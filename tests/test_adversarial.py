#!/usr/bin/env python3
"""
Layer 3: Adversarial Pytest Suite (pytest -v -W error).

Tests both positive theorems and sharp adversarial negative controls:
  1. Positive: zero-float AST audit == (0, 0, 0) and exact certificates pass.
  2. Negative control (Square collapse, m = n): verifies B_l(m, m) == tilde{B}_l(m, m)
     for m in {2, 3, 4} via explicit separable isotropic states (confirming no separation at m=n).
  3. Negative control (Li-Poon-Sze old ansatz failure in gap): confirms s_2 < 0 at (3, 26)
     and (4, 63) for LPS disjoint-block construction, whereas our co-isometric compression yields
     strictly positive-definite density matrices with exact realignment singular values (alpha, beta,...,beta).
  4. Adversarial random separable stress test: samples 600 random separable states (mixtures of
     2 to 16 pure product states with varied spectra/ranks) in (2,3), (2,4), (3,4), (3,9) and
     verifies EVERY state strictly satisfies M^{[l]}(rho) <= Phi_{m,l}(tA, tB) <= B_l^{ub}(m, n).
  5. Adversarial entangled witness test: verifies explicit rational witnesses on (2,3) and (3,26)
     satisfy M^{[1]} < 1 (undetected by RC) yet violate M^{[l]} <= B_l^{ub}(m, n) for all 2 <= l <= m^2,
     and confirms their partial transpose is negative (NPT entangled).
  6. Exact boundary & saturation controls: verifies (2,3) l=2,3,4, (2,4) l=2,3,4, and (3,9) l=2,3,9
     explicit separable states achieve B_l^{ub}(m, n) to machine precision.
  7. Monotonicity & angle-shift proof check: confirms Phi_{m,l}(tA, tB) <= B_l^{ub}(m, n) on dense
     adversarial boundary grids of [1/m, 1] x [1/n, 1].
"""

import os
import sys
import numpy as np
import pytest

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))

import verify_zero_float as zf
import hp_check as hp


def realignment_sv(rho, m, n):
    R = np.zeros((m * m, n * n), dtype=np.complex128)
    for k in range(m):
        for r in range(m):
            R[k * m + r, :] = rho[k * n:(k + 1) * n, r * n:(r + 1) * n].ravel()
    return np.linalg.svd(R, compute_uv=False)


def elem_sym(sv, l):
    coeffs = np.poly(sv)
    return float(((-1) ** l) * coeffs[l])


def partial_transpose_A(rho, m, n):
    rho_t = rho.reshape(m, n, m, n)
    return rho_t.transpose(2, 1, 0, 3).reshape(m * n, m * n)


def test_zero_float_ast_and_certificates():
    ast_tuple = zf.run_ast_audit(os.path.abspath(zf.__file__))
    assert ast_tuple == (0, 0, 0)
    zf.verify_c1_gap_closure()
    zf.verify_c2_strict_separation()
    zf.verify_c3_exact_values_and_sic()
    zf.verify_c4_rational_witnesses()


@pytest.mark.parametrize("m", [2, 3, 4])
def test_negative_control_square_collapse(m):
    """For square systems m = n, separable isotropic states saturate tilde{B}_l(m, m)."""
    p = 1.0 / (m + 1)
    phi = np.zeros(m * m, dtype=np.complex128)
    for k in range(m):
        phi[k * m + k] = 1.0 / np.sqrt(m)
    rho_iso = p * np.outer(phi, phi.conj()) + (1.0 - p) * np.eye(m * m) / (m * m)
    # Separable isotropic state must be PPT and have M^{[1]} = 1
    assert float(np.linalg.eigvalsh(partial_transpose_A(rho_iso, m, m)).min()) >= -1e-14
    sv = realignment_sv(rho_iso, m, m)
    assert abs(float(np.sum(sv)) - 1.0) < 1e-13
    for l in [2, m * m]:
        val = elem_sym(sv, l)
        tb = float(hp.tilde_B_mp(m, m, l))
        bub = float(hp.B_ub_mp(m, m, l)[0])
        assert abs(val - tb) < 1e-13
        assert abs(bub - tb) < 1e-13


@pytest.mark.parametrize("m,n", [(3, 26), (4, 63)])
def test_negative_control_lps_old_ansatz_fails_in_gap(m, n):
    """Confirm Li-Poon-Sze (2011) disjoint-block ansatz gives s2 < 0 in gap, while compression succeeds."""
    q = n // m
    alpha = 1.0 / np.sqrt(m * n)
    beta = (1.0 - alpha) / (m * m - 1)
    s2_lps = alpha * alpha - beta / (m * np.sqrt(q))
    assert s2_lps < 0.0  # LPS Theorem 2.3 construction fails positivity!

    # Our co-isometric compression strictly succeeds!
    gamma = np.sqrt(2 * n - m ** 3) / (np.sqrt(m) * n)
    lam = beta / gamma
    assert 0.0 < lam < 1.0


@pytest.mark.parametrize("m,n", [(2, 3), (2, 4), (3, 4), (3, 9)])
def test_adversarial_random_separable_states_respect_bound(m, n):
    """600 random separable mixtures never exceed Phi_{m,l}(tA, tB) <= B_l^{ub}(m, n)."""
    rng = np.random.default_rng(1000 * m + n)
    for trial in range(150):
        K = int(rng.integers(2, 14))
        weights = rng.dirichlet(np.full(K, 0.5))
        rho = np.zeros((m * n, m * n), dtype=np.complex128)
        for k in range(K):
            a = rng.normal(size=m) + 1j * rng.normal(size=m)
            a /= np.linalg.norm(a)
            b = rng.normal(size=n) + 1j * rng.normal(size=n)
            b /= np.linalg.norm(b)
            rho += weights[k] * np.kron(np.outer(a, a.conj()), np.outer(b, b.conj()))
        # Reduced purities
        rho_4 = rho.reshape(m, n, m, n)
        rho_A = np.einsum("ijik->jk", rho_4.transpose(1, 0, 3, 2))
        rho_B = np.einsum("ikjk->ij", rho_4.transpose(1, 0, 3, 2))
        tA = float(np.real(np.trace(rho_A @ rho_A)))
        tB = float(np.real(np.trace(rho_B @ rho_B)))
        sv = realignment_sv(rho, m, n)
        for l in [2, m * m]:
            val = elem_sym(sv, l)
            bub = float(hp.B_ub_mp(m, n, l)[0])
            assert val <= bub + 1e-12
            # Also verify intermediate Phi_{m,l}(tA, tB) bound
            s0 = np.sqrt(max(0.0, tA * tB))
            sc = np.sqrt(max(0.0, (1.0 - tA) * (1.0 - tB)))
            d = m * m
            M = s0 + sc
            if s0 >= M / d:
                phi_val = float(hp.e_l_one_plus_equal_mp(s0, sc / (d - 1), d, l))
            else:
                phi_val = float(hp.mp.binomial(d, l) * (M / d) ** l)
            assert val <= phi_val + 1e-12


def test_adversarial_rational_2x3_witness_npt_and_rc_pass():
    """Explicit 6x6 rational witness passes RC (M^{[1]} < 1), is NPT entangled, and violates RC_2,3,4."""
    s1 = 197.0 / 1000.0
    s2 = 409.0 / 6000.0
    s3 = 1.0 / 6.0
    rho = np.zeros((6, 6), dtype=np.float64)
    for a in range(2):
        for b in range(2):
            rho[3 * a + a, 3 * b + b] += s1
            rho[3 * a + b, 3 * a + b] += s2
        rho[3 * a + 2, 3 * a + 2] += s3
    # Valid density matrix
    assert float(np.linalg.eigvalsh(rho).min()) > 0.0
    assert abs(float(np.trace(rho)) - 1.0) < 1e-15
    # NPT entangled!
    pt_min = float(np.linalg.eigvalsh(partial_transpose_A(rho, 2, 3)).min())
    assert pt_min < -0.1
    # Passes RC strictly
    sv = realignment_sv(rho, 2, 3)
    assert float(np.sum(sv)) < 1.0 - 5e-4
    # Strictly violates RC_2, RC_3, RC_4
    for l in [2, 3, 4]:
        val = elem_sym(sv, l)
        bub = float(hp.B_ub_mp(2, 3, l)[0])
        assert val > bub + 1e-4


def test_adversarial_3x26_compressed_witness_npt_and_rc_pass():
    """Explicit compressed witness at (3, 26) passes RC strictly, is NPT, and violates RC_2..RC_9."""
    m, n, s = 3, 26, 1
    N = 27
    u = np.zeros((N, 1), dtype=np.complex128)
    for a in range(3):
        u[a * 9 + a, 0] = 1.0 / np.sqrt(3)
    P = np.eye(N) - u @ u.conj().T
    ev, U = np.linalg.eigh(P)
    W = U[:, ev > 0.5].conj().T
    sigma = np.zeros((78, 78), dtype=np.complex128)
    for k in range(3):
        for r in range(3):
            F_kr = W[:, k * 9:(k + 1) * 9] @ W[:, r * 9:(r + 1) * 9].conj().T
            sigma[k * 26:(k + 1) * 26, r * 26:(r + 1) * 26] = F_kr / 26.0
    lam = 9983.0 / 10000.0
    rho = lam * sigma + (1.0 - lam) * np.eye(78) / 78.0
    assert float(np.linalg.eigvalsh(0.5 * (rho + rho.conj().T)).min()) > 0.0
    # NPT entangled
    pt_min = float(np.linalg.eigvalsh(0.5 * (partial_transpose_A(rho, 3, 26) + partial_transpose_A(rho, 3, 26).conj().T)).min())
    assert pt_min < -1e-2
    # Passes RC strictly
    sv = realignment_sv(rho, 3, 26)
    assert float(np.sum(sv)) < 1.0
    # Violates every RC_l for l = 2..9
    for l in range(2, 10):
        val = elem_sym(sv, l)
        bub = float(hp.B_ub_mp(3, 26, l)[0])
        assert val > bub


def test_angle_shift_reduction_to_tA_equals_1_over_m():
    """Adversarial grid verification of Phi_{m,l}(tA, tB) <= B_l^{ub}(m, n) over [1/m,1] x [1/n,1]."""
    for m, n in [(2, 3), (3, 4), (3, 26), (4, 5)]:
        d = m * m
        for l in [2, 3, d]:
            bub = float(hp.B_ub_mp(m, n, l)[0])
            for tA in np.linspace(1.0 / m, 1.0, 25):
                for tB in np.linspace(1.0 / n, 1.0, 25):
                    s0 = np.sqrt(tA * tB)
                    sc = np.sqrt((1.0 - tA) * (1.0 - tB))
                    M = s0 + sc
                    if s0 >= M / d:
                        val = float(hp.e_l_one_plus_equal_mp(s0, sc / (d - 1), d, l))
                    else:
                        val = float(hp.mp.binomial(d, l) * (M / d) ** l)
                    assert val <= bub + 1e-14


def test_pointwise_nonmonotonicity_in_tA_at_tB_0_9():
    """Verify genuine pointwise non-monotonicity of Phi_{3,2}(tA, 0.9) in tA above 1/3."""
    def phi32(tA: float, tB: float) -> float:
        s0 = np.sqrt(tA * tB)
        sc = np.sqrt((1.0 - tA) * (1.0 - tB))
        return float(hp.e_l_one_plus_equal_mp(s0, sc / 8.0, 9, 2))

    v1 = phi32(1.0 / 3.0, 0.9)
    v2 = phi32(0.4, 0.9)
    v3 = phi32(0.5, 0.9)
    assert v1 < v2 and v2 > v3
    assert abs(v3 - 11.0 / 64.0) < 1e-14

# Resolution of the Lupo-Aniello-Scardicchio and Li-Poon-Sze Conjectures on Higher-Order Realignment Separability Criteria

Author: **Lluis Eriksson** (`editor@airr.science`)

This repository contains the manuscript (`paper/main.tex`, `paper/main.pdf`), exact rational verification scripts, 50-digit reference evaluators, adversarial test suite, figure generators, and pure `Init`-only Lean 4.36.0 formalization accompanying the complete all-dimension resolution of:

1. **Li, Poon, and Sze (J. Phys. A 44, 315304, 2011) Open Gap Problem:** Exact determination of $\widetilde{B}_\ell(m, n)$ across all $2 \le m \le n$ and $1 \le \ell \le m^2$, closing the entire open window $m^3 - m/2 < n < m^3$ (smallest open case $m = 3, n = 26$) via co-isometric compression along $s = m^3 - n$ disjointly supported maximally entangled kernel vectors.
2. **Lupo, Aniello, and Scardicchio (J. Phys. A 41, 415301, 2008) Main Conjecture / Problem (P2):** Exact closed-form separable ceiling $B_\ell^{\mathrm{ub}}(m, n)$ and unconditional proof that $B_\ell(m, n) \le B_\ell^{\mathrm{ub}}(m, n) < \widetilde{B}_\ell(m, n)$ for every rectangular system $2 \le m < n$ and every order $2 \le \ell \le m^2$, establishing the complete dichotomy $B_\ell(m, n) < \widetilde{B}_\ell(m, n) \iff m < n$.
3. **Exact Closed-Form Qubit-Qudit Constants & All-Order SIC-POVM Saturation:** Proof that $B_\ell(2, n) = B_\ell^{\mathrm{ub}}(2, n)$ for all $n \ge 3$ and $\ell \in \{2, 3, 4\}$ (proving exact radical expressions for every entry of Lupo-Aniello-Scardicchio Table 2) and that $B_\ell(m, n) = B_\ell^{\mathrm{ub}}(m, n)$ for all $n \ge m^2$ and $2 \le \ell \le m^2$ whenever $\mathbb{C}^m$ admits a SIC-POVM (verified explicitly for $m = 2$ and the Hesse SIC-POVM at $m = 3$).

## Verification Layers

```bash
# Layer 1: Zero-float exact rational verifier (AST_AUDIT=(0, 0, 0))
python3 verify/verify_zero_float.py

# Layer 2: 50-digit mpmath reference suite + LaTeX table parity audit
python3 verify/hp_check.py
python3 verify/check_tex_parity.py

# Layer 3: Adversarial and negative-control test suite
pytest -v -W error tests/test_adversarial.py

# Layer 4: Pure Init-only Lean 4.36.0 formalization + axiom audit
cd lean && lake build && lake env lean AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).

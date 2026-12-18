#!/usr/bin/env python3
"""
Generate publication-grade 300-DPI figures for:
  "Complete Resolution of Higher-Order Realignment Separability Conjectures"
All plotted values are computed via 50-digit mpmath arithmetic (no raw float shortcuts).
Outputs:
  paper/figures/fig1_separation.pdf  (+ .png for visual inspection)
  paper/figures/fig2_unimodal_landscape.pdf  (+ .png for visual inspection)
"""
from __future__ import annotations

import math
from pathlib import Path
import mpmath as mp
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

mp.mp.dps = 50


def e_l_symmetric(d: int, ell: int, a: mp.mpf, b: mp.mpf) -> mp.mpf:
    """Exact elementary symmetric polynomial e_ell(a, b, ..., b) with (d-1) copies of b."""
    term1 = mp.binomial(d - 1, ell - 1) * a * (b ** (ell - 1))
    term2 = mp.binomial(d - 1, ell) * (b ** ell) if ell <= d - 1 else mp.mpf(0)
    return term1 + term2


def B_tilde(m: int, n: int, ell: int) -> mp.mpf:
    d = m * m
    if n >= m ** 3:
        return mp.binomial(d, ell) / (mp.mpf(d) ** ell)
    alpha = mp.mpf(1) / mp.sqrt(m * n)
    beta = (mp.mpf(1) - alpha) / (d - 1)
    return e_l_symmetric(d, ell, alpha, beta)


def Phi_mp(m: int, ell: int, tA: mp.mpf, tB: mp.mpf) -> mp.mpf:
    d = m * m
    s0 = mp.sqrt(tA * tB)
    sc = mp.sqrt((1 - tA) * (1 - tB))
    M = s0 + sc
    if s0 >= M / d:
        return e_l_symmetric(d, ell, s0, sc / (d - 1))
    return mp.binomial(d, ell) * ((M / d) ** ell)


def t_star_mp(m: int, ell: int) -> mp.mpf:
    d = m * m
    c = (mp.mpf(d - ell) * mp.sqrt(m - 1)) / (d - 1)
    return mp.mpf(2) / (2 * ell + c * c + c * mp.sqrt(c * c + 4 * (ell - 1)))


def B_ub_mp(m: int, n: int, ell: int) -> mp.mpf:
    t_opt = max(mp.mpf(1) / n, t_star_mp(m, ell))
    return Phi_mp(m, ell, mp.mpf(1) / m, t_opt)


def setup_style() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 10,
        "axes.labelsize": 10.5,
        "axes.titlesize": 11,
        "legend.fontsize": 8.8,
        "xtick.labelsize": 9.2,
        "ytick.labelsize": 9.2,
        "axes.linewidth": 0.9,
        "lines.linewidth": 1.8,
        "figure.dpi": 300,
        "savefig.dpi": 300,
    })


def make_fig1(out_dir: Path) -> None:
    fig, axes = plt.subplots(1, 2, figsize=(10.6, 4.2), constrained_layout=True)

    # Panel (a): m = 2, n = 2..12
    ax = axes[0]
    ns2 = list(range(2, 13))
    palette2 = {2: "#1f5a96", 3: "#d1621d", 4: "#217a4d"}
    markers2 = {2: "o", 3: "s", 4: "^"}
    for ell in (2, 3, 4):
        ratios = [float(B_ub_mp(2, n, ell) / B_tilde(2, n, ell)) for n in ns2]
        lbl = rf"$\ell = {ell}$ (exact $B_{ell}(2, n)$ for $n \geq 3$)"
        ax.plot(ns2, ratios, marker=markers2[ell], markersize=5.2,
                color=palette2[ell], label=lbl, zorder=3)

    ax.axhline(1.0, color="#555555", linestyle="--", linewidth=1.0, zorder=1)
    ax.axvline(8, color="#888888", linestyle=":", linewidth=1.1, zorder=1)
    ax.text(8.18, 0.955, r"$n = m^3 = 8$", fontsize=8.8, color="#444444")
    ax.axvspan(2.6, 12.4, color="#eef5fb", alpha=0.55, zorder=0)
    ax.annotate(
        r"Square collapse ($m=n=2$)",
        xy=(2, 1.0), xytext=(3.1, 1.018),
        fontsize=8.3, color="#222222",
        arrowprops=dict(arrowstyle="->", color="#444444", lw=0.8),
    )
    ax.annotate(
        r"Exact LAS Table 2" + "\n" + r"($n=3$: $B_\ell = B_\ell^{\mathrm{ub}}$)",
        xy=(3, float(B_ub_mp(2, 3, 4) / B_tilde(2, 3, 4))),
        xytext=(4.3, 0.56),
        fontsize=8.3, color="#1b4d33",
        arrowprops=dict(arrowstyle="->", color="#217a4d", lw=0.9),
    )
    ax.set_title(r"(a) Qubit-qudit systems ($m = 2$, $2 \leq n \leq 12$)")
    ax.set_xlabel(r"Second subsystem dimension $n$")
    ax.set_ylabel(r"Separation ratio $B_\ell^{\mathrm{ub}}(m, n) / \tilde{B}_\ell(m, n)$")
    ax.set_xlim(1.6, 12.4)
    ax.set_ylim(0.45, 1.055)
    ax.set_xticks(ns2)
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel (b): m = 3, n = 3..32
    ax = axes[1]
    ns3 = list(range(3, 33))
    palette3 = {2: "#1f5a96", 4: "#8c3b9c", 9: "#c4302b"}
    markers3 = {2: "o", 4: "s", 9: "D"}
    for ell in (2, 4, 9):
        ratios = [float(B_ub_mp(3, n, ell) / B_tilde(3, n, ell)) for n in ns3]
        ax.plot(ns3, ratios, marker=markers3[ell], markersize=3.8, markevery=2,
                color=palette3[ell], label=rf"$\ell = {ell}$", zorder=3)

    ax.axhline(1.0, color="#555555", linestyle="--", linewidth=1.0, zorder=1)
    ax.axvline(9, color="#217a4d", linestyle="-.", linewidth=1.1, zorder=2)
    ax.text(9.5, 0.53, r"Hesse SIC" + "\n" + r"($n \geq 9$)", fontsize=8.3, color="#1b5e3a")
    ax.axvspan(25.5, 26.5, color="#fde6d8", alpha=0.9, zorder=1)
    ax.axvline(27, color="#888888", linestyle=":", linewidth=1.1, zorder=2)
    r26_l2 = float(B_ub_mp(3, 26, 2) / B_tilde(3, 26, 2))
    ax.scatter([26], [r26_l2], color="#b84400", s=42, zorder=5)
    ax.annotate(
        r"LPS gap closed" + "\n" + r"($n = 26$, Thm 1)",
        xy=(26, r26_l2), xytext=(15.5, 0.72),
        fontsize=8.3, color="#9a3700",
        arrowprops=dict(arrowstyle="->", color="#b84400", lw=0.95),
    )
    ax.text(27.4, 0.25, r"$n = m^3 = 27$", fontsize=8.5, color="#444444")
    ax.set_title(r"(b) Qutrit-qudit systems ($m = 3$, $3 \leq n \leq 32$)")
    ax.set_xlabel(r"Second subsystem dimension $n$")
    ax.set_ylabel(r"Separation ratio $B_\ell^{\mathrm{ub}}(m, n) / \tilde{B}_\ell(m, n)$")
    ax.set_xlim(2.3, 32.7)
    ax.set_ylim(-0.02, 1.06)
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(loc="lower left", bbox_to_anchor=(0.02, 0.03), frameon=True, framealpha=0.94)

    fig.savefig(out_dir / "fig1_separation.pdf", bbox_inches="tight")
    fig.savefig(out_dir / "fig1_separation.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2(out_dir: Path) -> None:
    fig, axes = plt.subplots(1, 2, figsize=(10.6, 4.25), constrained_layout=True)

    # Panel (a): (t_A, t_B) landscape of Phi_{2,2}(t_A, t_B) with angle-shift flow
    ax = axes[0]
    tA_vals = np.linspace(0.5, 1.0, 90)
    tB_vals = np.linspace(1.0 / 3.0, 1.0, 90)
    Z = np.zeros((len(tB_vals), len(tA_vals)))
    for i, tb in enumerate(tB_vals):
        tb_mp = mp.mpf(str(tb))
        for j, ta in enumerate(tA_vals):
            Z[i, j] = float(Phi_mp(2, 2, mp.mpf(str(ta)), tb_mp))

    levels = np.linspace(0.0, 0.35, 18)
    cf = ax.contourf(tA_vals, tB_vals, Z, levels=levels, cmap="YlGnBu")
    cs = ax.contour(tA_vals, tB_vals, Z, levels=[0.10, 0.20, 0.28, 0.32, 0.34],
                    colors="#1a1a1a", linewidths=0.7, alpha=0.75)
    ax.clabel(cs, inline=True, fontsize=7.8, fmt="%.2f")
    cbar = fig.colorbar(cf, ax=ax, pad=0.02)
    cbar.set_label(r"$\Phi_{2, 2}(t_A, t_B)$", fontsize=9.5)

    # Plot feasible piecewise trajectories of Section 4.2:
    # (i) Case 3 & Case 2 diagonal: theta_B - theta_A = delta <= 0 (t_B >= t_A), pushing onto t_A = 1/2
    thetaA_max = math.acos(math.sqrt(0.5))
    for delta in (-0.34, -0.18, 0.0):
        thA = np.linspace(max(0.08, -delta + 0.04), thetaA_max, 50)
        thB = thA + delta
        mask = (thB >= 0.0) & (np.cos(thB) ** 2 >= 1.0 / 3.0)
        if np.sum(mask) >= 5:
            x_tr = np.cos(thA[mask]) ** 2
            y_tr = np.cos(thB[mask]) ** 2
            ax.plot(x_tr, y_tr, color="#ffffff", linewidth=1.35, linestyle="--", alpha=0.92)
            mid = len(x_tr) // 2
            if mid + 2 < len(x_tr):
                ax.annotate(
                    "", xy=(x_tr[mid + 2], y_tr[mid + 2]), xytext=(x_tr[mid], y_tr[mid]),
                    arrowprops=dict(arrowstyle="->", color="#ffffff", lw=1.3),
                )
    # (ii) Case 1 (theta_B >= theta_A^{max}, i.e., t_B <= 1/2): horizontal arrows at fixed t_B onto t_A = 1/2
    for tb_h in (0.44, 0.37):
        ax.plot([0.50, 0.94], [tb_h, tb_h], color="#ffe082", linewidth=1.3, linestyle="-.", alpha=0.92)
        ax.annotate(
            "", xy=(0.68, tb_h), xytext=(0.76, tb_h),
            arrowprops=dict(arrowstyle="->", color="#ffe082", lw=1.3),
        )

    t_opt_22 = float(t_star_mp(2, 2))
    ax.scatter([0.5], [t_opt_22], color="#e63946", edgecolor="#ffffff",
               marker="*", s=180, zorder=6, label=r"Global max $(1/2,\, t_{2,2}^*)$")
    ax.axvline(0.5, color="#e63946", linewidth=1.2, linestyle="-", alpha=0.8)
    ax.annotate(
        r"$t_{2,2}^* = \frac{10-\sqrt{10}}{20}$",
        xy=(0.5, t_opt_22), xytext=(0.61, 0.39),
        fontsize=8.6, color="#ffffff", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#ffffff", lw=1.0),
    )
    ax.set_title(r"(a) Angle-shift reduction of $\Phi_{2, 2}(t_A, t_B)$")
    ax.set_xlabel(r"Reduced purity $t_A = \mathrm{Tr}(\rho_A^2)$")
    ax.set_ylabel(r"Reduced purity $t_B = \mathrm{Tr}(\rho_B^2)$")
    ax.set_xlim(0.49, 1.0)
    ax.set_ylim(1.0 / 3.0, 1.0)
    ax.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Panel (b): Unimodal profiles g_{m,l}(t_B) / B_tilde(m, m^3)
    ax = axes[1]
    ts = np.logspace(np.log10(0.015), 0.0, 260)
    specs = [
        (2, 2, "#1f5a96", "-", r"$(m,\ell)=(2,2)$"),
        (2, 3, "#d1621d", "-", r"$(m,\ell)=(2,3)$"),
        (2, 4, "#217a4d", "-", r"$(m,\ell)=(2,4)$"),
        (3, 2, "#8c3b9c", "--", r"$(m,\ell)=(3,2)$"),
        (3, 9, "#c4302b", "--", r"$(m,\ell)=(3,9)$"),
    ]
    for m, ell, col, ls, lbl in specs:
        bt = B_tilde(m, m ** 3, ell)
        vals = [float(Phi_mp(m, ell, mp.mpf(1) / m, mp.mpf(str(t))) / bt) for t in ts]
        ax.plot(ts, vals, color=col, linestyle=ls, label=lbl, zorder=3)
        ts_star = float(t_star_mp(m, ell))
        y_star = float(Phi_mp(m, ell, mp.mpf(1) / m, t_star_mp(m, ell)) / bt)
        ax.scatter([ts_star], [y_star], color=col, edgecolor="#ffffff", s=45, zorder=5)

    ax.axhline(1.0, color="#444444", linestyle="--", linewidth=1.0, zorder=1)
    ax.text(0.017, 1.015, r"RC plateau $\tilde{B}_\ell(m, m^3)$", fontsize=8.4, color="#333333")
    ax.axvline(1.0 / 10.0, color="#777777", linestyle=":", linewidth=1.0)
    ax.text(0.106, 0.04, r"$t_{\mathrm{crit}}(2)=\frac{1}{10}$", fontsize=8.0, color="#555555")
    ax.axvline(1.0 / 33.0, color="#777777", linestyle=":", linewidth=1.0)
    ax.text(0.032, 0.04, r"$t_{\mathrm{crit}}(3)=\frac{1}{33}$", fontsize=8.0, color="#555555")

    ax.set_xscale("log")
    ax.set_title(r"(b) Unimodal ceiling $g_{m, \ell}(t_B) / \tilde{B}_\ell(m, m^3)$")
    ax.set_xlabel(r"Second subsystem purity $t_B$ (log scale)")
    ax.set_ylabel(r"Normalized separable bound $g_{m,\ell}(t_B) / \tilde{B}_\ell(m, m^3)$")
    ax.set_xlim(0.015, 1.02)
    ax.set_ylim(-0.02, 1.22)
    ax.grid(True, which="both", linestyle=":", alpha=0.4)
    ax.legend(loc="upper center", frameon=True, framealpha=0.94, ncol=3, fontsize=7.9, columnspacing=0.9)

    fig.savefig(out_dir / "fig2_unimodal_landscape.pdf", bbox_inches="tight")
    fig.savefig(out_dir / "fig2_unimodal_landscape.png", bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    setup_style()
    repo_root = Path(__file__).resolve().parents[1]
    out_dir = repo_root / "paper" / "figures"
    out_dir.mkdir(parents=True, exist_ok=True)
    make_fig1(out_dir)
    make_fig2(out_dir)
    print("FIGURES_GENERATED_OK")


if __name__ == "__main__":
    main()

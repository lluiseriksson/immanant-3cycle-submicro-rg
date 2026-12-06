#!/srv/venv/science/bin/python3
"""
Generate 3 publication-grade 300-DPI figures for:
  "Sub-Microscopic 3-Cycle Renormalization-Group Self-Similarity, Universal
   Z_3-Symmetry Obstructions, and Quantitative Rouche Thresholds for Signed
   Immanant Matching Polynomials"

Zero overlapping labels; clean serif typography for LaTeX PDF.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import verify_immanant_3cycle_rg as v  # noqa: E402

FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.3,
    "axes.titlesize": 10.0,
    "axes.labelsize": 9.3,
    "legend.fontsize": 7.6,
    "xtick.labelsize": 8.3,
    "ytick.labelsize": 8.3,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
})


def make_fig1():
    """Fig 1: Z_3-Symmetric Root Orbits of Psi_{delta_r}^{(3)} & Tail/2-Quotient-Invariant Convergence."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.2), constrained_layout=True)

    # Panel A: Exact Z_3 root orbits of Psi_{delta_2}^{(3)} and Psi_{delta_3}^{(3)}
    # overlaid with finite-s zoomed roots of lambda(s; (3,2,1), ()) at s=1000!
    ax1.axhline(0.0, color="#999999", ls=":", lw=0.8)
    ax1.axvline(0.0, color="#999999", ls=":", lw=0.8)
    for ang_deg in [0, 60, 120, 180, -120, -60]:
        rad = math.radians(ang_deg)
        ax1.plot([0, 2.75 * math.cos(rad)], [0, 2.75 * math.sin(rad)], "--",
                 color="#cccccc" if ang_deg % 120 != 0 else "#999999", lw=0.85, zorder=1)

    # Exact Psi_{delta_2}^{(3)} = xi^3 - 2
    p2 = [float(x) for x in reversed(v.psi3_exact_coeffs(2))]
    r2 = np.roots(p2)
    ax1.plot(r2.real, r2.imag, "s", mfc="none", mec="#1f77b4", mew=1.8, ms=9.5, zorder=5,
             label=r"$\Psi_{\delta_2}^{(3)}(\xi)=\xi^3-2$ ($r=2$)")

    # Exact Psi_{delta_3}^{(3)} = xi^6 - 10 xi^3 - 20
    p3 = [float(x) for x in reversed(v.psi3_exact_coeffs(3))]
    r3 = np.roots(p3)
    ax1.plot(r3.real, r3.imag, "o", mfc="none", mec="#d62728", mew=1.8, ms=10.5, zorder=5,
             label=r"$\Psi_{\delta_3}^{(3)}(\xi)=\xi^6-10\xi^3-20$ ($r=3$)")

    # Finite-s zoomed roots at s = 1000 (s^{1/3}=10) for lambda_{3,0} = (3,2,1) and lambda_{3,1} = (3,2,1,1,1)
    for mu_lbl, mu_t, col, mk in [
        (r"$\mu=(3,2,1)$ ($s=1000$)", (3, 2, 1), "#d62728", "o"),
        (r"$\mu=(3,2,1^3)$ ($s=1000$)", (3, 2, 1, 1, 1), "#2ca02c", "^"),
        (r"$\mu=(2,1^3)$ ($s=1000$)", (2, 1, 1, 1), "#1f77b4", "s"),
    ]:
        cs = v.expand_Q_in_xi(10, mu_t)
        hi_lo = [float(x) for x in reversed(cs)]
        rts = np.roots(hi_lo)
        # Keep only sub-microscopic roots (|xi| < 3.2)
        sub = rts[np.abs(rts) < 3.2]
        ax1.plot(sub.real, sub.imag, mk, color=col, ms=5.2, zorder=6, label=mu_lbl)

    ax1.set_xlim(-2.95, 2.95)
    ax1.set_ylim(-2.55, 3.65)
    ax1.set_aspect("equal", adjustable="box")
    ax1.set_title(r"(a) $\mathbb{Z}_3$-Symmetric Orbits of $\Psi_{\delta_r}^{(3)}(\xi)$ vs $s=1000$")
    ax1.set_xlabel(r"$\mathrm{Re}(\xi)$")
    ax1.set_ylabel(r"$\mathrm{Im}(\xi)$")
    ax1.grid(True, ls="--", alpha=0.28)
    ax1.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.96, fontsize=6.7, columnspacing=0.8)

    # Panel B: Log-log O(s^{-1}) convergence of |c_3/c_6 - (-10)| across 3 distinct 2-quotients above delta_3
    sc_vals = [4, 6, 10, 20, 30]
    s_vals = [sc ** 3 for sc in sc_vals]
    configs = [
        (r"$\lambda_{3,0}=(3,2,1)$ ($\alpha=\emptyset,\beta=\emptyset$)", (3, 2, 1), "#1f77b4", "o"),
        (r"$\lambda_{3,1}=(3,2,1^3)$ ($\alpha=(1),\beta=\emptyset$)", (3, 2, 1, 1, 1), "#2ca02c", "s"),
        (r"$\mu=(5,2,1)$ ($\alpha=\emptyset,\beta=(1)$)", (5, 2, 1), "#d62728", "^"),
    ]
    for lbl, mu_t, col, mk in configs:
        errs = []
        for sc in sc_vals:
            cs = v.expand_Q_in_xi(sc, mu_t)
            err = abs(float(v.q_div(cs[3], cs[6])) - (-10.0))
            errs.append(err)
        ax2.loglog(s_vals, errs, "-" + mk, color=col, lw=1.7, ms=5.5, label=lbl)

    # Reference O(s^{-1}) slope line (same mod-3 residue correction scales as O(s^{-1}) via S=2s+1 & excess-3 terms)
    s_ref = np.array([64.0, 27000.0])
    ax2.loglog(s_ref, 220.0 * (s_ref ** (-1.0)), "k--", lw=1.2, label=r"Reference slope $O(s^{-1})$")
    ax2.set_title(r"(b) $2$-Quotient-Invariant Convergence to $\xi^3$-Coeff $(-10)$ ($r=3$)")
    ax2.set_xlabel(r"$2$-core staircase index $s$")
    ax2.set_ylabel(r"Absolute error $|c_3/c_6 - (-10)|$")
    ax2.grid(True, which="both", ls="--", alpha=0.28)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.95, fontsize=7.3)

    fig.savefig(FIG_DIR / "fig1_submicro_3cycle_rg_universality.png", dpi=300)
    plt.close(fig)


def make_fig2():
    """Fig 2: Transposition-Graph Excess Dichotomy & Exact Staircase 3-Cycle Character Law."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.2), constrained_layout=True)

    # Panel A: Transposition-graph component excess 3e - 2V across connected (V, e)
    ax1.axhline(0.0, color="#555555", ls="--", lw=1.0, zorder=1)
    ax1.axhspan(0.5, 13.5, color="#fdd0a2", alpha=0.28, zorder=0)
    Vs_other, ex_other = [], []
    for V in range(2, 7):
        for e in range(V - 1, min(V + 3, V * (V - 1) // 2 + 1)):
            exc = 3 * e - 2 * V
            if (V, e) == (2, 1) or (V, e) == (3, 2):
                continue
            Vs_other.append(V)
            ex_other.append(exc)
    ax1.scatter(Vs_other, ex_other, c="#d95f02", marker="x", s=52, lw=1.8, zorder=4,
                label=r"All other components ($3e-2V \geq +1$: $O(S^{-1/3})$)")
    ax1.scatter([2], [-1], c="#1f77b4", marker="o", s=110, edgecolors="black", lw=1.0, zorder=6,
                label=r"Unique $3e-2V = -1$: isolated $2$-cycle ($V=2,e=1$, capped $\leq v$)")
    ax1.scatter([3], [0], c="#2ca02c", marker="D", s=105, edgecolors="black", lw=1.0, zorder=6,
                label=r"Unique $3e-2V = 0$: isolated $3$-cycle ($V=3,e=2$)")

    ax1.annotate(r"$2$-cycle" + "\n" + r"($-1/3$)", xy=(2, -1), xytext=(2.42, -1.65), fontsize=7.8,
                 color="#08519c", arrowprops=dict(arrowstyle="->", color="#1f77b4", lw=1.0))
    ax1.annotate(r"$3$-cycle" + "\n" + r"($0$ excess)", xy=(3, 0), xytext=(3.55, -0.95), fontsize=7.8,
                 color="#006d2c", arrowprops=dict(arrowstyle="->", color="#2ca02c", lw=1.0))
    ax1.text(5.45, 0.95, "Strictly positive excess\nvanishes at scale $s^{-5/3}$", ha="center", va="center",
             fontsize=7.6, color="#8c2d04",
             bbox=dict(boxstyle="round,pad=0.25", fc="#fff5eb", ec="#d95f02", alpha=0.95))

    ax1.set_xlim(1.5, 6.5)
    ax1.set_ylim(-2.1, 13.2)
    ax1.set_xticks([2, 3, 4, 5, 6])
    ax1.set_title(r"(a) Transposition-Graph Component Excess $3e - 2V$")
    ax1.set_xlabel(r"Component vertex count $V$")
    ax1.set_ylabel(r"Scaled excess $3e - 2V$ (exponent $S^{-(3e-2V)/3}$)")
    ax1.grid(True, ls="--", alpha=0.28)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=7.0)

    # Panel B: Exact Staircase 3-Cycle Character Law -chi^{delta_r}(3)/f = 1/(r^2+r-4) & C_2(delta_r)
    rs_all = np.arange(2, 11)
    cs_all = rs_all * (rs_all + 1) // 2
    law_vals = 1.0 / (rs_all ** 2 + rs_all - 4.0)
    c2_vals = cs_all * (cs_all - 1) / 3.0

    # Exact MN points for r = 2..7
    rs_mn = np.arange(2, 8)
    mn_vals = []
    for r in rs_mn:
        dr = v.staircase(int(r))
        cr = int(r) * (int(r) + 1) // 2
        mn_vals.append(-float(v.chi_cycle_type(dr, (3,) + (1,) * (cr - 3))) / float(v.hook_dim(dr)))

    ax2.semilogy(rs_all, law_vals, "-", color="#1f77b4", lw=2.0,
                 label=r"Exact law $-\chi^{\delta_r}(3,1^{c-3})/f^{\delta_r} = \frac{1}{r^2+r-4}$")
    ax2.semilogy(rs_mn, mn_vals, "o", color="#1f77b4", ms=6.8, mec="black", mew=0.8,
                 label=r"Direct Murnaghan--Nakayama ($r=2\dots 7$, exact)")
    ax2.semilogy(rs_all, c2_vals, "-s", color="#d62728", lw=1.8, ms=5.0,
                 label=r"Leading $\xi^{c-3}$ magnitude $C_2(\delta_r) = \frac{c(r)(c(r)-1)}{3}$")
    ax2.set_xlim(1.6, 10.4)
    ax2.set_xticks(range(2, 11))
    ax2.set_title(r"(b) Exact Staircase $3$-Cycle Character Law & $C_2(\delta_r)$")
    ax2.set_xlabel(r"Staircase $2$-core index $r$ ($c(r)=\binom{r+1}{2}$)")
    ax2.set_ylabel(r"Exact magnitude (log scale)")
    ax2.grid(True, which="both", ls="--", alpha=0.28)
    ax2.legend(loc="center right", frameon=True, framealpha=0.95, fontsize=7.3)

    fig.savefig(FIG_DIR / "fig2_transposition_graph_excess_and_3cycle_law.png", dpi=300)
    plt.close(fig)


def make_fig3():
    """Fig 3: Complete Large-s Asymptotic Coverage Breakdown (w=1..12) & Quantitative S_0(w) Profile."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.2), constrained_layout=True)

    # Panel A: Stacked bar chart of ALL non-staircase oriented 2-quotients resolved across w = 1..12
    ws = np.arange(1, 13)
    by_A = []
    by_B = []
    by_C = []
    for w in ws:
        a_cnt = b_cnt = c_cnt = 0
        for a in range(int(w) + 1):
            b = int(w) - a
            for mu in v.partitions_of(a):
                for nu in v.partitions_of(b):
                    if b == 0 and mu == (1,) * int(w):
                        continue
                    if b >= 1:
                        a_cnt += 1
                    else:
                        r, _ = v.two_core_index(mu)
                        if r >= 2:
                            b_cnt += 1
                        else:
                            c_cnt += 1
        by_A.append(a_cnt)
        by_B.append(b_cnt)
        by_C.append(c_cnt)

    by_A = np.array(by_A)
    by_B = np.array(by_B)
    by_C = np.array(by_C)
    ax1.bar(ws, by_A, color="#9ecae1", edgecolor="#3182bd", lw=0.8,
            label=r"Thm 3: $b\geq 1$ explicit Rouché ($S_0(w)=4w^2 9^w$)")
    ax1.bar(ws, by_B, bottom=by_A, color="#fdae6b", edgecolor="#e6550d", lw=0.8,
            label=r"Thm 2: $b=0, r(\mu)\geq 2$ universal $3$-cycle RG")
    ax1.bar(ws, by_C, bottom=by_A + by_B, color="#a1d99b", edgecolor="#31a354", lw=0.8,
            label=r"Thm 4: $b=0, r(\mu)\leq 1$ non-real $\mu_{K_w}^\mu(u)$ (C12)")

    ax1.set_xticks(ws)
    ax1.set_title(r"(a) Complete Large-$s$ Classification of All $2$-Quotients ($w=1\dots 12$)")
    ax1.set_xlabel(r"$2$-weight $w = |\mu| + |\nu|$ (zero unresolved across all $w \leq 12$)")
    ax1.set_ylabel(r"Non-staircase $(\mu,\nu)$ pairs resolved")
    ax1.grid(True, axis="y", ls="--", alpha=0.28)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=7.2)

    # Panel B: Multi-scale root zoom schematic (log10 |z - 4/s| vs s) for mu = lambda_{3,1} = (3,2,1,1,1)
    # Shows the 3 distinct RG scaling regimes: macroscopic O(1/s), microscopic 2-cycle O(s^{-3/2}), sub-micro 3-cycle O(s^{-5/3})
    s_grid = np.logspace(1.2, 4.5, 120)
    ax2.loglog(s_grid, 4.0 / s_grid, "--", color="#555555", lw=1.4, label=r"Scale 1 (Macroscopic): $4/s \sim O(s^{-1})$")
    # Exact outer real root of mu_{K_8}^{(3,2,1,1,1)}(u) = u^8 - 7 u^6 is |u| = sqrt(7)!
    ax2.loglog(s_grid, 4.0 * math.sqrt(7.0) / (s_grid ** 1.5), "-.", color="#1f77b4", lw=1.6,
               label=r"Scale 2 ($2$-Cycle RG): $4\sqrt{7}/s^{3/2} \sim O(s^{-3/2})$")
    # Exact outer root radius of Psi_{delta_3}^{(3)} = xi^6 - 10 xi^3 - 20 -> xi^3 = 5 + 3*sqrt(5) ~ 11.708 -> |xi| ~ 2.271
    xi_outer = (5.0 + 3.0 * math.sqrt(5.0)) ** (1.0 / 3.0)
    ax2.loglog(s_grid, 4.0 * xi_outer / (s_grid ** (5.0 / 3.0)), "-", color="#d62728", lw=2.0,
               label=r"Scale 3 ($3$-Cycle RG): $4|\xi_{\max}|/s^{5/3} \sim O(s^{-5/3})$")

    # Overlay exact computed non-real root distances |z - 4/s| for lambda_{3,1} at s = 64, 216, 1000, 8000, 27000!
    sc_pts = [4, 6, 10, 20, 30]
    s_pts = [sc ** 3 for sc in sc_pts]
    d_outer_pts = []
    d_sub_pts = []
    for sc in sc_pts:
        s_val = sc ** 3
        cs = v.expand_Q_in_xi(sc, (3, 2, 1, 1, 1))
        rts = np.roots([float(x) for x in reversed(cs)])
        # Real outer roots have large |xi| ~ O(s^{1/6})
        # Complex sub-microscopic roots have |xi| ~ xi_outer ~ 2.27
        comp = rts[np.abs(rts.imag) > 0.1]
        max_comp_xi = np.max(np.abs(comp))
        d_sub_pts.append(4.0 * max_comp_xi / (s_val ** (5.0 / 3.0)))
        real_outer = rts[np.abs(rts.imag) <= 0.1]
        if len(real_outer) > 0:
            max_real_xi = np.max(np.abs(real_outer))
            d_outer_pts.append(4.0 * max_real_xi / (s_val ** (5.0 / 3.0)))
    ax2.loglog(s_pts, d_sub_pts, "o", color="#d62728", ms=6.2, mec="black", mew=0.8,
               label=r"Exact non-real roots of $\lambda_{3,1}$ ($s=64\dots 27000$)")
    ax2.loglog(s_pts, d_outer_pts, "s", color="#1f77b4", ms=5.6, mec="black", mew=0.7,
               label=r"Exact outer real $2$-cycle roots of $\lambda_{3,1}$")

    ax2.set_title(r"(b) Three-Scale RG Hierarchy for $\mu=\lambda_{3,1}=(3,2,1^3)$")
    ax2.set_xlabel(r"$2$-core staircase index $s$")
    ax2.set_ylabel(r"Root displacement $|z - 4/s|$")
    ax2.grid(True, which="both", ls="--", alpha=0.28)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.95, fontsize=6.9)

    fig.savefig(FIG_DIR / "fig3_multiscale_rg_hierarchy_and_asymptotic_coverage.png", dpi=300)
    plt.close(fig)


def main():
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures in", FIG_DIR)


if __name__ == "__main__":
    main()

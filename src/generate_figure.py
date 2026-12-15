#!/usr/bin/env python3
"""Generate publication-quality 3-panel figure for Cycle #51."""

from __future__ import annotations

from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import mpmath as mp
import numpy as np

mp.mp.dps = 30


def Z_UN(N: int, b):
    if N == 0:
        return mp.mpf(1)
    I = [mp.besseli(k, b) for k in range(N)]
    M = mp.matrix(N, N)
    for j in range(N):
        for k in range(N):
            M[j, k] = I[abs(j - k)]
    return mp.det(M)


def Z_Spn(n: int, b):
    x = 2 * b
    I = [mp.besseli(k, x) for k in range(2 * n + 2)]
    M = mp.matrix(n, n)
    for j in range(n):
        for k in range(n):
            M[j, k] = I[abs(j - k)] - I[j + k + 2]
    return mp.det(M)


def Z_SO_odd(n: int, b):
    x = 2 * b
    I = [mp.besseli(k, x) for k in range(2 * n + 1)]
    M = mp.matrix(n, n)
    for j in range(n):
        for k in range(n):
            M[j, k] = I[abs(j - k)] - I[j + k + 1]
    return mp.exp(b) * mp.det(M)


def Z_SO_even(n: int, b):
    x = 2 * b
    I = [mp.besseli(k, x) for k in range(2 * n)]
    M = mp.matrix(n, n)
    for j in range(n):
        for k in range(n):
            M[j, k] = I[k] if j == 0 else I[abs(j - k)] + I[j + k]
    return mp.det(M)


def Z_ON(N: int, b):
    if N % 2 == 0:
        return mp.mpf("0.5") * (Z_SO_even(N // 2, b) + Z_Spn(N // 2 - 1, b))
    n = (N - 1) // 2
    return mp.mpf("0.5") * (Z_SO_odd(n, b) + Z_SO_odd(n, -b))


def Z_SUN(N: int, b, Q: int = 12):
    I = [mp.besseli(m, b) for m in range(N + Q + 2)]
    tot = mp.mpf(0)
    for q in range(-Q, Q + 1):
        M = mp.matrix(N, N)
        for j in range(N):
            for k in range(N):
                M[j, k] = I[abs(j - k + q)]
        tot += mp.det(M)
    return tot


def k2_of(fn, b: float) -> float:
    if b < 1e-4:
        b = 1e-4
    x = mp.mpf(b)
    h = mp.mpf("1e-5")
    f0 = mp.log(fn(x))
    fp = mp.log(fn(x + h))
    fm = mp.log(fn(x - h))
    return float((fp - 2 * f0 + fm) / (h * h))


def main() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.0,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.linewidth": 0.8,
    })

    fig, axes = plt.subplots(1, 3, figsize=(13.2, 3.85), constrained_layout=True)

    # Panel (a): Normalized susceptibility kappa_2(beta) / kappa_2(0)
    ax = axes[0]
    bs = np.linspace(0.0, 5.5, 90)
    curves_a = [
        ("SO(3)", lambda x: Z_SO_odd(1, x), 1.0, "#b91c1c", "-", 1.8),
        ("SO(4)", lambda x: Z_SO_even(2, x), 1.0, "#ea580c", "--", 1.7),
        ("SU(3)", lambda x: Z_SUN(3, x), 0.5, "#9333ea", "-.", 1.7),
        ("SU(4)", lambda x: Z_SUN(4, x), 0.5, "#db2777", ":", 1.8),
        ("U(2)", lambda x: Z_UN(2, x), 0.5, "#1d4ed8", "-", 1.6),
        ("Sp(2)", lambda x: Z_Spn(2, x), 1.0, "#0f766e", "--", 1.6),
        ("O(3)", lambda x: Z_ON(3, x), 1.0, "#334155", "-.", 1.5),
    ]
    ax.axhline(1.0, color="#64748b", lw=1.0, ls=":", zorder=1)
    for label, fn, k20, col, ls, lw in curves_a:
        ys = [1.0 if b == 0.0 else k2_of(fn, b) / k20 for b in bs]
        ax.plot(bs, ys, label=label, color=col, ls=ls, lw=lw)
    ax.set_xlabel(r"Coupling $\beta$")
    ax.set_ylabel(r"Normalized susceptibility $\kappa_2^G(\beta)/\kappa_2^G(0)$")
    ax.set_title(r"(a) $\det U = 1$ susceptibility peak dichotomy")
    ax.set_xlim(0, 5.5)
    ax.set_ylim(0.0, 1.55)
    ax.legend(ncol=2, frameon=True, framealpha=0.92, loc="upper right")
    ax.grid(True, alpha=0.22, lw=0.6)

    # Panel (b): Verblunsky coefficients r_N(beta) for U(1..4)
    ax = axes[1]
    bs2 = np.linspace(0.02, 11.0, 100)
    cols_b = ["#1e3a8a", "#2563eb", "#0284c7", "#0d9488"]
    for idx, N in enumerate([1, 2, 3, 4]):
        rs = []
        for b in bs2:
            xb = mp.mpf(b)
            Dm = Z_UN(N - 1, xb)
            D0 = Z_UN(N, xb)
            Dp = Z_UN(N + 1, xb)
            r = mp.sqrt(max(mp.mpf(0), 1 - (Dp * Dm) / (D0 * D0)))
            rs.append(float(r))
        ax.plot(bs2, rs, label=rf"$r_{N}(\beta)$ ($N={N}$)", color=cols_b[idx], lw=1.8)
        ax.axvline(2 * N, color=cols_b[idx], ls=":", lw=0.85, alpha=0.55)
    ax.set_xlabel(r"Coupling $\beta$")
    ax.set_ylabel(r"Verblunsky coefficient $r_N(\beta)$")
    ax.set_title(r"(b) Monotonicity $r_N'(\beta) > 0$ across $\beta_c = 2N$")
    ax.set_xlim(0, 11.0)
    ax.set_ylim(0, 1.03)
    ax.legend(frameon=True, framealpha=0.92, loc="lower right")
    ax.grid(True, alpha=0.22, lw=0.6)

    # Panel (c): Imaginary-axis parity dichotomy: scaled r^{d_perp/2} Z_G(ir)
    ax = axes[2]
    rs_grid = np.linspace(0.5, 14.0, 220)
    ax.axhline(0.0, color="#111827", lw=0.9, ls="-", zorder=1)
    # Balanced strictly positive groups
    y_u2 = [float(mp.re(Z_UN(2, 1j * mp.mpf(r)))) * r for r in rs_grid]
    y_so4 = [float(mp.re(Z_SO_even(2, 1j * mp.mpf(r)))) * r for r in rs_grid]
    y_sp2 = [float(mp.re(Z_Spn(2, 1j * mp.mpf(r)))) * (r ** 3) for r in rs_grid]
    # Unbalanced oscillatory groups
    y_u1 = [float(mp.re(Z_UN(1, 1j * mp.mpf(r)))) * (r ** 0.5) for r in rs_grid]
    y_so6 = [float(mp.re(Z_SO_even(3, 1j * mp.mpf(r)))) * (r ** 3.5) * 0.25 for r in rs_grid]

    ax.plot(rs_grid, y_sp2, label=r"$r^3 Z_{\mathrm{Sp}(2)}(ir) \to 4/\pi$", color="#0f766e", lw=1.7)
    ax.plot(rs_grid, y_so4, label=r"$r Z_{\mathrm{SO}(4)}(ir) \to 2/\pi$", color="#ea580c", lw=1.7, ls="--")
    ax.plot(rs_grid, y_u2, label=r"$r Z_{\mathrm{U}(2)}(ir) \to 2/\pi$", color="#1d4ed8", lw=1.6, ls="-.")
    ax.plot(rs_grid, y_u1, label=r"$r^{1/2} Z_{\mathrm{U}(1)}(ir)$ (osc.)", color="#991b1b", lw=1.25, alpha=0.85)
    ax.plot(rs_grid, y_so6, label=r"$\frac{1}{4} r^{7/2} Z_{\mathrm{SO}(6)}(ir)$ (osc.)", color="#6b21a8", lw=1.2, ls=":", alpha=0.9)
    ax.set_xlabel(r"Imaginary coupling $r$ ($\beta = ir$)")
    ax.set_ylabel(r"Scaled partition function $r^{d_\perp/2} Z_G(ir)$")
    ax.set_title(r"(c) Imaginary-axis parity positivity vs. oscillation")
    ax.set_xlim(0.5, 14.0)
    ax.set_ylim(-1.15, 1.85)
    ax.legend(frameon=True, framealpha=0.92, loc="lower right", fontsize=7.5)
    ax.grid(True, alpha=0.22, lw=0.6)

    out_path = Path(__file__).resolve().parent.parent / "paper" / "figures" / "classical_group_dichotomy.pdf"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, bbox_inches="tight")
    print(f"OK: saved figure to {out_path}")


if __name__ == "__main__":
    main()

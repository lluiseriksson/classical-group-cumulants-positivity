#!/usr/bin/env python3
"""
Layer 2 (High-Precision 65-dps Outward-Rounded Interval Certification +
Explicitly Separated Non-Interval Diagnostics) for Cycle #51.

Section A (certified_iv_enclosures):
  All numbers are produced strictly using mpmath.iv at iv.dps = 65 with
  self-contained Taylor-series Bessel enclosures (explicit geometric tail
  intervals) and exact analytic determinant derivatives (no finite differences).
  Off-axis complex zeros of U(2), O(2), Sp(2), SO(4) are certified via the
  2D Krawczyk interval operator strictly in {Re(z) > 0, Im(z) > 0}.

Section B (non_interval_mp_diagnostics):
  Explicitly separated mpmath.mp (mp.dps = 65) point diagnostics for
  susceptibility peak locations beta_*(G) and large-r Morse-Bott ratios.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Callable, Dict, List, Tuple

import mpmath as mp

mp.mp.dps = 65
mp.iv.dps = 65


# ---------------------------------------------------------------------------
# Self-Contained Rigorous Outward-Rounded Bessel Enclosures in mpmath.iv
# ---------------------------------------------------------------------------

def iv_real_besseli(n: int, x: mp.iv.mpf) -> mp.iv.mpf:
    """Rigorous outward-rounded enclosure of I_n(x) for real interval x."""
    n = abs(n)
    half_x = x / 2
    half_x2 = half_x * half_x
    r_max = mp.mpf(abs(half_x).b)  # upper bound on |x/2| as pure mp.mpf
    # Choose truncation M so that r_max^2 / ((M+1)*(n+M+1)) <= 1/2 and tail < 1e-70
    M = max(40, int(float(r_max) * 3.5) + 45)
    while (r_max * r_max) / ((M + 1) * (n + M + 1)) >= mp.mpf("0.25"):
        M += 10

    # Accumulate series using recurrence on interval terms
    # term_m = (x/2)^{n+2m} / (m! (n+m)!)
    term = (half_x ** n) / mp.iv.mpf(mp.factorial(n))
    acc = term
    for m in range(1, M + 1):
        term = term * half_x2 / (m * (n + m))
        acc = acc + term

    # Rigorous geometric tail bound:
    # |sum_{m>=M+1} term_m| <= |term_{M+1}| / (1 - q), q = r_max^2 / ((M+2)*(n+M+2)) < 1/4
    next_upper = (r_max ** (n + 2 * (M + 1))) / (mp.factorial(M + 1) * mp.factorial(n + M + 1))
    q_upper = (r_max * r_max) / ((M + 2) * (n + M + 2))
    tail = next_upper / (mp.mpf(1) - q_upper)
    # Inflate tail slightly for safety in mp -> iv conversion
    tail_iv = mp.iv.mpf([-tail * mp.mpf("1.001"), tail * mp.mpf("1.001")])
    return acc + tail_iv


def iv_complex_besseli(n: int, z: mp.iv.mpc) -> mp.iv.mpc:
    """Rigorous outward-rounded enclosure of I_n(z) for complex interval z."""
    n = abs(n)
    half_z = z / 2
    half_z2 = half_z * half_z
    # Upper bound on |z/2|
    re_max = max(abs(mp.mpf(half_z.real.a)), abs(mp.mpf(half_z.real.b)))
    im_max = max(abs(mp.mpf(half_z.imag.a)), abs(mp.mpf(half_z.imag.b)))
    r_max = mp.sqrt(re_max * re_max + im_max * im_max) * mp.mpf("1.0001")

    M = max(40, int(float(r_max) * 3.5) + 45)
    while (r_max * r_max) / ((M + 1) * (n + M + 1)) >= mp.mpf("0.25"):
        M += 10

    term = (half_z ** n) / mp.iv.mpf(mp.factorial(n))
    acc = term
    for m in range(1, M + 1):
        term = term * half_z2 / (m * (n + m))
        acc = acc + term

    next_upper = (r_max ** (n + 2 * (M + 1))) / (mp.factorial(M + 1) * mp.factorial(n + M + 1))
    q_upper = (r_max * r_max) / ((M + 2) * (n + M + 2))
    tail = next_upper / (mp.mpf(1) - q_upper) * mp.mpf("1.001")
    t_iv = mp.iv.mpf([-tail, tail])
    return acc + mp.iv.mpc(t_iv, t_iv)


def iv_det(mat: List[List[mp.iv.mpf]]) -> mp.iv.mpf:
    """Exact bitmask determinant over mpmath.iv (division-free, zero pivoting blowup, fast for n<=6)."""
    n = len(mat)
    if n == 0:
        return mp.iv.mpf(1)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    memo: Dict[Tuple[int, int], mp.iv.mpf] = {}

    def rec(row: int, mask: int) -> mp.iv.mpf:
        if row == n:
            return mp.iv.mpf(1)
        key = (row, mask)
        if key in memo:
            return memo[key]
        acc = mp.iv.mpf(0)
        parity = 0
        for col in range(n):
            if not (mask & (1 << col)):
                sub = rec(row + 1, mask | (1 << col))
                prod = mat[row][col] * sub
                acc = acc + prod if (parity % 2 == 0) else acc - prod
                parity += 1
        memo[key] = acc
        return acc

    return rec(0, 0)


def iv_det_with_derivs(
    M: List[List[mp.iv.mpf]],
    dM: List[List[mp.iv.mpf]],
    ddM: List[List[mp.iv.mpf]],
) -> Tuple[mp.iv.mpf, mp.iv.mpf, mp.iv.mpf]:
    """Exact analytic (det, det', det'') via multilinearity in rows."""
    n = len(M)
    d0 = iv_det(M)
    d1 = mp.iv.mpf(0)
    for r in range(n):
        rows = [dM[r] if i == r else M[i] for i in range(n)]
        d1 = d1 + iv_det(rows)
    d2 = mp.iv.mpf(0)
    for r in range(n):
        rows = [ddM[r] if i == r else M[i] for i in range(n)]
        d2 = d2 + iv_det(rows)
    for r in range(n):
        for s in range(r + 1, n):
            rows = [dM[i] if (i == r or i == s) else M[i] for i in range(n)]
            d2 = d2 + 2 * iv_det(rows)
    return d0, d1, d2


def iv_besseli_deriv_tables(max_k: int, x: mp.iv.mpf, scale: int = 1) -> Tuple[List[mp.iv.mpf], List[mp.iv.mpf], List[mp.iv.mpf]]:
    """
    Return (I_k(scale*x), d/dx I_k(scale*x), d^2/dx^2 I_k(scale*x)) for k=0..max_k in mpmath.iv.
    Uses I_k'(u) = (I_{|k-1|}(u) + I_{k+1}(u))/2 and I_k''(u) = (I_{|k-2|}(u) + 2 I_k(u) + I_{k+2}(u))/4.
    """
    u = x * scale
    I = [iv_real_besseli(k, u) for k in range(max_k + 3)]
    dI = [scale * (I[abs(k - 1)] + I[k + 1]) / 2 for k in range(max_k + 1)]
    ddI = [(scale * scale) * (I[abs(k - 2)] + 2 * I[k] + I[k + 2]) / 4 for k in range(max_k + 1)]
    return I[: max_k + 1], dI, ddI


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def iv_Z_derivs_UN(N: int, b: mp.iv.mpf, shift_q: int = 0) -> Tuple[mp.iv.mpf, mp.iv.mpf, mp.iv.mpf]:
    if N == 0:
        return mp.iv.mpf(1), mp.iv.mpf(0), mp.iv.mpf(0)
    I, dI, ddI = iv_besseli_deriv_tables(N + abs(shift_q) + 2, b, scale=1)
    M = [[I[abs(j - k + shift_q)] for k in range(N)] for j in range(N)]
    dM = [[dI[abs(j - k + shift_q)] for k in range(N)] for j in range(N)]
    ddM = [[ddI[abs(j - k + shift_q)] for k in range(N)] for j in range(N)]
    return iv_det_with_derivs(M, dM, ddM)


def iv_Z_derivs_Spn(n: int, b: mp.iv.mpf) -> Tuple[mp.iv.mpf, mp.iv.mpf, mp.iv.mpf]:
    if n == 0:
        return mp.iv.mpf(1), mp.iv.mpf(0), mp.iv.mpf(0)
    I, dI, ddI = iv_besseli_deriv_tables(2 * n + 2, b, scale=2)
    M = [[I[abs(j - k)] - I[j + k + 2] for k in range(n)] for j in range(n)]
    dM = [[dI[abs(j - k)] - dI[j + k + 2] for k in range(n)] for j in range(n)]
    ddM = [[ddI[abs(j - k)] - ddI[j + k + 2] for k in range(n)] for j in range(n)]
    return iv_det_with_derivs(M, dM, ddM)


def iv_Z_derivs_SO_even(n: int, b: mp.iv.mpf) -> Tuple[mp.iv.mpf, mp.iv.mpf, mp.iv.mpf]:
    I, dI, ddI = iv_besseli_deriv_tables(2 * n, b, scale=2)
    M = [[I[k] if j == 0 else I[abs(j - k)] + I[j + k] for k in range(n)] for j in range(n)]
    dM = [[dI[k] if j == 0 else dI[abs(j - k)] + dI[j + k] for k in range(n)] for j in range(n)]
    ddM = [[ddI[k] if j == 0 else ddI[abs(j - k)] + ddI[j + k] for k in range(n)] for j in range(n)]
    return iv_det_with_derivs(M, dM, ddM)


def iv_Z_derivs_SO_odd(n: int, b: mp.iv.mpf) -> Tuple[mp.iv.mpf, mp.iv.mpf, mp.iv.mpf]:
    I, dI, ddI = iv_besseli_deriv_tables(2 * n + 1, b, scale=2)
    M = [[I[abs(j - k)] - I[j + k + 1] for k in range(n)] for j in range(n)]
    dM = [[dI[abs(j - k)] - dI[j + k + 1] for k in range(n)] for j in range(n)]
    ddM = [[ddI[abs(j - k)] - ddI[j + k + 1] for k in range(n)] for j in range(n)]
    d0, d1, d2 = iv_det_with_derivs(M, dM, ddM)
    eb = mp.iv.exp(b)
    return eb * d0, eb * (d0 + d1), eb * (d0 + 2 * d1 + d2)


def iv_Z_derivs_SUN(N: int, b: mp.iv.mpf, Q: int = 12) -> Tuple[mp.iv.mpf, mp.iv.mpf, mp.iv.mpf]:
    """
    Rigorous enclosure of Z_{SU(N)}(b) = sum_{q in Z} det[I_{j-k+q}(b)] with explicit tail bound.
    By Hadamard's inequality, |det[I_{j-k+q}(b)]| <= (sum_{m>=|q|-N+1} I_m(b))^N ...
    Even cleaner: for |q| >= Q+1 > N, every entry has order >= |q|-N+1, and since I_m(b) is decreasing in m >= 0
    for b > 0, |I_{j-k+q}(b)| <= I_{|q|-N+1}(b), so by Hadamard |det| <= N^{N/2} (I_{|q|-N+1}(b))^N!
    Same for d/db (multiply by N * (max |I'|)) and d^2/db^2!
    """
    max_ord = N + Q + 2
    I, dI, ddI = iv_besseli_deriv_tables(max_ord, b, scale=1)
    z0 = mp.iv.mpf(0)
    z1 = mp.iv.mpf(0)
    z2 = mp.iv.mpf(0)
    for q in range(-Q, Q + 1):
        M = [[I[abs(j - k + q)] for k in range(N)] for j in range(N)]
        dM = [[dI[abs(j - k + q)] for k in range(N)] for j in range(N)]
        ddM = [[ddI[abs(j - k + q)] for k in range(N)] for j in range(N)]
        t0, t1, t2 = iv_det_with_derivs(M, dM, ddM)
        z0 = z0 + t0
        z1 = z1 + t1
        z2 = z2 + t2

    # Rigorous tail bound for |q| >= Q + 1 (we enforce Q >= N + int(float(b.b)*2) + 8)
    b_up = mp.mpf(b.b)
    m0 = Q + 1 - (N - 1)
    require(m0 >= 2, "Verification check failed")
    # Standard upper bound: I_m(b) <= (b/2)^m / m! * exp(b^2 / (4*(m+1)))
    def I_upper(m: int) -> mp.mpf:
        return ((b_up / 2) ** m) / mp.factorial(m) * mp.exp((b_up * b_up) / (4 * (m + 1)))

    # For |q| = Q+1+s (s >= 0), min order is m0 + s, ratio of I_{m+1}/I_m <= (b_up/2)/(m+1) * exp(...)
    # Since I_m'(b) <= I_{m-1}(b) and I_m''(b) <= I_{m-2}(b) for b > 0, m >= 2:
    base0 = I_upper(m0)
    base1 = I_upper(m0 - 1)
    base2 = I_upper(m0 - 2)
    # Geometric ratio for N-th power when m increases by 1:
    rho = ((b_up / 2) / (m0 - 1)) ** N
    require(rho < mp.mpf("0.1"), f"Increase Q: rho={rho}")
    had = mp.mpf(N) ** (mp.mpf(N) / 2)
    geom = mp.mpf(2) / (mp.mpf(1) - rho)  # factor 2 for q > Q and q < -Q
    tail0 = geom * had * (base0 ** N) * mp.mpf("1.01")
    tail1 = geom * N * had * (base1 ** N) * mp.mpf("1.01")
    tail2 = geom * (N * N) * had * (base2 ** N) * mp.mpf("1.01")
    z0 = z0 + mp.iv.mpf([-tail0, tail0])
    z1 = z1 + mp.iv.mpf([-tail1, tail1])
    z2 = z2 + mp.iv.mpf([-tail2, tail2])
    return z0, z1, z2


def iv_cumulants_1_2(z0: mp.iv.mpf, z1: mp.iv.mpf, z2: mp.iv.mpf) -> Tuple[mp.iv.mpf, mp.iv.mpf]:
    u = z1 / z0
    k2 = (z2 * z0 - z1 * z1) / (z0 * z0)
    return u, k2


def iv_str(iv_val: mp.iv.mpf, digits: int = 25) -> List[str]:
    return [mp.nstr(mp.mpf(iv_val.a), digits), mp.nstr(mp.mpf(iv_val.b), digits)]


# ---------------------------------------------------------------------------
# Rigorous 2D Complex Krawczyk Certification for Off-Axis Zeros
# ---------------------------------------------------------------------------

def krawczyk_certify_complex_zero(
    f_iv: Callable[[mp.iv.mpc], mp.iv.mpc],
    df_iv: Callable[[mp.iv.mpc], mp.iv.mpc],
    z_approx: mp.mpc,
    radius: mp.mpf = mp.mpf("1e-25"),
) -> Dict[str, object]:
    """
    Certify existence & uniqueness of a complex zero z* of analytic f inside the box
    B = [Re(z0)-r, Re(z0)+r] + i*[Im(z0)-r, Im(z0)+r] via the complex Krawczyk operator:
      K(B) = z0 - C * f(z0) + (1 - C * f'(B)) * (B - z0),   C = 1 / f'(z0).
    By the Banach/Brouwer fixed-point theorem, if K(B) subset int(B), then f has a
    unique zero z* in B!
    """
    z0 = mp.iv.mpc(mp.iv.mpf(z_approx.real), mp.iv.mpf(z_approx.imag))
    B = mp.iv.mpc(
        mp.iv.mpf([z_approx.real - radius, z_approx.real + radius]),
        mp.iv.mpf([z_approx.imag - radius, z_approx.imag + radius]),
    )
    f0 = f_iv(z0)
    df0 = df_iv(z0)
    C = mp.iv.mpc(1) / df0
    dfB = df_iv(B)
    delta = B - z0
    K = z0 - C * f0 + (mp.iv.mpc(1) - C * dfB) * delta
    inside_re = (K.real.a > B.real.a) and (K.real.b < B.real.b)
    inside_im = (K.imag.a > B.imag.a) and (K.imag.b < B.imag.b)
    strictly_off_axis = (B.real.a > 0) and (B.imag.a > 0)
    require(inside_re and inside_im, f"Krawczyk containment failed: K={K}, B={B}")
    require(strictly_off_axis, f"Zero box not strictly in first quadrant: B={B}")
    return {
        "re_interval": iv_str(K.real, 28),
        "im_interval": iv_str(K.imag, 28),
        "strictly_in_first_quadrant": True,
        "krawczyk_contraction_certified": True,
    }


def iv_complex_Z_U2_and_deriv(z: mp.iv.mpc) -> Tuple[mp.iv.mpc, mp.iv.mpc]:
    I0 = iv_complex_besseli(0, z)
    I1 = iv_complex_besseli(1, z)
    I2 = iv_complex_besseli(2, z)
    dI0 = I1
    dI1 = (I0 + I2) / 2
    Z = I0 * I0 - I1 * I1
    dZ = 2 * I0 * dI0 - 2 * I1 * dI1
    return Z, dZ


def iv_complex_Z_O2_and_deriv(z: mp.iv.mpc) -> Tuple[mp.iv.mpc, mp.iv.mpc]:
    u = 2 * z
    I0 = iv_complex_besseli(0, u)
    I1 = iv_complex_besseli(1, u)
    Z = (mp.iv.mpc(1) + I0) / 2
    dZ = I1
    return Z, dZ


def iv_complex_Z_SO4_and_deriv(z: mp.iv.mpc) -> Tuple[mp.iv.mpc, mp.iv.mpc]:
    u = 2 * z
    I = [iv_complex_besseli(k, u) for k in range(4)]
    dI = [I[abs(k - 1)] + I[k + 1] for k in range(3)]  # d/dz I_k(2z) = I_{k-1}+I_{k+1}
    # Z = I0*(I0+I2) - 2*I1^2
    Z = I[0] * (I[0] + I[2]) - 2 * I[1] * I[1]
    dZ = dI[0] * (I[0] + I[2]) + I[0] * (dI[0] + dI[2]) - 4 * I[1] * dI[1]
    return Z, dZ


def iv_complex_Z_Sp2_and_deriv(z: mp.iv.mpc) -> Tuple[mp.iv.mpc, mp.iv.mpc]:
    u = 2 * z
    I = [iv_complex_besseli(k, u) for k in range(6)]
    dI = [I[abs(k - 1)] + I[k + 1] for k in range(5)]
    # Z = (I0 - I2)*(I0 - I4) - (I1 - I3)^2
    a = I[0] - I[2]
    b = I[0] - I[4]
    c = I[1] - I[3]
    da = dI[0] - dI[2]
    db = dI[0] - dI[4]
    dc = dI[1] - dI[3]
    Z = a * b - c * c
    dZ = da * b + a * db - 2 * c * dc
    return Z, dZ


# ---------------------------------------------------------------------------
# Non-Interval mpmath.mp Helpers (Explicitly Separated Section B)
# ---------------------------------------------------------------------------

def mp_Z_UN(N: int, b: mp.mpf | mp.mpc) -> mp.mpf | mp.mpc:
    if N == 0:
        return mp.mpf(1)
    I = [mp.besseli(k, b) for k in range(N)]
    M = mp.matrix(N, N)
    for j in range(N):
        for k in range(N):
            M[j, k] = I[abs(j - k)]
    return mp.det(M)


def mp_Z_Spn(n: int, b: mp.mpf | mp.mpc) -> mp.mpf | mp.mpc:
    if n == 0:
        return mp.mpf(1)
    x = 2 * b
    I = [mp.besseli(k, x) for k in range(2 * n + 2)]
    M = mp.matrix(n, n)
    for j in range(n):
        for k in range(n):
            M[j, k] = I[abs(j - k)] - I[j + k + 2]
    return mp.det(M)


def mp_Z_SO_odd(n: int, b: mp.mpf | mp.mpc) -> mp.mpf | mp.mpc:
    x = 2 * b
    I = [mp.besseli(k, x) for k in range(2 * n + 1)]
    M = mp.matrix(n, n)
    for j in range(n):
        for k in range(n):
            M[j, k] = I[abs(j - k)] - I[j + k + 1]
    return mp.exp(b) * mp.det(M)


def mp_Z_SO_even(n: int, b: mp.mpf | mp.mpc) -> mp.mpf | mp.mpc:
    x = 2 * b
    I = [mp.besseli(k, x) for k in range(2 * n)]
    M = mp.matrix(n, n)
    for j in range(n):
        for k in range(n):
            M[j, k] = I[k] if j == 0 else I[abs(j - k)] + I[j + k]
    return mp.det(M)


def mp_Z_ON(N: int, b: mp.mpf | mp.mpc) -> mp.mpf | mp.mpc:
    if N == 1:
        return mp.cosh(b)
    if N % 2 == 0:
        n = N // 2
        return mp.mpf("0.5") * (mp_Z_SO_even(n, b) + mp_Z_Spn(n - 1, b))
    n = (N - 1) // 2
    return mp.mpf("0.5") * (mp_Z_SO_odd(n, b) + mp_Z_SO_odd(n, -b))


def mp_Z_SUN(N: int, b: mp.mpf, Q: int = 12) -> mp.mpf:
    I = [mp.besseli(m, b) for m in range(N + Q + 2)]
    total = mp.mpf(0)
    for q in range(-Q, Q + 1):
        M = mp.matrix(N, N)
        for j in range(N):
            for k in range(N):
                M[j, k] = I[abs(j - k + q)]
        total += mp.det(M)
    return total


def mp_find_susceptibility_peak(fn: Callable[[mp.mpf], mp.mpf], a: mp.mpf, b: mp.mpf) -> Tuple[mp.mpf, mp.mpf]:
    """Golden-section search for max kappa_2(beta) on [a, b] (diagnostic only)."""
    h = mp.mpf("1e-7")
    def k2(x: mp.mpf) -> mp.mpf:
        f0 = mp.log(fn(x))
        fp = mp.log(fn(x + h))
        fm = mp.log(fn(x - h))
        return (fp - 2 * f0 + fm) / (h * h)

    phi = (mp.sqrt(5) - 1) / 2
    lo, hi = a, b
    c = hi - phi * (hi - lo)
    d = lo + phi * (hi - lo)
    fc, fd = k2(c), k2(d)
    for _ in range(75):
        if fc < fd:
            lo = c
            c, fc = d, fd
            d = lo + phi * (hi - lo)
            fd = k2(d)
        else:
            hi = d
            d, fd = c, fc
            c = hi - phi * (hi - lo)
            fc = k2(c)
    bstar = (lo + hi) / 2
    return bstar, k2(bstar)


# ---------------------------------------------------------------------------
# Main Certification Routine
# ---------------------------------------------------------------------------

def build_hp_certificates() -> Dict[str, object]:
    # -----------------------------------------------------------------------
    # SECTION A: CERTIFIED 65-DPS OUTWARD-ROUNDED INTERVAL ENCLOSURES
    # -----------------------------------------------------------------------

    # A1. Theorem 1 Corollary: Certified interior susceptibility peak kappa_2(beta_*) > kappa_2(0)
    iv_peaks = {}
    peak_witnesses = [
        ("SO(3)", lambda b: iv_Z_derivs_SO_odd(1, b), "0.67", mp.iv.mpf(1)),
        ("SO(4)", lambda b: iv_Z_derivs_SO_even(2, b), "1.18", mp.iv.mpf(1)),
        ("SO(5)", lambda b: iv_Z_derivs_SO_odd(2, b), "1.68", mp.iv.mpf(1)),
        ("SO(6)", lambda b: iv_Z_derivs_SO_even(3, b), "2.08", mp.iv.mpf(1)),
        ("SU(3)", lambda b: iv_Z_derivs_SUN(3, b, Q=14), "1.15", mp.iv.mpf("0.5")),
        ("SU(4)", lambda b: iv_Z_derivs_SUN(4, b, Q=16), "2.08", mp.iv.mpf("0.5")),
        ("SU(5)", lambda b: iv_Z_derivs_SUN(5, b, Q=18), "3.08", mp.iv.mpf("0.5")),
    ]
    for name, fn, b_str, k2_0 in peak_witnesses:
        b_iv = mp.iv.mpf(b_str)
        z0, z1, z2 = fn(b_iv)
        u, k2 = iv_cumulants_1_2(z0, z1, z2)
        ratio = k2 / k2_0
        require(k2.a > k2_0.b, f"Peak certification failed for {name}: {k2} vs {k2_0}")
        iv_peaks[name] = {
            "beta_witness": b_str,
            "kappa_2_0": mp.nstr(mp.mpf(k2_0.a), 5),
            "kappa_2_enclosure": iv_str(k2, 25),
            "excess_ratio_enclosure": iv_str(ratio, 25),
            "certified_exceeds_kappa_2_0": True,
        }

    # A2. Theorem 2(a)-(b): Non-circular U(N) Verblunsky r_N = D_N^{(1)} / D_N and analytic r_N' > 0
    iv_un_ceiling = {}
    for N in [1, 2, 3, 4]:
        pts = []
        for b_str in ["0.5", "1.5", "3.0", "6.0"]:
            b_iv = mp.iv.mpf(b_str)
            z0, z1, z2 = iv_Z_derivs_UN(N, b_iv, shift_q=0)
            q0, q1, _ = iv_Z_derivs_UN(N, b_iv, shift_q=1)
            u, k2 = iv_cumulants_1_2(z0, z1, z2)
            u_over_b = u / b_iv
            half = mp.iv.mpf("0.5")
            # Direct non-circular Verblunsky coefficient and analytic quotient derivative:
            rN = q0 / z0
            drN = (q1 * z0 - q0 * z1) / (z0 * z0)
            # Independent check against Szego identity 1 - r_N^2 == D_{N+1} D_{N-1} / D_N^2:
            Dm, _, _ = iv_Z_derivs_UN(N - 1, b_iv, shift_q=0)
            Dp, _, _ = iv_Z_derivs_UN(N + 1, b_iv, shift_q=0)
            szego_res = (mp.iv.mpf(1) - rN * rN) - (Dp * Dm) / (z0 * z0)
            require(szego_res.a <= 0 <= szego_res.b and mp.mpf(abs(szego_res).b) < mp.mpf("1e-45"), f"Szego residual too large for U({N}) at {b_str}")
            require(rN.a > 0 and rN.b < 1, f"0 < r_N < 1 failed for U({N}) at b={b_str}")
            require(drN.a > 0, f"r_N'(b) > 0 failed for U({N}) at b={b_str}: {drN}")
            require(k2.b < u_over_b.a and u_over_b.b < half.a, f"Ceiling chain failed for U({N}) at b={b_str}")
            pts.append({
                "beta": b_str,
                "kappa_2": iv_str(k2, 22),
                "u_over_beta": iv_str(u_over_b, 22),
                "r_N": iv_str(rN, 22),
                "r_N_prime": iv_str(drN, 22),
                "certified_chain_k2_lt_u_over_b_lt_half": True,
                "certified_rN_prime_pos": True,
                "szego_identity_verified": True,
            })
        iv_un_ceiling[f"U({N})"] = pts

    # A3. Theorem 2(c): Certified Dual-Group Sum Law kappa_2^{SO(2n+2)}(t) + kappa_2^{Sp(n)}(t) = 4 kappa_2^{U(2n+1)}(2t) < 2
    iv_dual_sum = {}
    for n, t_str in [(1, "1.18"), (2, "2.08")]:
        t_iv = mp.iv.mpf(t_str)
        _, k2_so = iv_cumulants_1_2(*iv_Z_derivs_SO_even(n + 1, t_iv))
        _, k2_sp = iv_cumulants_1_2(*iv_Z_derivs_Spn(n, t_iv))
        _, k2_u = iv_cumulants_1_2(*iv_Z_derivs_UN(2 * n + 1, 2 * t_iv))
        lhs = k2_so + k2_sp
        rhs = 4 * k2_u
        diff = lhs - rhs
        require(diff.a <= 0 <= diff.b and mp.mpf(abs(diff).b) < mp.mpf("1e-50"), "Dual sum residual failed")
        require(k2_so.a > 1 and k2_sp.b < 1 and rhs.b < 2, "Dual sum inequalities failed")
        iv_dual_sum[f"n={n}_SO({2*n+2})_Sp({n})_U({2*n+1})"] = {
            "t_witness": t_str,
            "kappa_2_SO": iv_str(k2_so, 22),
            "kappa_2_Sp": iv_str(k2_sp, 22),
            "four_kappa_2_U": iv_str(rhs, 22),
            "certified_SO_gt_1_and_Sp_lt_1_and_sum_lt_2": True,
        }

    # A4. Theorem 3(c): Certified Off-Axis Complex Zeros (2D Krawczyk Operator)
    # First locate high-precision starting points with mpmath.mp, then certify strictly in mpmath.iv!
    z0_u2 = mp.findroot(lambda z: mp_Z_UN(2, z), mp.mpc("1.28", "2.98"))
    z0_o2 = mp.findroot(lambda z: mp_Z_ON(2, z), mp.mpc("0.79", "1.87"))
    z0_so4 = mp.findroot(lambda z: mp_Z_SO_even(2, z), mp.mpc("1.22", "1.70"))
    z0_sp2 = mp.findroot(lambda z: mp_Z_Spn(2, z), mp.mpc("1.10", "2.47"))

    iv_off_axis_zeros = {
        "U(2)": krawczyk_certify_complex_zero(
            lambda z: iv_complex_Z_U2_and_deriv(z)[0],
            lambda z: iv_complex_Z_U2_and_deriv(z)[1],
            z0_u2,
        ),
        "O(2)": krawczyk_certify_complex_zero(
            lambda z: iv_complex_Z_O2_and_deriv(z)[0],
            lambda z: iv_complex_Z_O2_and_deriv(z)[1],
            z0_o2,
        ),
        "SO(4)": krawczyk_certify_complex_zero(
            lambda z: iv_complex_Z_SO4_and_deriv(z)[0],
            lambda z: iv_complex_Z_SO4_and_deriv(z)[1],
            z0_so4,
        ),
        "Sp(2)": krawczyk_certify_complex_zero(
            lambda z: iv_complex_Z_Sp2_and_deriv(z)[0],
            lambda z: iv_complex_Z_Sp2_and_deriv(z)[1],
            z0_sp2,
        ),
    }

    # -----------------------------------------------------------------------
    # SECTION B: NON-INTERVAL HIGH-PRECISION DIAGNOSTICS (mpmath.mp, 65 dps)
    # -----------------------------------------------------------------------
    mp_peaks = {}
    for name, fn, lo, hi, k20 in [
        ("SO(3)", lambda b: mp_Z_SO_odd(1, b), mp.mpf("0.3"), mp.mpf("1.5"), mp.mpf(1)),
        ("SO(4)", lambda b: mp_Z_SO_even(2, b), mp.mpf("0.5"), mp.mpf("2.5"), mp.mpf(1)),
        ("SO(5)", lambda b: mp_Z_SO_odd(2, b), mp.mpf("0.8"), mp.mpf("3.0"), mp.mpf(1)),
        ("SO(6)", lambda b: mp_Z_SO_even(3, b), mp.mpf("1.2"), mp.mpf("3.5"), mp.mpf(1)),
        ("SU(3)", lambda b: mp_Z_SUN(3, b, Q=16), mp.mpf("0.5"), mp.mpf("2.5"), mp.mpf("0.5")),
        ("SU(4)", lambda b: mp_Z_SUN(4, b, Q=18), mp.mpf("1.0"), mp.mpf("3.5"), mp.mpf("0.5")),
        ("SU(5)", lambda b: mp_Z_SUN(5, b, Q=20), mp.mpf("2.0"), mp.mpf("4.5"), mp.mpf("0.5")),
    ]:
        bstar, k2star = mp_find_susceptibility_peak(fn, lo, hi)
        mp_peaks[name] = {
            "beta_star_diagnostic": mp.nstr(bstar, 16),
            "kappa_2_star_diagnostic": mp.nstr(k2star, 16),
            "ratio_star_diagnostic": mp.nstr(k2star / k20, 16),
        }

    mp_morse_bott = {}
    for name, fn, exp_val, exact_const_label, exact_const_val in [
        ("U(2)", lambda r: mp.re(mp_Z_UN(2, 1j * r)), 1, "2/pi", 2 / mp.pi),
        ("U(4)", lambda r: mp.re(mp_Z_UN(4, 1j * r)), 4, None, None),
        ("Sp(2)", lambda r: mp.re(mp_Z_Spn(2, 1j * r)), 3, "4/pi", 4 / mp.pi),
        ("SO(4)", lambda r: mp.re(mp_Z_SO_even(2, 1j * r)), 1, "2/pi", 2 / mp.pi),
        ("O(2)", lambda r: mp.re(mp_Z_ON(2, 1j * r)), 0, "1/2", mp.mpf("0.5")),
        ("O(4)", lambda r: mp.re(mp_Z_ON(4, 1j * r)), 1, "1/pi", 1 / mp.pi),
        ("O(6)", lambda r: mp.re(mp_Z_ON(6, 1j * r)), 3, "2/pi", 2 / mp.pi),
    ]:
        r50 = mp.mpf(50)
        r100 = mp.mpf(100)
        r200 = mp.mpf(200)
        entry = {
            "decay_exponent": exp_val,
            "r50_scaled": mp.nstr(fn(r50) * (r50 ** exp_val), 12),
            "r100_scaled": mp.nstr(fn(r100) * (r100 ** exp_val), 12),
            "r200_scaled": mp.nstr(fn(r200) * (r200 ** exp_val), 12),
        }
        if exact_const_label is not None:
            entry["theoretical_leading_constant"] = exact_const_label
            entry["theoretical_value"] = mp.nstr(exact_const_val, 12)
        mp_morse_bott[name] = entry

    return {
        "schema_version": "cycle51-hp-interval-v1",
        "precision": {"iv_dps": 65, "mp_dps": 65},
        "certified_iv_enclosures": {
            "theorem_1_interior_susceptibility_peaks": iv_peaks,
            "theorem_2_un_verblunsky_and_ceiling": iv_un_ceiling,
            "theorem_2c_dual_group_sum_law": iv_dual_sum,
            "theorem_3c_krawczyk_off_axis_zeros": iv_off_axis_zeros,
        },
        "non_interval_mp_diagnostics": {
            "note": "Pointwise mpmath.mp diagnostics (not outward-rounded interval proofs).",
            "susceptibility_peaks": mp_peaks,
            "morse_bott_large_r_scaling": mp_morse_bott,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="High-precision 65-dps interval certification for Cycle #51")
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parent.parent / "certificates" / "hp_interval_certificates.json",
    )
    args = parser.parse_args()
    data = build_hp_certificates()
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(data, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    print(f"OK: 65-dps interval + diagnostic certificates written to {args.out}")


if __name__ == "__main__":
    main()

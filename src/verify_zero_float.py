#!/usr/bin/env python3
"""
Layer 1 (Zero-Float Exact Q/Z Certification) for Cycle #51:
Exact Leading Non-Gaussian Cumulants, Verblunsky Susceptibility Ceilings,
and Imaginary-Axis Positivity for Classical-Group Single-Plaquette Wilson Measures.

Strict zero-float guarantee: AST=(0,0,0) (no float literals, no float() calls,
no floating-point libraries). All power series, determinants, logarithms,
Toda/dPII identities, and Bessel quadratic forms are verified over Q[t]/(t^{D+1}).
"""

from __future__ import annotations

import argparse
import ast
import json
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple


# ---------------------------------------------------------------------------
# Exact Integer Combinatorics (no math import needed)
# ---------------------------------------------------------------------------

def fact(n: int) -> int:
    res = 1
    for k in range(2, n + 1):
        res *= k
    return res


def binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return fact(n) // (fact(k) * fact(n - k))


def catalan(n: int) -> int:
    return binom(2 * n, n) // (n + 1)


# ---------------------------------------------------------------------------
# Exact Truncated Power Series Arithmetic over Q[x]/(x^{D+1})
# ---------------------------------------------------------------------------

Poly = List[Fraction]


def poly_zero(deg: int) -> Poly:
    return [Fraction(0)] * (deg + 1)


def poly_const(c: Fraction, deg: int) -> Poly:
    p = poly_zero(deg)
    p[0] = c
    return p


def poly_add(a: Poly, b: Poly) -> Poly:
    return [x + y for x, y in zip(a, b)]


def poly_sub(a: Poly, b: Poly) -> Poly:
    return [x - y for x, y in zip(a, b)]


def poly_scale(a: Poly, c: Fraction) -> Poly:
    return [x * c for x in a]


def poly_mul(a: Poly, b: Poly) -> Poly:
    deg = len(a) - 1
    out = [Fraction(0)] * (deg + 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j in range(deg + 1 - i):
            bj = b[j]
            if bj != 0:
                out[i + j] += ai * bj
    return out


def poly_inv(a: Poly) -> Poly:
    """Invert power series a(x) with a[0] != 0 in Q[x]/(x^{deg+1})."""
    deg = len(a) - 1
    a0 = a[0]
    if a0 == 0:
        raise ValueError("Cannot invert series with zero constant term")
    inv_a0 = Fraction(1) / a0
    out = [Fraction(0)] * (deg + 1)
    out[0] = inv_a0
    for k in range(1, deg + 1):
        s = Fraction(0)
        for j in range(1, k + 1):
            if a[j] != 0 and out[k - j] != 0:
                s += a[j] * out[k - j]
        out[k] = -s * inv_a0
    return out


def poly_div(a: Poly, b: Poly) -> Poly:
    return poly_mul(a, poly_inv(b))


def poly_deriv(a: Poly) -> Poly:
    """Derivative of truncated series; highest coefficient padded with 0 (valid to deg-1)."""
    deg = len(a) - 1
    out = [Fraction(0)] * (deg + 1)
    for k in range(1, deg + 1):
        out[k - 1] = a[k] * k
    return out


def poly_shift_up(a: Poly, s: int = 1) -> Poly:
    """Multiply by x^s mod x^{deg+1}."""
    deg = len(a) - 1
    out = [Fraction(0)] * (deg + 1)
    for k in range(deg + 1 - s):
        out[k + s] = a[k]
    return out


def poly_shift_down(a: Poly, s: int = 1) -> Poly:
    """Divide by x^s (requires lowest s terms to be zero)."""
    deg = len(a) - 1
    for k in range(s):
        if a[k] != 0:
            raise ValueError(f"Nonzero coefficient at x^{k} in poly_shift_down({s})")
    out = [Fraction(0)] * (deg + 1)
    for k in range(s, deg + 1):
        out[k - s] = a[k]
    return out


def poly_subst_scale(a: Poly, c: Fraction) -> Poly:
    """Compute a(c * x) mod x^{deg+1}."""
    out = []
    pw = Fraction(1)
    for coeff in a:
        out.append(coeff * pw)
        pw *= c
    return out


def poly_log(a: Poly) -> Poly:
    """Compute log(a(x)) for a[0] == 1 in Q[x]/(x^{deg+1}) via a'/a integration."""
    deg = len(a) - 1
    if a[0] != 1:
        raise ValueError("poly_log requires constant term 1")
    # log(a)' = a' / a -> integrate termwise
    da = poly_deriv(a)
    q = poly_div(da, a)
    out = [Fraction(0)] * (deg + 1)
    for k in range(1, deg + 1):
        out[k] = q[k - 1] / k
    return out


def poly_exp_series(c: Fraction, deg: int) -> Poly:
    """Exact series for exp(c * x) mod x^{deg+1}."""
    out = [Fraction(0)] * (deg + 1)
    pw = Fraction(1)
    f = 1
    for k in range(deg + 1):
        if k > 0:
            pw *= c
            f *= k
        out[k] = pw / f
    return out


def poly_besseli(order: int, deg: int, scale: Fraction = Fraction(1)) -> Poly:
    """Exact series for I_n(scale * x) mod x^{deg+1}."""
    n = abs(order)
    out = [Fraction(0)] * (deg + 1)
    half = scale / 2
    m = 0
    while n + 2 * m <= deg:
        power = n + 2 * m
        out[power] = (half ** power) / (fact(m) * fact(n + m))
        m += 1
    return out


def poly_besselj(order: int, deg: int, scale: Fraction = Fraction(1)) -> Poly:
    """Exact series for J_n(scale * x) mod x^{deg+1}, handling negative integer order."""
    sign_neg = -1 if (order < 0 and ((-order) % 2 == 1)) else 1
    n = abs(order)
    out = [Fraction(0)] * (deg + 1)
    half = scale / 2
    m = 0
    while n + 2 * m <= deg:
        power = n + 2 * m
        sgn = -1 if (m % 2 == 1) else 1
        out[power] = Fraction(sign_neg * sgn) * (half ** power) / (fact(m) * fact(n + m))
        m += 1
    return out


def poly_det(mat: List[List[Poly]], deg: int) -> Poly:
    """Exact determinant of an n x n matrix over Q[x]/(x^{deg+1}) via Laplace / Bareiss-free elimination."""
    n = len(mat)
    if n == 0:
        return poly_const(Fraction(1), deg)
    if n == 1:
        return list(mat[0][0])
    if n == 2:
        return poly_sub(poly_mul(mat[0][0], mat[1][1]), poly_mul(mat[0][1], mat[1][0]))

    # Fraction-free Gaussian elimination on polynomial ring Q[x] truncated at deg?
    # Note: division by non-unit pivot works only if we factor out lowest x^v!
    # Even simpler and 100% division-safe for n <= 6: dynamic programming over column bitmasks!
    # O(n * 2^n) polynomial multiplications: for n=6, 6 * 64 = 384 ops (instant!).
    memo: Dict[Tuple[int, int], Poly] = {}

    def rec(row: int, mask: int) -> Poly:
        if row == n:
            return poly_const(Fraction(1), deg)
        key = (row, mask)
        if key in memo:
            return memo[key]
        acc = poly_zero(deg)
        parity = 0
        for col in range(n):
            if not (mask & (1 << col)):
                entry = mat[row][col]
                if any(c != 0 for c in entry):
                    sub = rec(row + 1, mask | (1 << col))
                    prod = poly_mul(entry, sub)
                    if parity % 2 == 0:
                        acc = poly_add(acc, prod)
                    else:
                        acc = poly_sub(acc, prod)
                parity += 1
        memo[key] = acc
        return acc

    return rec(0, 0)


# ---------------------------------------------------------------------------
# Exact Classical-Group Partition Function Series Z_G(beta) in Q[beta]/(beta^{deg+1})
# ---------------------------------------------------------------------------

def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def series_Z_UN(N: int, deg: int, scale: Fraction = Fraction(1), shift_q: int = 0) -> Poly:
    if N == 0:
        return poly_const(Fraction(1), deg)
    I_tab = [poly_besseli(k, deg, scale) for k in range(N + abs(shift_q) + 2)]
    mat = [[I_tab[abs(j - k + shift_q)] for k in range(N)] for j in range(N)]
    return poly_det(mat, deg)


def series_Z_Spn(n: int, deg: int) -> Poly:
    if n == 0:
        return poly_const(Fraction(1), deg)
    I_tab = [poly_besseli(k, deg, Fraction(2)) for k in range(2 * n + 2)]
    mat = [
        [poly_sub(I_tab[abs(j - k)], I_tab[j + k + 2]) for k in range(n)]
        for j in range(n)
    ]
    return poly_det(mat, deg)


def series_Z_SO_odd(n: int, deg: int, sign: int = 1) -> Poly:
    if n == 0:
        return poly_exp_series(Fraction(sign), deg)
    sc = Fraction(2 * sign)
    I_tab = [poly_besseli(k, deg, sc) for k in range(2 * n + 1)]
    mat = [
        [poly_sub(I_tab[abs(j - k)], I_tab[j + k + 1]) for k in range(n)]
        for j in range(n)
    ]
    return poly_mul(poly_exp_series(Fraction(sign), deg), poly_det(mat, deg))


def series_Z_SO_even(n: int, deg: int) -> Poly:
    I_tab = [poly_besseli(k, deg, Fraction(2)) for k in range(2 * n)]
    mat = []
    for j in range(n):
        row = []
        for k in range(n):
            if j == 0:
                row.append(I_tab[k])
            else:
                row.append(poly_add(I_tab[abs(j - k)], I_tab[j + k]))
        mat.append(row)
    return poly_det(mat, deg)


def series_Z_SON(N: int, deg: int) -> Poly:
    if N % 2 == 0:
        return series_Z_SO_even(N // 2, deg)
    return series_Z_SO_odd((N - 1) // 2, deg, sign=1)


def series_Z_ON(N: int, deg: int) -> Poly:
    if N == 1:
        ep = poly_exp_series(Fraction(1), deg)
        em = poly_exp_series(Fraction(-1), deg)
        return poly_scale(poly_add(ep, em), Fraction(1, 2))
    if N % 2 == 0:
        n = N // 2
        return poly_scale(poly_add(series_Z_SO_even(n, deg), series_Z_Spn(n - 1, deg)), Fraction(1, 2))
    n = (N - 1) // 2
    return poly_scale(
        poly_add(series_Z_SO_odd(n, deg, sign=1), series_Z_SO_odd(n, deg, sign=-1)),
        Fraction(1, 2),
    )


def series_Z_SUN(N: int, deg: int) -> Poly:
    """
    Exact Z_{SU(N)}(beta) = sum_{q in Z} det[I_{j-k+q}(beta)]_{0<=j,k<N} mod beta^{deg+1}.
    Since det[I_{j-k+q}(beta)] = O(beta^{|q|*N}), summing |q| <= deg // N is 100% EXACT mod beta^{deg+1}!
    """
    q_max = deg // N
    I_tab = [poly_besseli(m, deg, Fraction(1)) for m in range(N + q_max + 2)]
    acc = poly_zero(deg)
    for q in range(-q_max, q_max + 1):
        mat = [[I_tab[abs(j - k + q)] for k in range(N)] for j in range(N)]
        acc = poly_add(acc, poly_det(mat, deg))
    return acc


def exact_cumulants(Z_series: Poly) -> List[Fraction]:
    L = poly_log(Z_series)
    return [L[k] * fact(k) for k in range(len(L))]


def frac_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)


# ---------------------------------------------------------------------------
# AST Zero-Float Self-Audit
# ---------------------------------------------------------------------------

def audit_zero_float_ast(source_path: Path) -> Tuple[int, int, int]:
    tree = ast.parse(source_path.read_text(encoding="utf-8"))
    float_literals = 0
    float_calls = 0
    forbidden_imports = 0
    forbidden_mods = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_mods:
                    forbidden_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_mods:
                forbidden_imports += 1
    return (float_literals, float_calls, forbidden_imports)


# ---------------------------------------------------------------------------
# Main Certification Routine
# ---------------------------------------------------------------------------

def build_certificates() -> Dict[str, object]:
    ast_tuple = audit_zero_float_ast(Path(__file__))
    require(ast_tuple == (0, 0, 0), f"AST zero-float audit failed: {ast_tuple}")

    # 1. Theorem 1: Exact leading non-Gaussian cumulants across all 5 classical families
    thm1_UN = {}
    for N in [1, 2, 3, 4]:
        deg = 2 * N + 2
        ks = exact_cumulants(series_Z_UN(N, deg))
        require(ks[2] == Fraction(1, 2), "Verification check failed")
        for j in range(3, 2 * N + 2):
            require(ks[j] == 0, f"U({N}) k_{j} = {ks[j]}")
        expected = -Fraction(binom(2 * N + 2, N + 1), 2 ** (2 * N + 2))
        require(ks[2 * N + 2] == expected, f"U({N}) k_{2*N+2} mismatch")
        thm1_UN[f"U({N})"] = {
            "degree": 2 * N + 2,
            "kappa_2": frac_str(ks[2]),
            "kappa_lead": frac_str(ks[2 * N + 2]),
            "formula_match": True,
        }

    thm1_Spn = {}
    for n in [1, 2, 3]:
        deg = 2 * n + 2
        ks = exact_cumulants(series_Z_Spn(n, deg))
        require(ks[2] == Fraction(1), "Verification check failed")
        for j in range(3, 2 * n + 2):
            require(ks[j] == 0, "Verification check failed")
        require(ks[2 * n + 2] == Fraction(-1), "Verification check failed")
        thm1_Spn[f"Sp({n})"] = {
            "degree": 2 * n + 2,
            "kappa_2": frac_str(ks[2]),
            "kappa_lead": frac_str(ks[2 * n + 2]),
            "formula_match": True,
        }

    thm1_ON = {}
    for N in [1, 2, 3, 4]:
        deg = 2 * N + 2
        ks = exact_cumulants(series_Z_ON(N, deg))
        require(ks[2] == Fraction(1), "Verification check failed")
        for j in range(3, 2 * N + 2):
            require(ks[j] == 0, "Verification check failed")
        expected = Fraction(-catalan(N + 1))
        require(ks[2 * N + 2] == expected, "Verification check failed")
        thm1_ON[f"O({N})"] = {
            "degree": 2 * N + 2,
            "kappa_2": frac_str(ks[2]),
            "kappa_lead": frac_str(ks[2 * N + 2]),
            "catalan_index": N + 1,
            "formula_match": True,
        }

    thm1_SON = {}
    for N in [3, 4, 5, 6]:
        deg = N + 2
        ks = exact_cumulants(series_Z_SON(N, deg))
        require(ks[2] == Fraction(1), "Verification check failed")
        for j in range(3, N):
            require(ks[j] == 0, "Verification check failed")
        require(ks[N] == Fraction(1), "Verification check failed")
        require(ks[N + 1] == 0, "Verification check failed")
        require(ks[N + 2] == Fraction(-(N + 1)), "Verification check failed")
        thm1_SON[f"SO({N})"] = {
            "kappa_2": frac_str(ks[2]),
            "kappa_N_degree": N,
            "kappa_N": frac_str(ks[N]),
            "kappa_N_plus_2_degree": N + 2,
            "kappa_N_plus_2": frac_str(ks[N + 2]),
            "formula_match": True,
        }

    thm1_SUN = {}
    # Verify exact identity SU(2) == Sp(1) to degree 8
    z_su2 = series_Z_SUN(2, 8)
    z_sp1 = series_Z_Spn(1, 8)
    require(z_su2 == z_sp1, "Verification check failed")
    for N in [3, 4, 5, 6]:
        deg = N + 2
        ks = exact_cumulants(series_Z_SUN(N, deg))
        require(ks[2] == Fraction(1, 2), "Verification check failed")
        for j in range(3, N):
            require(ks[j] == 0, "Verification check failed")
        exp_N = Fraction(1, 2 ** (N - 1))
        exp_N2 = -Fraction(N + 2, 2 ** (N + 1))
        require(ks[N] == exp_N, "Verification check failed")
        require(ks[N + 1] == 0, "Verification check failed")
        require(ks[N + 2] == exp_N2, "Verification check failed")
        thm1_SUN[f"SU({N})"] = {
            "kappa_2": frac_str(ks[2]),
            "kappa_N_degree": N,
            "kappa_N": frac_str(ks[N]),
            "kappa_N_plus_2_degree": N + 2,
            "kappa_N_plus_2": frac_str(ks[N + 2]),
            "formula_match": True,
        }

    # 2. Exact Baik-Rains / Centrosymmetric Factorizations in Q[t]/(t^11)
    deg_f = 10
    factorizations = {}
    for m in [1, 2, 3]:
        lhs_even = series_Z_UN(2 * m, deg_f, scale=Fraction(2))
        rhs_even = poly_mul(series_Z_SO_odd(m, deg_f, sign=1), series_Z_SO_odd(m, deg_f, sign=-1))
        require(lhs_even == rhs_even, "Verification check failed")
        factorizations[f"U({2*m})(2t)=SO({2*m+1})(t)*SO({2*m+1})(-t)"] = {"verified_to_degree": deg_f, "exact": True}

        lhs_odd = series_Z_UN(2 * m - 1, deg_f, scale=Fraction(2))
        rhs_odd = poly_mul(series_Z_SO_even(m, deg_f), series_Z_Spn(m - 1, deg_f))
        require(lhs_odd == rhs_odd, "Verification check failed")
        factorizations[f"U({2*m-1})(2t)=SO({2*m})(t)*Sp({m-1})(t)"] = {"verified_to_degree": deg_f, "exact": True}

    # 3. Theorem 2: Cylindrical Bessel-Toda, Szego, Discrete Painleve II, and Ablowitz-Ladik Series Identities
    deg_t = 12
    D = [series_Z_UN(N, deg_t) for N in range(6)]
    D1 = [poly_const(Fraction(1), deg_t)] + [series_Z_UN(N, deg_t, shift_q=1) for N in range(1, 5)]
    r_ser = [poly_const(Fraction(1), deg_t)] + [poly_div(D1[N], D[N]) for N in range(1, 5)]
    toda_checks = {}
    for N in [1, 2, 3, 4]:
        DN = D[N]
        dDN = poly_deriv(DN)
        ddDN = poly_deriv(dDN)
        # Cleared Toda: beta * (D_N * D_N'' - (D_N')^2) + D_N * D_N' == beta * D_{N+1} * D_{N-1} mod beta^{deg_t-1}
        lhs = poly_add(
            poly_shift_up(poly_sub(poly_mul(DN, ddDN), poly_mul(dDN, dDN)), 1),
            poly_mul(DN, dDN),
        )
        rhs = poly_shift_up(poly_mul(D[N + 1], D[N - 1]), 1)
        require(lhs[: deg_t - 1] == rhs[: deg_t - 1], f"Toda identity failed for U({N})")
        # Direct non-circular Szego check: r_N^2 == 1 - D_{N+1} D_{N-1} / D_N^2 where r_N = D_N^{(1)} / D_N
        rN = r_ser[N]
        rN_sq_direct = poly_mul(rN, rN)
        r2_toda = poly_sub(poly_const(Fraction(1), deg_t), poly_div(poly_mul(D[N + 1], D[N - 1]), poly_mul(DN, DN)))
        require(rN_sq_direct == r2_toda, f"Szego identity failed for U({N})")
        for j in range(N):
            require(rN[j] == 0, f"r_{N} nonzero below degree {N}")
        expected_r_lead = Fraction(1, (2 ** N) * fact(N))
        require(rN[N] == expected_r_lead, f"r_{N} leading coeff mismatch")
        entry = {
            "toda_identity_degree": deg_t - 2,
            "szego_direct_degree": deg_t,
            "r_N_leading_degree": N,
            "r_N_leading_coeff": frac_str(rN[N]),
            "r_N_squared_leading_degree": 2 * N,
            "r_N_squared_leading_coeff": frac_str(r2_toda[2 * N]),
            "exact": True,
        }
        if N <= 3:
            # Verify discrete Painleve II: (beta/2)*(1 - r_N^2)*(r_{N+1} + r_{N-1}) == N * r_N
            omr2 = poly_sub(poly_const(Fraction(1), deg_t), rN_sq_direct)
            dPII_lhs = poly_scale(poly_shift_up(poly_mul(omr2, poly_add(r_ser[N + 1], r_ser[N - 1])), 1), Fraction(1, 2))
            dPII_rhs = poly_scale(rN, Fraction(N))
            require(dPII_lhs[:deg_t] == dPII_rhs[:deg_t], f"dPII failed for U({N})")
            # Verify Ablowitz-Ladik: r_N' == (1/2)*(1 - r_N^2)*(r_{N-1} - r_{N+1})
            al_lhs = poly_deriv(rN)
            al_rhs = poly_scale(poly_mul(omr2, poly_sub(r_ser[N - 1], r_ser[N + 1])), Fraction(1, 2))
            require(al_lhs[: deg_t - 1] == al_rhs[: deg_t - 1], f"Ablowitz-Ladik failed for U({N})")
            entry["dPII_verified_to_degree"] = deg_t - 1
            entry["ablowitz_ladik_verified_to_degree"] = deg_t - 2
        toda_checks[f"U({N})"] = entry

    # Verify Riccati ODE for r_nu(x) = I_{nu+1}(x)/I_nu(x) for nu = 0, 1, 2
    riccati_checks = {}
    deg_r = 12
    for nu in [0, 1, 2]:
        Inu = poly_shift_down(poly_besseli(nu, deg_r + nu), nu)
        Inu1 = poly_shift_down(poly_besseli(nu + 1, deg_r + nu), nu)
        r_nu = poly_div(Inu1, Inu)
        dr = poly_deriv(r_nu)
        ddr = poly_deriv(dr)
        # Cleared Riccati: x * r' == x * (1 - r^2) - (2*nu+1) * r
        lhs = poly_shift_up(dr, 1)
        rhs = poly_sub(
            poly_shift_up(poly_sub(poly_const(Fraction(1), deg_r), poly_mul(r_nu, r_nu)), 1),
            poly_scale(r_nu, Fraction(2 * nu + 1)),
        )
        require(lhs[: deg_r] == rhs[: deg_r], "Verification check failed")
        expected_ddr_x = -Fraction(3, 4 * ((nu + 1) ** 2) * (nu + 2))
        require(ddr[0] == 0 and ddr[1] == expected_ddr_x, "Verification check failed")
        riccati_checks[f"nu={nu}"] = {
            "riccati_degree": deg_r - 1,
            "r_dd_linear_coeff": frac_str(ddr[1]),
            "exact": True,
        }

    # 4. Theorem 3: Exact Imaginary-Axis Bessel Quadratic Forms Z_G(i*r) in Q[r]/(r^{13})
    deg_q = 12
    # Note: for even Z_G(beta) = sum c_{2m} beta^{2m}, Z_G(i*r) = sum (-1)^m c_{2m} r^{2m}
    def eval_imag_even(poly: Poly) -> Poly:
        out = poly_zero(len(poly) - 1)
        for k, c in enumerate(poly):
            if k % 2 == 1:
                require(c == 0, f"Expected even series, got nonzero odd coeff at {k}")
            else:
                out[k] = -c if ((k // 2) % 2 == 1) else c
        return out

    # U(2)(ir) == J0(r)^2 + J1(r)^2
    J0_r = poly_besselj(0, deg_q, Fraction(1))
    J1_r = poly_besselj(1, deg_q, Fraction(1))
    z_u2_ir = eval_imag_even(series_Z_UN(2, deg_q))
    rhs_u2 = poly_add(poly_mul(J0_r, J0_r), poly_mul(J1_r, J1_r))
    require(z_u2_ir == rhs_u2, "Verification check failed")

    # O(2)(ir) == (1 + J0(2r)) / 2
    J0_2r = poly_besselj(0, deg_q + 4, Fraction(2))
    J1_2r = poly_besselj(1, deg_q + 4, Fraction(2))
    J2_2r = poly_besselj(2, deg_q + 4, Fraction(2))
    z_o2_ir = eval_imag_even(series_Z_ON(2, deg_q))
    rhs_o2 = poly_scale(poly_add(poly_const(Fraction(1), deg_q), J0_2r[: deg_q + 1]), Fraction(1, 2))
    require(z_o2_ir == rhs_o2, "Verification check failed")

    # SO(4)(ir) == 2 J0(2r)^2 - (1/r) J0(2r) J1(2r) + 2 J1(2r)^2
    z_so4_ir = eval_imag_even(series_Z_SON(4, deg_q))
    j1_over_r = poly_shift_down(J1_2r, 1)[: deg_q + 1]
    rhs_so4 = poly_add(
        poly_sub(
            poly_scale(poly_mul(J0_2r[: deg_q + 1], J0_2r[: deg_q + 1]), Fraction(2)),
            poly_mul(J0_2r[: deg_q + 1], j1_over_r),
        ),
        poly_scale(poly_mul(J1_2r[: deg_q + 1], J1_2r[: deg_q + 1]), Fraction(2)),
    )
    require(z_so4_ir == rhs_so4, "Verification check failed")

    # Sp(2)(ir) == (4/r^2) * (J1(2r)^2 - (3/(2r)) J1(2r) J2(2r) + J2(2r)^2)
    z_sp2_ir = eval_imag_even(series_Z_Spn(2, deg_q))
    j1_sq = poly_mul(J1_2r, J1_2r)
    j2_sq = poly_mul(J2_2r, J2_2r)
    j2_over_r = poly_shift_down(J2_2r, 1)
    inner_sp2 = poly_add(
        poly_sub(j1_sq, poly_scale(poly_mul(J1_2r, j2_over_r), Fraction(3, 2))),
        j2_sq,
    )
    rhs_sp2 = poly_scale(poly_shift_down(inner_sp2, 2)[: deg_q + 1], Fraction(4))
    require(z_sp2_ir == rhs_sp2, "Verification check failed")

    # 5. Theorem 4: Exact Morse-Bott Codimension Table (m = 1..6)
    morse_bott = []
    for m in range(1, 7):
        u_dim, u_gr = 4 * m * m, 2 * m * m
        sp_dim, sp_gr = 2 * m * (4 * m + 1), 4 * m * m
        so4_dim, so4_gr = 2 * m * (4 * m - 1), 4 * m * m
        o2_dim, o2_gr = m * (2 * m - 1), m * m
        require((u_dim - u_gr) == 2 * (m * m), "Verification check failed")
        require((sp_dim - sp_gr) == 2 * (2 * m * m + m), "Verification check failed")
        require((so4_dim - so4_gr) == 2 * (2 * m * m - m), "Verification check failed")
        require((o2_dim - o2_gr) == m * (m - 1), "Verification check failed")
        morse_bott.append({
            "m": m,
            "U(2m)_decay_exp": m * m,
            "Sp(2m)_decay_exp": 2 * m * m + m,
            "SO(4m)_decay_exp": 2 * m * m - m,
            "O(2m)_decay_exp": m * (m - 1) // 2,
        })

    return {
        "schema_version": "cycle51-zero-float-v1",
        "ast_audit": {
            "float_literals": ast_tuple[0],
            "float_calls": ast_tuple[1],
            "forbidden_imports": ast_tuple[2],
            "status": "PASS",
        },
        "theorem_1_exact_cumulants": {
            "U_N": thm1_UN,
            "Sp_n": thm1_Spn,
            "O_N": thm1_ON,
            "SO_N": thm1_SON,
            "SU_N": thm1_SUN,
            "SU2_equals_Sp1_to_degree_8": True,
        },
        "baik_rains_factorizations": factorizations,
        "theorem_2_toda_and_riccati": {
            "cylindrical_toda": toda_checks,
            "bessel_riccati": riccati_checks,
        },
        "theorem_3_bessel_quadratic_forms": {
            "U(2)_J0sq_plus_J1sq": {"verified_to_degree": deg_q, "exact": True},
            "O(2)_half_one_plus_J0": {"verified_to_degree": deg_q, "exact": True},
            "SO(4)_quadratic_form": {"verified_to_degree": deg_q, "exact": True},
            "Sp(2)_quadratic_form": {"verified_to_degree": deg_q, "exact": True},
        },
        "theorem_4_morse_bott_exponents": morse_bott,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Zero-float exact Q/Z certification for Cycle #51")
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parent.parent / "certificates" / "zero_float_certificates.json",
    )
    args = parser.parse_args()
    data = build_certificates()
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(data, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    print(f"OK: zero-float certificates written to {args.out} (AST={data['ast_audit']})")


if __name__ == "__main__":
    main()

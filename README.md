# Exact Leading Non-Gaussian Cumulants, Verblunsky Susceptibility Ceilings, and Imaginary-Axis Positivity for Classical-Group Single-Plaquette Wilson Measures

Author: **Lluis Eriksson** (Independent Researcher, Östersund, Sweden; `editor@airr.science`)

This repository contains the complete manuscript, four-layer verification suite, JSON certificate artifacts, and pure-`Init` Lean 4.36.0 formalization for the study of the single-plaquette Wilson / Gross-Witten-Wadia partition functions $Z_G(\beta) = \int_G \exp(\beta\,\mathrm{Re}\,\mathrm{Tr}\,U)\,\mathrm{d}U$ across all five classical compact Lie group families $\mathrm{U}(N)$, $\mathrm{Sp}(n)$, $\mathrm{O}(N)$, $\mathrm{SO}(N)$, and $\mathrm{SU}(N)$.

## Summary of Main Theorems

1. **Theorem 1 (Exact Leading Non-Gaussian Cumulants and $\det U = 1$ GHS Breakdown):** Closed-form formulas at $\beta = 0$ across all ranks via Schur orthogonality and hook-length SYT counting:
   - $\mathrm{U}(N)$ ($N \ge 1$): $\kappa_{2N+2}(0) = -2^{-(2N+2)}\binom{2N+2}{N+1} < 0$.
   - $\mathrm{Sp}(n)$ ($n \ge 1$): $\kappa_{2n+2}(0) = -1 < 0$.
   - $\mathrm{O}(N)$ ($N \ge 1$): $\kappa_{2N+2}(0) = -C_{N+1} = -\frac{1}{N+2}\binom{2N+2}{N+1} < 0$ (exact negative Catalan number).
   - $\mathrm{SO}(N)$ ($N \ge 3$): $\kappa_N(0) = +1 > 0$ and $\kappa_{N+2}(0) = -(N+1) < 0$.
   - $\mathrm{SU}(N)$ ($N \ge 3$): $\kappa_N(0) = +2^{1-N} > 0$ and $\kappa_{N+2}(0) = -2^{-N-1}(N+2) < 0$.
   Every $\mathrm{SO}(N)$ and $\mathrm{SU}(N)$ with $N \ge 3$ violates GHS concavity on $(0,\varepsilon_G)$ and attains a strict interior susceptibility maximum $\kappa_2^G(\beta_*) > \kappa_2^G(0)$.
2. **Theorem 2 (All-$N$, All-$\beta > 0$ Verblunsky Monotonicity, $\mathrm{U}(N)$ Susceptibility Ceiling, Dual-Group Sum Law, and Rank-One GHS):** Inductive differential-inequality proof that $r_N(\beta) = \langle \det U \rangle_{\mathrm{U}(N),\beta}$ satisfies $0 < r_N(\beta) < 1$, $r_N'(\beta) > 0$, and $r_{N-1}(\beta) > r_{N+1}(\beta)$ for all $N \ge 1, \beta > 0$; global susceptibility ceiling $\kappa_2^{\mathrm{U}(N)}(\beta) < u_N(\beta)/\beta < 1/2$; dual-group sum law $\kappa_2^{\mathrm{SO}(2n+2)}(t) + \kappa_2^{\mathrm{Sp}(n)}(t) = 4\kappa_2^{\mathrm{U}(2n+1)}(2t) < 2$; and self-contained Bessel-Riccati proof of global GHS concavity $\kappa_3^G(\beta) < 0$ for $\mathrm{O}(1)$, $\mathrm{U}(1)\cong\mathrm{SO}(2)$, and $\mathrm{SU}(2)\cong\mathrm{Sp}(1)$.
3. **Theorem 3 (Imaginary-Axis Positivity, Bessel Quadratic Forms, and Lee-Yang / GHS Decoupling):** Centrosymmetric block-diagonalization proof of $Z_{\mathrm{U}(2m)}(ir) = |Z_{\mathrm{SO}(2m+1)}(ir/2)|^2 \ge 0$ ($\forall m \ge 1, r \in \mathbb{R}$), strict positivity $Z_G(ir) > 0$ ($\forall r \in \mathbb{R}$, zero imaginary-axis zeros) for $\mathrm{U}(2)$, $\mathrm{O}(2)$, $\mathrm{SO}(4)$, and $\mathrm{Sp}(2)$, and 2D Krawczyk-certified off-axis complex zeros.
4. **Theorem 4 (Morse-Bott Imaginary-Axis Asymptotic Parity Classification):** Exact Hessian computation on involutive Grassmannians $\mathcal{M}_{p,q}$ yielding strictly positive non-oscillatory decay $Z_G(ir) \sim C_G r^{-d_\perp/2}$ for balanced groups ($\mathrm{U}(2m), \mathrm{Sp}(2m), \mathrm{SO}(4m), \mathrm{O}(2m)$) and oscillatory cosine asymptotics with infinitely many imaginary-axis zeros for unbalanced groups ($\mathrm{U}(2m+1), \mathrm{Sp}(2m+1), \mathrm{SO}(4m+2), \mathrm{O}(2m+1)$).

## Four-Layer Verification Suite

- **Layer 1 (Zero-Float Exact $\mathbb{Q}/\mathbb{Z}$):** `python src/verify_zero_float.py` (`AST=(0,0,0)`).
- **Layer 2 (65-dps Outward-Rounded `mpmath.iv` Enclosures + Separated Diagnostics):** `python src/hp_certify.py`.
- **Layer 3 (Regression Tests):** `pytest -W error -v` (`tests/test_suite.py`).
- **Layer 4 (Pure-`Init` Lean 4.36.0 Formalization):** `cd lean && lake build && python3 check_axioms.py` (32 theorems, `-DwarningAsError=true`, whitelist `['Quot.sound', 'propext']`, zero `Classical.choice`, zero `sorry`).

## License

MIT License (see `LICENSE`).

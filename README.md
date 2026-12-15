# Exact Leading Non-Gaussian Cumulants, Verblunsky Susceptibility Ceilings, and Imaginary-Axis Positivity for Classical-Group Single-Plaquette Wilson Measures

Author: **Lluis Eriksson** (Independent Researcher, Östersund, Sweden; `editor@airr.science`)

This repository contains the manuscript, four-layer verification suite, JSON certificate artifacts, and pure-`Init` Lean 4.36.0 formalization for the study of the single-plaquette Wilson / Gross-Witten-Wadia partition functions $Z_G(\beta) = \int_G \exp(\beta\,\mathrm{Re}\,\mathrm{Tr}\,U)\,\mathrm{d}U$ across all five classical compact Lie group families $\mathrm{U}(N)$, $\mathrm{Sp}(n)$, $\mathrm{O}(N)$, $\mathrm{SO}(N)$, and $\mathrm{SU}(N)$.

## Summary of Main Results

1. **Theorem 1 & Corollary 1.1 (Exact Leading Non-Gaussian Cumulants and $\det U = 1$ GHS Breakdown):** Closed-form formulas at $\beta = 0$ across all ranks via Schur orthogonality and hook-length SYT counting: $\kappa_{2N+2}^{\mathrm{U}(N)}(0) = -2^{-(2N+2)}\binom{2N+2}{N+1}$, $\kappa_{2n+2}^{\mathrm{Sp}(n)}(0) = -1$, $\kappa_{2N+2}^{\mathrm{O}(N)}(0) = -C_{N+1}$ (negative Catalan number), $\kappa_N^{\mathrm{SO}(N)}(0) = +1$, $\kappa_{N+2}^{\mathrm{SO}(N)}(0) = -(N+1)$, and $\kappa_N^{\mathrm{SU}(N)}(0) = +2^{1-N}$, $\kappa_{N+2}^{\mathrm{SU}(N)}(0) = -2^{-N-1}(N+2)$ ($N \ge 3$). Every $\mathrm{SO}(N)$ and $\mathrm{SU}(N)$ with $N \ge 3$ violates GHS concavity on $(0,\varepsilon_G)$ and attains an interior global susceptibility maximum $\kappa_2^G(\beta_*) > \kappa_2^G(0)$.
2. **Theorem 2 (All-$N$, All-$\beta > 0$ Verblunsky Monotonicity, $\mathrm{U}(N)$ Susceptibility Ceiling, Dual-Group Sum Law, and Rank-One GHS):** Inductive proof from the discrete Painleve II / Ablowitz-Ladik equations that $r_N(\beta) = \langle \det U \rangle_{\mathrm{U}(N),\beta}$ satisfies $0 < r_N(\beta) < 1$, $r_N'(\beta) > 0$, and $r_{N-1}(\beta) > r_{N+1}(\beta)$ for all $N \ge 1, \beta > 0$; global susceptibility ceiling $\kappa_2^{\mathrm{U}(N)}(\beta) < u_N(\beta)/\beta < 1/2$; dual-group sum law $\kappa_2^{\mathrm{SO}(2n+2)}(t) + \kappa_2^{\mathrm{Sp}(n)}(t) = 4\kappa_2^{\mathrm{U}(2n+1)}(2t) < 2$; and self-contained Bessel-Riccati proof of global GHS concavity $\kappa_3^G(\beta) < 0$ for $\mathrm{O}(1)$, $\mathrm{U}(1)\cong\mathrm{SO}(2)$, and $\mathrm{SU}(2)\cong\mathrm{Sp}(1)$.
3. **Theorem 3 & Proposition 4.2 (Imaginary-Axis Positivity and Classification of Lee-Yang Confinement):** Centrosymmetric block-diagonalization proof of $Z_{\mathrm{U}(2m)}(ir) = |Z_{\mathrm{SO}(2m+1)}(ir/2)|^2 \ge 0$, strict positivity $Z_G(ir) > 0$ ($\forall r \in \mathbb{R}$) for $\mathrm{U}(2)$, $\mathrm{O}(2)$, $\mathrm{SO}(4)$, and $\mathrm{Sp}(2)$ with Krawczyk-certified off-axis zeros, and complete classification via Hadamard factorization showing that all zeros of $Z_G$ lie on $i\mathbb{R}$ if and only if $G \in \{\mathrm{O}(1), \mathrm{U}(1)\cong\mathrm{SO}(2), \mathrm{SU}(2)\cong\mathrm{Sp}(1)\}$.
4. **Theorem 4 (Morse-Bott Imaginary-Axis Asymptotic Parity Classification):** Exact Hessian computation on involutive Grassmannians $\mathcal{M}_{p,q}$ yielding strictly positive non-oscillatory decay $Z_G(ir) \sim C_G r^{-d_\perp/2}$ for balanced groups ($\mathrm{U}(2m), \mathrm{Sp}(2m), \mathrm{SO}(4m)$ with $O(r^{-1})$ relative remainder; $\mathrm{O}(2m)$ with $O(r^{-1/2})$ relative remainder) and oscillatory cosine asymptotics with infinitely many imaginary-axis zeros for unbalanced groups ($\mathrm{U}(2m+1), \mathrm{Sp}(2m+1), \mathrm{SO}(4m+2), \mathrm{O}(2m+1)$).

## Four-Layer Verification Suite

- **Layer 1 (Zero-Float Exact $\mathbb{Q}/\mathbb{Z}$):** `python src/verify_zero_float.py` (`AST=(0,0,0)`).
- **Layer 2 (65-dps Outward-Rounded `mpmath.iv` Enclosures + Separated Diagnostics):** `python src/hp_certify.py`.
- **Layer 3 (Regression Tests):** `pytest -W error -v` (`tests/test_suite.py`, 8 passing).
- **Layer 4 (Pure-`Init` Lean 4.36.0 Discrete Algebraic/Combinatorial Core):** `cd lean && lake build && python3 check_axioms.py` (34 declarations, `-DwarningAsError=true`, whitelist `['Quot.sound', 'propext']`, zero `Classical.choice`, zero `sorry`). Analytic, representation-theoretic, and asymptotic steps are proved mathematically in the manuscript.

## License

MIT License (see `LICENSE`).

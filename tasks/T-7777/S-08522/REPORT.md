# T-7777 (D-10): Finite-Field Quadratic Discriminant, Double-Root Factorization, and Square-Root Root Formulas

## Summary & Scope
- **Scope**: Pure field-theory / polynomial-algebra formalization in standalone Lean 4 + Mathlib (`QuadraticDiscriminant.lean`, namespace `QuadraticDiscriminant`). No elliptic-curve instantiation, no named-curve parameters, and no security or attack claims.
- **Lean 4 Kernel Verification**: Accepted by remote `/api/v1/lean/check` as **`LC-1e94e0ecc370`** (zero `sorry`, zero custom axioms, no `native_decide` or `#` commands, standard axioms `[propext, Classical.choice, Quot.sound]` only).

## Machine-Verified Theorems (`LC-1e94e0ecc370`)
For any field `F` and quadratic polynomial `quadPoly a b c = C a * X^2 + C b * X + C c` with discriminant `quadDisc a b c = b^2 - 4*a*c`:
1. **`eval_quadPoly`**, **`derivative_quadPoly`**, **`eval_derivative_quadPoly`**: evaluation `a*x^2 + b*x + c` and formal derivative `C (2*a) * X + C b` evaluating to `2*a*x + b`.
2. **`double_root_disc_eq_zero`**: any root `r` satisfying `2*a*r + b = 0` forces `b^2 - 4*a*c = 0`.
3. **`double_root_factorization`**: under `a ≠ 0` and `(2 : F) ≠ 0`, any root `r` with `2*a*r + b = 0` yields the exact square factorization `quadPoly a b c = C a * (X - C r)^2`.
4. **`quad_root_iff_sq_eq_disc`**: under `a ≠ 0` and `(2 : F) ≠ 0`, `a*x^2 + b*x + c = 0 ↔ (2*a*x + b)^2 = b^2 - 4*a*c`.
5. **`quad_formula_roots`** & **`quad_linear_factorization`**: under `a ≠ 0`, `(2 : F) ≠ 0`, and `y^2 = b^2 - 4*a*c`, both `(-b + y)/(2*a)` and `(-b - y)/(2*a)` are roots and `quadPoly a b c = C a * (X - C ((-b + y)/(2*a))) * (X - C ((-b - y)/(2*a)))`.
6. **`main`**: packages all four results cleanly.

## Pure-Stdlib Verifier (`verify_t7777.py`, `< 0.1s`, Deterministic)
Exhaustively checked all `14754` quadratic polynomials (`a ≠ 0`) across synthetic odd primes `p ∈ {5, 7, 11, 13, 17, 19}`: `244302` completion-of-the-square equivalence checks, `942` double-root discriminant and full polynomial factorization checks, and `14754` square-root formula checks, with `0` violations.

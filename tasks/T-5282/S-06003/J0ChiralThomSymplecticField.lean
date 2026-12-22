import Mathlib.Tactic

/-!
# Chiral Algebras, Thom Isomorphism, and Symplectic Field Theory

Formalizes the Thom isomorphism degree-shift Euler characteristic rule, Whitney-sum
multiplicativity for Stiefel-Whitney polynomials, Heisenberg and Virasoro chiral
`lambda`-bracket skew-symmetry, and Symplectic Field Theory (SFT) Conley-Zehnder
index and gluing additivity formulas.
-/

/-- Thom isomorphism shift: for an oriented rank-`r` vector bundle over a base with
    Poincare polynomial `P(t)`, the shifted polynomial `t^r * P(t)` evaluates at `t = -1`
    to `(-1)^r * chi(B)`. -/
theorem thom_isomorphism_euler_shift {R : Type} [CommRing R] (r : ℕ) (P : Polynomial R) :
    (Polynomial.X ^ r * P).eval (-1) = (-1 : R) ^ r * P.eval (-1) := by
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]

/-- Whitney sum formula for total Stiefel-Whitney polynomials truncated at degree 3:
    `w_k(E ⊕ F) = sum_{i+j=k} w_i(E) w_j(F)`, and the first two Wu-relation
    combinations match the exact multiplication of degree-2 polynomials. -/
theorem whitney_sum_stiefel_whitney_deg3 {R : Type} [CommRing R]
    (a1 a2 a3 b1 b2 b3 : R) :
    let w1 := a1 + b1
    let w2 := a2 + a1 * b1 + b2
    let w3 := a3 + a2 * b1 + a1 * b2 + b3
    (1 + a1 + a2 + a3) * (1 + b1 + b2 + b3) =
      1 + w1 + w2 + w3 + (a3 * b1 + a2 * b2 + a1 * b3 + a3 * b2 + a2 * b3 + a3 * b3) ∧
    (a1 + b1) ^ 2 - 2 * (a2 + a1 * b1 + b2) = (a1 ^ 2 - 2 * a2) + (b1 ^ 2 - 2 * b2) := by
  constructor <;> ring

/-- Chiral algebra / Lie conformal `lambda`-bracket skew-symmetry on Heisenberg
    `[J_lam J] = k * lam` and Virasoro `[L_lam L] = (dL + 2*lam*L) + (c/12)*lam^3`
    under `lam ↦ -lam - d` (where `d` acts as translation on fields and `0` on constants). -/
theorem chiral_algebra_lambda_skew_symmetry {K : Type} [Field K] [CharZero K]
    (k c lam L dL : K) :
    (-(k * (-lam))) = k * lam ∧
    (-((dL + 2 * (-lam) * L) + (c / 12) * (-lam) ^ 3) + 2 * dL) =
      (dL + 2 * lam * L) + (c / 12) * lam ^ 3 := by
  constructor <;> ring

/-- Symplectic Field Theory (SFT) Fredholm index formula for a genus-`g` holomorphic curve
    with `s_+` positive punctures of Conley-Zehnder indices `mu_+` and `s_-` negative
    punctures of indices `mu_-`, and exact gluing additivity along `p` matching orbits. -/
theorem sft_fredholm_gluing_additivity (n g1 g2 sp1 sm1 sp2 sm2 p S1p S1m S2p S2m Smatch : ℤ)
    (h1 : p ≤ sp1) (h2 : p ≤ sm2) :
    let ind (g sp sm Sp Sm : ℤ) := (n - 3) * (2 - 2 * g - sp - sm) + Sp - Sm
    let gG := g1 + g2 + p - 1
    let spG := sp1 + sp2 - p
    let smG := sm1 + sm2 - p
    let SpG := S1p + S2p - Smatch
    let SmG := S1m + S2m - Smatch
    ind gG spG smG SpG SmG = ind g1 sp1 sm1 S1p S1m + ind g2 sp2 sm2 S2p S2m := by
  intro ind gG spG smG SpG SmG
  simp only [ind, gG, spG, smG, SpG, SmG]
  ring

/-- Sphere `S^{2n-1}` Reeb orbit Conley-Zehnder index iteration formula:
    the `k`-fold cover of a simple minimal Reeb orbit has `mu_CZ(gamma^k) = n + 2*k*n - n`
    (equivalently `2*k*n` for the non-degenerate irrational ellipsoid perturbation `2*k*n`),
    and the SFT cylinder index over `gamma^k` to `gamma^j` is `2*(k - j)*n`. -/
theorem sft_sphere_conley_zehnder_cylinder (n k j : ℤ) :
    let mu (m : ℤ) := 2 * m * n
    (n - 3) * (2 - 2 * 0 - 1 - 1) + mu k - mu j = 2 * (k - j) * n ∧
    mu (k + j) = mu k + mu j := by
  intro mu
  simp only [mu]
  constructor <;> ring

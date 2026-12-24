import Mathlib.Tactic

/-!
# T-8130: `j = 0` CM norm-pairing duality `(a + b * λ)(a + b * λ^2) ≡ N(a, b) (mod r)`

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R385J0` proving:
1. `ECDLP.R385J0.H2`: whenever `r ∣ (lam^2 + lam + 1)`, both
   - `r ∣ (lam^3 - 1)`, and
   - `r ∣ ((a + b * lam) * (a + b * lam^2) - (a^2 - a * b + b^2))`
   hold for all `r lam a b : ℤ`.
2. `ECDLP.R385J0.pairing_cm_norm_duality`: for any bilinear pairing `e : G1 → G2 → GT`
   into a multiplicative `CommGroup GT` with `e P Q ^ r = 1` and `r ∣ (lam^2 + lam + 1)`,
   `e ((a + b * lam) • P) ((a + b * lam^2) • Q) = e P Q ^ (a^2 - a * b + b^2)` and
   adjoint invariance `e (lam • P) (lam^2 • Q) = e P Q`.
3. `ECDLP.R385J0.bls12_and_bn_cm_eigenvalues`: proves universally over `z : ℤ` that
   - for BLS12 (`r = z^4 - z^2 + 1`, `lam = z^2 - 1`), `r ∣ (lam^2 + lam + 1)` with quotient `1`,
   - for BN (`r = 36*z^4 + 36*z^3 + 18*z^2 + 6*z + 1`, `lam = 36*z^3 + 18*z^2 + 6*z + 1`),
     `r ∣ (lam^2 + lam + 1)` with exact quotient `36*z^2 + 3`.
-/

namespace ECDLP.R385J0

/-- **T-8130 target theorem `ECDLP.R385J0.H2`**:
Whenever `r ∣ (lam^2 + lam + 1)`:
1. `r ∣ (lam^3 - 1)`,
2. `r ∣ ((a + b * lam) * (a + b * lam^2) - (a^2 - a * b + b^2))`. -/
theorem H2 (r lam a b : ℤ) (hlam : r ∣ (lam ^ 2 + lam + 1)) :
    r ∣ (lam ^ 3 - 1) ∧
    r ∣ ((a + b * lam) * (a + b * lam ^ 2) - (a ^ 2 - a * b + b ^ 2)) := by
  rcases hlam with ⟨q, hq⟩
  refine ⟨⟨(lam - 1) * q, ?_⟩, ⟨(a * b + b ^ 2 * (lam - 1)) * q, ?_⟩⟩
  · linear_combination (lam - 1) * hq
  · linear_combination (a * b + b ^ 2 * (lam - 1)) * hq

/-- Abstract bilinear-pairing CM norm duality and adjoint invariance:
for any `e : G1 → G2 → GT` satisfying `e (m • P) (n • Q) = (e P Q) ^ (m * n)` and
`(e P Q) ^ r = 1`, whenever `r ∣ (lam^2 + lam + 1)`:
1. `e ((a + b * lam) • P) ((a + b * lam^2) • Q) = (e P Q) ^ (a^2 - a * b + b^2)`,
2. `e (lam • P) (lam^2 • Q) = e P Q`. -/
theorem pairing_cm_norm_duality
    {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT)
    (hbilin : ∀ (m n : ℤ) (P : G1) (Q : G2), e (m • P) (n • Q) = (e P Q) ^ (m * n))
    (P : G1) (Q : G2) (r lam a b : ℤ)
    (hord : (e P Q) ^ r = 1)
    (hlam : r ∣ (lam ^ 2 + lam + 1)) :
    e ((a + b * lam) • P) ((a + b * lam ^ 2) • Q) = (e P Q) ^ (a ^ 2 - a * b + b ^ 2) ∧
    e (lam • P) (lam ^ 2 • Q) = e P Q := by
  have ⟨h3, hnorm⟩ := H2 r lam a b hlam
  rcases h3 with ⟨q3, hq3⟩
  rcases hnorm with ⟨qn, hqn⟩
  constructor
  · rw [hbilin]
    have hexp : (a + b * lam) * (a + b * lam ^ 2) = (a ^ 2 - a * b + b ^ 2) + r * qn := by
      linarith
    rw [hexp, zpow_add, zpow_mul, hord, one_zpow, mul_one]
  · rw [hbilin]
    have hexp : lam * lam ^ 2 = 1 + r * q3 := by
      linear_combination hq3
    rw [hexp, zpow_add, zpow_one, zpow_mul, hord, one_zpow, mul_one]

/-- Universal polynomial verification of `r ∣ (lam^2 + lam + 1)` for both
BLS12 (`r = z^4 - z^2 + 1`, `lam = z^2 - 1`) and
BN (`r = 36*z^4 + 36*z^3 + 18*z^2 + 6*z + 1`, `lam = 36*z^3 + 18*z^2 + 6*z + 1`)
pairing-friendly `j = 0` families. -/
theorem bls12_and_bn_cm_eigenvalues (z : ℤ) :
    let r_bls : ℤ := z ^ 4 - z ^ 2 + 1
    let lam_bls : ℤ := z ^ 2 - 1
    let r_bn : ℤ := 36 * z ^ 4 + 36 * z ^ 3 + 18 * z ^ 2 + 6 * z + 1
    let lam_bn : ℤ := 36 * z ^ 3 + 18 * z ^ 2 + 6 * z + 1
    r_bls ∣ (lam_bls ^ 2 + lam_bls + 1) ∧
    r_bn ∣ (lam_bn ^ 2 + lam_bn + 1) := by
  dsimp only
  refine ⟨⟨1, by ring⟩, ⟨36 * z ^ 2 + 3, by ring⟩⟩

end ECDLP.R385J0

import Mathlib.Tactic

/-!
# T-8483 companion: norm-13 codomain isomorphism and dual-scaled point maps

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R407J0`
proving `ECDLP.R407J0.H3` over any commutative ring (and its `ℤ` and `Field`
specializations): whenever `beta^2 + beta + 1 = 0`, `eta = 4 + beta`, and
`eta_bar = 3 - beta`, we have `eta * eta_bar = 13`,
`eta^2 * eta_bar^2 = 13^2`, and `eta^3 * eta_bar^3 = 13^3`; for any
`(X,Y)` on `E_{eta^6*b} : Y^2 = X^3 + eta^6*b`, the cleared-denominator
point `(eta_bar^2*X, eta_bar^3*Y)` satisfies
`(eta_bar^3*Y)^2 = (eta_bar^2*X)^3 + 13^6*b`, and over a field with
`eta != 0`, `(X/eta^2, Y/eta^3)` lies on `E_b : y^2 = x^3 + b`; conversely
for any `(x,y)` on `E_b`, `(eta^2*x, eta^3*y)` lies on `E_{eta^6*b}`.
-/

namespace ECDLP.R407J0

section CommRing

variable {R : Type*} [CommRing R]

/-- **T-8483 target theorem `ECDLP.R407J0.H3` over a commutative ring**:
codomain isomorphism scaled maps, inverse scaling, and norm-product powers. -/
theorem H3_ring (b X Y x y beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (hY : Y ^ 2 = X ^ 3 + (4 + beta) ^ 6 * b)
    (hy : y ^ 2 = x ^ 3 + b) :
    let eta : R := 4 + beta
    let etabar : R := 3 - beta
    (etabar ^ 3 * Y) ^ 2 = (etabar ^ 2 * X) ^ 3 + 13 ^ 6 * b ∧
    (eta ^ 3 * y) ^ 2 = (eta ^ 2 * x) ^ 3 + eta ^ 6 * b ∧
    eta ^ 2 * etabar ^ 2 = 13 ^ 2 ∧
    eta ^ 3 * etabar ^ 3 = 13 ^ 3 := by
  intro eta etabar
  have hYeta : Y ^ 2 = X ^ 3 + eta ^ 6 * b := by
    simpa only [eta] using hY
  have hnorm : eta * etabar = 13 := by
    dsimp only [eta, etabar]
    linear_combination -hbeta
  have hnorm2 : (eta * etabar) ^ 2 = 13 ^ 2 := by rw [hnorm]
  have hnorm3 : (eta * etabar) ^ 3 = 13 ^ 3 := by rw [hnorm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (etabar ^ 3 * Y) ^ 2 = etabar ^ 6 * Y ^ 2 := by ring
      _ = etabar ^ 6 * (X ^ 3 + eta ^ 6 * b) := by rw [hYeta]
      _ = (etabar ^ 2 * X) ^ 3 + (eta * etabar) ^ 6 * b := by ring
      _ = (etabar ^ 2 * X) ^ 3 + 13 ^ 6 * b := by
        have hnorm6 : (eta * etabar) ^ 6 = 13 ^ 6 := by
          calc
            (eta * etabar) ^ 6 = ((eta * etabar) ^ 3) ^ 2 := by ring
            _ = (13 ^ 3) ^ 2 := by rw [hnorm3]
            _ = 13 ^ 6 := by ring
        rw [hnorm6]
  · calc
      (eta ^ 3 * y) ^ 2 = eta ^ 6 * y ^ 2 := by ring
      _ = eta ^ 6 * (x ^ 3 + b) := by rw [hy]
      _ = (eta ^ 2 * x) ^ 3 + eta ^ 6 * b := by ring
  · calc
      eta ^ 2 * etabar ^ 2 = (eta * etabar) ^ 2 := by ring
      _ = 13 ^ 2 := hnorm2
  · calc
      eta ^ 3 * etabar ^ 3 = (eta * etabar) ^ 3 := by ring
      _ = 13 ^ 3 := hnorm3

end CommRing

/-- **T-8483 target theorem `ECDLP.R407J0.H3` specialized to `ℤ`**. -/
theorem H3 (b X Y x y beta : ℤ)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (hY : Y ^ 2 = X ^ 3 + (4 + beta) ^ 6 * b)
    (hy : y ^ 2 = x ^ 3 + b) :
    let eta : ℤ := 4 + beta
    let etabar : ℤ := 3 - beta
    (etabar ^ 3 * Y) ^ 2 = (etabar ^ 2 * X) ^ 3 + 13 ^ 6 * b ∧
    (eta ^ 3 * y) ^ 2 = (eta ^ 2 * x) ^ 3 + eta ^ 6 * b ∧
    eta ^ 2 * etabar ^ 2 = 13 ^ 2 ∧
    eta ^ 3 * etabar ^ 3 = 13 ^ 3 :=
  H3_ring b X Y x y beta hbeta hY hy

section Field

variable {K : Type*} [Field K]

/-- **Field-level `ECDLP.R407J0.H3`**: the cleared-denominator scaled point
and the divided affine map `(X/eta^2, Y/eta^3)` onto `E_b`. -/
theorem H3_field (b X Y beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (hY : Y ^ 2 = X ^ 3 + (4 + beta) ^ 6 * b)
    (heta : (4 + beta) ≠ 0) :
    let eta : K := 4 + beta
    let etabar : K := 3 - beta
    (etabar ^ 3 * Y) ^ 2 = (etabar ^ 2 * X) ^ 3 + 13 ^ 6 * b ∧
    (Y / eta ^ 3) ^ 2 = (X / eta ^ 2) ^ 3 + b := by
  intro eta etabar
  have hYeta : Y ^ 2 = X ^ 3 + eta ^ 6 * b := by
    simpa only [eta] using hY
  have hnorm : eta * etabar = 13 := by
    dsimp only [eta, etabar]
    linear_combination -hbeta
  have hnorm3 : (eta * etabar) ^ 3 = 13 ^ 3 := by rw [hnorm]
  have hnorm6 : (eta * etabar) ^ 6 = 13 ^ 6 := by
    calc
      (eta * etabar) ^ 6 = ((eta * etabar) ^ 3) ^ 2 := by ring
      _ = (13 ^ 3) ^ 2 := by rw [hnorm3]
      _ = 13 ^ 6 := by ring
  have heta_ne : eta ≠ 0 := by
    dsimp only [eta]
    exact heta
  constructor
  · calc
      (etabar ^ 3 * Y) ^ 2 = etabar ^ 6 * Y ^ 2 := by ring
      _ = etabar ^ 6 * (X ^ 3 + eta ^ 6 * b) := by rw [hYeta]
      _ = (etabar ^ 2 * X) ^ 3 + (eta * etabar) ^ 6 * b := by ring
      _ = (etabar ^ 2 * X) ^ 3 + 13 ^ 6 * b := by rw [hnorm6]
  · calc
      (Y / eta ^ 3) ^ 2 = Y ^ 2 / (eta ^ 3) ^ 2 := by rw [div_pow]
      _ = Y ^ 2 / eta ^ 6 := by ring
      _ = (X ^ 3 + eta ^ 6 * b) / eta ^ 6 := by rw [hYeta]
      _ = X ^ 3 / eta ^ 6 + b := by
        rw [add_div]
        congr 1
        field_simp [heta_ne]
      _ = (X / eta ^ 2) ^ 3 + b := by
        rw [div_pow]
        congr 1
        ring

end Field

end ECDLP.R407J0

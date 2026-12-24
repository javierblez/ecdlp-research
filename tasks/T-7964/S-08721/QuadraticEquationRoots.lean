import Mathlib

namespace QuadraticEquationRoots

/-- Exact discriminant identity: `(2*a*x + b)^2 - (b^2 - 4*a*c) = 4*a*(a*x^2+b*x+c)`. -/
theorem quadratic_discriminant_identity {F : Type*} [Field F] (a b c x : F) :
    (2 * a * x + b) ^ 2 - (b ^ 2 - 4 * a * c) =
      4 * a * (a * x ^ 2 + b * x + c) := by
  ring

/-- Over a field with `(2 : F) ≠ 0`, for `a ≠ 0` the equation
`a*x^2 + b*x + c = 0` is equivalent to `(2*a*x+b)^2 = b^2 - 4*a*c`. -/
theorem quadratic_eq_iff_discriminant_sq {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {a b c x : F} (ha : a ≠ 0) :
    a * x ^ 2 + b * x + c = 0 ↔ (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * c := by
  have h4a : 4 * a ≠ 0 := by
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 ^ 2 := by norm_num
      rw [this]; exact pow_ne_zero 2 h2
    exact mul_ne_zero h4 ha
  constructor
  · intro h
    have h' := quadratic_discriminant_identity a b c x
    rw [h, mul_zero] at h'
    exact sub_eq_zero.mp h'
  · intro h
    have h' := quadratic_discriminant_identity a b c x
    have hdiff : (2 * a * x + b) ^ 2 - (b ^ 2 - 4 * a * c) = 0 := sub_eq_zero.mpr h
    rw [h'] at hdiff
    exact (mul_eq_zero.mp hdiff).resolve_left h4a

/-- A quadratic with `a ≠ 0` has a root in the field iff its discriminant is a square. -/
theorem has_root_iff_isSquare_discriminant {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {a b c : F} (ha : a ≠ 0) :
    (∃ x : F, a * x ^ 2 + b * x + c = 0) ↔ IsSquare (b ^ 2 - 4 * a * c) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨2 * a * x + b, ?_⟩
    simpa [sq] using ((quadratic_eq_iff_discriminant_sq h2 ha).mp hx).symm
  · rintro ⟨s, hs⟩
    refine ⟨(-b + s) / (2 * a), ?_⟩
    rw [quadratic_eq_iff_discriminant_sq h2 ha]
    have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
    have hcalc : 2 * a * ((-b + s) / (2 * a)) + b = s := by
      field_simp [h2a]
      ring
    rw [hcalc]
    simpa [sq] using hs.symm

/-- When `s^2 = b^2 - 4*a*c`, the explicit root `(-b + s)/(2*a)` solves the equation. -/
theorem quadratic_root_of_discriminant_sqrt {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {a b c s : F} (ha : a ≠ 0)
    (hs : s ^ 2 = b ^ 2 - 4 * a * c) :
    a * ((-b + s) / (2 * a)) ^ 2 + b * ((-b + s) / (2 * a)) + c = 0 := by
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
  have hmain : ((2 * a * ((-b + s) / (2 * a)) + b) ^ 2 = b ^ 2 - 4 * a * c) := by
    have hcalc : 2 * a * ((-b + s) / (2 * a)) + b = s := by
      field_simp [h2a]
      ring
    rw [hcalc]
    exact hs
  exact (quadratic_eq_iff_discriminant_sq h2 ha).mpr hmain

/-- If the discriminant is a non-square, then there are no roots in the field. -/
theorem quadratic_no_roots_of_nonsquare_discriminant {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {a b c : F} (ha : a ≠ 0)
    (hns : ¬ IsSquare (b ^ 2 - 4 * a * c)) :
    ∀ x : F, a * x ^ 2 + b * x + c ≠ 0 := by
  intro x hx
  apply hns
  exact (has_root_iff_isSquare_discriminant h2 ha).mp ⟨x, hx⟩

end QuadraticEquationRoots

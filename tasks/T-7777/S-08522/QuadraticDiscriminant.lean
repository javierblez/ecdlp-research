import Mathlib

/-!
# T-7777 (D-10): Finite-Field Quadratic Discriminant, Double-Root Factorization,
and Square-Root Root Formulas

Standalone Lean 4 + Mathlib formalization in namespace `QuadraticDiscriminant`:
For any field `F` and quadratic polynomial `quadPoly a b c = C a * X^2 + C b * X + C c`
with discriminant `quadDisc a b c = b^2 - 4*a*c`:
1. Evaluation and formal derivative formulas `eval_quadPoly`, `derivative_quadPoly`,
   `eval_derivative_quadPoly`.
2. Double-root discriminant vanishing (`double_root_disc_eq_zero`) and exact square
   factorization `quadPoly a b c = C a * (X - C r)^2` (`double_root_factorization`).
3. Completion-of-the-square equivalence (`quad_root_iff_sq_eq_disc`): for `a ≠ 0` and
   `(2 : F) ≠ 0`, `a*x^2 + b*x + c = 0 ↔ (2*a*x + b)^2 = b^2 - 4*a*c`.
4. Square-root formulas (`quad_formula_roots`) and full linear factorization
   (`quad_linear_factorization`) whenever `y^2 = b^2 - 4*a*c`.
-/

namespace QuadraticDiscriminant

open Polynomial

/-- Quadratic polynomial `a * X^2 + b * X + c` over a field `F`. -/
noncomputable def quadPoly {F : Type*} [Field F] (a b c : F) : Polynomial F :=
  C a * X ^ 2 + C b * X + C c

/-- Discriminant `b^2 - 4 * a * c` of `a * X^2 + b * X + c`. -/
def quadDisc {F : Type*} [Field F] (a b c : F) : F :=
  b ^ 2 - 4 * a * c

theorem eval_quadPoly {F : Type*} [Field F] (a b c x : F) :
    (quadPoly a b c).eval x = a * x ^ 2 + b * x + c := by
  simp [quadPoly]

theorem derivative_quadPoly {F : Type*} [Field F] (a b c : F) :
    derivative (quadPoly a b c) = C (2 * a) * X + C b := by
  simp only [quadPoly, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
             derivative_X_pow, derivative_X, mul_one, add_zero, Nat.cast_ofNat, map_mul,
             map_ofNat]
  ring

theorem eval_derivative_quadPoly {F : Type*} [Field F] (a b c x : F) :
    (derivative (quadPoly a b c)).eval x = 2 * a * x + b := by
  rw [derivative_quadPoly]
  simp

/-- Any root `r` of `quadPoly a b c` with vanishing derivative `2 * a * r + b = 0` forces
the discriminant `b^2 - 4 * a * c = 0`. -/
theorem double_root_disc_eq_zero {F : Type*} [Field F] {a b c r : F}
    (hroot : (quadPoly a b c).eval r = 0) (hderiv : 2 * a * r + b = 0) :
    quadDisc a b c = 0 := by
  rw [eval_quadPoly] at hroot
  unfold quadDisc
  linear_combination (2 * a * r + b) * hderiv - 4 * a * hroot

/-- Exact double-root factorization: if `a ≠ 0`, `2 ≠ 0`, and `r` is a root with vanishing
derivative `2 * a * r + b = 0`, then `quadPoly a b c = C a * (X - C r)^2`. -/
theorem double_root_factorization {F : Type*} [Field F] {a b c r : F}
    (_ha : a ≠ 0) (_h2 : (2 : F) ≠ 0)
    (hroot : (quadPoly a b c).eval r = 0) (hderiv : 2 * a * r + b = 0) :
    quadPoly a b c = C a * (X - C r) ^ 2 := by
  rw [eval_quadPoly] at hroot
  have hb : b = -(2 * a * r) := by linear_combination hderiv
  have hc : c = a * r ^ 2 := by linear_combination hroot - r * hderiv
  rw [quadPoly, hb, hc]
  simp only [map_neg, map_mul, map_pow, map_ofNat]
  ring

/-- Completion-of-the-square equivalence: for `a ≠ 0` and `(2 : F) ≠ 0`,
`a * x^2 + b * x + c = 0 ↔ (2 * a * x + b)^2 = b^2 - 4 * a * c`. -/
theorem quad_root_iff_sq_eq_disc {F : Type*} [Field F] {a b c : F}
    (ha : a ≠ 0) (h2 : (2 : F) ≠ 0) (x : F) :
    a * x ^ 2 + b * x + c = 0 ↔ (2 * a * x + b) ^ 2 = quadDisc a b c := by
  have h4a : (4 : F) * a ≠ 0 := by
    have h4 : (4 : F) = 2 * 2 := by norm_num
    rw [h4]
    exact mul_ne_zero (mul_ne_zero h2 h2) ha
  have hid : 4 * a * (a * x ^ 2 + b * x + c) = (2 * a * x + b) ^ 2 - quadDisc a b c := by
    unfold quadDisc
    ring
  constructor
  · intro h0
    have : (2 * a * x + b) ^ 2 - quadDisc a b c = 0 := by rw [← hid, h0, mul_zero]
    exact sub_eq_zero.mp this
  · intro hsq
    have hmul : 4 * a * (a * x ^ 2 + b * x + c) = 0 := by
      rw [hid, hsq, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left h4a

/-- Square-root root formulas: if `a ≠ 0`, `(2 : F) ≠ 0`, and `y^2 = b^2 - 4 * a * c`, then
both `(-b + y) / (2 * a)` and `(-b - y) / (2 * a)` are roots of `quadPoly a b c`. -/
theorem quad_formula_roots {F : Type*} [Field F] {a b c y : F}
    (ha : a ≠ 0) (h2 : (2 : F) ≠ 0) (hy : y ^ 2 = quadDisc a b c) :
    (quadPoly a b c).eval ((-b + y) / (2 * a)) = 0 ∧
    (quadPoly a b c).eval ((-b - y) / (2 * a)) = 0 := by
  have h2a : (2 : F) * a ≠ 0 := mul_ne_zero h2 ha
  constructor
  · rw [eval_quadPoly, quad_root_iff_sq_eq_disc ha h2]
    have hlin : 2 * a * ((-b + y) / (2 * a)) + b = y := by
      field_simp [h2a]
      ring
    rw [hlin, hy]
  · rw [eval_quadPoly, quad_root_iff_sq_eq_disc ha h2]
    have hlin : 2 * a * ((-b - y) / (2 * a)) + b = -y := by
      field_simp [h2a]
      ring
    rw [hlin, neg_sq, hy]

/-- Complete linear factorization when the discriminant has a square root `y^2 = b^2 - 4*a*c`. -/
theorem quad_linear_factorization {F : Type*} [Field F] {a b c y : F}
    (ha : a ≠ 0) (h2 : (2 : F) ≠ 0) (hy : y ^ 2 = quadDisc a b c) :
    quadPoly a b c =
      C a * (X - C ((-b + y) / (2 * a))) * (X - C ((-b - y) / (2 * a))) := by
  have h2a : (2 : F) * a ≠ 0 := mul_ne_zero h2 ha
  have hsum : a * (((-b + y) / (2 * a)) + ((-b - y) / (2 * a))) = -b := by
    field_simp [h2a]
    ring
  have hprod : a * (((-b + y) / (2 * a)) * ((-b - y) / (2 * a))) = c := by
    unfold quadDisc at hy
    field_simp [h2a]
    linear_combination -hy
  have hexp :
      C a * (X - C ((-b + y) / (2 * a))) * (X - C ((-b - y) / (2 * a))) =
      C a * X ^ 2 - C (a * (((-b + y) / (2 * a)) + ((-b - y) / (2 * a)))) * X +
        C (a * (((-b + y) / (2 * a)) * ((-b - y) / (2 * a)))) := by
    simp only [map_add, map_mul]
    ring
  rw [hexp, hsum, hprod, map_neg, quadPoly]
  ring

/-- Packaged T-7777 main theorem combining all four quadratic-discriminant identities. -/
theorem main {F : Type*} [Field F] {a b c : F} (ha : a ≠ 0) (h2 : (2 : F) ≠ 0) :
    (∀ r : F, (quadPoly a b c).eval r = 0 → 2 * a * r + b = 0 →
      quadPoly a b c = C a * (X - C r) ^ 2 ∧ quadDisc a b c = 0) ∧
    (∀ x : F, a * x ^ 2 + b * x + c = 0 ↔ (2 * a * x + b) ^ 2 = quadDisc a b c) ∧
    (∀ y : F, y ^ 2 = quadDisc a b c →
      (quadPoly a b c).eval ((-b + y) / (2 * a)) = 0 ∧
      (quadPoly a b c).eval ((-b - y) / (2 * a)) = 0) :=
  ⟨fun _ hroot hderiv =>
      ⟨double_root_factorization ha h2 hroot hderiv,
       double_root_disc_eq_zero hroot hderiv⟩,
   quad_root_iff_sq_eq_disc ha h2,
   fun _ hy => quad_formula_roots ha h2 hy⟩

end QuadraticDiscriminant

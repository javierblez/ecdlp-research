import Mathlib.Tactic

/-!
The double 3-isogeny codomain `Y^2 = X^3 + 729 b` is the curve `Y^2 = X^3 + 3^6 b`.
The scaling `(X, Y) ↦ (X/9, Y/27)` returns a point of `y^2 = x^3 + b`.
-/

lemma nine_cubed : (9 : ℤ) ^ 3 = 729 := by
  norm_num

lemma twenty_seven_squared : (27 : ℤ) ^ 2 = 729 := by
  norm_num

lemma three_pow_six : (3 : ℤ) ^ 6 = 729 := by
  norm_num

/-- `Y^2 = X^3 + 729 b` and `Y^2 = X^3 + 3^6 b` are the same equation. -/
theorem j0_double_3isogeny_codomain_eq {R : Type*} [CommRing R] (b X Y : R) :
    (Y ^ 2 = X ^ 3 + 729 * b) ↔ (Y ^ 2 = X ^ 3 + (3 : R) ^ 6 * b) := by
  have h : (3 : R) ^ 6 = 729 := by norm_num
  rw [h]

/-- Scaling a point of `Y^2 = X^3 + 729 b` by `(1/9, 1/27)` lands on `y^2 = x^3 + b`. -/
theorem j0_double_3isogeny_scale {K : Type*} [Field K] (b X Y : K)
    (h3 : (3 : K) ≠ 0) (hcurve : Y ^ 2 = X ^ 3 + 729 * b) :
    (Y / 27) ^ 2 = (X / 9) ^ 3 + b := by
  have h9 : (9 : K) ≠ 0 := by
    intro hz
    have hmul : (3 : K) * 3 = 0 := by
      calc
        (3 : K) * 3 = 9 := by norm_num
        _ = 0 := hz
    exact h3 ((mul_eq_zero.mp hmul).elim id id)
  have h27 : (27 : K) ≠ 0 := by
    intro hz
    have hmul : (9 : K) * 3 = 0 := by
      calc
        (9 : K) * 3 = 27 := by norm_num
        _ = 0 := hz
    exact h9 ((mul_eq_zero.mp hmul).elim id (fun h => (h3 h).elim))
  have hden9 : (9 : K) ^ 3 = 729 := by norm_num
  have hden27 : (27 : K) ^ 2 = 729 := by norm_num
  field_simp [h9, h27]
  rw [hcurve, hden9, hden27]
  ring

import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B12D_2

/-- Exact cubic difference factorization for `w^2 + w + 1 = 0`:
    `(x2 - x1)*(x2 - w*x1)*(x2 - w^2*x1) = x2^3 - x1^3`. -/
theorem cube_diff_factor {R : Type*} [CommRing R] (w x1 x2 : R) (hw : w ^ 2 + w + 1 = 0) :
    (x2 - x1) * (x2 - w * x1) * (x2 - w ^ 2 * x1) = x2 ^ 3 - x1 ^ 3 := by
  have hw3 : w ^ 3 = 1 := by
    calc w ^ 3 = (w - 1) * (w ^ 2 + w + 1) + 1 := by ring
      _ = (w - 1) * 0 + 1 := by rw [hw]
      _ = 1 := by ring
  calc (x2 - x1) * (x2 - w * x1) * (x2 - w ^ 2 * x1)
      = x2 ^ 3 - x2 ^ 2 * x1 * (w ^ 2 + w + 1) + x2 * x1 ^ 2 * w * (w ^ 2 + w + 1) - w ^ 3 * x1 ^ 3 := by ring
    _ = x2 ^ 3 - x2 ^ 2 * x1 * 0 + x2 * x1 ^ 2 * w * 0 - 1 * x1 ^ 3 := by rw [hw, hw3]
    _ = x2 ^ 3 - x1 ^ 3 := by ring

/-- Complete faithfulness of the `x^3` quotient coordinate on `j = 0` curves `y^2 = x^3 + b`:
    over any integral domain `R` with `w^2 + w + 1 = 0`, two curve points `(x1, y1)` and `(x2, y2)`
    have `x1^3 = x2^3` IF AND ONLY IF `(x2, y2)` lies in the exact 6-element `G_6 = <φ, -1>` orbit
    `{(x1, ±y1), (w*x1, ±y1), (w^2*x1, ±y1)}` (certifying `x^3` as a canonical `G_6`-walk state!). -/
theorem j0_g6_orbit_iff_x3_eq {R : Type*} [CommRing R] [IsDomain R]
    (b w x1 y1 x2 y2 : R) (hw : w ^ 2 + w + 1 = 0)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b) :
    x1 ^ 3 = x2 ^ 3 ↔
      (x2 = x1 ∨ x2 = w * x1 ∨ x2 = w ^ 2 * x1) ∧ (y2 = y1 ∨ y2 = -y1) := by
  have hw3 : w ^ 3 = 1 := by
    calc w ^ 3 = (w - 1) * (w ^ 2 + w + 1) + 1 := by ring
      _ = (w - 1) * 0 + 1 := by rw [hw]
      _ = 1 := by ring
  constructor
  · intro hx3
    have hfac : (x2 - x1) * (x2 - w * x1) * (x2 - w ^ 2 * x1) = 0 := by
      rw [cube_diff_factor w x1 x2 hw, ← hx3, sub_self]
    have hxorb : x2 = x1 ∨ x2 = w * x1 ∨ x2 = w ^ 2 * x1 := by
      rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with ha | hb
        · exact Or.inl (sub_eq_zero.mp ha)
        · exact Or.inr (Or.inl (sub_eq_zero.mp hb))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
    have hy2 : (y2 - y1) * (y2 + y1) = 0 := by
      calc (y2 - y1) * (y2 + y1) = y2 ^ 2 - y1 ^ 2 := by ring
        _ = (x2 ^ 3 + b) - (x1 ^ 3 + b) := by rw [h2, h1]
        _ = (x2 ^ 3 + b) - (x2 ^ 3 + b) := by rw [hx3]
        _ = 0 := by ring
    have hyorb : y2 = y1 ∨ y2 = -y1 := by
      rcases mul_eq_zero.mp hy2 with ha | hb
      · exact Or.inl (sub_eq_zero.mp ha)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hb)
    exact ⟨hxorb, hyorb⟩
  · rintro ⟨hxorb, _⟩
    rcases hxorb with rfl | rfl | rfl
    · rfl
    · calc x1 ^ 3 = 1 * x1 ^ 3 := by ring
        _ = w ^ 3 * x1 ^ 3 := by rw [hw3]
        _ = (w * x1) ^ 3 := by ring
    · calc x1 ^ 3 = 1 ^ 2 * x1 ^ 3 := by ring
        _ = (w ^ 3) ^ 2 * x1 ^ 3 := by rw [hw3]
        _ = (w ^ 2 * x1) ^ 3 := by ring

end B12D_2

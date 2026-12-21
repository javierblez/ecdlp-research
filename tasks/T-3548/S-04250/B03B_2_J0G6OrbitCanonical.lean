import Mathlib.Tactic.Ring

namespace B03B_2

/-- From `w^2 + w + 1 = 0`, derive `w^3 = 1` over any `CommRing R`. -/
theorem w_cube_eq_one {R : Type*} [CommRing R] (w : R) (hw : w ^ 2 + w + 1 = 0) :
    w ^ 3 = 1 := by
  calc
    w ^ 3 = (w - 1) * (w ^ 2 + w + 1) + 1 := by ring
    _ = (w - 1) * 0 + 1 := by rw [hw]
    _ = 1 := by ring

/-- Complete elementary symmetric invariants of the `G_3` / `G_6` orbit `{x, w*x, w^2*x}`:
    `e1 = 0` (proving `P + φ(P) + φ^2(P) = O` via horizontal collinearity), `e2 = 0`, `e3 = x^3`. -/
theorem g6_orbit_elem_symm {R : Type*} [CommRing R] (w x : R) (hw : w ^ 2 + w + 1 = 0) :
    (x + w * x + w ^ 2 * x = 0) ∧
    (x * (w * x) + (w * x) * (w ^ 2 * x) + (w ^ 2 * x) * x = 0) ∧
    (x * (w * x) * (w ^ 2 * x) = x ^ 3) := by
  have hw3 : w ^ 3 = 1 := w_cube_eq_one w hw
  refine ⟨?_, ?_, ?_⟩
  · calc
      x + w * x + w ^ 2 * x = x * (w ^ 2 + w + 1) := by ring
      _ = x * 0 := by rw [hw]
      _ = 0 := by ring
  · calc
      x * (w * x) + (w * x) * (w ^ 2 * x) + (w ^ 2 * x) * x
          = w * x ^ 2 * (w ^ 2 + w + 1) := by ring
      _ = w * x ^ 2 * 0 := by rw [hw]
      _ = 0 := by ring
  · calc
      x * (w * x) * (w ^ 2 * x) = w ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [hw3]
      _ = x ^ 3 := by ring

/-- Orbit characteristic polynomial factorization: `(T - x)*(T - w*x)*(T - w^2*x) = T^3 - x^3`,
    certifying `x^3` as the canonical degree-3 `G_6` quotient coordinate for Pollard-rho walks. -/
theorem g6_orbit_char_poly {R : Type*} [CommRing R] (w x T : R) (hw : w ^ 2 + w + 1 = 0) :
    (T - x) * (T - w * x) * (T - w ^ 2 * x) = T ^ 3 - x ^ 3 := by
  have hw3 : w ^ 3 = 1 := w_cube_eq_one w hw
  calc
    (T - x) * (T - w * x) * (T - w ^ 2 * x)
        = T ^ 3 - T ^ 2 * x * (w ^ 2 + w + 1) + T * w * x ^ 2 * (w ^ 2 + w + 1) - w ^ 3 * x ^ 3 := by ring
    _ = T ^ 3 - T ^ 2 * x * 0 + T * w * x ^ 2 * 0 - 1 * x ^ 3 := by rw [hw, hw3]
    _ = T ^ 3 - x ^ 3 := by ring

end B03B_2

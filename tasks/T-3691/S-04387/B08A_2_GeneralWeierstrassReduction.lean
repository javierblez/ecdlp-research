import Mathlib.Tactic.Ring

namespace B08A_2

/-- Exact completion of the square reducing the generalized Weierstrass equation
    `y^2 + a1*x*y + a3*y = x^3 + a2*x^2 + a4*x + a6` to Tate's `b2, b4, b6` form
    `(2y + a1*x + a3)^2 = 4*x^3 + b2*x^2 + 2*b4*x + b6` over any `CommRing R`. -/
theorem general_weierstrass_complete_sq {R : Type*} [CommRing R]
    (a1 a2 a3 a4 a6 x y : R)
    (h : y ^ 2 + a1 * x * y + a3 * y = x ^ 3 + a2 * x ^ 2 + a4 * x + a6) :
    let b2 := a1 ^ 2 + 4 * a2
    let b4 := 2 * a4 + a1 * a3
    let b6 := a3 ^ 2 + 4 * a6
    (2 * y + a1 * x + a3) ^ 2 = 4 * x ^ 3 + b2 * x ^ 2 + 2 * b4 * x + b6 := by
  dsimp only
  calc
    (2 * y + a1 * x + a3) ^ 2
        = 4 * (y ^ 2 + a1 * x * y + a3 * y) + (a1 * x + a3) ^ 2 := by ring
    _ = 4 * (x ^ 3 + a2 * x ^ 2 + a4 * x + a6) + (a1 * x + a3) ^ 2 := by rw [h]
    _ = 4 * x ^ 3 + (a1 ^ 2 + 4 * a2) * x ^ 2 + 2 * (2 * a4 + a1 * a3) * x + (a3 ^ 2 + 4 * a6) := by ring

/-- Short-Weierstrass isomorphism `(x, y) ↦ (u^2*x, u^3*y)` preserves the curve equation
    and scales the discriminant `Δ = -16*(4*a^3 + 27*b^2)` by `u^12`. -/
theorem sw_iso_and_disc_scale {R : Type*} [CommRing R] (a b u x y : R)
    (h : y ^ 2 = x ^ 3 + a * x + b) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + (u ^ 4 * a) * (u ^ 2 * x) + (u ^ 6 * b) ∧
    -16 * (4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2) =
      u ^ 12 * (-16 * (4 * a ^ 3 + 27 * b ^ 2)) := by
  constructor
  · calc
      (u ^ 3 * y) ^ 2 = u ^ 6 * y ^ 2 := by ring
      _ = u ^ 6 * (x ^ 3 + a * x + b) := by rw [h]
      _ = (u ^ 2 * x) ^ 3 + (u ^ 4 * a) * (u ^ 2 * x) + (u ^ 6 * b) := by ring
  · ring

end B08A_2

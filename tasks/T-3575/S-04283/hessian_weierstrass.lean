import Mathlib.Tactic.Ring

/-- The cleared Hessian map lands on the short Weierstrass model. -/
theorem hessian_to_weierstrass {R : Type*} [CommRing R] (d x y : R)
    (h : x ^ 3 + y ^ 3 + 1 = 3 * d * x * y) :
    let Zw := x + y + d
    let Xw := 12 * (d ^ 3 - 1) - 9 * d ^ 2 * Zw
    let Yw := 36 * (d ^ 3 - 1) * (x - y)
    let a := -27 * d * (d ^ 3 + 8)
    let b := 54 * (d ^ 6 - 20 * d ^ 3 - 8)
    Zw * Yw ^ 2 = Xw ^ 3 + a * Xw * Zw ^ 2 + b * Zw ^ 3 := by
  intro Zw Xw Yw a b
  have hdiff :
      Zw * Yw ^ 2 - (Xw ^ 3 + a * Xw * Zw ^ 2 + b * Zw ^ 3) =
        1728 * (d ^ 3 - 1) ^ 2 * (x ^ 3 + y ^ 3 + 1 - 3 * d * x * y) := by
    ring
  have hz : x ^ 3 + y ^ 3 + 1 - 3 * d * x * y = 0 := by
    rw [h]
    ring
  have : Zw * Yw ^ 2 - (Xw ^ 3 + a * Xw * Zw ^ 2 + b * Zw ^ 3) = 0 := by
    rw [hdiff, hz]
    ring
  exact sub_eq_zero.mp this

/-- Discriminant transfer for the Hessian parameter `d`. -/
theorem hessian_discriminant {R : Type*} [CommRing R] (d : R) :
    let a := -27 * d * (d ^ 3 + 8)
    let b := 54 * (d ^ 6 - 20 * d ^ 3 - 8)
    4 * a ^ 3 + 27 * b ^ 2 = -5038848 * (d ^ 3 - 1) ^ 3 := by
  intro a b
  ring

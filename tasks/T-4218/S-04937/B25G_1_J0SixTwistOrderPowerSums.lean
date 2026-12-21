import Mathlib.Tactic.Ring

namespace B25G_1

/-- `j = 0` Six-Sextic-Twist Group-Order Power Sums (Degrees 1, 2, 3, 4) over ANY `CommRing R`
    with `4*p = t^2 + 3*y^2`: ALL FOUR moments `∑ (#E_k)^m` (`m = 1, 2, 3, 4`) depend ONLY on `p`,
    completely independent of the Frobenius trace `t` and CM coordinate `y`! -/
theorem j0_six_twist_order_power_sums {R : Type*} [CommRing R] (p t y : R)
    (hcm : 4 * p = t ^ 2 + 3 * y ^ 2) :
    let N0 := 2 * (p + 1) - 2 * t
    let N1 := 2 * (p + 1) + 2 * t
    let N2 := 2 * (p + 1) - (t + 3 * y)
    let N3 := 2 * (p + 1) + (t + 3 * y)
    let N4 := 2 * (p + 1) - (t - 3 * y)
    let N5 := 2 * (p + 1) + (t - 3 * y)
    (N0 + N1 + N2 + N3 + N4 + N5 = 12 * (p + 1)) ∧
    (N0 ^ 2 + N1 ^ 2 + N2 ^ 2 + N3 ^ 2 + N4 ^ 2 + N5 ^ 2 = 24 * (p ^ 2 + 4 * p + 1)) ∧
    (N0 ^ 3 + N1 ^ 3 + N2 ^ 3 + N3 ^ 3 + N4 ^ 3 + N5 ^ 3 = 48 * (p + 1) * (p ^ 2 + 8 * p + 1)) ∧
    (N0 ^ 4 + N1 ^ 4 + N2 ^ 4 + N3 ^ 4 + N4 ^ 4 + N5 ^ 4 =
      96 * (p ^ 4 + 16 * p ^ 3 + 36 * p ^ 2 + 16 * p + 1)) := by
  dsimp only
  refine ⟨by ring, ?_, ?_, ?_⟩
  · calc (2 * (p + 1) - 2 * t) ^ 2 + (2 * (p + 1) + 2 * t) ^ 2 +
          (2 * (p + 1) - (t + 3 * y)) ^ 2 + (2 * (p + 1) + (t + 3 * y)) ^ 2 +
          (2 * (p + 1) - (t - 3 * y)) ^ 2 + (2 * (p + 1) + (t - 3 * y)) ^ 2
        = 24 * (p + 1) ^ 2 + 12 * (t ^ 2 + 3 * y ^ 2) := by ring
      _ = 24 * (p + 1) ^ 2 + 12 * (4 * p) := by rw [← hcm]
      _ = 24 * (p ^ 2 + 4 * p + 1) := by ring
  · calc (2 * (p + 1) - 2 * t) ^ 3 + (2 * (p + 1) + 2 * t) ^ 3 +
          (2 * (p + 1) - (t + 3 * y)) ^ 3 + (2 * (p + 1) + (t + 3 * y)) ^ 3 +
          (2 * (p + 1) - (t - 3 * y)) ^ 3 + (2 * (p + 1) + (t - 3 * y)) ^ 3
        = 48 * (p + 1) ^ 3 + 72 * (p + 1) * (t ^ 2 + 3 * y ^ 2) := by ring
      _ = 48 * (p + 1) ^ 3 + 72 * (p + 1) * (4 * p) := by rw [← hcm]
      _ = 48 * (p + 1) * (p ^ 2 + 8 * p + 1) := by ring
  · calc (2 * (p + 1) - 2 * t) ^ 4 + (2 * (p + 1) + 2 * t) ^ 4 +
          (2 * (p + 1) - (t + 3 * y)) ^ 4 + (2 * (p + 1) + (t + 3 * y)) ^ 4 +
          (2 * (p + 1) - (t - 3 * y)) ^ 4 + (2 * (p + 1) + (t - 3 * y)) ^ 4
        = 96 * (p + 1) ^ 4 + 288 * (p + 1) ^ 2 * (t ^ 2 + 3 * y ^ 2) +
            36 * (t ^ 2 + 3 * y ^ 2) ^ 2 := by ring
      _ = 96 * (p + 1) ^ 4 + 288 * (p + 1) ^ 2 * (4 * p) + 36 * (4 * p) ^ 2 := by rw [← hcm]
      _ = 96 * (p ^ 4 + 16 * p ^ 3 + 36 * p ^ 2 + 16 * p + 1) := by ring

end B25G_1

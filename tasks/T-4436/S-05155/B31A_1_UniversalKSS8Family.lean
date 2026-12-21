import Mathlib.Tactic.Ring

namespace B31A_1

/-- Universal Kachisa-Schaefer-Scott `KSS8` (`k = 8, D = 1, j = 1728, ρ = 3/2`) Pairing-Friendly
    Family Theorem over ANY `CommRing R`. -/
theorem universal_kss8_family {R : Type*} [CommRing R] (x : R) :
    let den := x ^ 4 - 8 * x ^ 2 + 25
    let t15 := 2 * x ^ 3 - 11 * x + 15
    let y15 := x ^ 3 + 5 * x ^ 2 + 2 * x - 20
    let p180 := x ^ 6 + 2 * x ^ 5 - 3 * x ^ 4 + 8 * x ^ 3 - 15 * x ^ 2 - 82 * x + 125
    (5 * p180 = t15 ^ 2 + y15 ^ 2) ∧
    (p180 + 180 - 12 * t15 = (x ^ 2 + 2 * x + 5) * den) ∧
    ((t15 - 15) ^ 4 + 15 ^ 4 =
      (16 * x ^ 8 - 224 * x ^ 6 + 712 * x ^ 4 + 648 * x ^ 2 + 2025) * den) ∧
    ((x ^ 2 - 4) ^ 2 + 9 = den) ∧
    ((x ^ 2 - 4) * y15 - 3 * (t15 - 30) = (x + 5) * den) ∧
    ((t15 - 30) ^ 2 + y15 ^ 2 = 5 * (x ^ 2 + 2 * x + 5) * den) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

end B31A_1

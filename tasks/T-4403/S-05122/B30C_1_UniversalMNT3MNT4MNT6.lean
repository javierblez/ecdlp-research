import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B30C_1

/-- Universal Miyaji-Nakabayashi-Takano (2001) `MNT3 (k = 3)`, `MNT4 (k = 4)`, and `MNT6 (k = 6)`
    Prime-Order (`ρ = 1`) Pairing-Friendly Families Theorem over ANY `CommRing R`. -/
theorem universal_mnt3_mnt4_mnt6_families {R : Type*} [CommRing R] (x : R) :
    -- MNT3 (k = 3)
    let p3 := 12 * x ^ 2 - 1
    let t3 := -1 + 6 * x
    let r3 := 12 * x ^ 2 - 6 * x + 1
    -- MNT4 (k = 4)
    let p4 := x ^ 2 + x + 1
    let t4 := x + 1
    let r4 := x ^ 2 + 1
    -- MNT6 (k = 6)
    let p6 := 4 * x ^ 2 + 1
    let t6 := 1 + 2 * x
    let r6 := 4 * x ^ 2 - 2 * x + 1
    (p3 + 1 - t3 = r3 ∧ p3 ^ 2 + p3 + 1 = (12 * x ^ 2 + 6 * x + 1) * r3 ∧ 4 * p3 - t3 ^ 2 = 12 * x ^ 2 + 12 * x - 5) ∧
    (p4 + 1 - t4 = r4 ∧ p4 ^ 2 + 1 = (x ^ 2 + 2 * x + 2) * r4 ∧ 4 * p4 - t4 ^ 2 = 3 * x ^ 2 + 2 * x + 3) ∧
    (p6 + 1 - t6 = r6 ∧ p6 ^ 2 - p6 + 1 = (4 * x ^ 2 + 2 * x + 1) * r6 ∧ 4 * p6 - t6 ^ 2 = 12 * x ^ 2 - 4 * x + 3) := by
  dsimp only
  refine ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩

end B30C_1

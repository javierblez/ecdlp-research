import Mathlib.Tactic.Ring

namespace B07H_1

/-- Primitive 6th-root-of-unity laws from `Φ_6(z) = z^2 - z + 1 = 0` over any `CommRing R`:
    `z^3 = -1`, `z^6 = 1`, and `w = z^2` satisfies `Φ_3(w) = w^2 + w + 1 = 0`. -/
theorem phi6_root_identities {R : Type*} [CommRing R] (z : R) (hz : z ^ 2 - z + 1 = 0) :
    z ^ 3 = -1 ∧ z ^ 6 = 1 ∧ (z ^ 2) ^ 2 + z ^ 2 + 1 = 0 := by
  have hz3 : z ^ 3 = -1 := by
    calc z ^ 3 = (z + 1) * (z ^ 2 - z + 1) - 1 := by ring
      _ = (z + 1) * 0 - 1 := by rw [hz]
      _ = -1 := by ring
  refine ⟨hz3, ?_, ?_⟩
  · calc z ^ 6 = (z ^ 3) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hz3]
      _ = 1 := by ring
  · calc
      (z ^ 2) ^ 2 + z ^ 2 + 1 = (z ^ 2 + z + 1) * (z ^ 2 - z + 1) := by ring
      _ = (z ^ 2 + z + 1) * 0 := by rw [hz]
      _ = 0 := by ring

/-- The order-6 automorphism `(x, y) ↦ (z^2*x, z^3*y)` preserves `y^2 = x^3 + b`, and
    multiplying a sextic-twist scalar `u` by `z` leaves `u^6 * b` invariant (order-6 stabilizer). -/
theorem j0_sixth_root_aut_and_stabilizer {R : Type*} [CommRing R] (b u z x y : R)
    (hz : z ^ 2 - z + 1 = 0) (hpt : y ^ 2 = x ^ 3 + b) :
    (z ^ 3 * y) ^ 2 = (z ^ 2 * x) ^ 3 + b ∧
    (z * u) ^ 6 * b = u ^ 6 * b := by
  have hz6 : z ^ 6 = 1 := (phi6_root_identities z hz).2.1
  constructor
  · calc
      (z ^ 3 * y) ^ 2 = z ^ 6 * y ^ 2 := by ring
      _ = 1 * (x ^ 3 + b) := by rw [hz6, hpt]
      _ = 1 * x ^ 3 + b := by ring
      _ = z ^ 6 * x ^ 3 + b := by rw [hz6]
      _ = (z ^ 2 * x) ^ 3 + b := by ring
  · calc
      (z * u) ^ 6 * b = z ^ 6 * (u ^ 6 * b) := by ring
      _ = 1 * (u ^ 6 * b) := by rw [hz6]
      _ = u ^ 6 * b := by ring

end B07H_1

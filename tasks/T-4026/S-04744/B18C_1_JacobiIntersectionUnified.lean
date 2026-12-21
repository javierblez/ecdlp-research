import Mathlib.Tactic.Ring

namespace B18C_1

/-- Unified projective addition on the Jacobi Intersection curve `S^2 + C^2 = Z^2, a*S^2 + D^2 = Z^2`. -/
def jiAdd {R : Type*} [CommRing R] (a S1 C1 D1 Z1 S2 C2 D2 Z2 : R) : R × R × R × R :=
  (S1 * C2 * D2 * Z1 + C1 * D1 * S2 * Z2,
   C1 * C2 * Z1 * Z2 - S1 * D1 * S2 * D2,
   D1 * D2 * Z1 * Z2 - a * S1 * C1 * S2 * C2,
   Z1 ^ 2 * Z2 ^ 2 - a * S1 ^ 2 * S2 ^ 2)

/-- Simultaneous preservation of BOTH Jacobi Intersection quadrics `S^2 + C^2 = Z^2` and
    `a*S^2 + D^2 = Z^2` under unified projective addition over ANY `CommRing R`. -/
theorem jacobi_intersection_preserves_both_quadrics {R : Type*} [CommRing R]
    (a S1 C1 D1 Z1 S2 C2 D2 Z2 : R)
    (hC1 : C1 ^ 2 = Z1 ^ 2 - S1 ^ 2) (hD1 : D1 ^ 2 = Z1 ^ 2 - a * S1 ^ 2)
    (hC2 : C2 ^ 2 = Z2 ^ 2 - S2 ^ 2) (hD2 : D2 ^ 2 = Z2 ^ 2 - a * S2 ^ 2) :
    let P3 := jiAdd a S1 C1 D1 Z1 S2 C2 D2 Z2
    (P3.1 ^ 2 + P3.2.1 ^ 2 = P3.2.2.2 ^ 2) ∧
    (a * P3.1 ^ 2 + P3.2.2.1 ^ 2 = P3.2.2.2 ^ 2) := by
  unfold jiAdd; dsimp only
  constructor
  · calc (S1 * C2 * D2 * Z1 + C1 * D1 * S2 * Z2) ^ 2 + (C1 * C2 * Z1 * Z2 - S1 * D1 * S2 * D2) ^ 2
        = S1 ^ 2 * Z1 ^ 2 * C2 ^ 2 * D2 ^ 2 + C1 ^ 2 * D1 ^ 2 * S2 ^ 2 * Z2 ^ 2 +
          C1 ^ 2 * C2 ^ 2 * Z1 ^ 2 * Z2 ^ 2 + S1 ^ 2 * D1 ^ 2 * S2 ^ 2 * D2 ^ 2 := by ring
      _ = S1 ^ 2 * Z1 ^ 2 * (Z2 ^ 2 - S2 ^ 2) * (Z2 ^ 2 - a * S2 ^ 2) +
          (Z1 ^ 2 - S1 ^ 2) * (Z1 ^ 2 - a * S1 ^ 2) * S2 ^ 2 * Z2 ^ 2 +
          (Z1 ^ 2 - S1 ^ 2) * (Z2 ^ 2 - S2 ^ 2) * Z1 ^ 2 * Z2 ^ 2 +
          S1 ^ 2 * (Z1 ^ 2 - a * S1 ^ 2) * S2 ^ 2 * (Z2 ^ 2 - a * S2 ^ 2) := by
            rw [hC1, hD1, hC2, hD2]
      _ = (Z1 ^ 2 * Z2 ^ 2 - a * S1 ^ 2 * S2 ^ 2) ^ 2 := by ring
  · calc a * (S1 * C2 * D2 * Z1 + C1 * D1 * S2 * Z2) ^ 2 +
          (D1 * D2 * Z1 * Z2 - a * S1 * C1 * S2 * C2) ^ 2
        = a * S1 ^ 2 * Z1 ^ 2 * C2 ^ 2 * D2 ^ 2 + a * C1 ^ 2 * D1 ^ 2 * S2 ^ 2 * Z2 ^ 2 +
          D1 ^ 2 * D2 ^ 2 * Z1 ^ 2 * Z2 ^ 2 + a ^ 2 * S1 ^ 2 * C1 ^ 2 * S2 ^ 2 * C2 ^ 2 := by ring
      _ = a * S1 ^ 2 * Z1 ^ 2 * (Z2 ^ 2 - S2 ^ 2) * (Z2 ^ 2 - a * S2 ^ 2) +
          a * (Z1 ^ 2 - S1 ^ 2) * (Z1 ^ 2 - a * S1 ^ 2) * S2 ^ 2 * Z2 ^ 2 +
          (Z1 ^ 2 - a * S1 ^ 2) * (Z2 ^ 2 - a * S2 ^ 2) * Z1 ^ 2 * Z2 ^ 2 +
          a ^ 2 * S1 ^ 2 * (Z1 ^ 2 - S1 ^ 2) * S2 ^ 2 * (Z2 ^ 2 - S2 ^ 2) := by
            rw [hC1, hD1, hC2, hD2]
      _ = (Z1 ^ 2 * Z2 ^ 2 - a * S1 ^ 2 * S2 ^ 2) ^ 2 := by ring

/-- Commutativity, identity at `O = (0, 1, 1, 1)`, and inverse law `P + (-P) = (0, ..., ..., ...)`
    for Jacobi Intersection unified addition over ANY `CommRing R`. -/
theorem jacobi_intersection_group_laws {R : Type*} [CommRing R]
    (a S1 C1 D1 Z1 S2 C2 D2 Z2 : R) :
    (jiAdd a S1 C1 D1 Z1 S2 C2 D2 Z2 = jiAdd a S2 C2 D2 Z2 S1 C1 D1 Z1) ∧
    (jiAdd a 0 1 1 1 S2 C2 D2 Z2 = (S2 * Z2, C2 * Z2, D2 * Z2, Z2 * Z2)) ∧
    ((jiAdd a S1 C1 D1 Z1 (-S1) C1 D1 Z1).1 = 0) := by
  unfold jiAdd
  refine ⟨?_, ?_, by dsimp only; ring⟩
  · apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext <;> ring

end B18C_1

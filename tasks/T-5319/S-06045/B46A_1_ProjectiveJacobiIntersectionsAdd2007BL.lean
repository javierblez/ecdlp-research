import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B46A_1

def projJacAdd {R : Type*} [CommRing R] (k S1 C1 D1 Z1 S2 C2 D2 Z2 : R) : R × R × R × R :=
  (S1 * Z1 * C2 * D2 + S2 * Z2 * C1 * D1,
   C1 * Z1 * C2 * Z2 - S1 * D1 * S2 * D2,
   D1 * Z1 * D2 * Z2 - k * S1 * C1 * S2 * C2,
   Z1 ^ 2 * Z2 ^ 2 - k * S1 ^ 2 * S2 ^ 2)

/-- Projective Jacobi Intersections `(S : C : D : Z)` Unified Addition: Exact `CommRing` Quadric
    Factorizations, `c1^2*c2^2`-Homogeneity, Commutativity & Neutral `(0 : 1 : 1 : 1)`. -/
theorem projective_jacobi_intersections_add_syzygy {R : Type*} [CommRing R]
    (k S1 C1 D1 Z1 S2 C2 D2 Z2 c1 c2 : R) :
    let (S3, C3, D3, Z3) := projJacAdd k S1 C1 D1 Z1 S2 C2 D2 Z2
    let E1 := S1 ^ 2 + C1 ^ 2 - Z1 ^ 2
    let F1 := k * S1 ^ 2 + D1 ^ 2 - Z1 ^ 2
    let E2 := S2 ^ 2 + C2 ^ 2 - Z2 ^ 2
    let F2 := k * S2 ^ 2 + D2 ^ 2 - Z2 ^ 2
    (S3 ^ 2 + C3 ^ 2 = (Z3 + Z2 ^ 2 * E1 + S1 ^ 2 * F2) * (Z3 + Z1 ^ 2 * E2 + S2 ^ 2 * F1)) ∧
    (k * S3 ^ 2 + D3 ^ 2 = (Z3 + Z2 ^ 2 * F1 + k * S1 ^ 2 * E2) * (Z3 + Z1 ^ 2 * F2 + k * S2 ^ 2 * E1)) ∧
    projJacAdd k (c1 * S1) (c1 * C1) (c1 * D1) (c1 * Z1) (c2 * S2) (c2 * C2) (c2 * D2) (c2 * Z2) =
      (c1 ^ 2 * c2 ^ 2 * S3, c1 ^ 2 * c2 ^ 2 * C3, c1 ^ 2 * c2 ^ 2 * D3, c1 ^ 2 * c2 ^ 2 * Z3) ∧
    projJacAdd k S1 C1 D1 Z1 S2 C2 D2 Z2 = projJacAdd k S2 C2 D2 Z2 S1 C1 D1 Z1 ∧
    projJacAdd k 0 1 1 1 S2 C2 D2 Z2 = (S2 * Z2, C2 * Z2, D2 * Z2, Z2 ^ 2) := by
  unfold projJacAdd; dsimp only
  refine ⟨by ring, by ring, ?_, ?_, ?_⟩
  · apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext <;> ring

/-- Exact Affine Equivalence of Projective Jacobi Intersections Addition over ANY `Field F`. -/
theorem projective_jacobi_intersections_add_affine {F : Type*} [Field F]
    (k S1 C1 D1 Z1 S2 C2 D2 Z2 : F)
    (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) (hZ3 : Z1 ^ 2 * Z2 ^ 2 - k * S1 ^ 2 * S2 ^ 2 ≠ 0) :
    let (S3, C3, D3, Z3) := projJacAdd k S1 C1 D1 Z1 S2 C2 D2 Z2
    let s1 := S1 / Z1; let c1 := C1 / Z1; let d1 := D1 / Z1
    let s2 := S2 / Z2; let c2 := C2 / Z2; let d2 := D2 / Z2
    let W := 1 - k * s1 ^ 2 * s2 ^ 2
    S3 / Z3 = (s1 * c2 * d2 + s2 * c1 * d1) / W ∧
    C3 / Z3 = (c1 * c2 - s1 * d1 * s2 * d2) / W ∧
    D3 / Z3 = (d1 * d2 - k * s1 * c1 * s2 * c2) / W := by
  unfold projJacAdd; dsimp only
  have hW : 1 - k * (S1 / Z1) ^ 2 * (S2 / Z2) ^ 2 = (Z1 ^ 2 * Z2 ^ 2 - k * S1 ^ 2 * S2 ^ 2) / (Z1 ^ 2 * Z2 ^ 2) := by
    field_simp [hZ1, hZ2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hW]; field_simp [hZ1, hZ2, hZ3]
  · rw [hW]; field_simp [hZ1, hZ2, hZ3]
  · rw [hW]; field_simp [hZ1, hZ2, hZ3]

end B46A_1

import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B51A_2

def jiProjDbl {R : Type*} [CommRing R] (S1 C1 D1 Z1 : R) : R × R × R × R :=
  let A := Z1 ^ 2 * C1 ^ 2
  let B := S1 ^ 2 * D1 ^ 2
  let Z3 := A + B
  (2 * S1 * C1 * D1 * Z1, A - B, 2 * Z1 ^ 2 * D1 ^ 2 - Z3, Z3)

/-- Projective Jacobi Intersections (`S^2 + C^2 = Z^2`, `k*S^2 + D^2 = Z^2`) Dedicated `k`-Free Doubling:
    Exact `CommRing` Quadric Syzygies `E3 = 0` & `F3 = 4*Z1^2*D1^2*(C1^2*F1 - D1^2*E1)` + Homogeneity. -/
theorem projective_ji_kfree_dbl_syzygy {R : Type*} [CommRing R]
    (k S1 C1 D1 Z1 c : R) :
    let (S3, C3, D3, Z3) := jiProjDbl S1 C1 D1 Z1
    let E1 := S1 ^ 2 + C1 ^ 2 - Z1 ^ 2
    let F1 := k * S1 ^ 2 + D1 ^ 2 - Z1 ^ 2
    (S3 ^ 2 + C3 ^ 2 - Z3 ^ 2 = 0) ∧
    (k * S3 ^ 2 + D3 ^ 2 - Z3 ^ 2 = 4 * Z1 ^ 2 * D1 ^ 2 * (C1 ^ 2 * F1 - D1 ^ 2 * E1)) ∧
    jiProjDbl (c * S1) (c * C1) (c * D1) (c * Z1) = (c ^ 4 * S3, c ^ 4 * C3, c ^ 4 * D3, c ^ 4 * Z3) := by
  unfold jiProjDbl; dsimp only
  refine ⟨by ring, by ring, ?_⟩
  apply Prod.ext; · ring
  apply Prod.ext; · ring
  apply Prod.ext <;> ring

/-- Exact Affine Jacobi Intersections Doubling Equivalence of `jiProjDbl` over ANY `Field F`. -/
theorem projective_ji_kfree_dbl_affine {F : Type*} [Field F]
    (k S1 C1 D1 Z1 : F) (hZ : Z1 ≠ 0) (hZ3 : Z1 ^ 2 * C1 ^ 2 + S1 ^ 2 * D1 ^ 2 ≠ 0)
    (hE1 : S1 ^ 2 + C1 ^ 2 = Z1 ^ 2) (hF1 : k * S1 ^ 2 + D1 ^ 2 = Z1 ^ 2) :
    let (S3, C3, D3, Z3) := jiProjDbl S1 C1 D1 Z1
    let s1 := S1 / Z1; let c1 := C1 / Z1; let d1 := D1 / Z1
    S3 / Z3 = (2 * s1 * c1 * d1) / (1 - k * s1 ^ 4) ∧
    C3 / Z3 = (c1 ^ 2 - s1 ^ 2 * d1 ^ 2) / (1 - k * s1 ^ 4) ∧
    D3 / Z3 = (d1 ^ 2 - k * s1 ^ 2 * c1 ^ 2) / (1 - k * s1 ^ 4) := by
  unfold jiProjDbl; dsimp only
  have hden_eq : Z1 ^ 4 - k * S1 ^ 4 = Z1 ^ 2 * C1 ^ 2 + S1 ^ 2 * D1 ^ 2 := by
    have h1 : k * S1 ^ 2 = Z1 ^ 2 - D1 ^ 2 := by
      calc k * S1 ^ 2 = (k * S1 ^ 2 + D1 ^ 2) - D1 ^ 2 := by ring
        _ = Z1 ^ 2 - D1 ^ 2 := by rw [hF1]
    have h2 : C1 ^ 2 = Z1 ^ 2 - S1 ^ 2 := by
      calc C1 ^ 2 = (S1 ^ 2 + C1 ^ 2) - S1 ^ 2 := by ring
        _ = Z1 ^ 2 - S1 ^ 2 := by rw [hE1]
    calc Z1 ^ 4 - k * S1 ^ 4 = Z1 ^ 4 - (k * S1 ^ 2) * S1 ^ 2 := by ring
      _ = Z1 ^ 4 - (Z1 ^ 2 - D1 ^ 2) * S1 ^ 2 := by rw [h1]
      _ = Z1 ^ 2 * (Z1 ^ 2 - S1 ^ 2) + S1 ^ 2 * D1 ^ 2 := by ring
      _ = Z1 ^ 2 * C1 ^ 2 + S1 ^ 2 * D1 ^ 2 := by rw [← h2]
  have hd : 1 - k * (S1 / Z1) ^ 4 = (Z1 ^ 2 * C1 ^ 2 + S1 ^ 2 * D1 ^ 2) / Z1 ^ 4 := by
    rw [← hden_eq]; field_simp [hZ]
  have hDnum : Z1 ^ 2 * D1 ^ 2 - k * S1 ^ 2 * C1 ^ 2 = 2 * Z1 ^ 2 * D1 ^ 2 - (Z1 ^ 2 * C1 ^ 2 + S1 ^ 2 * D1 ^ 2) := by
    have h1 : k * S1 ^ 2 = Z1 ^ 2 - D1 ^ 2 := by
      calc k * S1 ^ 2 = (k * S1 ^ 2 + D1 ^ 2) - D1 ^ 2 := by ring
        _ = Z1 ^ 2 - D1 ^ 2 := by rw [hF1]
    have h2 : S1 ^ 2 + C1 ^ 2 = Z1 ^ 2 := hE1
    calc Z1 ^ 2 * D1 ^ 2 - k * S1 ^ 2 * C1 ^ 2 = Z1 ^ 2 * D1 ^ 2 - (k * S1 ^ 2) * C1 ^ 2 := by ring
      _ = Z1 ^ 2 * D1 ^ 2 - (Z1 ^ 2 - D1 ^ 2) * C1 ^ 2 := by rw [h1]
      _ = Z1 ^ 2 * D1 ^ 2 - Z1 ^ 2 * C1 ^ 2 + D1 ^ 2 * (S1 ^ 2 + C1 ^ 2) - S1 ^ 2 * D1 ^ 2 := by ring
      _ = Z1 ^ 2 * D1 ^ 2 - Z1 ^ 2 * C1 ^ 2 + D1 ^ 2 * Z1 ^ 2 - S1 ^ 2 * D1 ^ 2 := by rw [h2]
      _ = 2 * Z1 ^ 2 * D1 ^ 2 - (Z1 ^ 2 * C1 ^ 2 + S1 ^ 2 * D1 ^ 2) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hd]; field_simp [hZ, hZ3]
  · rw [hd]; field_simp [hZ, hZ3]
  · rw [hd, ← hDnum]; field_simp [hZ, hZ3]

end B51A_2

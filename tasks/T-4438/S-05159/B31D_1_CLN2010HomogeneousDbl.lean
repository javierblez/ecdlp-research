import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B31D_1

def clnDbl {R : Type*} [CommRing R] (b : R) (P : R × R × R) : R × R × R :=
  let (X, Y, Z) := P
  let E := 3 * b * Z ^ 2
  let F_ := Y ^ 2
  (2 * X * Y * (F_ - 3 * E), (F_ + 3 * E) ^ 2 - 12 * E ^ 2, 8 * Y * F_ * Z)

def clnTanLine {R : Type*} [CommRing R] (b : R) (P : R × R × R) (x y : R) : R :=
  let (X, Y, Z) := P
  3 * X ^ 2 * x - 2 * Y * Z * y + (3 * b * Z ^ 2 - Y ^ 2)

def j0Dbl {F : Type*} [Field F] (P : F × F) : F × F :=
  let lam := 3 * P.1 ^ 2 / (2 * P.2)
  let x3 := lam ^ 2 - 2 * P.1
  (x3, lam * (P.1 - x3) - P.2)

/-- Costello-Lange-Naehrig (2010) Homogeneous Projective `j = 0` Miller Doubling & Tangent Line
    Theorem over ANY `Field F` (`2 ≠ 0`). -/
theorem cln2010_homogeneous_j0_dbl_and_tangent {F : Type*} [Field F]
    (b l β X Y Z : F) (h2 : (2 : F) ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (hon : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) :
    let (X3, Y3, Z3) := clnDbl b (X, Y, Z)
    (Y3 ^ 2 * Z3 = X3 ^ 3 + b * Z3 ^ 3) ∧
    ((X3 / Z3, Y3 / Z3) = j0Dbl (X / Z, Y / Z)) ∧
    (clnTanLine b (X, Y, Z) (X / Z) (Y / Z) = 0 ∧
      clnTanLine b (X, Y, Z) (X3 / Z3) (-Y3 / Z3) = 0) ∧
    (clnDbl b (l * X, l * Y, l * Z) = (l ^ 4 * X3, l ^ 4 * Y3, l ^ 4 * Z3)) ∧
    (clnDbl b (β * X, Y, Z) = (β * X3, Y3, Z3)) := by
  dsimp only
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 * 2 * 2 := by ring
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hX3 : X ^ 3 = Y ^ 2 * Z - b * Z ^ 3 := by
    calc X ^ 3 = (X ^ 3 + b * Z ^ 3) - b * Z ^ 3 := by ring
      _ = Y ^ 2 * Z - b * Z ^ 3 := by rw [← hon]
  have hX4 : X ^ 4 = X * (Y ^ 2 * Z - b * Z ^ 3) := by
    calc X ^ 4 = X * X ^ 3 := by ring
      _ = X * (Y ^ 2 * Z - b * Z ^ 3) := by rw [hX3]
  have hX6 : X ^ 6 = (Y ^ 2 * Z - b * Z ^ 3) ^ 2 := by
    calc X ^ 6 = (X ^ 3) ^ 2 := by ring
      _ = (Y ^ 2 * Z - b * Z ^ 3) ^ 2 := by rw [hX3]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold clnDbl; dsimp only
    rw [← sub_eq_zero]
    have h0 : Y ^ 2 * Z - (X ^ 3 + b * Z ^ 3) = 0 := by rw [hon]; ring
    calc ((Y ^ 2 + 3 * (3 * b * Z ^ 2)) ^ 2 - 12 * (3 * b * Z ^ 2) ^ 2) ^ 2 * (8 * Y * Y ^ 2 * Z) -
          ((2 * X * Y * (Y ^ 2 - 3 * (3 * b * Z ^ 2))) ^ 3 + b * (8 * Y * Y ^ 2 * Z) ^ 3)
        = 8 * Y ^ 3 * (Y ^ 2 - 9 * b * Z ^ 2) ^ 3 * (Y ^ 2 * Z - (X ^ 3 + b * Z ^ 3)) := by ring
      _ = 8 * Y ^ 3 * (Y ^ 2 - 9 * b * Z ^ 2) ^ 3 * 0 := by rw [h0]
      _ = 0 := by ring
  · unfold clnDbl j0Dbl; dsimp only
    apply Prod.ext
    · field_simp [h2, h8, hY, hZ]
      ring_nf; simp only [hX4, hX3]; ring
    · field_simp [h2, h8, hY, hZ]
      ring_nf; simp only [hX6, hX4, hX3]; ring
  · unfold clnTanLine; dsimp only
    field_simp [hZ]
    rw [← sub_eq_zero]
    have h0 : X ^ 3 + b * Z ^ 3 - Y ^ 2 * Z = 0 := by rw [hon]; ring
    calc 3 * X ^ 3 - Z * 2 * Y ^ 2 + Z * (3 * Z ^ 2 * b - Y ^ 2) - Z * 0
        = 3 * (X ^ 3 + b * Z ^ 3 - Y ^ 2 * Z) := by ring
      _ = 3 * 0 := by rw [h0]
      _ = 0 := by ring
  · unfold clnTanLine clnDbl; dsimp only
    field_simp [h2, h8, hY, hZ]
    ring_nf; simp only [hX3]; ring
  · unfold clnDbl; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · unfold clnDbl; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

end B31D_1

import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B39A_2

def edDbl {R : Type*} [CommRing R] (X1 Y1 Z1 : R) : R × R × R :=
  let B := (X1 + Y1) ^ 2
  let C := X1 ^ 2
  let D := Y1 ^ 2
  let E := C + D
  let H := Z1 ^ 2
  let J := E - 2 * H
  ((B - E) * J, E * (C - D), E * J)

/-- Bernstein-Lange (ASIACRYPT 2007) `d`-Free Projective Edwards Doubling `dbl-2007-bl` Exact
    `CommRing` Syzygy Closure & Affine Equivalence Theorem. -/
theorem bl2007_proj_edwards_dbl_syzygy_and_closure {R : Type*} [CommRing R]
    (d X1 Y1 Z1 : R) :
    let (X3, Y3, Z3) := edDbl X1 Y1 Z1
    ((X3 ^ 2 + Y3 ^ 2) * Z3 ^ 2 - (Z3 ^ 4 + d * X3 ^ 2 * Y3 ^ 2) =
      4 * (X1 ^ 2 + Y1 ^ 2) ^ 2 * (X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2) ^ 2 * (X1 ^ 2 - Y1 ^ 2) ^ 2 *
        ((X1 ^ 2 + Y1 ^ 2) * Z1 ^ 2 - (Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2))) ∧
    ((X1 ^ 2 + Y1 ^ 2) * Z1 ^ 2 = Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2 →
     (X3 ^ 2 + Y3 ^ 2) * Z3 ^ 2 = Z3 ^ 4 + d * X3 ^ 2 * Y3 ^ 2) := by
  dsimp only
  have hsyz : let (X3, Y3, Z3) := edDbl X1 Y1 Z1
      (X3 ^ 2 + Y3 ^ 2) * Z3 ^ 2 - (Z3 ^ 4 + d * X3 ^ 2 * Y3 ^ 2) =
      4 * (X1 ^ 2 + Y1 ^ 2) ^ 2 * (X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2) ^ 2 * (X1 ^ 2 - Y1 ^ 2) ^ 2 *
        ((X1 ^ 2 + Y1 ^ 2) * Z1 ^ 2 - (Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2)) := by
    unfold edDbl; dsimp only; ring
  refine ⟨hsyz, ?_⟩
  intro hon
  unfold edDbl at hsyz ⊢; dsimp only at hsyz ⊢
  apply sub_eq_zero.mp
  rw [hsyz, hon, sub_self, mul_zero]

theorem bl2007_proj_edwards_dbl_affine_equiv {F : Type*} [Field F]
    (d X1 Y1 Z1 : F) (hZ1 : Z1 ≠ 0)
    (hon : (X1 / Z1) ^ 2 + (Y1 / Z1) ^ 2 = 1 + d * (X1 / Z1) ^ 2 * (Y1 / Z1) ^ 2)
    (hp : 1 + d * (X1 / Z1) ^ 2 * (Y1 / Z1) ^ 2 ≠ 0)
    (hm : 1 - d * (X1 / Z1) ^ 2 * (Y1 / Z1) ^ 2 ≠ 0) :
    let (X3, Y3, Z3) := edDbl X1 Y1 Z1
    Z3 ≠ 0 ∧
    (X3 / Z3, Y3 / Z3) =
      (2 * (X1 / Z1) * (Y1 / Z1) / (1 + d * (X1 / Z1) ^ 2 * (Y1 / Z1) ^ 2),
       ((Y1 / Z1) ^ 2 - (X1 / Z1) ^ 2) / (1 - d * (X1 / Z1) ^ 2 * (Y1 / Z1) ^ 2)) := by
  unfold edDbl; dsimp only
  have hE : X1 ^ 2 + Y1 ^ 2 = Z1 ^ 2 * (1 + d * (X1 / Z1) ^ 2 * (Y1 / Z1) ^ 2) := by
    rw [← hon]; field_simp [hZ1]
  have hJ : X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2 = -(Z1 ^ 2 * (1 - d * (X1 / Z1) ^ 2 * (Y1 / Z1) ^ 2)) := by
    rw [hE]; ring
  have hEne : X1 ^ 2 + Y1 ^ 2 ≠ 0 := by rw [hE]; exact mul_ne_zero (pow_ne_zero 2 hZ1) hp
  have hJne : X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2 ≠ 0 := by
    rw [hJ]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hZ1) hm)
  refine ⟨mul_ne_zero hEne hJne, ?_⟩
  apply Prod.ext
  · have hX3 : ((X1 + Y1) ^ 2 - (X1 ^ 2 + Y1 ^ 2)) * (X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2) /
        ((X1 ^ 2 + Y1 ^ 2) * (X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2)) = (2 * X1 * Y1) / (X1 ^ 2 + Y1 ^ 2) := by
      field_simp [hEne, hJne]; ring
    rw [hX3, div_eq_div_iff hEne hp, hE]; field_simp [hZ1]
  · have hY3 : (X1 ^ 2 + Y1 ^ 2) * (X1 ^ 2 - Y1 ^ 2) /
        ((X1 ^ 2 + Y1 ^ 2) * (X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2)) =
        (X1 ^ 2 - Y1 ^ 2) / (X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2) := by
      field_simp [hEne, hJne]
    rw [hY3, div_eq_div_iff hJne hm, hJ]; field_simp [hZ1]; ring

end B39A_2

import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B53E_1

def invEdMadd2007BL {R : Type*} [CommRing R] (a d X1 Y1 Z1 X2 Y2 : R) : R × R × R :=
  let B := d * Z1 ^ 2
  let C := X1 * X2
  let D := Y1 * Y2
  let Ev := C * D
  let U := X1 * Y2 + Y1 * X2
  let V := C - a * D
  ((Ev + B) * V, (Ev - B) * U, Z1 * U * V)

/-- Bernstein-Lange (2007) Projective Inverted Edwards Mixed Addition `madd-2007-bl` (`Z2 = 1`, `8M + 1S`):
    Exact `CommRing` Curve Closure (valid over EVERY `CommRing R`, zero inversions!) & Degree-3 Homogeneity. -/
theorem inverted_edwards_madd_2007_bl_closure {R : Type*} [CommRing R]
    (a d X1 Y1 Z1 X2 Y2 c : R)
    (h1 : (X1 ^ 2 + a * Y1 ^ 2) * Z1 ^ 2 = X1 ^ 2 * Y1 ^ 2 + d * Z1 ^ 4)
    (h2 : X2 ^ 2 + a * Y2 ^ 2 = X2 ^ 2 * Y2 ^ 2 + d) :
    let (X3, Y3, Z3) := invEdMadd2007BL a d X1 Y1 Z1 X2 Y2
    ((X3 ^ 2 + a * Y3 ^ 2) * Z3 ^ 2 = X3 ^ 2 * Y3 ^ 2 + d * Z3 ^ 4) ∧
    invEdMadd2007BL a d (c * X1) (c * Y1) (c * Z1) X2 Y2 = (c ^ 3 * X3, c ^ 3 * Y3, c ^ 3 * Z3) := by
  unfold invEdMadd2007BL; dsimp only
  constructor
  · set B := d * Z1 ^ 2
    set C := X1 * X2
    set D := Y1 * Y2
    set Ev := C * D
    set U := X1 * Y2 + Y1 * X2
    set V := C - a * D
    set S1 := (X1 ^ 2 + a * Y1 ^ 2) * Z1 ^ 2
    set S2 := X2 ^ 2 + a * Y2 ^ 2
    set T1 := X1 ^ 2 * Y1 ^ 2 + d * Z1 ^ 4
    set T2 := X2 ^ 2 * Y2 ^ 2 + d
    have hfactor : (((Ev + B) * V) ^ 2 + a * ((Ev - B) * U) ^ 2) * (Z1 * U * V) ^ 2 -
        (((Ev + B) * V) ^ 2 * ((Ev - B) * U) ^ 2 + d * (Z1 * U * V) ^ 4) =
        U ^ 2 * V ^ 2 * (Z1 ^ 2 * ((Ev + B) ^ 2 * V ^ 2 + a * (Ev - B) ^ 2 * U ^ 2) -
          (Ev + B) ^ 2 * (Ev - B) ^ 2 - d * Z1 ^ 4 * U ^ 2 * V ^ 2) := by
      ring
    have hinner1 : Z1 ^ 2 * ((Ev + B) ^ 2 * V ^ 2 + a * (Ev - B) ^ 2 * U ^ 2) -
        (Ev + B) ^ 2 * (Ev - B) ^ 2 - d * Z1 ^ 4 * U ^ 2 * V ^ 2 =
        (Ev ^ 2 + B ^ 2) * (S1 * S2 - (Ev ^ 2 + B ^ 2)) + 4 * Ev ^ 2 * B ^ 2 -
        d * (S1 ^ 2 * X2 ^ 2 * Y2 ^ 2 + Z1 ^ 4 * S2 ^ 2 * X1 ^ 2 * Y1 ^ 2) := by
      dsimp only [S1, S2, Ev, B, U, V, C, D]; ring
    have hinner2 : (Ev ^ 2 + B ^ 2) * (T1 * T2 - (Ev ^ 2 + B ^ 2)) + 4 * Ev ^ 2 * B ^ 2 -
        d * (T1 ^ 2 * X2 ^ 2 * Y2 ^ 2 + Z1 ^ 4 * T2 ^ 2 * X1 ^ 2 * Y1 ^ 2) = 0 := by
      dsimp only [T1, T2, Ev, B, C, D]; ring
    have hdiff0 : (((Ev + B) * V) ^ 2 + a * ((Ev - B) * U) ^ 2) * (Z1 * U * V) ^ 2 -
        (((Ev + B) * V) ^ 2 * ((Ev - B) * U) ^ 2 + d * (Z1 * U * V) ^ 4) = 0 := by
      rw [hfactor, hinner1, h1, h2, hinner2, mul_zero]
    exact sub_eq_zero.mp hdiff0
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring

/-- Exact Affine Inverted Edwards Addition Equivalence of `madd-2007-bl` over ANY `Field F`. -/
theorem inverted_edwards_madd_2007_bl_affine {F : Type*} [Field F]
    (a d X1 Y1 Z1 X2 Y2 : F) (hZ1 : Z1 ≠ 0)
    (hU : X1 * Y2 + Y1 * X2 ≠ 0) (hV : X1 * X2 - a * (Y1 * Y2) ≠ 0) :
    let (X3, Y3, Z3) := invEdMadd2007BL a d X1 Y1 Z1 X2 Y2
    let x1 := X1 / Z1; let y1 := Y1 / Z1
    X3 / Z3 = (x1 * X2 * y1 * Y2 + d) / (x1 * Y2 + y1 * X2) ∧
    Y3 / Z3 = (x1 * X2 * y1 * Y2 - d) / (x1 * X2 - a * y1 * Y2) := by
  unfold invEdMadd2007BL; dsimp only
  have hU' : X1 / Z1 * Y2 + Y1 / Z1 * X2 = (X1 * Y2 + Y1 * X2) / Z1 := by field_simp [hZ1]
  have hV' : X1 / Z1 * X2 - a * (Y1 / Z1) * Y2 = (X1 * X2 - a * (Y1 * Y2)) / Z1 := by field_simp [hZ1]
  constructor
  · rw [hU']
    have hrhs : (X1 / Z1 * X2 * (Y1 / Z1) * Y2 + d) / ((X1 * Y2 + Y1 * X2) / Z1) =
        ((X1 * X2) * (Y1 * Y2) + d * Z1 ^ 2) / (Z1 * (X1 * Y2 + Y1 * X2)) := by
      field_simp [hZ1, hU]
    rw [hrhs, div_eq_div_iff (mul_ne_zero (mul_ne_zero hZ1 hU) hV) (mul_ne_zero hZ1 hU)]; ring
  · rw [hV']
    have hrhs : (X1 / Z1 * X2 * (Y1 / Z1) * Y2 - d) / ((X1 * X2 - a * (Y1 * Y2)) / Z1) =
        ((X1 * X2) * (Y1 * Y2) - d * Z1 ^ 2) / (Z1 * (X1 * X2 - a * (Y1 * Y2))) := by
      field_simp [hZ1, hV]
    rw [hrhs, div_eq_div_iff (mul_ne_zero (mul_ne_zero hZ1 hU) hV) (mul_ne_zero hZ1 hV)]; ring

end B53E_1

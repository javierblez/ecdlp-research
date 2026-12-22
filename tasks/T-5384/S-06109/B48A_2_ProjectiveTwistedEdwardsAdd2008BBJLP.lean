import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B48A_2

def add2008BBJLP {R : Type*} [CommRing R] (a d X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let A := Z1 * Z2
  let B := A ^ 2
  let C := X1 * X2
  let D := Y1 * Y2
  let Ev := d * C * D
  let Fv := B - Ev
  let Gv := B + Ev
  (A * Fv * ((X1 + Y1) * (X2 + Y2) - C - D), A * Gv * (D - a * C), Fv * Gv)

/-- Projective Twisted Edwards Unified Addition `add-2008-bbjlp` (`10M + 1S + 1*a + 1*d`):
    Exact `CommRing` Curve Closure (valid over EVERY `CommRing R`, zero inversions!) & Bihomogeneity. -/
theorem projective_ted_add_2008_bbjlp_closure {R : Type*} [CommRing R]
    (a d X1 Y1 Z1 X2 Y2 Z2 c1 c2 : R)
    (h1 : a * X1 ^ 2 * Z1 ^ 2 + Y1 ^ 2 * Z1 ^ 2 = Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2)
    (h2 : a * X2 ^ 2 * Z2 ^ 2 + Y2 ^ 2 * Z2 ^ 2 = Z2 ^ 4 + d * X2 ^ 2 * Y2 ^ 2) :
    let (X3, Y3, Z3) := add2008BBJLP a d X1 Y1 Z1 X2 Y2 Z2
    (a * X3 ^ 2 * Z3 ^ 2 + Y3 ^ 2 * Z3 ^ 2 = Z3 ^ 4 + d * X3 ^ 2 * Y3 ^ 2) ∧
    add2008BBJLP a d (c1 * X1) (c1 * Y1) (c1 * Z1) (c2 * X2) (c2 * Y2) (c2 * Z2) =
      ((c1 * c2) ^ 4 * X3, (c1 * c2) ^ 4 * Y3, (c1 * c2) ^ 4 * Z3) := by
  unfold add2008BBJLP; dsimp only
  constructor
  · set A := Z1 * Z2
    set B := A ^ 2
    set C := X1 * X2
    set D := Y1 * Y2
    set Ev := d * C * D
    set Fv := B - Ev
    set Gv := B + Ev
    set U := (X1 + Y1) * (X2 + Y2) - C - D
    set V := D - a * C
    set S1 := a * X1 ^ 2 * Z1 ^ 2 + Y1 ^ 2 * Z1 ^ 2
    set S2 := a * X2 ^ 2 * Z2 ^ 2 + Y2 ^ 2 * Z2 ^ 2
    set T1 := Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2
    set T2 := Z2 ^ 4 + d * X2 ^ 2 * Y2 ^ 2
    have hfactor : a * (A * Fv * U) ^ 2 * (Fv * Gv) ^ 2 + (A * Gv * V) ^ 2 * (Fv * Gv) ^ 2 -
        ((Fv * Gv) ^ 4 + d * (A * Fv * U) ^ 2 * (A * Gv * V) ^ 2) =
        Fv ^ 2 * Gv ^ 2 * (B * (a * Fv ^ 2 * U ^ 2 + Gv ^ 2 * V ^ 2) - Fv ^ 2 * Gv ^ 2 - d * B ^ 2 * U ^ 2 * V ^ 2) := by
      dsimp only [B]; ring
    have hinner1 : B * (a * Fv ^ 2 * U ^ 2 + Gv ^ 2 * V ^ 2) - Fv ^ 2 * Gv ^ 2 - d * B ^ 2 * U ^ 2 * V ^ 2 =
        (B ^ 2 + Ev ^ 2) * (S1 * S2 - (B ^ 2 + Ev ^ 2)) + 4 * B ^ 2 * Ev ^ 2 -
        d * (Z2 ^ 4 * S1 ^ 2 * X2 ^ 2 * Y2 ^ 2 + Z1 ^ 4 * S2 ^ 2 * X1 ^ 2 * Y1 ^ 2) := by
      dsimp only [S1, S2, Fv, Gv, Ev, U, V, B, A, C, D]; ring
    have hinner2 : (B ^ 2 + Ev ^ 2) * (T1 * T2 - (B ^ 2 + Ev ^ 2)) + 4 * B ^ 2 * Ev ^ 2 -
        d * (Z2 ^ 4 * T1 ^ 2 * X2 ^ 2 * Y2 ^ 2 + Z1 ^ 4 * T2 ^ 2 * X1 ^ 2 * Y1 ^ 2) = 0 := by
      dsimp only [T1, T2, Ev, B, A, C, D]; ring
    have hdiff0 : a * (A * Fv * U) ^ 2 * (Fv * Gv) ^ 2 + (A * Gv * V) ^ 2 * (Fv * Gv) ^ 2 -
        ((Fv * Gv) ^ 4 + d * (A * Fv * U) ^ 2 * (A * Gv * V) ^ 2) = 0 := by
      rw [hfactor, hinner1, h1, h2, hinner2, mul_zero]
    exact sub_eq_zero.mp hdiff0
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring

/-- Exact Affine Unified Twisted Edwards Addition Equivalence of `add-2008-bbjlp` over ANY `Field F`. -/
theorem projective_ted_add_2008_bbjlp_affine {F : Type*} [Field F]
    (a d X1 Y1 Z1 X2 Y2 Z2 : F) (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0)
    (hF : (Z1 * Z2) ^ 2 - d * (X1 * X2) * (Y1 * Y2) ≠ 0)
    (hG : (Z1 * Z2) ^ 2 + d * (X1 * X2) * (Y1 * Y2) ≠ 0) :
    let (X3, Y3, Z3) := add2008BBJLP a d X1 Y1 Z1 X2 Y2 Z2
    let x1 := X1 / Z1; let y1 := Y1 / Z1; let x2 := X2 / Z2; let y2 := Y2 / Z2
    X3 / Z3 = (x1 * y2 + y1 * x2) / (1 + d * x1 * x2 * y1 * y2) ∧
    Y3 / Z3 = (y1 * y2 - a * x1 * x2) / (1 - d * x1 * x2 * y1 * y2) := by
  unfold add2008BBJLP; dsimp only
  have hd1 : 1 + d * (X1 / Z1) * (X2 / Z2) * (Y1 / Z1) * (Y2 / Z2) =
      ((Z1 * Z2) ^ 2 + d * (X1 * X2) * (Y1 * Y2)) / (Z1 * Z2) ^ 2 := by
    field_simp [hZ1, hZ2]
  have hd2 : 1 - d * (X1 / Z1) * (X2 / Z2) * (Y1 / Z1) * (Y2 / Z2) =
      ((Z1 * Z2) ^ 2 - d * (X1 * X2) * (Y1 * Y2)) / (Z1 * Z2) ^ 2 := by
    field_simp [hZ1, hZ2]
  constructor
  · have hrhs : (X1 / Z1 * (Y2 / Z2) + Y1 / Z1 * (X2 / Z2)) /
        (1 + d * (X1 / Z1) * (X2 / Z2) * (Y1 / Z1) * (Y2 / Z2)) =
        (Z1 * Z2 * (X1 * Y2 + Y1 * X2)) / ((Z1 * Z2) ^ 2 + d * (X1 * X2) * (Y1 * Y2)) := by
      rw [hd1]; field_simp [hZ1, hZ2, hG]
    rw [hrhs, div_eq_div_iff (mul_ne_zero hF hG) hG]; ring
  · have hrhs : (Y1 / Z1 * (Y2 / Z2) - a * (X1 / Z1) * (X2 / Z2)) /
        (1 - d * (X1 / Z1) * (X2 / Z2) * (Y1 / Z1) * (Y2 / Z2)) =
        (Z1 * Z2 * (Y1 * Y2 - a * X1 * X2)) / ((Z1 * Z2) ^ 2 - d * (X1 * X2) * (Y1 * Y2)) := by
      rw [hd2]; field_simp [hZ1, hZ2, hF]
    rw [hrhs, div_eq_div_iff (mul_ne_zero hF hG) hF]; ring

end B48A_2

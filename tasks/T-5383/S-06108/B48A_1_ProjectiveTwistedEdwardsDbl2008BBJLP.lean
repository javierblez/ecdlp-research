import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B48A_1

def dbl2008BBJLP {R : Type*} [CommRing R] (a X1 Y1 Z1 : R) : R × R × R :=
  let B := (X1 + Y1) ^ 2
  let C := X1 ^ 2
  let D := Y1 ^ 2
  let Ev := a * C
  let Fv := Ev + D
  let H := Z1 ^ 2
  let J := Fv - 2 * H
  ((B - C - D) * J, Fv * (Ev - D), Fv * J)

/-- Projective Twisted Edwards Dedicated `d`-Free Doubling `dbl-2008-bbjlp` (`3M + 4S + 1*a`):
    Exact `CommRing` Curve Syzygy `E3 = 4*Y3^2*J^2*E1` & Degree-4 Projective Homogeneity. -/
theorem projective_ted_dbl_2008_bbjlp_syzygy {R : Type*} [CommRing R]
    (a d X1 Y1 Z1 c : R) :
    let (X3, Y3, Z3) := dbl2008BBJLP a X1 Y1 Z1
    let J := a * X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2
    let E1 := a * X1 ^ 2 * Z1 ^ 2 + Y1 ^ 2 * Z1 ^ 2 - Z1 ^ 4 - d * X1 ^ 2 * Y1 ^ 2
    (a * X3 ^ 2 * Z3 ^ 2 + Y3 ^ 2 * Z3 ^ 2 - Z3 ^ 4 - d * X3 ^ 2 * Y3 ^ 2 = 4 * Y3 ^ 2 * J ^ 2 * E1) ∧
    dbl2008BBJLP a (c * X1) (c * Y1) (c * Z1) = (c ^ 4 * X3, c ^ 4 * Y3, c ^ 4 * Z3) := by
  unfold dbl2008BBJLP; dsimp only
  refine ⟨by ring, ?_⟩
  apply Prod.ext; · ring
  apply Prod.ext <;> ring

/-- Exact Affine Unified Twisted Edwards Doubling Equivalence of `dbl-2008-bbjlp` over ANY `Field F`. -/
theorem projective_ted_dbl_2008_bbjlp_affine {F : Type*} [Field F]
    (a d X1 Y1 Z1 : F) (hZ : Z1 ≠ 0)
    (hon : a * X1 ^ 2 * Z1 ^ 2 + Y1 ^ 2 * Z1 ^ 2 = Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2)
    (hF : a * X1 ^ 2 + Y1 ^ 2 ≠ 0) (hJ : a * X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2 ≠ 0) :
    let (X3, Y3, Z3) := dbl2008BBJLP a X1 Y1 Z1
    let x1 := X1 / Z1; let y1 := Y1 / Z1
    X3 / Z3 = (2 * x1 * y1) / (1 + d * x1 ^ 2 * y1 ^ 2) ∧
    Y3 / Z3 = (y1 ^ 2 - a * x1 ^ 2) / (1 - d * x1 ^ 2 * y1 ^ 2) := by
  unfold dbl2008BBJLP; dsimp only
  have h1 : Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2 ≠ 0 := by
    rw [← hon]
    have : a * X1 ^ 2 * Z1 ^ 2 + Y1 ^ 2 * Z1 ^ 2 = (a * X1 ^ 2 + Y1 ^ 2) * Z1 ^ 2 := by ring
    rw [this]; exact mul_ne_zero hF (pow_ne_zero 2 hZ)
  have h2 : Z1 ^ 4 - d * X1 ^ 2 * Y1 ^ 2 ≠ 0 := by
    have : Z1 ^ 4 - d * X1 ^ 2 * Y1 ^ 2 = -(a * X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2) * Z1 ^ 2 := by
      have hsub : Z1 ^ 4 - d * X1 ^ 2 * Y1 ^ 2 = 2 * Z1 ^ 4 - (Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2) := by ring
      rw [hsub, ← hon]; ring
    rw [this]; exact mul_ne_zero (neg_ne_zero.mpr hJ) (pow_ne_zero 2 hZ)
  have hd1 : 1 + d * (X1 / Z1) ^ 2 * (Y1 / Z1) ^ 2 = (Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2) / Z1 ^ 4 := by
    field_simp [hZ]
  have hd2 : 1 - d * (X1 / Z1) ^ 2 * (Y1 / Z1) ^ 2 = (Z1 ^ 4 - d * X1 ^ 2 * Y1 ^ 2) / Z1 ^ 4 := by
    field_simp [hZ]
  constructor
  · have hrhs : 2 * (X1 / Z1) * (Y1 / Z1) / (1 + d * (X1 / Z1) ^ 2 * (Y1 / Z1) ^ 2) =
        (2 * X1 * Y1 * Z1 ^ 2) / (Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2) := by
      rw [hd1]; field_simp [hZ, h1]
    rw [hrhs, div_eq_div_iff (mul_ne_zero hF hJ) h1]
    calc ((X1 + Y1) ^ 2 - X1 ^ 2 - Y1 ^ 2) * (a * X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2) * (Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2)
        = 2 * X1 * Y1 * (a * X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2) * (a * X1 ^ 2 * Z1 ^ 2 + Y1 ^ 2 * Z1 ^ 2) := by
            rw [← hon]; ring
      _ = 2 * X1 * Y1 * Z1 ^ 2 * ((a * X1 ^ 2 + Y1 ^ 2) * (a * X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2)) := by ring
  · have hrhs : ((Y1 / Z1) ^ 2 - a * (X1 / Z1) ^ 2) / (1 - d * (X1 / Z1) ^ 2 * (Y1 / Z1) ^ 2) =
        ((Y1 ^ 2 - a * X1 ^ 2) * Z1 ^ 2) / (Z1 ^ 4 - d * X1 ^ 2 * Y1 ^ 2) := by
      rw [hd2]; field_simp [hZ, h2]
    rw [hrhs, div_eq_div_iff (mul_ne_zero hF hJ) h2]
    calc (a * X1 ^ 2 + Y1 ^ 2) * (a * X1 ^ 2 - Y1 ^ 2) * (Z1 ^ 4 - d * X1 ^ 2 * Y1 ^ 2)
        = (a * X1 ^ 2 + Y1 ^ 2) * (a * X1 ^ 2 - Y1 ^ 2) * (2 * Z1 ^ 4 - (Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2)) := by ring
      _ = (a * X1 ^ 2 + Y1 ^ 2) * (a * X1 ^ 2 - Y1 ^ 2) * (2 * Z1 ^ 4 - (a * X1 ^ 2 * Z1 ^ 2 + Y1 ^ 2 * Z1 ^ 2)) := by
            rw [← hon]
      _ = (Y1 ^ 2 - a * X1 ^ 2) * Z1 ^ 2 * ((a * X1 ^ 2 + Y1 ^ 2) * (a * X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2)) := by ring

end B48A_1

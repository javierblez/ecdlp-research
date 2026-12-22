import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B53E_2

def tpl2007BL2 {R : Type*} [CommRing R] (X1 Y1 Z1 : R) : R × R × R :=
  let XX := X1 ^ 2
  let YY := Y1 ^ 2
  let ZZ := Z1 ^ 2
  let YYYY := YY ^ 2
  let M := 3 * (X1 - ZZ) * (X1 + ZZ)
  let MM := M ^ 2
  let Ev := 6 * ((X1 + YY) ^ 2 - XX - YYYY) - MM
  let EE := Ev ^ 2
  let T := 16 * YYYY
  let U := (M + Ev) ^ 2 - MM - EE - T
  (4 * (X1 * EE - 4 * YY * U), 8 * Y1 * (U * (T - U) - Ev * EE), (Z1 + Ev) ^ 2 - ZZ - EE)

/-- Bernstein-Lange (2007) Dedicated `a = -3` Jacobian Tripling `tpl-2007-bl-2` (`7M + 7S`):
    Exact `CommRing` Jacobian Syzygy `E3 = 64*E^6*E1` & Weighted Scaling `(c^18, c^27, c^9)`. -/
theorem jacobian_a_neg3_tpl_2007_bl2_syzygy {R : Type*} [CommRing R]
    (b X1 Y1 Z1 c : R) :
    let (X3, Y3, Z3) := tpl2007BL2 X1 Y1 Z1
    let M := 3 * (X1 - Z1 ^ 2) * (X1 + Z1 ^ 2)
    let Ev := 12 * X1 * Y1 ^ 2 - M ^ 2
    let E1 := Y1 ^ 2 - (X1 ^ 3 - 3 * X1 * Z1 ^ 4 + b * Z1 ^ 6)
    (Y3 ^ 2 - (X3 ^ 3 - 3 * X3 * Z3 ^ 4 + b * Z3 ^ 6) = 64 * Ev ^ 6 * E1) ∧
    tpl2007BL2 (c ^ 2 * X1) (c ^ 3 * Y1) (c * Z1) = (c ^ 18 * X3, c ^ 27 * Y3, c ^ 9 * Z3) := by
  unfold tpl2007BL2; dsimp only
  refine ⟨by ring, ?_⟩
  apply Prod.ext; · ring
  apply Prod.ext <;> ring

/-- Exact Affine `a = -3` Short-Weierstrass Tripling Equivalence of `tpl-2007-bl-2` over ANY `Field F`. -/
theorem jacobian_a_neg3_tpl_2007_bl2_affine {F : Type*} [Field F]
    (X1 Y1 Z1 : F) (h2 : (2 : F) ≠ 0) (hY : Y1 ≠ 0) (hZ : Z1 ≠ 0)
    (hE : 12 * X1 * Y1 ^ 2 - (3 * (X1 - Z1 ^ 2) * (X1 + Z1 ^ 2)) ^ 2 ≠ 0) :
    let (X3, Y3, Z3) := tpl2007BL2 X1 Y1 Z1
    let x1 := X1 / Z1 ^ 2; let y1 := Y1 / Z1 ^ 3
    let l2 := (3 * x1 ^ 2 - 3) / (2 * y1)
    let x2 := l2 ^ 2 - 2 * x1
    let y2 := l2 * (x1 - x2) - y1
    let l3 := (y2 - y1) / (x2 - x1)
    let x3 := l3 ^ 2 - x1 - x2
    let y3 := l3 * (x1 - x3) - y1
    X3 / Z3 ^ 2 = x3 ∧ Y3 / Z3 ^ 3 = y3 := by
  unfold tpl2007BL2; dsimp only
  set M := 3 * (X1 - Z1 ^ 2) * (X1 + Z1 ^ 2)
  set Ev := 12 * X1 * Y1 ^ 2 - M ^ 2
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 * 4 := by ring
    rw [this]; exact mul_ne_zero h2 h4
  have hdx : ((3 * (X1 / Z1 ^ 2) ^ 2 - 3) / (2 * (Y1 / Z1 ^ 3))) ^ 2 - 2 * (X1 / Z1 ^ 2) - X1 / Z1 ^ 2 =
      -Ev / (4 * Y1 ^ 2 * Z1 ^ 2) := by
    dsimp only [Ev, M]; field_simp [h2, h4, hY, hZ]; ring
  have hdy : ((3 * (X1 / Z1 ^ 2) ^ 2 - 3) / (2 * (Y1 / Z1 ^ 3))) *
        (X1 / Z1 ^ 2 - (((3 * (X1 / Z1 ^ 2) ^ 2 - 3) / (2 * (Y1 / Z1 ^ 3))) ^ 2 - 2 * (X1 / Z1 ^ 2))) -
        Y1 / Z1 ^ 3 - Y1 / Z1 ^ 3 =
      (M * Ev - 16 * Y1 ^ 4) / (8 * Y1 ^ 3 * Z1 ^ 3) := by
    dsimp only [Ev, M]; field_simp [h2, h4, h8, hY, hZ]; ring
  have hdx_ne : -Ev / (4 * Y1 ^ 2 * Z1 ^ 2) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hE) (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hY)) (pow_ne_zero 2 hZ))
  have hl3 : (((3 * (X1 / Z1 ^ 2) ^ 2 - 3) / (2 * (Y1 / Z1 ^ 3))) *
        (X1 / Z1 ^ 2 - (((3 * (X1 / Z1 ^ 2) ^ 2 - 3) / (2 * (Y1 / Z1 ^ 3))) ^ 2 - 2 * (X1 / Z1 ^ 2))) -
        Y1 / Z1 ^ 3 - Y1 / Z1 ^ 3) /
      (((3 * (X1 / Z1 ^ 2) ^ 2 - 3) / (2 * (Y1 / Z1 ^ 3))) ^ 2 - 2 * (X1 / Z1 ^ 2) - X1 / Z1 ^ 2) =
      (16 * Y1 ^ 4 - M * Ev) / (2 * Y1 * Z1 * Ev) := by
    rw [hdy, hdx]; field_simp [h2, h4, h8, hY, hZ, hE]; ring
  have hZ3eq : (Z1 + (6 * ((X1 + Y1 ^ 2) ^ 2 - X1 ^ 2 - (Y1 ^ 2) ^ 2) - M ^ 2)) ^ 2 - Z1 ^ 2 -
      (6 * ((X1 + Y1 ^ 2) ^ 2 - X1 ^ 2 - (Y1 ^ 2) ^ 2) - M ^ 2) ^ 2 = 2 * Z1 * Ev := by
    dsimp only [Ev, M]; ring
  have hX3eq : 4 * (X1 * (6 * ((X1 + Y1 ^ 2) ^ 2 - X1 ^ 2 - (Y1 ^ 2) ^ 2) - M ^ 2) ^ 2 -
      4 * Y1 ^ 2 * ((M + (6 * ((X1 + Y1 ^ 2) ^ 2 - X1 ^ 2 - (Y1 ^ 2) ^ 2) - M ^ 2)) ^ 2 - M ^ 2 -
        (6 * ((X1 + Y1 ^ 2) ^ 2 - X1 ^ 2 - (Y1 ^ 2) ^ 2) - M ^ 2) ^ 2 - 16 * (Y1 ^ 2) ^ 2)) =
      4 * (X1 * Ev ^ 2 - 4 * Y1 ^ 2 * (2 * M * Ev - 16 * Y1 ^ 4)) := by
    dsimp only [Ev, M]; ring
  have hY3eq : 8 * Y1 * (((M + (6 * ((X1 + Y1 ^ 2) ^ 2 - X1 ^ 2 - (Y1 ^ 2) ^ 2) - M ^ 2)) ^ 2 - M ^ 2 -
        (6 * ((X1 + Y1 ^ 2) ^ 2 - X1 ^ 2 - (Y1 ^ 2) ^ 2) - M ^ 2) ^ 2 - 16 * (Y1 ^ 2) ^ 2) *
      (16 * (Y1 ^ 2) ^ 2 - ((M + (6 * ((X1 + Y1 ^ 2) ^ 2 - X1 ^ 2 - (Y1 ^ 2) ^ 2) - M ^ 2)) ^ 2 - M ^ 2 -
        (6 * ((X1 + Y1 ^ 2) ^ 2 - X1 ^ 2 - (Y1 ^ 2) ^ 2) - M ^ 2) ^ 2 - 16 * (Y1 ^ 2) ^ 2)) -
      (6 * ((X1 + Y1 ^ 2) ^ 2 - X1 ^ 2 - (Y1 ^ 2) ^ 2) - M ^ 2) *
        (6 * ((X1 + Y1 ^ 2) ^ 2 - X1 ^ 2 - (Y1 ^ 2) ^ 2) - M ^ 2) ^ 2) =
      8 * Y1 * ((2 * M * Ev - 16 * Y1 ^ 4) * (32 * Y1 ^ 4 - 2 * M * Ev) - Ev ^ 3) := by
    dsimp only [Ev, M]; ring
  constructor
  · rw [hl3, hZ3eq, hX3eq]
    have hx2 : ((3 * (X1 / Z1 ^ 2) ^ 2 - 3) / (2 * (Y1 / Z1 ^ 3))) ^ 2 - 2 * (X1 / Z1 ^ 2) =
        (M ^ 2 - 8 * X1 * Y1 ^ 2) / (4 * Y1 ^ 2 * Z1 ^ 2) := by
      dsimp only [M]; field_simp [h2, h4, hY, hZ]; ring
    rw [hx2]; field_simp [h2, h4, h8, hY, hZ, hE]; dsimp only [Ev, M]; ring
  · rw [hl3, hZ3eq, hY3eq]
    have hx2 : ((3 * (X1 / Z1 ^ 2) ^ 2 - 3) / (2 * (Y1 / Z1 ^ 3))) ^ 2 - 2 * (X1 / Z1 ^ 2) =
        (M ^ 2 - 8 * X1 * Y1 ^ 2) / (4 * Y1 ^ 2 * Z1 ^ 2) := by
      dsimp only [M]; field_simp [h2, h4, hY, hZ]; ring
    rw [hx2]; field_simp [h2, h4, h8, hY, hZ, hE]; dsimp only [Ev, M]; ring

end B53E_2

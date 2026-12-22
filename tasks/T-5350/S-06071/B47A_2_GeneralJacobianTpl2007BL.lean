import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B47A_2

def tpl2007BL {R : Type*} [CommRing R] (a X1 Y1 Z1 : R) : R × R × R :=
  let XX := X1 ^ 2
  let YY := Y1 ^ 2
  let YYYY := YY ^ 2
  let ZZ := Z1 ^ 2
  let M := 3 * XX + a * ZZ ^ 2
  let MM := M ^ 2
  let Ev := 6 * ((X1 + YY) ^ 2 - XX - YYYY) - MM
  let EE := Ev ^ 2
  let T := 16 * YYYY
  let U := (M + Ev) ^ 2 - MM - EE - T
  (4 * (X1 * EE - 4 * YY * U), 8 * Y1 * (U * (T - U) - Ev * EE), (Z1 + Ev) ^ 2 - ZZ - EE)

/-- Bernstein-Lange (2007) General `(a, b)` Jacobian Tripling `tpl-2007-bl` (`5M + 10S + 1*a`):
    Exact `CommRing` Curve Syzygy `E3 = 64*E^6*E1` & Jacobian Scaling Homogeneity. -/
theorem general_jacobian_tpl_2007bl_syzygy {R : Type*} [CommRing R]
    (a b X1 Y1 Z1 c : R) :
    let (X3, Y3, Z3) := tpl2007BL a X1 Y1 Z1
    let M := 3 * X1 ^ 2 + a * Z1 ^ 4
    let Ev := 12 * X1 * Y1 ^ 2 - M ^ 2
    let E1 := Y1 ^ 2 - (X1 ^ 3 + a * X1 * Z1 ^ 4 + b * Z1 ^ 6)
    (Y3 ^ 2 - (X3 ^ 3 + a * X3 * Z3 ^ 4 + b * Z3 ^ 6) = 64 * Ev ^ 6 * E1) ∧
    tpl2007BL a (c ^ 2 * X1) (c ^ 3 * Y1) (c * Z1) = (c ^ 18 * X3, c ^ 27 * Y3, c ^ 9 * Z3) := by
  unfold tpl2007BL; dsimp only
  refine ⟨by ring, ?_⟩
  apply Prod.ext; · ring
  apply Prod.ext <;> ring

/-- Exact Affine Tripling Equivalence of `tpl-2007-bl` (`P + [2]P`) over ANY `Field F`. -/
theorem general_jacobian_tpl_2007bl_affine {F : Type*} [Field F]
    (a X1 Y1 Z1 : F) (h2 : (2 : F) ≠ 0) (hY : Y1 ≠ 0) (hZ : Z1 ≠ 0)
    (hE : 12 * X1 * Y1 ^ 2 - (3 * X1 ^ 2 + a * Z1 ^ 4) ^ 2 ≠ 0) :
    let (X3, Y3, Z3) := tpl2007BL a X1 Y1 Z1
    let x1 := X1 / Z1 ^ 2; let y1 := Y1 / Z1 ^ 3
    let s2 := (3 * x1 ^ 2 + a) / (2 * y1)
    let x2 := s2 ^ 2 - 2 * x1; let y2 := s2 * (x1 - x2) - y1
    let s3 := (y2 - y1) / (x2 - x1)
    let x3 := s3 ^ 2 - x1 - x2; let y3 := s3 * (x1 - x3) - y1
    X3 / Z3 ^ 2 = x3 ∧ Y3 / Z3 ^ 3 = y3 := by
  unfold tpl2007BL; dsimp only
  set M := 3 * X1 ^ 2 + a * (Z1 ^ 2) ^ 2
  set Ev := 12 * X1 * Y1 ^ 2 - M ^ 2
  have hM : M = 3 * X1 ^ 2 + a * Z1 ^ 4 := by dsimp only [M]; ring
  have hZ3 : (Z1 + (6 * ((X1 + Y1 ^ 2) ^ 2 - X1 ^ 2 - (Y1 ^ 2) ^ 2) - M ^ 2)) ^ 2 -
      Z1 ^ 2 - (6 * ((X1 + Y1 ^ 2) ^ 2 - X1 ^ 2 - (Y1 ^ 2) ^ 2) - M ^ 2) ^ 2 = 2 * Z1 * Ev := by
    dsimp only [Ev, M]; ring
  have hE' : Ev ≠ 0 := by rwa [show Ev = 12 * X1 * Y1 ^ 2 - (3 * X1 ^ 2 + a * Z1 ^ 4) ^ 2 by dsimp only [Ev]; rw [hM]]
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
  have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2
  have hdx : ((3 * (X1 / Z1 ^ 2) ^ 2 + a) / (2 * (Y1 / Z1 ^ 3))) ^ 2 - 2 * (X1 / Z1 ^ 2) - X1 / Z1 ^ 2 =
      -Ev / (4 * Y1 ^ 2 * Z1 ^ 2) := by
    dsimp only [Ev, M]; field_simp [h2, h4, hY, hZ]; ring
  have hdy : (3 * (X1 / Z1 ^ 2) ^ 2 + a) / (2 * (Y1 / Z1 ^ 3)) *
        (X1 / Z1 ^ 2 - (((3 * (X1 / Z1 ^ 2) ^ 2 + a) / (2 * (Y1 / Z1 ^ 3))) ^ 2 - 2 * (X1 / Z1 ^ 2))) -
        Y1 / Z1 ^ 3 - Y1 / Z1 ^ 3 =
      (M * Ev - 16 * Y1 ^ 4) / (8 * Y1 ^ 3 * Z1 ^ 3) := by
    dsimp only [Ev, M]; field_simp [h2, h4, h8, hY, hZ]; ring
  have hs3 : ((3 * (X1 / Z1 ^ 2) ^ 2 + a) / (2 * (Y1 / Z1 ^ 3)) *
        (X1 / Z1 ^ 2 - (((3 * (X1 / Z1 ^ 2) ^ 2 + a) / (2 * (Y1 / Z1 ^ 3))) ^ 2 - 2 * (X1 / Z1 ^ 2))) -
        Y1 / Z1 ^ 3 - Y1 / Z1 ^ 3) /
      (((3 * (X1 / Z1 ^ 2) ^ 2 + a) / (2 * (Y1 / Z1 ^ 3))) ^ 2 - 2 * (X1 / Z1 ^ 2) - X1 / Z1 ^ 2) =
      (16 * Y1 ^ 4 - M * Ev) / (2 * Y1 * Z1 * Ev) := by
    rw [hdy, hdx]; field_simp [h2, h4, h8, hY, hZ, hE']; ring
  have hx2 : ((3 * (X1 / Z1 ^ 2) ^ 2 + a) / (2 * (Y1 / Z1 ^ 3))) ^ 2 - 2 * (X1 / Z1 ^ 2) =
      (M ^ 2 - 8 * X1 * Y1 ^ 2) / (4 * Y1 ^ 2 * Z1 ^ 2) := by
    dsimp only [M]; field_simp [h2, h4, hY, hZ]; ring
  constructor
  · rw [hZ3, hs3, hx2]
    field_simp [h2, h4, hY, hZ, hE']; dsimp only [Ev, M]; ring
  · rw [hZ3, hs3, hx2]
    field_simp [h2, h4, h8, hY, hZ, hE']; dsimp only [Ev, M]; ring

end B47A_2

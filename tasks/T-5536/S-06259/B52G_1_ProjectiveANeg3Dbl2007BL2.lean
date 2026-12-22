import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B52G_1

def dbl2007BL2 {R : Type*} [CommRing R] (X1 Y1 Z1 : R) : R × R × R :=
  let w := 3 * (X1 - Z1) * (X1 + Z1)
  let s := 2 * Y1 * Z1
  let ss := s ^ 2
  let sss := s * ss
  let Rv := Y1 * s
  let RR := Rv ^ 2
  let B := (X1 + Rv) ^ 2 - X1 ^ 2 - RR
  let h := w ^ 2 - 2 * B
  (h * s, w * (B - h) - 2 * RR, sss)

/-- Bernstein-Lange (2007) Dedicated `a = -3` Homogeneous Projective Doubling `dbl-2007-bl-2` (`3M + 5S`):
    Exact `CommRing` Curve Syzygy `E3 = 512*Y1^9*Z1^6*E1` & Degree-6 Projective Homogeneity. -/
theorem projective_a_neg3_dbl_2007_bl2_syzygy {R : Type*} [CommRing R]
    (b X1 Y1 Z1 c : R) :
    let (X3, Y3, Z3) := dbl2007BL2 X1 Y1 Z1
    let E1 := Y1 ^ 2 * Z1 - (X1 ^ 3 - 3 * X1 * Z1 ^ 2 + b * Z1 ^ 3)
    (Y3 ^ 2 * Z3 - (X3 ^ 3 - 3 * X3 * Z3 ^ 2 + b * Z3 ^ 3) = 512 * Y1 ^ 9 * Z1 ^ 6 * E1) ∧
    dbl2007BL2 (c * X1) (c * Y1) (c * Z1) = (c ^ 6 * X3, c ^ 6 * Y3, c ^ 6 * Z3) := by
  unfold dbl2007BL2; dsimp only
  refine ⟨by ring, ?_⟩
  apply Prod.ext; · ring
  apply Prod.ext <;> ring

/-- Exact Affine `a = -3` Short-Weierstrass Doubling Equivalence of `dbl-2007-bl-2` over ANY `Field F`. -/
theorem projective_a_neg3_dbl_2007_bl2_affine {F : Type*} [Field F]
    (X1 Y1 Z1 : F) (h2 : (2 : F) ≠ 0) (hY : Y1 ≠ 0) (hZ : Z1 ≠ 0) :
    let (X3, Y3, Z3) := dbl2007BL2 X1 Y1 Z1
    let x1 := X1 / Z1; let y1 := Y1 / Z1
    let lam := (3 * x1 ^ 2 - 3) / (2 * y1)
    let x3 := lam ^ 2 - 2 * x1
    let y3 := lam * (x1 - x3) - y1
    X3 / Z3 = x3 ∧ Y3 / Z3 = y3 := by
  unfold dbl2007BL2; dsimp only
  constructor
  · field_simp [h2, hY, hZ]; ring
  · field_simp [h2, hY, hZ]; ring

end B52G_1

import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B44A_2

def projDbl2007BL {R : Type*} [CommRing R] (a X1 Y1 Z1 : R) : R × R × R :=
  let XX := X1 ^ 2
  let ZZ := Z1 ^ 2
  let w := a * ZZ + 3 * XX
  let s := 2 * Y1 * Z1
  let ss := s ^ 2
  let sss := s * ss
  let Rv := Y1 * s
  let RR := Rv ^ 2
  let B := (X1 + Rv) ^ 2 - XX - RR
  let h := w ^ 2 - 2 * B
  (h * s, w * (B - h) - 2 * RR, sss)

/-- Bernstein-Lange (2007) General `(a, b)` Homogeneous Projective Doubling `dbl-2007-bl`
    (`5M + 6S + 1*a`): Exact `CommRing` Curve Syzygy `E3 = 512*Y1^9*Z1^6*E1` & `c^6`-Homogeneity. -/
theorem homogeneous_projective_dbl_2007bl_syzygy {R : Type*} [CommRing R]
    (a b X1 Y1 Z1 c : R) :
    let (X3, Y3, Z3) := projDbl2007BL a X1 Y1 Z1
    let E1 := Y1 ^ 2 * Z1 - (X1 ^ 3 + a * X1 * Z1 ^ 2 + b * Z1 ^ 3)
    (Y3 ^ 2 * Z3 - (X3 ^ 3 + a * X3 * Z3 ^ 2 + b * Z3 ^ 3) = 512 * Y1 ^ 9 * Z1 ^ 6 * E1) ∧
    projDbl2007BL a (c * X1) (c * Y1) (c * Z1) = (c ^ 6 * X3, c ^ 6 * Y3, c ^ 6 * Z3) := by
  unfold projDbl2007BL; dsimp only
  refine ⟨by ring, ?_⟩
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

/-- Exact Affine Tangent-Doubling Equivalence of Homogeneous Projective `dbl-2007-bl`. -/
theorem homogeneous_projective_dbl_2007bl_affine {F : Type*} [Field F]
    (a X1 Y1 Z1 : F) (h2 : (2 : F) ≠ 0) (hY : Y1 ≠ 0) (hZ : Z1 ≠ 0) :
    let (X3, Y3, Z3) := projDbl2007BL a X1 Y1 Z1
    let x1 := X1 / Z1
    let y1 := Y1 / Z1
    let lam := (3 * x1 ^ 2 + a) / (2 * y1)
    let x3 := lam ^ 2 - 2 * x1
    let y3 := lam * (x1 - x3) - y1
    X3 / Z3 = x3 ∧ Y3 / Z3 = y3 := by
  unfold projDbl2007BL; dsimp only
  constructor
  · field_simp [h2, hY, hZ]; ring
  · field_simp [h2, hY, hZ]; ring

end B44A_2

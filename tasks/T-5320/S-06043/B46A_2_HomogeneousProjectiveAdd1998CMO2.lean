import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B46A_2

def projAdd1998CMO2 {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let Y1Z2 := Y1 * Z2
  let X1Z2 := X1 * Z2
  let Z1Z2 := Z1 * Z2
  let u := Y2 * Z1 - Y1Z2
  let uu := u ^ 2
  let v := X2 * Z1 - X1Z2
  let vv := v ^ 2
  let vvv := v * vv
  let Rv := vv * X1Z2
  let A := uu * Z1Z2 - vvv - 2 * Rv
  (v * A, u * (Rv - A) - vvv * Y1Z2, vvv * Z1Z2)

/-- Cohen-Miyaji-Ono (ASIACRYPT 1998) General `(a, b)` Full Homogeneous Projective Addition
    `add-1998-cmo-2` (`12M + 2S`): Exact `CommRing` Curve Syzygy & `c1^4*c2^4`-Homogeneity. -/
theorem homogeneous_projective_add_1998cmo2_syzygy {R : Type*} [CommRing R]
    (a b X1 Y1 Z1 X2 Y2 Z2 c1 c2 : R) :
    let (X3, Y3, Z3) := projAdd1998CMO2 X1 Y1 Z1 X2 Y2 Z2
    let u := Y2 * Z1 - Y1 * Z2
    let v := X2 * Z1 - X1 * Z2
    let A := u ^ 2 * (Z1 * Z2) - v ^ 3 - 2 * v ^ 2 * (X1 * Z2)
    let E1 := Y1 ^ 2 * Z1 - (X1 ^ 3 + a * X1 * Z1 ^ 2 + b * Z1 ^ 3)
    let E2 := Y2 ^ 2 * Z2 - (X2 ^ 3 + a * X2 * Z2 ^ 2 + b * Z2 ^ 3)
    (Y3 ^ 2 * Z3 - (X3 ^ 3 + a * X3 * Z3 ^ 2 + b * Z3 ^ 3) =
      v ^ 6 * (Z2 ^ 3 * (X2 * Z1 * v ^ 2 - A) * E1 + Z1 ^ 3 * (A - X1 * Z2 * v ^ 2) * E2)) ∧
    projAdd1998CMO2 (c1 * X1) (c1 * Y1) (c1 * Z1) (c2 * X2) (c2 * Y2) (c2 * Z2) =
      (c1 ^ 4 * c2 ^ 4 * X3, c1 ^ 4 * c2 ^ 4 * Y3, c1 ^ 4 * c2 ^ 4 * Z3) := by
  unfold projAdd1998CMO2; dsimp only
  refine ⟨by ring, ?_⟩
  apply Prod.ext; · ring
  apply Prod.ext <;> ring

/-- Exact Affine Chord-Addition Equivalence of `add-1998-cmo-2` over ANY `Field F`. -/
theorem homogeneous_projective_add_1998cmo2_affine {F : Type*} [Field F]
    (X1 Y1 Z1 X2 Y2 Z2 : F) (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) (hne : X2 * Z1 ≠ X1 * Z2) :
    let (X3, Y3, Z3) := projAdd1998CMO2 X1 Y1 Z1 X2 Y2 Z2
    let x1 := X1 / Z1; let y1 := Y1 / Z1
    let x2 := X2 / Z2; let y2 := Y2 / Z2
    let s := (y2 - y1) / (x2 - x1)
    let x3 := s ^ 2 - x1 - x2
    let y3 := s * (x1 - x3) - y1
    X3 / Z3 = x3 ∧ Y3 / Z3 = y3 := by
  unfold projAdd1998CMO2; dsimp only
  set v := X2 * Z1 - X1 * Z2
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have hdx : X2 / Z2 - X1 / Z1 = v / (Z1 * Z2) := by dsimp only [v]; field_simp [hZ1, hZ2]
  constructor
  · rw [hdx]; field_simp [hZ1, hZ2, hv]; dsimp only [v]; ring
  · rw [hdx]; field_simp [hZ1, hZ2, hv]; dsimp only [v]; ring

end B46A_2

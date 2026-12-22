import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace B45A_2

def projMAdd1998CMO {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 : R) : R × R × R :=
  let u := Y2 * Z1 - Y1
  let uu := u ^ 2
  let v := X2 * Z1 - X1
  let vv := v ^ 2
  let vvv := v * vv
  let Rv := vv * X1
  let A := uu * Z1 - vvv - 2 * Rv
  (v * A, u * (Rv - A) - vvv * Y1, vvv * Z1)

/-- Cohen-Miyaji-Ono (ASIACRYPT 1998) General `(a, b)` Homogeneous Projective Mixed Addition
    `madd-1998-cmo` (`Z2 = 1`, `9M + 2S`): Exact `CommRing` Curve Syzygy & `c^4`-Homogeneity. -/
theorem homogeneous_projective_madd_1998cmo_syzygy {R : Type*} [CommRing R]
    (a b X1 Y1 Z1 X2 Y2 c : R) :
    let (X3, Y3, Z3) := projMAdd1998CMO X1 Y1 Z1 X2 Y2
    let u := Y2 * Z1 - Y1
    let v := X2 * Z1 - X1
    let A := u ^ 2 * Z1 - v ^ 3 - 2 * v ^ 2 * X1
    let E1 := Y1 ^ 2 * Z1 - (X1 ^ 3 + a * X1 * Z1 ^ 2 + b * Z1 ^ 3)
    let E2 := Y2 ^ 2 - (X2 ^ 3 + a * X2 + b)
    (Y3 ^ 2 * Z3 - (X3 ^ 3 + a * X3 * Z3 ^ 2 + b * Z3 ^ 3) =
      v ^ 6 * ((X2 * Z1 * v ^ 2 - A) * E1 + Z1 ^ 3 * (A - X1 * v ^ 2) * E2)) ∧
    projMAdd1998CMO (c * X1) (c * Y1) (c * Z1) X2 Y2 = (c ^ 4 * X3, c ^ 4 * Y3, c ^ 4 * Z3) := by
  unfold projMAdd1998CMO; dsimp only
  refine ⟨by ring, ?_⟩
  apply Prod.ext; · ring
  apply Prod.ext <;> ring

/-- Exact Affine Chord-Addition Equivalence of `madd-1998-cmo` over ANY `Field F`. -/
theorem homogeneous_projective_madd_1998cmo_affine {F : Type*} [Field F]
    (X1 Y1 Z1 X2 Y2 : F) (hZ : Z1 ≠ 0) (hne : X2 * Z1 ≠ X1) :
    let (X3, Y3, Z3) := projMAdd1998CMO X1 Y1 Z1 X2 Y2
    let x1 := X1 / Z1
    let y1 := Y1 / Z1
    let s := (Y2 - y1) / (X2 - x1)
    let x3 := s ^ 2 - x1 - X2
    let y3 := s * (x1 - x3) - y1
    X3 / Z3 = x3 ∧ Y3 / Z3 = y3 := by
  unfold projMAdd1998CMO; dsimp only
  set v := X2 * Z1 - X1
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have hdx : X2 - X1 / Z1 = v / Z1 := by dsimp only [v]; field_simp [hZ]
  constructor
  · rw [hdx]; field_simp [hZ, hv]; dsimp only [v]; ring
  · rw [hdx]; field_simp [hZ, hv]; dsimp only [v]; ring

end B45A_2

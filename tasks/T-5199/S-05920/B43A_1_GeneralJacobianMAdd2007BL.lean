import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B43A_1

def madd2007BL {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 : R) : R × R × R :=
  let Z1Z1 := Z1 ^ 2
  let U2 := X2 * Z1Z1
  let S2 := Y2 * Z1 * Z1Z1
  let H := U2 - X1
  let HH := H ^ 2
  let I := 4 * HH
  let J := H * I
  let r := 2 * (S2 - Y1)
  let V := X1 * I
  let X3 := r ^ 2 - J - 2 * V
  let Y3 := r * (V - X3) - 2 * Y1 * J
  let Z3 := (Z1 + H) ^ 2 - Z1Z1 - HH
  (X3, Y3, Z3)

/-- Bernstein-Lange (2007) General `(a, b)` Jacobian Mixed Addition `madd-2007-bl` (`Z2 = 1`, `7M + 4S`):
    Exact `CommRing` Curve-Preservation Syzygy & `P1`-Scaling Homogeneity Theorem. -/
theorem general_jacobian_madd_2007bl_syzygy {R : Type*} [CommRing R]
    (a b X1 Y1 Z1 X2 Y2 c : R) :
    let (X3, Y3, Z3) := madd2007BL X1 Y1 Z1 X2 Y2
    let U2 := X2 * Z1 ^ 2
    let H := U2 - X1
    let E1 := Y1 ^ 2 - (X1 ^ 3 + a * X1 * Z1 ^ 4 + b * Z1 ^ 6)
    let E2 := Y2 ^ 2 - (X2 ^ 3 + a * X2 + b)
    (Y3 ^ 2 - (X3 ^ 3 + a * X3 * Z3 ^ 4 + b * Z3 ^ 6) =
      16 * H ^ 3 * ((4 * H ^ 2 * U2 - X3) * E1 + Z1 ^ 6 * (X3 - 4 * H ^ 2 * X1) * E2)) ∧
    madd2007BL (c ^ 2 * X1) (c ^ 3 * Y1) (c * Z1) X2 Y2 = (c ^ 6 * X3, c ^ 9 * Y3, c ^ 3 * Z3) := by
  unfold madd2007BL; dsimp only
  refine ⟨by ring, ?_⟩
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

/-- Exact Equivalence of `madd-2007-bl` with Affine Chord Addition over ANY `Field F`. -/
theorem general_jacobian_madd_2007bl_affine {F : Type*} [Field F]
    (X1 Y1 Z1 X2 Y2 : F) (h2 : (2 : F) ≠ 0) (hZ : Z1 ≠ 0) (hne : X2 * Z1 ^ 2 ≠ X1) :
    let (X3, Y3, Z3) := madd2007BL X1 Y1 Z1 X2 Y2
    let x1 := X1 / Z1 ^ 2
    let y1 := Y1 / Z1 ^ 3
    let s := (Y2 - y1) / (X2 - x1)
    let x3 := s ^ 2 - x1 - X2
    let y3 := s * (x1 - x3) - y1
    Z3 = 2 * Z1 * (X2 * Z1 ^ 2 - X1) ∧ X3 / Z3 ^ 2 = x3 ∧ Y3 / Z3 ^ 3 = y3 := by
  unfold madd2007BL; dsimp only
  set H := X2 * Z1 ^ 2 - X1
  have hH : H ≠ 0 := sub_ne_zero.mpr hne
  have hZ3 : (Z1 + H) ^ 2 - Z1 ^ 2 - H ^ 2 = 2 * Z1 * H := by ring
  have hdx : X2 - X1 / Z1 ^ 2 = H / Z1 ^ 2 := by dsimp only [H]; field_simp [hZ]
  refine ⟨hZ3, ?_, ?_⟩
  · rw [hZ3, hdx]; field_simp [h2, hZ, hH]; dsimp only [H]; ring
  · rw [hZ3, hdx]; field_simp [h2, hZ, hH]; dsimp only [H]; ring

end B43A_1

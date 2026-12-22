import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B41A_2

def mmadd2007BL {R : Type*} [CommRing R] (X1 Y1 X2 Y2 : R) : R × R × R :=
  let H := X2 - X1
  let HH := H ^ 2
  let I := 4 * HH
  let J := H * I
  let r := 2 * (Y2 - Y1)
  let V := X1 * I
  let X3 := r ^ 2 - J - 2 * V
  let Y3 := r * (V - X3) - 2 * Y1 * J
  let Z3 := 2 * H
  (X3, Y3, Z3)

/-- Bernstein-Lange (2007) Affine-to-Jacobian Addition `mmadd-2007-bl` (`Z1 = Z2 = 1`, `4M + 2S`):
    Exact `CommRing` Curve-Preservation Syzygy & Projective Commutativity Theorem. -/
theorem general_mmadd_2007bl_syzygy {R : Type*} [CommRing R]
    (a b X1 Y1 X2 Y2 : R) :
    let (X3, Y3, Z3) := mmadd2007BL X1 Y1 X2 Y2
    let H := X2 - X1
    let E1 := Y1 ^ 2 - (X1 ^ 3 + a * X1 + b)
    let E2 := Y2 ^ 2 - (X2 ^ 3 + a * X2 + b)
    (Y3 ^ 2 - (X3 ^ 3 + a * X3 * Z3 ^ 4 + b * Z3 ^ 6) =
      16 * H ^ 3 * ((4 * H ^ 2 * X2 - X3) * E1 + (X3 - 4 * H ^ 2 * X1) * E2)) ∧
    mmadd2007BL X2 Y2 X1 Y1 = (X3, -Y3, -Z3) := by
  unfold mmadd2007BL; dsimp only
  refine ⟨by ring, ?_⟩
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

/-- Exact Equivalence of `mmadd-2007-bl` with Affine Chord Addition over ANY `Field F`. -/
theorem general_mmadd_2007bl_affine {F : Type*} [Field F]
    (X1 Y1 X2 Y2 : F) (h2 : (2 : F) ≠ 0) (hne : X2 ≠ X1) :
    let (X3, Y3, Z3) := mmadd2007BL X1 Y1 X2 Y2
    let s := (Y2 - Y1) / (X2 - X1)
    let x3 := s ^ 2 - X1 - X2
    let y3 := s * (X1 - x3) - Y1
    X3 / Z3 ^ 2 = x3 ∧ Y3 / Z3 ^ 3 = y3 := by
  unfold mmadd2007BL; dsimp only
  have hH : X2 - X1 ≠ 0 := sub_ne_zero.mpr hne
  constructor
  · field_simp [h2, hH]; ring
  · field_simp [h2, hH]; ring

end B41A_2

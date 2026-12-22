import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B41A_1

def dbl2007BL {R : Type*} [CommRing R] (a X1 Y1 Z1 : R) : R × R × R :=
  let XX := X1 ^ 2
  let YY := Y1 ^ 2
  let YYYY := YY ^ 2
  let ZZ := Z1 ^ 2
  let S := 2 * ((X1 + YY) ^ 2 - XX - YYYY)
  let M := 3 * XX + a * ZZ ^ 2
  let T := M ^ 2 - 2 * S
  let X3 := T
  let Y3 := M * (S - T) - 8 * YYYY
  let Z3 := (Y1 + Z1) ^ 2 - YY - ZZ
  (X3, Y3, Z3)

def jacErr {R : Type*} [CommRing R] (a b X Y Z : R) : R :=
  Y ^ 2 - (X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6)

/-- Bernstein-Lange (2007) General `(a, b)` Jacobian Doubling `dbl-2007-bl` (`1M + 8S + 1*a`):
    Exact `CommRing` Curve-Preservation Syzygy & Projective Homogeneity Theorem. -/
theorem general_jacobian_dbl_2007bl_syzygy {R : Type*} [CommRing R]
    (a b X1 Y1 Z1 c : R) :
    let (X3, Y3, Z3) := dbl2007BL a X1 Y1 Z1
    jacErr a b X3 Y3 Z3 = 64 * Y1 ^ 6 * jacErr a b X1 Y1 Z1 ∧
    dbl2007BL a (c ^ 2 * X1) (c ^ 3 * Y1) (c * Z1) = (c ^ 8 * X3, c ^ 12 * Y3, c ^ 4 * Z3) := by
  unfold dbl2007BL jacErr; dsimp only
  refine ⟨by ring, ?_⟩
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

/-- Exact Equivalence of `dbl-2007-bl` with Affine Tangent Doubling over ANY `Field F`. -/
theorem general_jacobian_dbl_2007bl_affine {F : Type*} [Field F]
    (a X1 Y1 Z1 : F) (h2 : (2 : F) ≠ 0) (hY : Y1 ≠ 0) (hZ : Z1 ≠ 0) :
    let (X3, Y3, Z3) := dbl2007BL a X1 Y1 Z1
    let x1 := X1 / Z1 ^ 2
    let y1 := Y1 / Z1 ^ 3
    let s := (3 * x1 ^ 2 + a) / (2 * y1)
    let x3 := s ^ 2 - 2 * x1
    let y3 := s * (x1 - x3) - y1
    Z3 = 2 * Y1 * Z1 ∧ X3 / Z3 ^ 2 = x3 ∧ Y3 / Z3 ^ 3 = y3 := by
  unfold dbl2007BL; dsimp only
  have hZ3 : (Y1 + Z1) ^ 2 - Y1 ^ 2 - Z1 ^ 2 = 2 * Y1 * Z1 := by ring
  refine ⟨hZ3, ?_, ?_⟩
  · rw [hZ3]; field_simp [h2, hY, hZ]; ring
  · rw [hZ3]; field_simp [h2, hY, hZ]; ring

end B41A_1

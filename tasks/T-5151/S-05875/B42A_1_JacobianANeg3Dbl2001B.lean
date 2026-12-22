import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B42A_1

def dbl2001B {R : Type*} [CommRing R] (X1 Y1 Z1 : R) : R × R × R :=
  let delta := Z1 ^ 2
  let gamma := Y1 ^ 2
  let beta := X1 * gamma
  let alpha := 3 * (X1 - delta) * (X1 + delta)
  let X3 := alpha ^ 2 - 8 * beta
  let Z3 := (Y1 + Z1) ^ 2 - gamma - delta
  let Y3 := alpha * (4 * beta - X3) - 8 * gamma ^ 2
  (X3, Y3, Z3)

def jacErrNeg3 {R : Type*} [CommRing R] (b X Y Z : R) : R :=
  Y ^ 2 - (X ^ 3 - 3 * X * Z ^ 4 + b * Z ^ 6)

/-- Bernstein (2001, `dbl-2001-b`) Dedicated `a = -3` Jacobian Doubling (`3M + 5S`):
    Exact `CommRing` Curve-Preservation Syzygy & Projective Homogeneity Theorem. -/
theorem jacobian_a_neg3_dbl_2001b_syzygy {R : Type*} [CommRing R]
    (b X1 Y1 Z1 c : R) :
    let (X3, Y3, Z3) := dbl2001B X1 Y1 Z1
    jacErrNeg3 b X3 Y3 Z3 = 64 * Y1 ^ 6 * jacErrNeg3 b X1 Y1 Z1 ∧
    dbl2001B (c ^ 2 * X1) (c ^ 3 * Y1) (c * Z1) = (c ^ 8 * X3, c ^ 12 * Y3, c ^ 4 * Z3) := by
  unfold dbl2001B jacErrNeg3; dsimp only
  refine ⟨by ring, ?_⟩
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

/-- Exact Equivalence of `dbl-2001-b` with Affine Tangent Doubling on `y^2 = x^3 - 3*x + b`. -/
theorem jacobian_a_neg3_dbl_2001b_affine {F : Type*} [Field F]
    (X1 Y1 Z1 : F) (h2 : (2 : F) ≠ 0) (hY : Y1 ≠ 0) (hZ : Z1 ≠ 0) :
    let (X3, Y3, Z3) := dbl2001B X1 Y1 Z1
    let x1 := X1 / Z1 ^ 2
    let y1 := Y1 / Z1 ^ 3
    let s := (3 * x1 ^ 2 - 3) / (2 * y1)
    let x3 := s ^ 2 - 2 * x1
    let y3 := s * (x1 - x3) - y1
    Z3 = 2 * Y1 * Z1 ∧ X3 / Z3 ^ 2 = x3 ∧ Y3 / Z3 ^ 3 = y3 := by
  unfold dbl2001B; dsimp only
  have hZ3 : (Y1 + Z1) ^ 2 - Y1 ^ 2 - Z1 ^ 2 = 2 * Y1 * Z1 := by ring
  refine ⟨hZ3, ?_, ?_⟩
  · rw [hZ3]; field_simp [h2, hY, hZ]; ring
  · rw [hZ3]; field_simp [h2, hY, hZ]; ring

end B42A_1

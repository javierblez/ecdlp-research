import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B54A_2

def hessAdd {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  (Y1 ^ 2 * X2 * Z2 - Y2 ^ 2 * X1 * Z1,
   X1 ^ 2 * Y2 * Z2 - X2 ^ 2 * Y1 * Z1,
   Z1 ^ 2 * X2 * Y2 - Z2 ^ 2 * X1 * Y1)

/-- Joye-Quisquater / Bernstein-Lange Projective Hessian `d`-Free Addition `add-2007-bl`:
    Exact `CommRing` Curve Syzygy `E3 = A*E1 - B*E2`, Commutativity, Bihomogeneity, Identity & Inverse. -/
theorem projective_hessian_add_2007_bl_syzygy {R : Type*} [CommRing R]
    (d X1 Y1 Z1 X2 Y2 Z2 c1 c2 : R) :
    let (X3, Y3, Z3) := hessAdd X1 Y1 Z1 X2 Y2 Z2
    let E1 := X1 ^ 3 + Y1 ^ 3 + Z1 ^ 3 - 3 * d * X1 * Y1 * Z1
    let E2 := X2 ^ 3 + Y2 ^ 3 + Z2 ^ 3 - 3 * d * X2 * Y2 * Z2
    let A := Y1 ^ 3 * X2 ^ 3 * Z2 ^ 3 + X1 ^ 3 * Y2 ^ 3 * Z2 ^ 3 + Z1 ^ 3 * X2 ^ 3 * Y2 ^ 3 -
             3 * X1 * Y1 * Z1 * X2 ^ 2 * Y2 ^ 2 * Z2 ^ 2
    let B := X1 ^ 3 * Y1 ^ 3 * Z2 ^ 3 + Y1 ^ 3 * Z1 ^ 3 * X2 ^ 3 + Z1 ^ 3 * X1 ^ 3 * Y2 ^ 3 -
             3 * X1 ^ 2 * Y1 ^ 2 * Z1 ^ 2 * X2 * Y2 * Z2
    (X3 ^ 3 + Y3 ^ 3 + Z3 ^ 3 - 3 * d * X3 * Y3 * Z3 = A * E1 - B * E2) ∧
    (hessAdd X2 Y2 Z2 X1 Y1 Z1 = (-X3, -Y3, -Z3)) ∧
    (hessAdd (c1 * X1) (c1 * Y1) (c1 * Z1) (c2 * X2) (c2 * Y2) (c2 * Z2) =
      ((c1 * c2) ^ 2 * X3, (c1 * c2) ^ 2 * Y3, (c1 * c2) ^ 2 * Z3)) ∧
    (hessAdd X1 Y1 Z1 1 (-1) 0 = (-Z1 * X1, -Z1 * Y1, -Z1 * Z1)) ∧
    (hessAdd X1 Y1 Z1 Y1 X1 Z1 = ((Y1 ^ 3 - X1 ^ 3) * Z1, -((Y1 ^ 3 - X1 ^ 3) * Z1), 0)) := by
  unfold hessAdd; dsimp only
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring

end B54A_2

import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B57G_2

def bcklAdd {R : Type*} [CommRing R] (a X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  (Y1 ^ 2 * X2 * Y2 - X1 * Z1 * Z2 ^ 2,
   a * X1 ^ 2 * X2 * Z2 - Y1 * Z1 * Y2 ^ 2,
   Z1 ^ 2 * Y2 * Z2 - a * X1 * Y1 * X2 ^ 2)

/-- Bernstein-Chuengsatiansup-Kohel-Lange (BCKL 2015) Complete `d`-Free Rotated Twisted Hessian Addition
    `add-2015-bckl` on `a*X^3 + Y^3 + Z^3 = d*X*Y*Z` over ANY `CommRing R`:
    Exact Syzygy `E3 = A*E1 + B*E2`, Unified Doubling, Complete Neutral `O=(0,-1,1)` & Inverse Law. -/
theorem bckl_complete_twisted_hessian_add_syzygy {R : Type*} [CommRing R]
    (a d X1 Y1 Z1 X2 Y2 Z2 c1 c2 : R) :
    let (X3, Y3, Z3) := bcklAdd a X1 Y1 Z1 X2 Y2 Z2
    let E1 := a * X1 ^ 3 + Y1 ^ 3 + Z1 ^ 3 - d * X1 * Y1 * Z1
    let E2 := a * X2 ^ 3 + Y2 ^ 3 + Z2 ^ 3 - d * X2 * Y2 * Z2
    let A := a ^ 2 * X1 ^ 3 * X2 ^ 3 * Z2 ^ 3 + a * Y1 ^ 3 * X2 ^ 3 * Y2 ^ 3 +
             Z1 ^ 3 * Y2 ^ 3 * Z2 ^ 3 - 3 * a * (X1 * Y1 * Z1) * (X2 * Y2 * Z2) ^ 2
    let B := -(a ^ 2 * X1 ^ 3 * Y1 ^ 3 * X2 ^ 3 + Y1 ^ 3 * Z1 ^ 3 * Y2 ^ 3 +
             a * X1 ^ 3 * Z1 ^ 3 * Z2 ^ 3) + 3 * a * (X1 * Y1 * Z1) ^ 2 * (X2 * Y2 * Z2)
    (a * X3 ^ 3 + Y3 ^ 3 + Z3 ^ 3 - d * X3 * Y3 * Z3 = A * E1 + B * E2) ∧
    (bcklAdd a X1 Y1 Z1 X1 Y1 Z1 = (X1 * (Y1 ^ 3 - Z1 ^ 3), Z1 * (a * X1 ^ 3 - Y1 ^ 3), Y1 * (Z1 ^ 3 - a * X1 ^ 3))) ∧
    (bcklAdd a X1 Y1 Z1 0 (-1) 1 = (-Z1 * X1, -Z1 * Y1, -Z1 * Z1)) ∧
    (bcklAdd a X1 Y1 Z1 X1 Z1 Y1 = (0, Y1 * (a * X1 ^ 3 - Z1 ^ 3), -(Y1 * (a * X1 ^ 3 - Z1 ^ 3)))) ∧
    (bcklAdd a (c1 * X1) (c1 * Y1) (c1 * Z1) (c2 * X2) (c2 * Y2) (c2 * Z2) =
      (c1 ^ 2 * c2 ^ 2 * X3, c1 ^ 2 * c2 ^ 2 * Y3, c1 ^ 2 * c2 ^ 2 * Z3)) := by
  unfold bcklAdd; dsimp only
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring

end B57G_2

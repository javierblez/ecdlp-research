import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B56E_2

def invEdDbl {R : Type*} [CommRing R] (d X1 Y1 Z1 : R) : R × R × R :=
  let C := X1 ^ 2 + Y1 ^ 2
  let D := X1 ^ 2 - Y1 ^ 2
  let E := 2 * X1 * Y1
  (C * D, E * (C - 2 * d * Z1 ^ 2), D * E)

/-- Bernstein-Lange (2007) Projective Inverted Edwards Doubling `dbl-2007-bl` (`3M + 4S`) over ANY `CommRing R`:
    Exact Curve Syzygy `E3 = 4 * d * D^4 * E^2 * E1`, Degree-4 Homogeneity & Negation Equivariance. -/
theorem inverted_edwards_dbl_2007_bl_syzygy {R : Type*} [CommRing R]
    (d X1 Y1 Z1 c : R) :
    let (X3, Y3, Z3) := invEdDbl d X1 Y1 Z1
    let D := X1 ^ 2 - Y1 ^ 2
    let E := 2 * X1 * Y1
    let E1 := X1 ^ 2 * Y1 ^ 2 + d * Z1 ^ 4 - (X1 ^ 2 + Y1 ^ 2) * Z1 ^ 2
    (X3 ^ 2 * Y3 ^ 2 + d * Z3 ^ 4 - (X3 ^ 2 + Y3 ^ 2) * Z3 ^ 2 = 4 * d * D ^ 4 * E ^ 2 * E1) ∧
    (invEdDbl d (c * X1) (c * Y1) (c * Z1) = (c ^ 4 * X3, c ^ 4 * Y3, c ^ 4 * Z3)) ∧
    (invEdDbl d (-X1) Y1 Z1 = (X3, -Y3, -Z3)) ∧
    (invEdDbl d X1 (-Y1) Z1 = (X3, -Y3, -Z3)) ∧
    (invEdDbl d X1 Y1 (-Z1) = (X3, Y3, Z3)) := by
  unfold invEdDbl; dsimp only
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring

end B56E_2

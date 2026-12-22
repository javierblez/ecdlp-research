import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B55A_2

def hessDbl {R : Type*} [CommRing R] (X1 Y1 Z1 : R) : R × R × R :=
  (Y1 * (Z1 ^ 3 - X1 ^ 3), X1 * (Y1 ^ 3 - Z1 ^ 3), Z1 * (X1 ^ 3 - Y1 ^ 3))

/-- Bernstein-Lange (2007) Projective Hessian `d`-Free Doubling `dbl-2007-bl`:
    Exact `CommRing` Syzygy `E3 = (X1^3 - Y1^3)*(Y1^3 - Z1^3)*(Z1^3 - X1^3)*E1` & Torsion Laws. -/
theorem projective_hessian_dbl_2007_bl_syzygy {R : Type*} [CommRing R]
    (d X1 Y1 Z1 c ω : R) (hω : ω ^ 3 = 1) :
    let (X3, Y3, Z3) := hessDbl X1 Y1 Z1
    let E1 := X1 ^ 3 + Y1 ^ 3 + Z1 ^ 3 - 3 * d * X1 * Y1 * Z1
    (X3 ^ 3 + Y3 ^ 3 + Z3 ^ 3 - 3 * d * X3 * Y3 * Z3 =
      (X1 ^ 3 - Y1 ^ 3) * (Y1 ^ 3 - Z1 ^ 3) * (Z1 ^ 3 - X1 ^ 3) * E1) ∧
    (hessDbl (c * X1) (c * Y1) (c * Z1) = (c ^ 4 * X3, c ^ 4 * Y3, c ^ 4 * Z3)) ∧
    (hessDbl Y1 X1 Z1 = (-Y3, -X3, -Z3)) ∧
    (hessDbl 1 1 c = (c ^ 3 - 1, -(c ^ 3 - 1), 0)) ∧
    (hessDbl 1 (-1) 0 = (1, -1, 0)) ∧
    (hessDbl 1 (-ω) 0 = (ω, -1, 0)) := by
  unfold hessDbl; dsimp only
  refine ⟨by ring, ?_, ?_, ?_, ?_, ?_⟩
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext
    · calc 1 * ((-ω) ^ 3 - 0 ^ 3) = -(ω ^ 3) := by ring
        _ = -1 := by rw [hω]
    · ring

end B55A_2

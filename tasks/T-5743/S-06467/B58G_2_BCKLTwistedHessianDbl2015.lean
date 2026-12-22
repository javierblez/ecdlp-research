import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B58G_2

def twHessDbl {R : Type*} [CommRing R] (a X1 Y1 Z1 : R) : R × R × R :=
  (X1 * (Y1 ^ 3 - Z1 ^ 3), Z1 * (a * X1 ^ 3 - Y1 ^ 3), Y1 * (Z1 ^ 3 - a * X1 ^ 3))

/-- BCKL (2015) Projective Twisted Hessian `d`-Free Doubling `dbl-2015-bckl` on `a*X^3 + Y^3 + Z^3 = d*X*Y*Z`:
    Exact `CommRing` Syzygy `E3 = (a*X1^3 - Y1^3)*(Y1^3 - Z1^3)*(Z1^3 - a*X1^3)*E1` & Torsion Laws. -/
theorem bckl_twisted_hessian_dbl_syzygy {R : Type*} [CommRing R]
    (a d X1 Y1 Z1 c ω : R) (hω : ω ^ 3 = 1) :
    let (X3, Y3, Z3) := twHessDbl a X1 Y1 Z1
    let E1 := a * X1 ^ 3 + Y1 ^ 3 + Z1 ^ 3 - d * X1 * Y1 * Z1
    (a * X3 ^ 3 + Y3 ^ 3 + Z3 ^ 3 - d * X3 * Y3 * Z3 =
      (a * X1 ^ 3 - Y1 ^ 3) * (Y1 ^ 3 - Z1 ^ 3) * (Z1 ^ 3 - a * X1 ^ 3) * E1) ∧
    (twHessDbl a (c * X1) (c * Y1) (c * Z1) = (c ^ 4 * X3, c ^ 4 * Y3, c ^ 4 * Z3)) ∧
    (twHessDbl a X1 Z1 Y1 = (-X3, -Z3, -Y3)) ∧
    (twHessDbl a 0 (-1) 1 = (0, 1, -1)) ∧
    (twHessDbl a c 1 1 = (0, a * c ^ 3 - 1, -(a * c ^ 3 - 1))) ∧
    (twHessDbl a 0 (-ω) 1 = (0, 1, -ω)) := by
  unfold twHessDbl; dsimp only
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
    · calc 1 * (a * 0 ^ 3 - (-ω) ^ 3) = ω ^ 3 := by ring
        _ = 1 := hω
    · ring

end B58G_2

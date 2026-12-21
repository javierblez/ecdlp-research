import Mathlib

namespace CubicTower

variable {R : Type*} [CommRing R]

/-- Cubic extension `R[v]/(v^3 - xi)` represented as `a0 + a1*v + a2*v^2`. -/
structure Cubic (R : Type*) where
  a0 : R
  a1 : R
  a2 : R

@[ext]
theorem Cubic.ext {x y : Cubic R} (h0 : x.a0 = y.a0) (h1 : x.a1 = y.a1)
    (h2 : x.a2 = y.a2) : x = y := by
  cases x
  cases y
  simp_all

/-- Multiplication in `R[v]/(v^3 - xi)`. -/
def cMul (xi : R) (x y : Cubic R) : Cubic R :=
  { a0 := x.a0 * y.a0 + xi * (x.a1 * y.a2 + x.a2 * y.a1)
    a1 := x.a0 * y.a1 + x.a1 * y.a0 + xi * x.a2 * y.a2
    a2 := x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0 }

/-- Degree-3 norm `a0^3 + xi*a1^3 + xi^2*a2^3 - 3*xi*a0*a1*a2`. -/
def cNorm (xi : R) (x : Cubic R) : R :=
  x.a0^3 + xi * x.a1^3 + xi^2 * x.a2^3 - 3 * xi * x.a0 * x.a1 * x.a2

theorem cMul_comm (xi : R) (x y : Cubic R) :
    cMul xi x y = cMul xi y x := by
  ext <;> simp [cMul] <;> ring

theorem cMul_assoc (xi : R) (x y z : Cubic R) :
    cMul xi (cMul xi x y) z = cMul xi x (cMul xi y z) := by
  ext <;> simp [cMul] <;> ring

theorem cNorm_mul (xi : R) (x y : Cubic R) :
    cNorm xi (cMul xi x y) = cNorm xi x * cNorm xi y := by
  simp only [cNorm, cMul]
  ring

end CubicTower

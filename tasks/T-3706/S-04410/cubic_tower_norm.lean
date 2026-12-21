import Mathlib

/-- Multiplication in `R[v] / (v^3 - xi)`. -/
def cMul {R : Type*} [CommRing R] (xi : R) (x y : R × R × R) : R × R × R :=
  (x.1 * y.1 + xi * (x.2.1 * y.2.2 + x.2.2 * y.2.1),
    x.1 * y.2.1 + x.2.1 * y.1 + xi * x.2.2 * y.2.2,
    x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)

/-- The cofactor of a cubic-tower element. -/
def cAdj {R : Type*} [CommRing R] (xi : R) (x : R × R × R) : R × R × R :=
  (x.1 ^ 2 - xi * x.2.1 * x.2.2,
    xi * x.2.2 ^ 2 - x.1 * x.2.1,
    x.2.1 ^ 2 - x.1 * x.2.2)

/-- The cubic-tower norm, the constant term of `x * adj(x)`. -/
def cNorm {R : Type*} [CommRing R] (xi : R) (x : R × R × R) : R :=
  x.1 ^ 3 + xi * x.2.1 ^ 3 + xi ^ 2 * x.2.2 ^ 3 - 3 * xi * x.1 * x.2.1 * x.2.2

/-- First Frobenius conjugate, sending `v` to `w * v`. -/
def sigma1 {R : Type*} [CommRing R] (w : R) (x : R × R × R) : R × R × R :=
  (x.1, w * x.2.1, w ^ 2 * x.2.2)

/-- Second Frobenius conjugate, sending `v` to `w^2 * v`. -/
def sigma2 {R : Type*} [CommRing R] (w : R) (x : R × R × R) : R × R × R :=
  (x.1, w ^ 2 * x.2.1, w * x.2.2)

/-- Exact cofactor inversion: `x * adj(x)` is the norm. -/
theorem cubic_cofactor_inversion {R : Type*} [CommRing R] (xi : R) (x : R × R × R) :
    cMul xi x (cAdj xi x) = (cNorm xi x, 0, 0) := by
  rcases x with ⟨a0, a1, a2⟩
  simp [cMul, cAdj, cNorm]
  ring_nf
  simp

/-- The two Frobenius conjugates multiply to the cofactor. -/
theorem cubic_frobenius_cofactor {R : Type*} [CommRing R]
    (xi w : R) (hw : w ^ 2 + w + 1 = 0) (x : R × R × R) :
    cMul xi (sigma1 w x) (sigma2 w x) = cAdj xi x := by
  rcases x with ⟨a0, a1, a2⟩
  have hw2 : w ^ 2 = -w - 1 := by
    linear_combination hw
  have hw3 : w ^ 3 = 1 := by
    linear_combination (w - 1) * hw
  have hw4 : w ^ 4 = w := by
    calc
      w ^ 4 = w * w ^ 3 := by ring
      _ = w * 1 := by rw [hw3]
      _ = w := by ring
  simp [cMul, cAdj, sigma1, sigma2]
  ring_nf
  rw [hw4, hw3]
  ring_nf
  rw [hw2]
  ring_nf
  simp

/-- The Frobenius norm factorization `x * sigma1(x) * sigma2(x) = N(x)`. -/
theorem cubic_frobenius_norm {R : Type*} [CommRing R]
    (xi w : R) (hw : w ^ 2 + w + 1 = 0) (x : R × R × R) :
    cMul xi x (cMul xi (sigma1 w x) (sigma2 w x)) = (cNorm xi x, 0, 0) := by
  rw [cubic_frobenius_cofactor xi w hw x]
  exact cubic_cofactor_inversion xi x

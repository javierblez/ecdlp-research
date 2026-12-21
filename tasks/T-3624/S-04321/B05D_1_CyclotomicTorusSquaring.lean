import Mathlib.Tactic.Ring

namespace B05D_1

/-- Multiplication in the quadratic extension `R[u] / (u^2 - β)` (e.g., `F_{p^12} / F_{p^6}`). -/
def qMul {R : Type*} [CommRing R] (beta : R) (x y : R × R) : R × R :=
  (x.1 * y.1 + beta * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def qConj {R : Type*} [CommRing R] (x : R × R) : R × R := (x.1, -x.2)

def qNorm {R : Type*} [CommRing R] (beta : R) (x : R × R) : R :=
  x.1 ^ 2 - beta * x.2 ^ 2

/-- Multiplicativity of the quadratic-extension norm `N(x * y) = N(x) * N(y)`. -/
theorem qNorm_mul {R : Type*} [CommRing R] (beta : R) (x y : R × R) :
    qNorm beta (qMul beta x y) = qNorm beta x * qNorm beta y := by
  unfold qNorm qMul
  dsimp only
  ring

/-- On the cyclotomic unitary torus `N(x) = 1`, Frobenius conjugation `qConj x = (a, -b)`
    is the exact two-sided multiplicative inverse (eliminating all field inversions). -/
theorem torus_conj_is_inv {R : Type*} [CommRing R] (beta : R) (x : R × R)
    (hunit : qNorm beta x = 1) :
    qMul beta x (qConj x) = (1, 0) ∧ qMul beta (qConj x) x = (1, 0) := by
  unfold qNorm at hunit
  unfold qMul qConj
  dsimp only
  constructor
  · ext
    · calc x.1 * x.1 + beta * x.2 * -x.2 = x.1 ^ 2 - beta * x.2 ^ 2 := by ring
        _ = 1 := hunit
    · ring
  · ext
    · calc x.1 * x.1 + beta * -x.2 * x.2 = x.1 ^ 2 - beta * x.2 ^ 2 := by ring
        _ = 1 := hunit
    · ring

/-- Granger-Scott cyclotomic torus squaring: when `N(a, b) = 1`, `(a, b)^2 = (2*a^2 - 1, 2*a*b)`,
    eliminating the `β * b^2` squaring term completely. -/
theorem granger_scott_cyclotomic_sq {R : Type*} [CommRing R] (beta : R) (x : R × R)
    (hunit : qNorm beta x = 1) :
    qMul beta x x = (2 * x.1 ^ 2 - 1, 2 * x.1 * x.2) := by
  unfold qNorm at hunit
  unfold qMul
  ext
  · calc
      x.1 * x.1 + beta * x.2 * x.2 = 2 * x.1 ^ 2 - (x.1 ^ 2 - beta * x.2 ^ 2) := by ring
      _ = 2 * x.1 ^ 2 - 1 := by rw [hunit]
  · ring

end B05D_1

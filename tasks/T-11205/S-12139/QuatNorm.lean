import Mathlib.Tactic

namespace ECDLP
namespace EulerFourSquare

/-!
# Euler four-square identity and quaternion norm multiplicativity

Over any commutative ring `R`, define the four-square norm
`norm4 a0 a1 a2 a3 = a0^2 + a1^2 + a2^2 + a3^2` and the two quaternion
product component tuples `mulLeft` (left factor first) and `mulRight`
(right factor first).  We prove both Euler four-square identities and
package the resulting norm product law.

No elliptic curves, ECDLP complexity claims, or security claims are made.
-/

/-- Four-square norm. -/
def norm4 {R : Type*} [CommRing R] (a0 a1 a2 a3 : R) : R :=
  a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2

/-- First quaternion product component tuple. -/
def mul0 {R : Type*} [CommRing R] (a0 a1 a2 a3 b0 b1 b2 b3 : R) : R :=
  a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3

def mul1 {R : Type*} [CommRing R] (a0 a1 a2 a3 b0 b1 b2 b3 : R) : R :=
  a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2

def mul2 {R : Type*} [CommRing R] (a0 a1 a2 a3 b0 b1 b2 b3 : R) : R :=
  a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1

def mul3 {R : Type*} [CommRing R] (a0 a1 a2 a3 b0 b1 b2 b3 : R) : R :=
  a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0

/-- Swapped-factor quaternion product component tuple. -/
def swap0 {R : Type*} [CommRing R] (a0 a1 a2 a3 b0 b1 b2 b3 : R) : R :=
  b0 * a0 - b1 * a1 - b2 * a2 - b3 * a3

def swap1 {R : Type*} [CommRing R] (a0 a1 a2 a3 b0 b1 b2 b3 : R) : R :=
  b0 * a1 + b1 * a0 + b2 * a3 - b3 * a2

def swap2 {R : Type*} [CommRing R] (a0 a1 a2 a3 b0 b1 b2 b3 : R) : R :=
  b0 * a2 - b1 * a3 + b2 * a0 + b3 * a1

def swap3 {R : Type*} [CommRing R] (a0 a1 a2 a3 b0 b1 b2 b3 : R) : R :=
  b0 * a3 + b1 * a2 - b2 * a1 + b3 * a0

/-- Euler four-square identity for the first quaternion product order. -/
theorem euler_four_square {R : Type*} [CommRing R]
    (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    norm4 a0 a1 a2 a3 * norm4 b0 b1 b2 b3 =
      norm4 (mul0 a0 a1 a2 a3 b0 b1 b2 b3)
        (mul1 a0 a1 a2 a3 b0 b1 b2 b3)
        (mul2 a0 a1 a2 a3 b0 b1 b2 b3)
        (mul3 a0 a1 a2 a3 b0 b1 b2 b3) := by
  unfold norm4 mul0 mul1 mul2 mul3
  ring

/-- Swapped-factor (opposite-order) Euler four-square identity. -/
theorem euler_four_square_swap {R : Type*} [CommRing R]
    (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    norm4 a0 a1 a2 a3 * norm4 b0 b1 b2 b3 =
      norm4 (swap0 a0 a1 a2 a3 b0 b1 b2 b3)
        (swap1 a0 a1 a2 a3 b0 b1 b2 b3)
        (swap2 a0 a1 a2 a3 b0 b1 b2 b3)
        (swap3 a0 a1 a2 a3 b0 b1 b2 b3) := by
  unfold norm4 swap0 swap1 swap2 swap3
  ring

/-- Packaged quaternion norm product law body (left multiplication). -/
theorem quaternion_norm_product_law {R : Type*} [CommRing R]
    (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    norm4 a0 a1 a2 a3 * norm4 b0 b1 b2 b3 =
        norm4 (mul0 a0 a1 a2 a3 b0 b1 b2 b3)
          (mul1 a0 a1 a2 a3 b0 b1 b2 b3)
          (mul2 a0 a1 a2 a3 b0 b1 b2 b3)
          (mul3 a0 a1 a2 a3 b0 b1 b2 b3) ∧
      norm4 a0 a1 a2 a3 * norm4 b0 b1 b2 b3 =
        norm4 (swap0 a0 a1 a2 a3 b0 b1 b2 b3)
          (swap1 a0 a1 a2 a3 b0 b1 b2 b3)
          (swap2 a0 a1 a2 a3 b0 b1 b2 b3)
          (swap3 a0 a1 a2 a3 b0 b1 b2 b3) :=
  ⟨euler_four_square a0 a1 a2 a3 b0 b1 b2 b3,
    euler_four_square_swap a0 a1 a2 a3 b0 b1 b2 b3⟩

end EulerFourSquare
end ECDLP

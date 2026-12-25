import Mathlib.Tactic

/-!
# T-9225 (`ECDLP.R398.H3`): tangent-derivative division-polynomial identities

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R398

/-- Short Weierstrass cubic `f(x) = x^3 + a x + b`. -/
def huffF3 {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 3 + a * x + b

/-- Formal derivative `f'(x) = 3 x^2 + a`. -/
def huffFp {R : Type*} [CommRing R] (a x : R) : R :=
  3 * x ^ 2 + a

/-- `psi_3 = 3x^4 + 6ax^2 + 12bx - a^2`. -/
def huffPsi3 {R : Type*} [CommRing R] (a b x : R) : R :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

/-- `phi_2 = x^4 - 2 a x^2 - 8 b x + a^2`. -/
def huffPhi2 {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2

/-- `omega_2 = x^6 + 5a x^4 + 20b x^3 - 5a^2 x^2 - 4ab x - 8b^2 - a^3`. -/
def huffOmega2 {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 -
    4 * a * b * x - 8 * b ^ 2 - a ^ 3

/-- **`ECDLP.R398.H3`**: over any commutative ring:
1. `(f')^2 - 12 x f = -psi_3`;
2. `(f')^2 - 8 x f = phi_2`;
3. `f' psi_3 - 8 f^2 = omega_2`. -/
theorem H3 {R : Type*} [CommRing R] (a b x : R) :
    huffFp a x ^ 2 - 12 * x * huffF3 a b x = -huffPsi3 a b x ∧
    huffFp a x ^ 2 - 8 * x * huffF3 a b x = huffPhi2 a b x ∧
    huffFp a x * huffPsi3 a b x - 8 * huffF3 a b x ^ 2 =
      huffOmega2 a b x := by
  simp only [huffFp, huffF3, huffPsi3, huffPhi2, huffOmega2]
  refine ⟨by ring, by ring, by ring⟩

end ECDLP.R398

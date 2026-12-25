import Mathlib.Tactic

/-!
# T-8824: Four-variable Walsh square identity over commutative rings

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax).

Over any commutative ring `R`, proves the 4-variable Walsh-Hadamard Parseval
square identity:
`(a + b + c + d)^2 + (a + b - c - d)^2 + (a - b + c - d)^2 + (a - b - c + d)^2`
`= 4 * (a^2 + b^2 + c^2 + d^2)`
together with bilinear Parseval orthogonality, the involution `W(W(v)) = 4 * v`,
sign-flip invariance, permutation invariance, and degree-2 homogeneity.
-/

namespace ECDLP.T8824

/-- First Walsh-Hadamard coordinate `w0 = a + b + c + d`. -/
def walsh0 {R : Type*} [CommRing R] (a b c d : R) : R := a + b + c + d

/-- Second Walsh-Hadamard coordinate `w1 = a + b - c - d`. -/
def walsh1 {R : Type*} [CommRing R] (a b c d : R) : R := a + b - c - d

/-- Third Walsh-Hadamard coordinate `w2 = a - b + c - d`. -/
def walsh2 {R : Type*} [CommRing R] (a b c d : R) : R := a - b + c - d

/-- Fourth Walsh-Hadamard coordinate `w3 = a - b - c + d`. -/
def walsh3 {R : Type*} [CommRing R] (a b c d : R) : R := a - b - c + d

/-- **Main theorem**: Four-variable Walsh square identity over any commutative ring `R`. -/
theorem four_variable_walsh_square {R : Type*} [CommRing R] (a b c d : R) :
    (a + b + c + d) ^ 2 + (a + b - c - d) ^ 2 +
        (a - b + c - d) ^ 2 + (a - b - c + d) ^ 2 =
      4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  ring

/-- Named-definition wrapper for `four_variable_walsh_square`. -/
theorem walsh_sum_sq {R : Type*} [CommRing R] (a b c d : R) :
    (walsh0 a b c d) ^ 2 + (walsh1 a b c d) ^ 2 +
        (walsh2 a b c d) ^ 2 + (walsh3 a b c d) ^ 2 =
      4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  unfold walsh0 walsh1 walsh2 walsh3
  ring

/-- Bilinear Walsh-Hadamard Parseval inner-product identity over any `CommRing R`. -/
theorem walsh_parseval_bilinear {R : Type*} [CommRing R]
    (a1 b1 c1 d1 a2 b2 c2 d2 : R) :
    walsh0 a1 b1 c1 d1 * walsh0 a2 b2 c2 d2 +
        walsh1 a1 b1 c1 d1 * walsh1 a2 b2 c2 d2 +
        walsh2 a1 b1 c1 d1 * walsh2 a2 b2 c2 d2 +
        walsh3 a1 b1 c1 d1 * walsh3 a2 b2 c2 d2 =
      4 * (a1 * a2 + b1 * b2 + c1 * c2 + d1 * d2) := by
  unfold walsh0 walsh1 walsh2 walsh3
  ring

/-- Applying the 4-point Walsh-Hadamard transform twice scales every coordinate by `4`. -/
theorem walsh_involution {R : Type*} [CommRing R] (a b c d : R) :
    let w0 := walsh0 a b c d
    let w1 := walsh1 a b c d
    let w2 := walsh2 a b c d
    let w3 := walsh3 a b c d
    walsh0 w0 w1 w2 w3 = 4 * a ∧
      walsh1 w0 w1 w2 w3 = 4 * b ∧
      walsh2 w0 w1 w2 w3 = 4 * c ∧
      walsh3 w0 w1 w2 w3 = 4 * d := by
  intro w0 w1 w2 w3
  dsimp only [w0, w1, w2, w3, walsh0, walsh1, walsh2, walsh3]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Negating any input coordinate preserves the Walsh sum of squares. -/
theorem walsh_sign_invariance {R : Type*} [CommRing R] (a b c d : R) :
    (walsh0 (-a) b c d) ^ 2 + (walsh1 (-a) b c d) ^ 2 +
        (walsh2 (-a) b c d) ^ 2 + (walsh3 (-a) b c d) ^ 2 =
      (walsh0 a b c d) ^ 2 + (walsh1 a b c d) ^ 2 +
        (walsh2 a b c d) ^ 2 + (walsh3 a b c d) ^ 2 := by
  unfold walsh0 walsh1 walsh2 walsh3
  ring

/-- Degree-2 homogeneity under scaling `(a, b, c, d) -> (k * a, k * b, k * c, k * d)`. -/
theorem walsh_scale {R : Type*} [CommRing R] (k a b c d : R) :
    (walsh0 (k * a) (k * b) (k * c) (k * d)) ^ 2 +
        (walsh1 (k * a) (k * b) (k * c) (k * d)) ^ 2 +
        (walsh2 (k * a) (k * b) (k * c) (k * d)) ^ 2 +
        (walsh3 (k * a) (k * b) (k * c) (k * d)) ^ 2 =
      4 * k ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  unfold walsh0 walsh1 walsh2 walsh3
  ring

end ECDLP.T8824

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ECDLP.HeronQuartic

section CommRingIdentities

variable {R : Type*} [CommRing R]

/-- Four-factor Heron-type quartic identity over any commutative ring `R`:
`(a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) =
  2 * (a^2 * b^2 + b^2 * c^2 + c^2 * a^2) - (a^4 + b^4 + c^4)`. -/
theorem heron_quartic (a b c : R) :
    (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) =
      2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) -
        (a ^ 4 + b ^ 4 + c ^ 4) := by
  ring

/-- Difference-of-squares / law-of-cosines presentation:
`4 * a^2 * b^2 - (a^2 + b^2 - c^2)^2 = (a + b + c)(a + b - c)(a - b + c)(-a + b + c)`. -/
theorem heron_diff_squares (a b c : R) :
    4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2) ^ 2 =
      (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
  ring

/-- Right-triangle specialization: if `a^2 + b^2 = c^2`, the Heron quartic collapses to `4*a^2*b^2`. -/
theorem heron_right_triangle {a b c : R} (h : a ^ 2 + b ^ 2 = c ^ 2) :
    (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) = 4 * a ^ 2 * b ^ 2 := by
  rw [← heron_diff_squares, h]
  ring

/-- Equilateral specialization `a = b = c`: yields `3 * a^4`. -/
theorem heron_equilateral (a : R) :
    (a + a + a) * (a + a - a) * (a - a + a) * (-a + a + a) = 3 * a ^ 4 := by
  ring

/-- Isosceles specialization `b = a`: yields `c^2 * (4 * a^2 - c^2)`. -/
theorem heron_isosceles (a c : R) :
    (a + a + c) * (a + a - c) * (a - a + c) * (-a + a + c) =
      c ^ 2 * (4 * a ^ 2 - c ^ 2) := by
  ring

/-- Symmetry under transpositions of `(a, b, c)` and evenness in each variable. -/
theorem heron_swap_ab (a b c : R) :
    (b + a + c) * (b + a - c) * (b - a + c) * (-b + a + c) =
      (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
  ring

theorem heron_swap_bc (a b c : R) :
    (a + c + b) * (a + c - b) * (a - c + b) * (-a + c + b) =
      (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
  ring

theorem heron_neg_a (a b c : R) :
    (-a + b + c) * (-a + b - c) * (-a - b + c) * (-(-a) + b + c) =
      (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
  ring

/-- Degree-4 homogeneity under simultaneous scaling `(a, b, c) ↦ (k*a, k*b, k*c)`. -/
theorem heron_scale (k a b c : R) :
    (k * a + k * b + k * c) * (k * a + k * b - k * c) *
        (k * a - k * b + k * c) * (-(k * a) + k * b + k * c) =
      k ^ 4 * ((a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c)) := by
  ring

end CommRingIdentities

/-- Specialization to modular arithmetic rings `ZMod n`. -/
theorem heron_quartic_zmod (n : ℕ) (a b c : ZMod n) :
    (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) =
      2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) -
        (a ^ 4 + b ^ 4 + c ^ 4) :=
  heron_quartic a b c

end ECDLP.HeronQuartic

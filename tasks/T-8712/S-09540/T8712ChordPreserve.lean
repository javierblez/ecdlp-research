import Mathlib.Tactic

/-!
# T-8712 (`ECDLP.R380.H2`): cleared-denominator chord addition preservation and symmetry

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R380`.
-/

namespace ECDLP.R380

/-- Chord x-difference `Delta x = x2 - x1`. -/
def chordDx {R : Type*} [CommRing R] (x1 x2 : R) : R := x2 - x1

/-- Chord y-difference `Delta y = y2 - y1`. -/
def chordDy {R : Type*} [CommRing R] (y1 y2 : R) : R := y2 - y1

/-- Cleared-denominator chord addition x-coordinate `X_3`. -/
def chordX3 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2

/-- Cleared-denominator chord addition y-coordinate `Y_3`. -/
def chordY3 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  y1 * (x2 - x1) ^ 3 +
    (y2 - y1) * (chordX3 x1 y1 x2 y2 - x1 * (x2 - x1) ^ 2)

/-- Swapping `P1 <-> P2` leaves `X_3` invariant. -/
theorem chord_swap_X3 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) :
    chordX3 x2 y2 x1 y1 = chordX3 x1 y1 x2 y2 := by
  simp only [chordX3]
  ring

/-- Swapping `P1 <-> P2` negates `Y_3`. -/
theorem chord_swap_Y3 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) :
    chordY3 x2 y2 x1 y1 = -chordY3 x1 y1 x2 y2 := by
  simp only [chordY3, chordX3]
  ring

/-- Cleared-denominator chord addition preserves the general
short-Weierstrass curve `Y^2 = X^3 + a X dx^4 + b dx^6`. -/
theorem chord_curve_preservation {R : Type*} [CommRing R]
    (a b x1 y1 x2 y2 : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    (chordY3 x1 y1 x2 y2) ^ 2 =
      (chordX3 x1 y1 x2 y2) ^ 3 +
        a * (chordX3 x1 y1 x2 y2) * (x2 - x1) ^ 4 +
        b * (x2 - x1) ^ 6 := by
  simp only [chordY3, chordX3]
  linear_combination
    (a * x1 ^ 3 * x2 - 3 * a * x1 ^ 2 * x2 ^ 2 +
      3 * a * x1 * x2 ^ 3 - a * x2 ^ 4 +
      b * x1 ^ 3 - 3 * b * x1 ^ 2 * x2 +
      3 * b * x1 * x2 ^ 2 - b * x2 ^ 3 -
      x1 ^ 6 + 3 * x1 ^ 5 * x2 - 9 * x1 ^ 3 * x2 ^ 3 +
      x1 ^ 3 * y1 ^ 2 - 2 * x1 ^ 3 * y1 * y2 +
      12 * x1 ^ 2 * x2 ^ 4 - 3 * x1 ^ 2 * x2 * y1 ^ 2 +
      6 * x1 ^ 2 * x2 * y1 * y2 - 6 * x1 * x2 ^ 5 +
      3 * x1 * x2 ^ 2 * y1 ^ 2 - 6 * x1 * x2 ^ 2 * y1 * y2 +
      x2 ^ 6 - x2 ^ 3 * y1 ^ 2 + 2 * x2 ^ 3 * y1 * y2) * h1 +
    (-a * x1 ^ 4 + 3 * a * x1 ^ 3 * x2 -
      3 * a * x1 ^ 2 * x2 ^ 2 + a * x1 * x2 ^ 3 -
      b * x1 ^ 3 + 3 * b * x1 ^ 2 * x2 -
      3 * b * x1 * x2 ^ 2 + b * x2 ^ 3 + x1 ^ 6 -
      6 * x1 ^ 5 * x2 + 12 * x1 ^ 4 * x2 ^ 2 -
      9 * x1 ^ 3 * x2 ^ 3 + 2 * x1 ^ 3 * y1 * y2 -
      x1 ^ 3 * y2 ^ 2 - 6 * x1 ^ 2 * x2 * y1 * y2 +
      3 * x1 ^ 2 * x2 * y2 ^ 2 + 3 * x1 * x2 ^ 5 +
      6 * x1 * x2 ^ 2 * y1 * y2 -
      3 * x1 * x2 ^ 2 * y2 ^ 2 - x2 ^ 6 -
      2 * x2 ^ 3 * y1 * y2 + x2 ^ 3 * y2 ^ 2) * h2

/-- **T-8712 target theorem `ECDLP.R380.H2`**. -/
theorem H2 {R : Type*} [CommRing R]
    (a b x1 y1 x2 y2 : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    (chordY3 x1 y1 x2 y2) ^ 2 =
        (chordX3 x1 y1 x2 y2) ^ 3 +
          a * (chordX3 x1 y1 x2 y2) * (x2 - x1) ^ 4 +
          b * (x2 - x1) ^ 6 ∧
      chordX3 x2 y2 x1 y1 = chordX3 x1 y1 x2 y2 ∧
      chordY3 x2 y2 x1 y1 = -chordY3 x1 y1 x2 y2 := by
  exact ⟨chord_curve_preservation a b x1 y1 x2 y2 h1 h2,
    chord_swap_X3 x1 y1 x2 y2,
    chord_swap_Y3 x1 y1 x2 y2⟩

end ECDLP.R380

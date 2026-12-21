import Mathlib.Tactic.Ring

namespace B19F_1

/-- Cleared-denominator `j = 0` (`a = 0`) Miller tangent line at `T = (xT, yT)` evaluated at `(x, y)`. -/
def tanLine {R : Type*} [CommRing R] (xT yT x y : R) : R :=
  2 * yT * (y - yT) - 3 * xT ^ 2 * (x - xT)

/-- Cleared-denominator chord line through `T = (xT, yT)` and `Q = (xQ, yQ)` evaluated at `(x, y)`. -/
def chordLine {R : Type*} [CommRing R] (xT yT xQ yQ x y : R) : R :=
  (xQ - xT) * (y - yT) - (yQ - yT) * (x - xT)

/-- Exact divisor-zero and CM `φ`-invariance theorem for `j = 0` Miller tangent and chord line
    functions over ANY `CommRing R`:
    1. Tangent line `ℓ_{T,T}` vanishes at `T`, vanishes in projective Jacobian form at `-2T`,
       and is **strictly CM `φ`-invariant**: `ℓ_{φ T, φ T}(φ P) = ℓ_{T,T}(P)` when `β^3 = 1`!
    2. Chord line `ℓ_{T,Q}` vanishes at `T`, `Q`, and in cleared-denominator form at `-(T + Q)`,
       and scales cleanly as `ℓ_{φ T, φ Q}(φ P) = β * ℓ_{T,Q}(P)`. -/
theorem j0_miller_line_divisor_zeros_and_cm {R : Type*} [CommRing R]
    (β xT yT xQ yQ x y : R) (hβ : β ^ 3 = 1) :
    let Z2 := 2 * yT
    let X2 := 9 * xT ^ 4 - 8 * xT * yT ^ 2
    let Y2 := 3 * xT ^ 2 * (4 * xT * yT ^ 2 - X2) - 8 * yT ^ 4
    let D := xQ - xT
    let X3 := (yQ - yT) ^ 2 - (xT + xQ) * D ^ 2
    let Y3 := (yQ - yT) * (xT * D ^ 2 - X3) - yT * D ^ 3
    (tanLine xT yT xT yT = 0) ∧
    (2 * yT * (-Y2 - yT * Z2 ^ 3) - 3 * xT ^ 2 * (X2 * Z2 - xT * Z2 ^ 3) = 0) ∧
    (tanLine (β * xT) yT (β * x) y = tanLine xT yT x y) ∧
    (chordLine xT yT xQ yQ xT yT = 0 ∧ chordLine xT yT xQ yQ xQ yQ = 0) ∧
    (D * (-Y3 - yT * D ^ 3) - (yQ - yT) * (X3 * D - xT * D ^ 3) = 0) ∧
    (chordLine (β * xT) yT (β * xQ) yQ (β * x) y = β * chordLine xT yT xQ yQ x y) := by
  dsimp only
  refine ⟨by unfold tanLine; ring, by ring, ?_, ⟨by unfold chordLine; ring, by unfold chordLine; ring⟩,
    by ring, by unfold chordLine; ring⟩
  unfold tanLine
  calc 2 * yT * (y - yT) - 3 * (β * xT) ^ 2 * (β * x - β * xT)
      = 2 * yT * (y - yT) - β ^ 3 * (3 * xT ^ 2 * (x - xT)) := by ring
    _ = 2 * yT * (y - yT) - 3 * xT ^ 2 * (x - xT) := by rw [hβ]; ring

end B19F_1

import Mathlib.Tactic

namespace ECDLP.R995

variable {K : Type*} [Field K]

/-- On-curve predicate for `E_b : y^2 = x^3 + b`. -/
def OnJ0 (b x y : K) : Prop := y ^ 2 = x ^ 3 + b

/-- X-coordinate of the double of `(x1, y1)` on `E_b` (for `y1 ≠ 0`). -/
def dblX (b x1 y1 : K) : K := x1 * (x1 ^ 3 - 8 * b) / (4 * y1 ^ 2)

/-- Affine Miller tangent line at `(x1, y1)`, written as
`3*x1^2*(x-x1) + 2*y1^2`. -/
def millerTan (x1 y1 x _y : K) : K :=
  3 * x1 ^ 2 * (x - x1) + 2 * y1 ^ 2

/-- Affine Miller chord line through `(x1,y1)` and `(x2,y2)`, written as
`(y2-y1)*(x-x1) + y1*(x2-x1)`. -/
def millerChord (x1 y1 x2 y2 x _y : K) : K :=
  (y2 - y1) * (x - x1) + y1 * (x2 - x1)

/-- Vertical Miller line through `xR`, written as `x - xR`. -/
def millerVert (xR x : K) : K := x - xR

/-- Tangent line at the CM-conjugate point `(β*x1, y1)` is strictly invariant
under `(x, y) ↦ (β*x, y)` whenever `β^2 + β + 1 = 0` (hence `β^3 = 1`). -/
lemma millerTan_phi {β x1 y1 x y : K} (hβ : β ^ 2 + β + 1 = 0) :
    millerTan (β * x1) y1 (β * x) y = millerTan x1 y1 x y := by
  have hβ3 : β ^ 3 = 1 := by
    have h : (β - 1) * (β ^ 2 + β + 1) = β ^ 3 - 1 := by ring
    rw [hβ] at h
    have : β ^ 3 - 1 = 0 := by simpa using h.symm
    exact sub_eq_zero.mp this
  unfold millerTan
  have h1 : (β * x1) ^ 2 = β ^ 2 * x1 ^ 2 := by ring
  have h2 : β * x - β * x1 = β * (x - x1) := by ring
  rw [h1, h2]
  calc
    3 * (β ^ 2 * x1 ^ 2) * (β * (x - x1)) + 2 * y1 ^ 2
        = 3 * (β ^ 2 * β) * (x1 ^ 2 * (x - x1)) + 2 * y1 ^ 2 := by ring
    _ = 3 * β ^ 3 * (x1 ^ 2 * (x - x1)) + 2 * y1 ^ 2 := by ring
    _ = 3 * x1 ^ 2 * (x - x1) + 2 * y1 ^ 2 := by rw [hβ3]; ring

/-- The Miller chord is exactly `β`-equivariant under the CM map. -/
lemma millerChord_phi {β x1 y1 x2 y2 x y : K} :
    millerChord (β * x1) y1 (β * x2) y2 (β * x) y
      = β * millerChord x1 y1 x2 y2 x y := by
  unfold millerChord
  have h1 : (y2 - y1) * (β * x - β * x1)
      = β * ((y2 - y1) * (x - x1)) := by ring
  have h2 : y1 * (β * x2 - β * x1)
      = β * (y1 * (x2 - x1)) := by ring
  rw [h1, h2]
  ring

/-- The vertical Miller line is exactly `β`-equivariant. -/
lemma millerVert_phi {β xR x : K} :
    millerVert (β * xR) (β * x) = β * millerVert xR x := by
  unfold millerVert
  ring

/-- The Miller chord-over-vertical ratio is CM-invariant for `β ≠ 0`. -/
lemma millerRatio_phi {β x1 y1 x2 y2 xR x y : K}
    (hβ0 : β ≠ 0) :
    millerChord (β * x1) y1 (β * x2) y2 (β * x) y
        / millerVert (β * xR) (β * x)
      = millerChord x1 y1 x2 y2 x y / millerVert xR x := by
  rw [millerChord_phi, millerVert_phi]
  field_simp [hβ0]

/-- Miller tangent line is invariant under negation of both `y`-coordinates. -/
lemma millerTan_negate {x1 y1 x y : K} :
    millerTan x1 (-y1) x (-y) = millerTan x1 y1 x y := by
  unfold millerTan
  ring

/-- Miller chord line is odd under simultaneous negation of both points. -/
lemma millerChord_negate {x1 y1 x2 y2 x y : K} :
    millerChord x1 (-y1) x2 (-y2) x (-y)
      = -millerChord x1 y1 x2 y2 x y := by
  unfold millerChord
  ring

/-- R995 Step 2 (`H2 K`): exact CM `φ`-invariance of the `a = 0` Miller
tangent line, exact `β`-equivariance of the chord and vertical lines,
invariance of the chord-over-vertical ratio for `β ≠ 0`, and exact
negation equivariance. -/
def H2 (K : Type*) [Field K] : Prop :=
  (∀ (β x1 y1 x y : K), β ^ 2 + β + 1 = 0 →
    millerTan (β * x1) y1 (β * x) y = millerTan x1 y1 x y) ∧
  (∀ (β x1 y1 x2 y2 x y : K), β ^ 2 + β + 1 = 0 →
    millerChord (β * x1) y1 (β * x2) y2 (β * x) y
      = β * millerChord x1 y1 x2 y2 x y) ∧
  (∀ (β xR x : K), β ^ 2 + β + 1 = 0 →
    millerVert (β * xR) (β * x) = β * millerVert xR x) ∧
  (∀ (β x1 y1 x2 y2 xR x y : K), β ^ 2 + β + 1 = 0 → β ≠ 0 →
    millerChord (β * x1) y1 (β * x2) y2 (β * x) y
        / millerVert (β * xR) (β * x)
      = millerChord x1 y1 x2 y2 x y / millerVert xR x) ∧
  (∀ (x1 y1 x y : K),
    millerTan x1 (-y1) x (-y) = millerTan x1 y1 x y) ∧
  (∀ (x1 y1 x2 y2 x y : K),
    millerChord x1 (-y1) x2 (-y2) x (-y)
      = -millerChord x1 y1 x2 y2 x y)

/-- Machine-checked proof of `H2 K` for an arbitrary field `K`. -/
theorem H2_proved (K : Type*) [Field K] : H2 K := by
  constructor
  · intro β x1 y1 x y hβ
    exact millerTan_phi hβ
  constructor
  · intro β x1 y1 x2 y2 x y hβ
    exact millerChord_phi
  constructor
  · intro β xR x hβ
    exact millerVert_phi
  constructor
  · intro β x1 y1 x2 y2 xR x y hβ hβ0
    exact millerRatio_phi hβ0
  constructor
  · intro x1 y1 x y
    exact millerTan_negate
  · intro x1 y1 x2 y2 x y
    exact millerChord_negate

end ECDLP.R995

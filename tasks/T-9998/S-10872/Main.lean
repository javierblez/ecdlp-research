import Mathlib.Tactic

/-!
# T-9998 / R995 Step 1: a = 0 Miller tangent and chord divisor factorizations

Standalone Lean 4 module in namespace `ECDLP.R995`, over an arbitrary field `K`
with `(2 : K) ≠ 0`.  It proves the four identities required by `ECDLP.R995.H1`:

1. tangent divisor factorization,
2. tangent zero-locus vanishing at `P1` and at `-(2*P1)`,
3. chord divisor factorization for two distinct points,
4. chord line vanishing at `P1`, `P2`, and `-(P1+P2)`.

No `sorry`, no custom axioms, no `native_decide`.
-/

namespace ECDLP.R995

variable {K : Type*} [Field K]

/-- The point `(x,y)` lies on the j = 0 curve `E_b : y^2 = x^3 + b`. -/
def OnJ0 (b x y : K) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- X-coordinate of the doubling `2*(x1,y1)` on `E_b`. -/
def dblX (b x1 y1 : K) : K :=
  x1 * (x1 ^ 3 - 8 * b) / (4 * y1 ^ 2)

/-- Y-coordinate of the doubling `2*(x1,y1)` on `E_b`. -/
def dblY (b x1 y1 : K) : K :=
  (3 * x1 ^ 2 / (2 * y1)) * (x1 - dblX b x1 y1) - y1

/-- Affine Miller tangent line at `(x1,y1)`, written as
`3*x1^2*(x-x1) - 2*y1*y + 2*y1^2 = 0`. -/
def millerTan (x1 y1 x y : K) : K :=
  3 * x1 ^ 2 * (x - x1) - 2 * y1 * y + 2 * y1 ^ 2

/-- X-coordinate of the chord sum `P1 + P2` for distinct x-coordinates. -/
def addX (x1 y1 x2 y2 : K) : K :=
  ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2

/-- Y-coordinate of the chord sum `P1 + P2` for distinct x-coordinates. -/
def addY (x1 y1 x2 y2 : K) : K :=
  ((y2 - y1) / (x2 - x1)) * (x1 - addX x1 y1 x2 y2) - y1

/-- Affine Miller chord line through `(x1,y1)` and `(x2,y2)`, written as
`(x2-x1)*y - ((y2-y1)*(x-x1) + y1*(x2-x1)) = 0`. -/
def millerChord (x1 y1 x2 y2 x y : K) : K :=
  (x2 - x1) * y - ((y2 - y1) * (x - x1) + y1 * (x2 - x1))

/-- The four identities of R995 Step 1 (`H1 K`), stated under the standing
hypothesis `(2 : K) ≠ 0`. -/
def H1 (K : Type*) [Field K] : Prop :=
  (2 : K) ≠ 0 →
    (∀ (b x1 y1 x : K),
      OnJ0 b x1 y1 → y1 ≠ 0 →
        4 * y1 ^ 2 * (x ^ 3 + b)
          - (3 * x1 ^ 2 * (x - x1) + 2 * y1 ^ 2) ^ 2
        = 4 * y1 ^ 2 * (x - x1) ^ 2 * (x - dblX b x1 y1))
    ∧ (∀ (b x1 y1 : K),
        OnJ0 b x1 y1 → y1 ≠ 0 →
          millerTan x1 y1 x1 y1 = 0 ∧
          millerTan x1 y1 (dblX b x1 y1) (-dblY b x1 y1) = 0)
    ∧ (∀ (b x1 y1 x2 y2 x : K),
        OnJ0 b x1 y1 → OnJ0 b x2 y2 → x2 ≠ x1 →
          (x2 - x1) ^ 2 * (x ^ 3 + b)
            - ((y2 - y1) * (x - x1) + y1 * (x2 - x1)) ^ 2
          = (x2 - x1) ^ 2 * (x - x1) * (x - x2)
              * (x - addX x1 y1 x2 y2))
    ∧ (∀ (b x1 y1 x2 y2 : K),
        OnJ0 b x1 y1 → OnJ0 b x2 y2 → x2 ≠ x1 →
          millerChord x1 y1 x2 y2 x1 y1 = 0 ∧
          millerChord x1 y1 x2 y2 x2 y2 = 0 ∧
          millerChord x1 y1 x2 y2 (addX x1 y1 x2 y2) (-addY x1 y1 x2 y2) = 0)

/-- Tangent divisor factorization. -/
theorem tan_div_factorization (b x1 y1 x : K)
    (h1 : OnJ0 b x1 y1) (hy : y1 ≠ 0) (h2 : (2 : K) ≠ 0) :
    4 * y1 ^ 2 * (x ^ 3 + b)
        - (3 * x1 ^ 2 * (x - x1) + 2 * y1 ^ 2) ^ 2
      = 4 * y1 ^ 2 * (x - x1) ^ 2 * (x - dblX b x1 y1) := by
  unfold dblX
  have h4 : (4 : K) ≠ 0 := by
    have h4eq : (4 : K) = (2 : K) ^ 2 := by norm_num
    rw [h4eq]
    exact pow_ne_zero 2 h2
  have h1' : y1 ^ 2 = x1 ^ 3 + b := h1
  field_simp [hy, h4]
  rw [h1']
  ring

/-- Tangent line vanishes at `(x1,y1)` and at the third tangent intersection
`(dblX b x1 y1, -dblY b x1 y1)`. -/
theorem tan_zero_locus (b x1 y1 : K)
    (_h1 : OnJ0 b x1 y1) (hy : y1 ≠ 0) (h2 : (2 : K) ≠ 0) :
    millerTan x1 y1 x1 y1 = 0 ∧
    millerTan x1 y1 (dblX b x1 y1) (-dblY b x1 y1) = 0 := by
  have h2y : (2 * y1) ≠ 0 := mul_ne_zero h2 hy
  unfold millerTan
  constructor
  · ring
  · unfold dblY
    field_simp [h2y]
    ring

/-- Chord divisor factorization for two distinct x-coordinates. -/
theorem chord_div_factorization (b x1 y1 x2 y2 x : K)
    (h1 : OnJ0 b x1 y1) (h2pt : OnJ0 b x2 y2) (hx : x2 ≠ x1) :
    (x2 - x1) ^ 2 * (x ^ 3 + b)
        - ((y2 - y1) * (x - x1) + y1 * (x2 - x1)) ^ 2
      = (x2 - x1) ^ 2 * (x - x1) * (x - x2)
          * (x - addX x1 y1 x2 y2) := by
  unfold addX
  have hx2 : (x2 - x1) ≠ 0 := sub_ne_zero.mpr hx
  have h1' : y1 ^ 2 = x1 ^ 3 + b := h1
  have h2' : y2 ^ 2 = x2 ^ 3 + b := h2pt
  field_simp [hx2]
  ring_nf
  rw [h1', h2']
  ring

/-- Chord line vanishes at `P1`, `P2`, and `-(P1+P2)`. -/
theorem chord_zero_locus (b x1 y1 x2 y2 : K)
    (_h1 : OnJ0 b x1 y1) (_h2pt : OnJ0 b x2 y2) (hx : x2 ≠ x1) :
    millerChord x1 y1 x2 y2 x1 y1 = 0 ∧
    millerChord x1 y1 x2 y2 x2 y2 = 0 ∧
    millerChord x1 y1 x2 y2 (addX x1 y1 x2 y2) (-addY x1 y1 x2 y2) = 0 := by
  have hx2 : (x2 - x1) ≠ 0 := sub_ne_zero.mpr hx
  constructor
  · unfold millerChord
    ring
  constructor
  · unfold millerChord
    ring
  · unfold millerChord
    unfold addY
    unfold addX
    field_simp [hx2]
    ring

/-- R995 Step 1 (`H1 K`): all four identities for every field `K` with
`(2 : K) ≠ 0`. -/
theorem H1_proved (K : Type*) [Field K] : H1 K := by
  intro h2
  constructor
  · intro b x1 y1 x h1 hy
    exact tan_div_factorization b x1 y1 x h1 hy h2
  constructor
  · intro b x1 y1 h1 hy
    exact tan_zero_locus b x1 y1 h1 hy h2
  constructor
  · intro b x1 y1 x2 y2 x h1 h2pt hx
    exact chord_div_factorization b x1 y1 x2 y2 x h1 h2pt hx
  · intro b x1 y1 x2 y2 h1 h2pt hx
    exact chord_zero_locus b x1 y1 x2 y2 h1 h2pt hx

/-- Convenience alias for the R995 Step 1 contract. -/
theorem h1_proof (K : Type*) [Field K] : H1 K :=
  H1_proved K

end ECDLP.R995
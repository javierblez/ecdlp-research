import Mathlib.Tactic

/-!
# T-9105 (`ECDLP.R388.H1`): general Semaev `f_3` symmetry and chord vanishing

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R388

/-- General Semaev third summation polynomial for `y^2 = x^3 + a*x + b`. -/
def f3 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 -
    2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3 +
    (x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)

/-- Curve membership predicate `y^2 = x^3 + a*x + b`. -/
def onCurve {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- Cleared-denominator chord-addition x numerator
`X3 = (y2-y1)^2 - (x1+x2)*(x2-x1)^2`. -/
def chordX3 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2

/-- **`ECDLP.R388.H1`**:
1. `f3` is invariant under `x1 <-> x2` and `x2 <-> x3` (hence S3-symmetric);
2. cleaned-denominator chord-addition vanishing: for points on
   `y^2 = x^3 + a*x + b`, if `(x1-x2)^2 * x3 = chordX3`, then
   `(x1-x2)^2 * f3(a,b,x1,x2,x3) = 0`;
3. over a field with `x1 != x2`, the same hypothesis gives
   `f3(a,b,x1,x2,x3) = 0`. -/
theorem H1 {R : Type*} [CommRing R] :
    (∀ (a b x1 x2 x3 : R),
      f3 a b x1 x2 x3 = f3 a b x2 x1 x3 ∧
      f3 a b x1 x2 x3 = f3 a b x1 x3 x2) ∧
    (∀ (a b x1 y1 x2 y2 x3 : R),
      onCurve a b x1 y1 → onCurve a b x2 y2 →
      (x1 - x2) ^ 2 * x3 = chordX3 x1 y1 x2 y2 →
      (x1 - x2) ^ 2 * f3 a b x1 x2 x3 = 0) := by
  constructor
  · intro a b x1 x2 x3
    constructor
    · unfold f3
      ring
    · unfold f3
      ring
  · intro a b x1 y1 x2 y2 x3 h1 h2 hchord
    unfold onCurve at h1 h2
    have h14 : y1 ^ 4 = (x1 ^ 3 + a * x1 + b) ^ 2 := by
      calc y1 ^ 4 = (y1 ^ 2) ^ 2 := by ring
        _ = (x1 ^ 3 + a * x1 + b) ^ 2 := by rw [h1]
    have h24 : y2 ^ 4 = (x2 ^ 3 + a * x2 + b) ^ 2 := by
      calc y2 ^ 4 = (y2 ^ 2) ^ 2 := by ring
        _ = (x2 ^ 3 + a * x2 + b) ^ 2 := by rw [h2]
    have hprod : (x1 - x2) ^ 2 * f3 a b x1 x2 x3 =
        ((x1 - x2) ^ 2 * x3 - chordX3 x1 y1 x2 y2) *
          ((x1 - x2) ^ 2 * x3 -
            ((y2 + y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2)) := by
      unfold f3 chordX3
      ring_nf
      rw [h14, h24, h1, h2]
      ring
    rw [hprod, hchord, sub_self, zero_mul]

/-- Field corollary: if `x1 != x2`, the same cleared chord coordinate gives
`f3(a,b,x1,x2,x3) = 0`. -/
theorem f3_chord_zero_field {K : Type*} [Field K]
    (a b x1 y1 x2 y2 x3 : K) (h12 : x1 - x2 ≠ 0)
    (h1 : onCurve a b x1 y1) (h2 : onCurve a b x2 y2)
    (hchord : (x1 - x2) ^ 2 * x3 = chordX3 x1 y1 x2 y2) :
    f3 a b x1 x2 x3 = 0 := by
  have hz := H1.2 a b x1 y1 x2 y2 x3 h1 h2 hchord
  have hd2 : (x1 - x2) ^ 2 ≠ 0 := pow_ne_zero 2 h12
  exact (mul_eq_zero.mp hz).resolve_left hd2

end ECDLP.R388

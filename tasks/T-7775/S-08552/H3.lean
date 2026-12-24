import Mathlib

namespace ECDLP.R984

/-- The shifted constant `b'` determined by a purported point `(x, y)`. -/
def shiftedB {F : Type*} [Field F] (a x y : F) : F := y ^ 2 - x ^ 3 - a * x

/-- H3(1): a point determines a unique curve constant `b'`, and validation of
`(x,y)` against `y^2 = x^3 + a*x + b` is equivalent to `b' = b`. -/
theorem b_shift_validation {F : Type*} [Field F] (a b x y : F) :
    y ^ 2 = x ^ 3 + a * x + shiftedB a x y ∧
      (y ^ 2 = x ^ 3 + a * x + b ↔ shiftedB a x y = b) := by
  constructor
  · unfold shiftedB
    ring
  · constructor
    · intro h
      unfold shiftedB
      linear_combination h
    · intro h
      rw [← h]
      unfold shiftedB
      ring

/-- H3(2): the short-Weierstrass chord formula is independent of `b`; if
`P1, P2` lie on the same `b'`-curve with `x1 != x2`, the chord point lies on
the same curve. -/
theorem chord_b_independent {F : Type*} [Field F] (a b' x1 y1 x2 y2 : F)
    (hx : x1 ≠ x2)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b')
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b') :
    let lam := (y2 - y1) / (x2 - x1)
    let x3 := lam ^ 2 - x1 - x2
    let y3 := lam * (x1 - x3) - y1
    y3 ^ 2 = x3 ^ 3 + a * x3 + b' := by
  dsimp
  have hxne : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hx1 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  field_simp [hxne]
  linear_combination (-2*a^2*x1*x2 + 9*a^2*x2^2 - 2*a*b'*x1 + 7*a*b'*x2 + 2*a*x1^3*x2 - 9*a*x1^2*x2^2 + 13*a*x1*x2^3 + 2*a*x1*y2^2 - a*x2^4 + a*x2*y1^2 + 2*a*x2*y1*y2 - 10*a*x2*y2^2 - 2*b'^2 + 2*b'*x1^3 - 9*b'*x1^2*x2 + 15*b'*x1*x2^2 - 12*b'*x2^3 + b'*y1^2 + 2*b'*y1*y2 + b'*y2^2 - x1^6 + 3*x1^5*x2 - 8*x1^3*x2^3 + x1^3*y1^2 - 2*x1^3*y1*y2 - x1^3*y2^2 + 6*x1^2*x2^4 - 3*x1^2*x2*y1^2 + 6*x1^2*x2*y1*y2 + 6*x1^2*x2*y2^2 + 6*x1*x2^5 + 3*x1*x2^2*y1^2 - 6*x1*x2^2*y1*y2 - 12*x1*x2^2*y2^2 - 8*x2^6 + 4*x2^3*y1*y2 + 8*x2^3*y2^2 - y1^2*y2^2 - 2*y1*y2^3 + y2^4) * h1 + (2*a^2*x1^2 - 9*a^2*x1*x2 + 4*a*b'*x1 - 9*a*b'*x2 - 15*a*x1^2*x2^2 + 10*a*x1*x2^3 - 3*a*x1*y1^2 - 2*a*x1*y1*y2 + a*x1*y2^2 + 9*a*x2*y1^2 + 2*b'^2 + 9*b'*x1^2*x2 - 15*b'*x1*x2^2 + 10*b'*x2^3 - 3*b'*y1^2 - 2*b'*y1*y2 + b'*y2^2 - 6*x1^2*x2*y1^2 - 6*x1^2*x2*y1*y2 + 3*x1^2*x2*y2^2 + 3*x1*x2^5 + 12*x1*x2^2*y1^2 + 6*x1*x2^2*y1*y2 - 3*x1*x2^2*y2^2 - x2^6 - 9*x2^3*y1^2 - 2*x2^3*y1*y2 + x2^3*y2^2 + y1^4 + 2*y1^3*y2 - y1^2*y2^2) * h2

/-- H3(3): if `d` is a non-square and `rhs != 0`, then a twist coordinate
`d*y^2 = rhs` can never be a square root of `rhs` on the original curve. -/
theorem twist_not_square {F : Type*} [Field F] {d rhs : F}
    (hd : ∀ u : F, u ^ 2 ≠ d) (hrhs : rhs ≠ 0)
    (htw : ∃ y : F, d * y ^ 2 = rhs) :
    ∀ z : F, z ^ 2 ≠ rhs := by
  rintro z hz
  obtain ⟨y, hy⟩ := htw
  have hy0 : y ≠ 0 := by
    intro h0
    subst h0
    simp at hy
    exact hrhs hy.symm
  have hz0 : z ≠ 0 := by
    intro h0
    subst h0
    simp at hz
    exact hrhs hz.symm
  apply hd (z / y)
  field_simp [hy0]
  rw [hz]
  rw [← hy]
  ring

/-- Prime-field corollary of H3(3) for odd primes and non-square twist
parameters. -/
theorem twist_not_square_zmod {p : ℕ} [Fact p.Prime] (_hp2 : p ≠ 2)
    {d rhs : ZMod p}
    (hd : ∀ u : ZMod p, u ^ 2 ≠ d) (hrhs : rhs ≠ 0)
    (htw : ∃ y : ZMod p, d * y ^ 2 = rhs) :
    ∀ z : ZMod p, z ^ 2 ≠ rhs :=
  twist_not_square hd hrhs htw

/-- H3 packaged: unique validation constant, b-independent chord addition, and
twist-coordinate exclusion on prime fields. -/
theorem H3 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (∀ (a b x y : ZMod p),
        y ^ 2 = x ^ 3 + a * x + shiftedB a x y ∧
          (y ^ 2 = x ^ 3 + a * x + b ↔ shiftedB a x y = b)) ∧
    (∀ (a b' x1 y1 x2 y2 : ZMod p), x1 ≠ x2 →
        y1 ^ 2 = x1 ^ 3 + a * x1 + b' →
        y2 ^ 2 = x2 ^ 3 + a * x2 + b' →
        let lam := (y2 - y1) / (x2 - x1)
        let x3 := lam ^ 2 - x1 - x2
        let y3 := lam * (x1 - x3) - y1
        y3 ^ 2 = x3 ^ 3 + a * x3 + b') ∧
    (∀ d rhs : ZMod p, (∀ u : ZMod p, u ^ 2 ≠ d) → rhs ≠ 0 →
        (∃ y : ZMod p, d * y ^ 2 = rhs) →
        ∀ z : ZMod p, z ^ 2 ≠ rhs) := by
  refine ⟨fun a b x y => b_shift_validation a b x y, ?_, ?_⟩
  · intro a b' x1 y1 x2 y2 hx h1 h2
    exact chord_b_independent a b' x1 y1 x2 y2 hx h1 h2
  · intro d rhs hd hrhs htw
    exact twist_not_square_zmod hp2 hd hrhs htw

end ECDLP.R984

import Mathlib.Tactic

/-!
# R980: affine chord-addition characteristic identity on j = 0 curves

For any field `K` and primitive cube root of unity `β` (`β^2 + β + 1 = 0`),
the affine chord sum of `(β*x, y)` and `(β^2*x, y)` is `(x, -y)`, provided
`β^2*x - β*x ≠ 0` (so the two points are distinct and the secant slope exists).

The slope of the secant through the two points is
`(y - y) / (β^2*x - β*x) = 0`, hence the x-coordinate of the sum is
`-β*x - β^2*x = -(β + β^2)*x = x` and the y-coordinate is `0 * (...) - y = -y`.
-/

namespace R980

variable {K : Type*} [Field K]

/-- Affine secant slope of `(x1, y1)` and `(x2, y2)`, when `x1 ≠ x2`. -/
def chordSlope (x1 y1 x2 y2 : K) : K :=
  (y2 - y1) / (x2 - x1)

/-- Affine x-coordinate of the chord sum of `(x1, y1)` and `(x2, y2)`. -/
def chordAddX (x1 y1 x2 y2 : K) : K :=
  let m := chordSlope x1 y1 x2 y2
  m ^ 2 - x1 - x2

/-- Affine y-coordinate of the chord sum of `(x1, y1)` and `(x2, y2)`. -/
def chordAddY (x1 y1 x2 y2 : K) : K :=
  let m := chordSlope x1 y1 x2 y2
  let x3 := m ^ 2 - x1 - x2
  m * (x1 - x3) - y1

/-- R980.H3: the characteristic chord identity `φ(P) + φ²(P) = -P`
for the order-three automorphism `φ(x, y) = (β*x, y)` on a j = 0 curve. -/
def H3 (K : Type*) [Field K] : Prop :=
  ∀ (β x y : K), β ^ 2 + β + 1 = 0 → β ^ 2 * x - β * x ≠ 0 →
    chordAddX (β * x) y (β ^ 2 * x) y = x ∧
      chordAddY (β * x) y (β ^ 2 * x) y = -y

/-- Proof of R980.H3 by direct field arithmetic. -/
theorem h3_proof {K : Type*} [Field K] : H3 K := by
  intro β x y hβ hden
  have hsum : β + β ^ 2 = -1 := by
    have h4 : β ^ 2 + β + 1 = 0 := by
      simpa [add_assoc, add_comm, add_left_comm] using hβ
    have h5 : β ^ 2 + β = -1 := by
      rw [eq_neg_iff_add_eq_zero]
      simpa [add_assoc] using h4
    simpa [add_comm] using h5
  have hslope : chordSlope (β * x) y (β ^ 2 * x) y = 0 := by
    unfold chordSlope
    field_simp [hden]
    ring
  have hdx : chordAddX (β * x) y (β ^ 2 * x) y = x := by
    unfold chordAddX
    rw [hslope]
    have hcalc : (0 : K) ^ 2 - β * x - β ^ 2 * x = x := by
      calc
        (0 : K) ^ 2 - β * x - β ^ 2 * x = -(β + β ^ 2) * x := by ring
        _ = 1 * x := by rw [hsum]; ring
        _ = x := by ring
    exact hcalc
  have hdy : chordAddY (β * x) y (β ^ 2 * x) y = -y := by
    unfold chordAddY
    rw [hslope]
    ring
  exact ⟨hdx, hdy⟩

end R980

/-- Convenience alias: the R980.H3 contract, stated at the top level. -/
theorem h3_proof' {K : Type*} [Field K] : R980.H3 K := R980.h3_proof

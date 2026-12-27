import Mathlib

/-!
# T-9716 / R981 Step 2: Vieta factorization and roots of the j=0 Semaev S_3

This standalone module proves, over an arbitrary field `K`, the exact
chord-addition factorization of the j=0 specialization of the third Semaev
summation polynomial

  `S_3(b; x1, x2, X) = e2^2 - 4*e1*(e3 + b)`,

where `e1 = x1+x2+X`, `e2 = x1*x2+x1*X+x2*X`, `e3 = x1*x2*X`, for two distinct
points `P1 = (x1,y1)` and `P2 = (x2,y2)` on `E_b : y^2 = x^3 + b`.

The factorization is

  `S_3(b; x1, x2, X) = (x1-x2)^2 * (X - x(P1+P2)) * (X - x(P1-P2))`,

and consequently the exact root characterization

  `S_3(b; x1, x2, X) = 0  <=>  X = x(P1+P2) or X = x(P1-P2)`.

No unproved placeholders, no custom axioms, and no ordering assumptions on `K` are used.
-/

namespace ECDLP.R981

variable {K : Type*} [Field K]

/-- The point `(x,y)` lies on the j=0 curve `E_b : y^2 = x^3 + b`. -/
def OnJ0 (b x y : K) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- The j=0 specialization of the third Semaev summation polynomial, written
with the elementary symmetric functions of `x1, x2, X`. -/
def semaev3 (b x1 x2 X : K) : K :=
  (x1 * x2 + x1 * X + x2 * X) ^ 2 - 4 * (x1 + x2 + X) * (x1 * x2 * X + b)

/-- The x-coordinate of the chord sum `P1 + P2` for distinct x-coordinates. -/
def addX (x1 y1 x2 y2 : K) : K :=
  ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2

/-- Exact Vieta factorization of `semaev3` over the two chord-sum x-coordinates. -/
theorem semaev3_factor (b x1 x2 X y1 y2 : K) (hx : x1 ≠ x2)
    (h1 : OnJ0 b x1 y1) (h2 : OnJ0 b x2 y2) :
    semaev3 b x1 x2 X =
      (x1 - x2) ^ 2 * (X - addX x1 y1 x2 y2) * (X - addX x1 y1 x2 (-y2)) := by
  unfold semaev3 addX
  have hden : (x2 - x1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hx))
  have h1sq : y1 ^ 2 = x1 ^ 3 + b := h1
  have h2sq : y2 ^ 2 = x2 ^ 3 + b := h2
  have h1four : y1 ^ 4 = (x1 ^ 3 + b) ^ 2 := by
    calc y1 ^ 4 = y1 ^ 2 * y1 ^ 2 := by ring
      _ = (x1 ^ 3 + b) * (x1 ^ 3 + b) := by rw [h1sq]
      _ = (x1 ^ 3 + b) ^ 2 := by ring
  have h2four : y2 ^ 4 = (x2 ^ 3 + b) ^ 2 := by
    calc y2 ^ 4 = y2 ^ 2 * y2 ^ 2 := by ring
      _ = (x2 ^ 3 + b) * (x2 ^ 3 + b) := by rw [h2sq]
      _ = (x2 ^ 3 + b) ^ 2 := by ring
  field_simp [hden]
  ring_nf
  rw [h1four, h2four, h1sq, h2sq]
  ring

/-- Exact root characterization of `semaev3` for distinct `x1, x2`. -/
theorem semaev3_roots (b x1 x2 X y1 y2 : K) (hx : x1 ≠ x2)
    (h1 : OnJ0 b x1 y1) (h2 : OnJ0 b x2 y2) :
    semaev3 b x1 x2 X = 0 ↔
      X = addX x1 y1 x2 y2 ∨ X = addX x1 y1 x2 (-y2) := by
  rw [semaev3_factor b x1 x2 X y1 y2 hx h1 h2]
  have hx2 : (x1 - x2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
  rw [mul_eq_zero, mul_eq_zero]
  simp [hx2, sub_eq_zero]

/-- The full `R981.H2` statement: factorization and root characterization for
all `b`, distinct `x1, x2`, and on-curve `y1, y2`. -/
def H2 (K : Type*) [Field K] : Prop :=
  ∀ (b x1 x2 X y1 y2 : K),
    x1 ≠ x2 → OnJ0 b x1 y1 → OnJ0 b x2 y2 →
      (semaev3 b x1 x2 X =
        (x1 - x2) ^ 2 * (X - addX x1 y1 x2 y2) * (X - addX x1 y1 x2 (-y2))) ∧
      (semaev3 b x1 x2 X = 0 ↔
        X = addX x1 y1 x2 y2 ∨ X = addX x1 y1 x2 (-y2))

/-- Machine-checkable target contract: `H2 K` for every field `K`. -/
theorem h2_proof {K : Type*} [Field K] : H2 K := by
  intro b x1 x2 X y1 y2 hx h1 h2
  exact ⟨semaev3_factor b x1 x2 X y1 y2 hx h1 h2,
         semaev3_roots b x1 x2 X y1 y2 hx h1 h2⟩

end ECDLP.R981

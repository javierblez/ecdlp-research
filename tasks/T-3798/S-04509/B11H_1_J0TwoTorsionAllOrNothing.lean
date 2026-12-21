import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B11H_1

/-- Complete 2-torsion cubic splitting on ordinary `j = 0` curves (`w^2 + w + 1 = 0`):
    if ONE rational 2-torsion point `(x0, 0)` exists (`x0^3 = -b`), then `x^3 + b` splits
    completely over `R` into `(x - x0)*(x - w*x0)*(x - w^2*x0)`, producing all three 2-torsion points. -/
theorem j0_2torsion_complete_split {R : Type*} [CommRing R] (b w x0 x : R)
    (hw : w ^ 2 + w + 1 = 0) (hx0 : x0 ^ 3 = -b) :
    (x - x0) * (x - w * x0) * (x - w ^ 2 * x0) = x ^ 3 + b := by
  have hw3 : w ^ 3 = 1 := by
    calc w ^ 3 = (w - 1) * (w ^ 2 + w + 1) + 1 := by ring
      _ = (w - 1) * 0 + 1 := by rw [hw]
      _ = 1 := by ring
  calc (x - x0) * (x - w * x0) * (x - w ^ 2 * x0)
      = x ^ 3 - x ^ 2 * x0 * (w ^ 2 + w + 1) + x * x0 ^ 2 * w * (w ^ 2 + w + 1) - w ^ 3 * x0 ^ 3 := by ring
    _ = x ^ 3 - x ^ 2 * x0 * 0 + x * x0 ^ 2 * w * 0 - 1 * (-b) := by rw [hw, hw3, hx0]
    _ = x ^ 3 + b := by ring

/-- Pairwise distinctness of the three 2-torsion `x`-coordinates `x0, w*x0, w^2*x0` over any
    integral domain `R` with `x0 ≠ 0` and primitive cube root `w` (`w^2 + w + 1 = 0`, `w ≠ 1`),
    certifying full rational 2-torsion `|E[2](F_p)| = 4` (hence `4 ∣ #E(F_p)`). -/
theorem j0_2torsion_three_distinct {R : Type*} [CommRing R] [IsDomain R] (w x0 : R)
    (hw : w ^ 2 + w + 1 = 0) (hw1 : w ≠ 1) (hx0 : x0 ≠ 0) :
    x0 ≠ w * x0 ∧ x0 ≠ w ^ 2 * x0 ∧ w * x0 ≠ w ^ 2 * x0 := by
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0] at hw
    have : (1 : R) = 0 := by simpa using hw
    exact one_ne_zero this
  have hw2ne1 : w ^ 2 ≠ 1 := by
    intro h2
    have hmul : (w - 1) * (w + 1) = 0 := by
      calc (w - 1) * (w + 1) = w ^ 2 - 1 := by ring
        _ = 1 - 1 := by rw [h2]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hmul with h1 | hm1
    · exact hw1 (sub_eq_zero.mp h1)
    · have hwm1 : w = -1 := eq_neg_of_add_eq_zero_left hm1
      rw [hwm1] at hw
      have : (1 : R) = 0 := by
        calc (1 : R) = (-1 : R) ^ 2 + (-1 : R) + 1 := by ring
          _ = 0 := hw
      exact one_ne_zero this
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have : (1 - w) * x0 = 0 := by
      calc (1 - w) * x0 = x0 - w * x0 := by ring
        _ = 0 := sub_eq_zero.mpr h
    exact hw1 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hx0)).symm
  · intro h
    have : (1 - w ^ 2) * x0 = 0 := by
      calc (1 - w ^ 2) * x0 = x0 - w ^ 2 * x0 := by ring
        _ = 0 := sub_eq_zero.mpr h
    exact hw2ne1 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hx0)).symm
  · intro h
    have : w * (1 - w) * x0 = 0 := by
      calc w * (1 - w) * x0 = w * x0 - w ^ 2 * x0 := by ring
        _ = 0 := sub_eq_zero.mpr h
    have h1w : (1 - w) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hx0)).resolve_left hw0
    exact hw1 (sub_eq_zero.mp h1w).symm

end B11H_1

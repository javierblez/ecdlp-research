import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Multi-atom heavy-hitter checking

Finite expected-work formula and descending-mass optimality for known heavy atoms.
`C` is total residual work, including all failed atom checks.  Adaptivity is
handled by its path decomposition as a finite mixture of fixed orders.
-/
namespace MultiAtom

open Equiv Equiv.Perm Finset Function

/-- Expected number of atom checks charged at a successful atom, in checking order `p`. -/
def atomCheckCost {m : ℕ} (p : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ((i.val : ℝ) + 1) * p i

/-- Probability mass falling through every known atom. -/
def tailMass {m : ℕ} (p : Fin m → ℝ) : ℝ := 1 - ∑ i : Fin m, p i

/-- Total expected work: atom successes plus the residual tail. -/
def expectedWork {m : ℕ} (p : Fin m → ℝ) (C : ℝ) : ℝ :=
  atomCheckCost p + tailMass p * C

lemma tailMass_comp_perm {m : ℕ} (p : Fin m → ℝ) (σ : Perm (Fin m)) :
    tailMass (p ∘ σ) = tailMass p := by
  unfold tailMass
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ p]

/-- The check index is strictly increasing, hence monotone. -/
lemma checkIndex_monotone {m : ℕ} : Monotone (fun i : Fin m => (i.val : ℝ) + 1) := by
  intro i j hij
  have hv : i.val ≤ j.val := hij
  exact add_le_add_left (by exact_mod_cast hv) 1

/-- Rearrangement: descending atom masses minimize expected atom-check cost. -/
theorem atomCheckCost_le_of_antitone {m : ℕ} {p : Fin m → ℝ}
    (hp : Antitone p) (σ : Perm (Fin m)) :
    atomCheckCost p ≤ atomCheckCost (p ∘ σ) := by
  have h := (checkIndex_monotone.antivary hp).sum_smul_le_sum_smul_comp_perm (σ := σ)
  simpa only [atomCheckCost, Function.comp_apply, smul_eq_mul] using h

/-- Total expected work is minimized by descending atom masses. -/
theorem expectedWork_le_of_antitone {m : ℕ} {p : Fin m → ℝ}
    (hp : Antitone p) (C : ℝ) (σ : Perm (Fin m)) :
    expectedWork p C ≤ expectedWork (p ∘ σ) C := by
  unfold expectedWork
  rw [tailMass_comp_perm]
  exact add_le_add_left (atomCheckCost_le_of_antitone hp σ) _

/-- A finite path mixture of adaptive fixed-order policies.  Nonnegative weights
sum to one; each path may choose a different atom order. -/
def adaptiveWork {m α : ℕ} (weight : Fin α → ℝ)
    (order : Fin α → Perm (Fin m)) (p : Fin m → ℝ) (C : ℝ) : ℝ :=
  ∑ a : Fin α, weight a * expectedWork (p ∘ order a) C

/-- Independent-atom adaptive lower bound: no finite path mixture of fixed orders
beats the descending-mass order. -/
theorem expectedWork_le_adaptive {m α : ℕ} {p : Fin m → ℝ}
    (hp : Antitone p) (C : ℝ) (weight : Fin α → ℝ)
    (hweight_nonneg : ∀ a, 0 ≤ weight a) (hweight_sum : ∑ a, weight a = 1)
    (order : Fin α → Perm (Fin m)) :
    expectedWork p C ≤ adaptiveWork weight order p C := by
  have hterm : ∀ a : Fin α,
      weight a * expectedWork p C ≤ weight a * expectedWork (p ∘ order a) C := by
    intro a
    exact mul_le_mul_of_nonneg_left (expectedWork_le_of_antitone hp C (order a))
      (hweight_nonneg a)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin α))) (fun a _ => hterm a)
  rw [← Finset.sum_mul, hweight_sum, one_mul] at hsum
  exact hsum

/-- Exact residual-barrier form with `C = c * sqrt(r-m)`; `m` is fixed. -/
theorem adaptive_residual_sqrt_lower_bound {m α : ℕ} {p : Fin m → ℝ}
    (hp : Antitone p) (r c : ℝ) (weight : Fin α → ℝ)
    (hweight_nonneg : ∀ a, 0 ≤ weight a) (hweight_sum : ∑ a, weight a = 1)
    (order : Fin α → Perm (Fin m)) :
    atomCheckCost p + tailMass p * (c * Real.sqrt (r - m)) ≤
      adaptiveWork weight order p (c * Real.sqrt (r - m)) := by
  exact expectedWork_le_adaptive hp (c * Real.sqrt (r - m)) weight
    hweight_nonneg hweight_sum order

/-- If residual work is bounded below by `c * sqrt(r-m)`, then the descending
strategy has the corresponding explicit residual lower bound. -/
theorem descending_residual_lower_bound {m : ℕ} {p : Fin m → ℝ}
    (r c C : ℝ) (hmass : 0 ≤ tailMass p) (_hc : 0 ≤ c)
    (hC : c * Real.sqrt (r - m) ≤ C) :
    atomCheckCost p + tailMass p * (c * Real.sqrt (r - m)) ≤ expectedWork p C := by
  unfold expectedWork
  exact add_le_add_right (mul_le_mul_of_nonneg_left hC hmass) _

end MultiAtom

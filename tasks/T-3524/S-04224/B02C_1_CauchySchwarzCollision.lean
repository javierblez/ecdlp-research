import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B02C_1

open Finset

/-- Exact double-sum variance identity over any finite state space `s`:
    `∑_{i∈s} ∑_{j∈s} (w i - w j)^2 = 2 * |s| * (∑_{i∈s} (w i)^2) - 2 * (∑_{i∈s} w i)^2`. -/
theorem double_sum_sq_diff {ι : Type*} (s : Finset ι) (w : ι → ℤ) :
    ∑ i ∈ s, ∑ j ∈ s, (w i - w j) ^ 2 =
      2 * (s.card : ℤ) * (∑ i ∈ s, (w i) ^ 2) - 2 * (∑ i ∈ s, w i) ^ 2 := by
  have h1 : ∀ i ∈ s, ∑ j ∈ s, (w i - w j) ^ 2 =
      (s.card : ℤ) * (w i) ^ 2 - 2 * w i * (∑ j ∈ s, w j) + ∑ j ∈ s, (w j) ^ 2 := by
    intro i _
    have hexp : ∀ j ∈ s, (w i - w j) ^ 2 = (w i) ^ 2 - 2 * w i * w j + (w j) ^ 2 := by
      intro j _; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hmid : ∑ i ∈ s, (2 * w i * ∑ j ∈ s, w j) = 2 * (∑ i ∈ s, w i) ^ 2 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hmid]
  ring

/-- Universal walk-collision lower bound (uniform distribution minimizes collision probability):
    `(∑_{i∈s} w i)^2 ≤ |s| * ∑_{i∈s} (w i)^2`. -/
theorem collision_prob_lower_bound {ι : Type*} (s : Finset ι) (w : ι → ℤ) :
    (∑ i ∈ s, w i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (w i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (w i - w j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hid := double_sum_sq_diff s w
  linarith

end B02C_1

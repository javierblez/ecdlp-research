import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B04E_2

open Finset

/-- Weierstrass-Bernoulli product lower bound over `ℚ`:
    for any sequence `p : ℕ → ℚ` with `0 ≤ p i ≤ 1`,
    `1 - ∑ i ∈ range k, p i ≤ ∏ i ∈ range k, (1 - p i)`. -/
theorem weierstrass_prod_lower (p : ℕ → ℚ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) :
    ∀ k : ℕ, 1 - ∑ i ∈ range k, p i ≤ ∏ i ∈ range k, (1 - p i)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have ih := weierstrass_prod_lower p h0 h1 k
    have hp0 : 0 ≤ p k := h0 k
    have hp1 : 0 ≤ 1 - p k := by linarith [h1 k]
    have hsum_nn : 0 ≤ ∑ i ∈ range k, p i := Finset.sum_nonneg (fun i _ => h0 i)
    have hstep : (1 - ∑ i ∈ range k, p i) * (1 - p k) ≤
        (∏ i ∈ range k, (1 - p i)) * (1 - p k) :=
      mul_le_mul_of_nonneg_right ih hp1
    have hrem : 1 - (∑ i ∈ range k, p i + p k) ≤ (1 - ∑ i ∈ range k, p i) * (1 - p k) := by
      nlinarith
    linarith

/-- Triangular sum identity over `ℚ`: `2 * ∑ i ∈ range k, (i : ℚ) = k * (k - 1)`. -/
theorem two_mul_sum_range_rat : ∀ k : ℕ, 2 * ∑ i ∈ range k, (i : ℚ) = (k : ℚ) * ((k : ℚ) - 1)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, mul_add, two_mul_sum_range_rat k]
    push_cast
    ring

/-- Exact Shoup / birthday non-collision survival lower bound over `ℚ`:
    for any `N > 0` and `k ≤ N`, `1 - k*(k-1)/(2*N) ≤ ∏ i ∈ range k, (1 - i/N)`. -/
theorem birthday_survival_lower_bound (N k : ℕ) (hN : 0 < N) (hk : k ≤ N) :
    1 - ((k : ℚ) * ((k : ℚ) - 1)) / (2 * (N : ℚ)) ≤
      ∏ i ∈ range k, (1 - (i : ℚ) / (N : ℚ)) := by
  let p : ℕ → ℚ := fun i => if i < k then (i : ℚ) / (N : ℚ) else 0
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have h0 : ∀ i, 0 ≤ p i := by
    intro i; dsimp only [p]
    split_ifs
    · exact div_nonneg (Nat.cast_nonneg i) (le_of_lt hNpos)
    · exact le_rfl
  have h1 : ∀ i, p i ≤ 1 := by
    intro i; dsimp only [p]
    split_ifs with hi
    · have hik : i ≤ N := le_trans (le_of_lt hi) hk
      have hcast : (i : ℚ) ≤ (N : ℚ) := by exact_mod_cast hik
      exact (div_le_one hNpos).mpr hcast
    · norm_num
  have hwb := weierstrass_prod_lower p h0 h1 k
  have hsum_eq : ∑ i ∈ range k, p i = ∑ i ∈ range k, (i : ℚ) / (N : ℚ) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have : i < k := Finset.mem_range.mp hi
    simp [p, this]
  have hprod_eq : ∏ i ∈ range k, (1 - p i) = ∏ i ∈ range k, (1 - (i : ℚ) / (N : ℚ)) := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have : i < k := Finset.mem_range.mp hi
    simp [p, this]
  rw [hsum_eq, hprod_eq] at hwb
  have hsum_val : ∑ i ∈ range k, (i : ℚ) / (N : ℚ) = ((k : ℚ) * ((k : ℚ) - 1)) / (2 * (N : ℚ)) := by
    rw [← Finset.sum_div]
    have htri := two_mul_sum_range_rat k
    have hNne : (N : ℚ) ≠ 0 := ne_of_gt hNpos
    have h2Nne : (2 * (N : ℚ)) ≠ 0 := by positivity
    rw [div_eq_div_iff hNne h2Nne]
    calc
      (∑ i ∈ range k, (i : ℚ)) * (2 * (N : ℚ))
          = (2 * ∑ i ∈ range k, (i : ℚ)) * (N : ℚ) := by ring
      _ = (k : ℚ) * ((k : ℚ) - 1) * (N : ℚ) := by rw [htri]
  rw [hsum_val] at hwb
  exact hwb

end B04E_2

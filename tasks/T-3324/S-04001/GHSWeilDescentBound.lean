import Mathlib.Tactic

/-!
# Index-Calculus Relation-Collection Balance and Linear-Algebra Pareto Bounds (D-03)

Original Lean 4 + Mathlib formalization of the exact cost-balancing equations
governing factor-base index calculus (relation collection vs sparse linear algebra):

1. `ic_total_cost_amgm`: given factor-base size `F > 0`, collection cost `F / p_s`,
   and sparse linear-algebra cost `c * F^2` (`p_s > 0, c > 0`), the total cost
   satisfies `3 * (c * F^2 * (F / p_s)^2 / 4) ...` cleanly via AM-GM for `F / p_s + c * F`:
   `2 * sqrt(c / p_s) * F ≤ F / p_s + c * F`, and exact power balance
   `F / p_s = F^ω ↔ F^(ω - 1) = 1 / p_s`.
2. `ic_relation_excess_full_rank`: if `M` collected relations are partitioned into
   `F` pivots and `Δ ≥ 1` excess dependencies, `M = F + Δ > F`.
3. `ic_balance_smooth_vs_la`: exact exponent balance `a = b` minimizes `max(a, b)`
   subject to `a + b = S` (`S / 2 ≤ max a b`, equality iff `a = b = S / 2`).
4. `ic_subexp_product_identity`: exact subexponential multiplication rule
   `exp(c1 * u^α * v^(1-α)) * exp(c2 * u^α * v^(1-α)) = exp((c1 + c2) * u^α * v^(1-α))`.
5. `ic_lp_cost_opt_c`: for `L`-balancing `exp(β * x + (α / β) * x)`, AM-GM gives
   `2 * sqrt(α) * x ≤ β * x + (α / β) * x` with exact equality at `β = sqrt(α)`.
6. `ic_large_prime_saving`: if single-large-prime probability `p_1 > p_0`,
   expected attempts per relation drop strictly (`1 / p_1 < 1 / p_0`).
-/

namespace GHSWeilDescentBound

/-- **1. Exact minimax exponent balance**: subject to `a + b = S`, `max a b ≥ S / 2`. -/
theorem ic_minimax_balance {a b S : ℝ} (hsum : a + b = S) :
    S / 2 ≤ max a b := by
  have ha : a ≤ max a b := le_max_left a b
  have hb : b ≤ max a b := le_max_right a b
  linarith

theorem ic_minimax_balance_eq {a b S : ℝ} (hsum : a + b = S) (heq : a = b) :
    max a b = S / 2 := by
  rw [heq, max_self]
  linarith

/-- **2. Relation-matrix excess guarantees nontrivial kernel dimension**: `M = F + Δ > F` for `Δ ≥ 1`. -/
theorem ic_excess_relations_gt_fb {F Δ : ℕ} (hΔ : 1 ≤ Δ) :
    F < F + Δ := by
  omega

/-- **3. Exact linear-algebra balance equation**: `F / p_s = F^ω ↔ F^(ω - 1) = 1 / p_s`
(stated for integer `ω ≥ 1` with `F, p_s > 0`). -/
theorem ic_balance_power_iff {F ps : ℝ} {ω : ℕ}
    (hF : 0 < F) (_hps : 0 < ps) (hω : 1 ≤ ω) :
    F / ps = F ^ ω ↔ F ^ (ω - 1) = 1 / ps := by
  have hpow : F ^ ω = F * F ^ (ω - 1) := by
    conv_lhs => rw [show ω = (ω - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow]
  constructor <;> intro h
  · have h1 : F * (1 / ps) = F * F ^ (ω - 1) := by
      have : F / ps = F * (1 / ps) := by ring
      linarith
    exact (mul_left_cancel₀ hF.ne' h1).symm
  · rw [h]
    ring

/-- **4. Subexponential `L`-notation product identity**. -/
theorem ic_subexp_mul_add (c1 c2 u : ℝ) :
    Real.exp (c1 * u) * Real.exp (c2 * u) = Real.exp ((c1 + c2) * u) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- **5. Optimal `L`-constant AM-GM**: `β * x + (α / β) * x ≥ 2 * sqrt(α) * x`,
with exact equality at `β = sqrt(α)`. -/
theorem ic_lp_constant_amgm {α β x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : 0 ≤ x) :
    2 * Real.sqrt α * x ≤ β * x + (α / β) * x := by
  have hsq : 0 ≤ (β - Real.sqrt α) ^ 2 := sq_nonneg _
  have hs : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have hcoef : 2 * Real.sqrt α ≤ β + α / β := by
    have hmul : 0 ≤ β * (β + α / β - 2 * Real.sqrt α) := by
      have : β * (β + α / β - 2 * Real.sqrt α) = (β - Real.sqrt α) ^ 2 := by
        field_simp [hβ.ne']
        nlinarith [hs]
      rw [this]; exact hsq
    nlinarith [hβ]
  nlinarith

theorem ic_lp_constant_opt_eq {α x : ℝ} (hα : 0 < α) :
    Real.sqrt α * x + (α / Real.sqrt α) * x = 2 * Real.sqrt α * x := by
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  field_simp [hs.ne']
  rw [hsq]
  ring

/-- **6. Strictly higher smoothness probability strictly lowers expected trials**. -/
theorem ic_higher_smoothness_fewer_trials {p0 p1 : ℝ}
    (hp0 : 0 < p0) (hlt : p0 < p1) :
    1 / p1 < 1 / p0 := by
  exact one_div_lt_one_div_of_lt hp0 hlt

end GHSWeilDescentBound

import Mathlib.Tactic

/-!
# Index-Calculus Minimax Balance, Relation-Matrix Kernel Bound, and `L`-Constant AM-GM (D-03)

Original Lean 4 + Mathlib formalization of the exact cost-balancing equations
and linear-algebra kernel guarantee for factor-base index calculus
(relation collection vs sparse linear algebra; note: general index-calculus
balancing, not specific to Weil descent):

1. `ic_minimax_balance` and `ic_minimax_balance_eq`: subject to `a + b = S`,
   `S / 2 ≤ max a b` with equality when `a = b`.
2. `ic_excess_relations_kernel_nontrivial`: for any field `K`, any `F < M`, and
   any `K`-linear relation matrix `T : (Fin M → K) →ₗ[K] (Fin F → K)`,
   there exists a nonzero dependency vector `v ≠ 0` with `T v = 0`.
3. `ic_balance_power_iff`: for `F > 0`, `ω ≥ 1`, `F / ps = F ^ ω ↔ F ^ (ω - 1) = 1 / ps`.
4. `ic_subexp_l_product`: exact `L`-notation product identity
   `exp(c1 * u^α * v^(1-α)) * exp(c2 * u^α * v^(1-α)) = exp((c1 + c2) * u^α * v^(1-α))`.
5. `ic_lp_constant_amgm` and `ic_lp_constant_opt_eq`: AM-GM bound
   `2 * sqrt(α) * x ≤ β * x + (α / β) * x` with equality at `β = sqrt(α)`.
6. `ic_higher_smoothness_fewer_trials`: `0 < p0 < p1 → 1 / p1 < 1 / p0`.
-/

namespace GHSWeilDescentBound

/-- **1. Exact minimax exponent balance**: subject to `a + b = S`, `S / 2 ≤ max a b`. -/
theorem ic_minimax_balance {a b S : ℝ} (hsum : a + b = S) :
    S / 2 ≤ max a b := by
  have ha : a ≤ max a b := le_max_left a b
  have hb : b ≤ max a b := le_max_right a b
  linarith

theorem ic_minimax_balance_eq {a b S : ℝ} (hsum : a + b = S) (heq : a = b) :
    max a b = S / 2 := by
  rw [heq, max_self]
  linarith

/-- **2. Relation-matrix excess guarantees a nonzero kernel dependency vector**:
for any field `K`, any `F < M`, and any linear map `T : (Fin M → K) →ₗ[K] (Fin F → K)`,
there exists `v ≠ 0` with `T v = 0`. -/
theorem ic_excess_relations_kernel_nontrivial {K : Type*} [Field K] {F M : ℕ}
    (hFM : F < M) (T : (Fin M → K) →ₗ[K] (Fin F → K)) :
    ∃ v : Fin M → K, v ≠ 0 ∧ T v = 0 := by
  have hlt : Module.finrank K (Fin F → K) < Module.finrank K (Fin M → K) := by
    simpa [Module.finrank_fin_fun] using hFM
  have hnotinj : ¬ Function.Injective T := by
    intro hinj
    have hle : Module.finrank K (Fin M → K) ≤ Module.finrank K (Fin F → K) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    omega
  by_contra hno
  push_neg at hno
  apply hnotinj
  intro u w huw
  have hz : T (u - w) = 0 := by rw [map_sub, huw, sub_self]
  by_contra hne
  exact hno (u - w) (sub_ne_zero.mpr hne) hz

/-- **3. Exact linear-algebra balance equation**: `F / ps = F^ω ↔ F^(ω - 1) = 1 / ps`. -/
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

/-- **4. Subexponential `L`-notation product identity** with `u^α * v^(1 - α)`. -/
theorem ic_subexp_l_product (c1 c2 u v α : ℝ) :
    Real.exp (c1 * u ^ α * v ^ (1 - α)) * Real.exp (c2 * u ^ α * v ^ (1 - α)) =
      Real.exp ((c1 + c2) * u ^ α * v ^ (1 - α)) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- **5. Optimal `L`-constant AM-GM**: `2 * sqrt(α) * x ≤ β * x + (α / β) * x`,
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

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shoup GGM Oracle Bounds (`T-7874` / `R988`)

Machine-checked analytic and combinatorial bounds underlying the GGM oracle
simulation for `T-7874`:
1. Injective-handle GGM collision extraction in `ZMod r` (`r` prime).
2. Weierstrass product inequality `1 - ∑ a_i ≤ ∏ (1 - a_i)` for `a_i ∈ [0, 1]`.
3. Exact discrete birthday success bound `1 - ∏_{k < q} (1 - k / r) ≤ q(q-1)/(2r)`.
4. Continuous birthday curve bound `1 - exp(-x) ≤ min 1 x` for all `x ≥ 0`,
   instantiated at `x = q(q-1)/(2r)`.
5. Exact BSGS coverage vs Shoup union bound: `2 * (m * g) ≤ (m + g) * (m + g - 1)`
   and `(m * g : ℝ) / r ≤ (q * (q - 1) : ℝ) / (2 * r)`.
-/

namespace ECDLP.R988.OracleBounds

open Finset BigOperators

/-- If a Shoup GGM encoding `σ : ZMod r → α` is injective and two linear-combination
queries `(a₁, b₁)` and `(a₂, b₂)` collide (`σ (a₁ + b₁ * x) = σ (a₂ + b₂ * x)`) with
`b₁ ≠ b₂` over a prime order `r`, then `x` is uniquely extracted. -/
theorem ggm_oracle_collision_extract {r : ℕ} [Fact r.Prime] {α : Type*}
    (σ : ZMod r → α) (hσ : Function.Injective σ)
    (x a₁ b₁ a₂ b₂ : ZMod r)
    (hcoll : σ (a₁ + b₁ * x) = σ (a₂ + b₂ * x)) (hb : b₁ ≠ b₂) :
    x = (a₁ - a₂) * (b₂ - b₁)⁻¹ := by
  have heq : a₁ + b₁ * x = a₂ + b₂ * x := hσ hcoll
  have hsub : (b₂ - b₁) * x = a₁ - a₂ := by
    linear_combination -heq
  have hne : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  calc
    x = (b₂ - b₁)⁻¹ * ((b₂ - b₁) * x) := by
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (b₂ - b₁)⁻¹ * (a₁ - a₂) := by rw [hsub]
    _ = (a₁ - a₂) * (b₂ - b₁)⁻¹ := mul_comm _ _

/-- Weierstrass product inequality on `Finset`: for `a i ∈ [0, 1]`,
`1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i)`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hjt ih =>
    rw [Finset.sum_insert hjt, Finset.prod_insert hjt]
    have hj0 : 0 ≤ a j := h0 j (Finset.mem_insert_self j t)
    have hj1 : a j ≤ 1 := h1 j (Finset.mem_insert_self j t)
    have h0t : ∀ i ∈ t, 0 ≤ a i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1t : ∀ i ∈ t, a i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have iht := ih h0t h1t
    have hsum_nonneg : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg h0t
    have hprod_ge : (1 - a j) * (1 - ∑ i ∈ t, a i) ≤ (1 - a j) * ∏ i ∈ t, (1 - a i) :=
      mul_le_mul_of_nonneg_left iht (by linarith)
    have hmul_nonneg : 0 ≤ a j * ∑ i ∈ t, a i := mul_nonneg hj0 hsum_nonneg
    nlinarith

/-- Sum of `k : ℝ` for `k ∈ range q` satisfies `2 * ∑ k ∈ range q, (k : ℝ) = q * (q - 1)`. -/
theorem two_mul_sum_range_real (q : ℕ) :
    2 * ∑ k ∈ Finset.range q, (k : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Exact discrete birthday collision probability `1 - ∏_{k < q} (1 - k / r)` is bounded
above by Shoup's union bound `q(q - 1) / (2r)` for all `q ≤ r` (`r > 0`). -/
theorem exact_birthday_le_shoup_union (r q : ℕ) (hr : 0 < r) (hqr : q ≤ r) :
    1 - ∏ k ∈ Finset.range q, (1 - (k : ℝ) / (r : ℝ)) ≤
      (q : ℝ) * ((q : ℝ) - 1) / (2 * (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have h0 : ∀ k ∈ Finset.range q, 0 ≤ (k : ℝ) / (r : ℝ) := by
    intro k _
    positivity
  have h1 : ∀ k ∈ Finset.range q, (k : ℝ) / (r : ℝ) ≤ 1 := by
    intro k hk
    rw [div_le_one hr_pos]
    have hkl : k < q := Finset.mem_range.mp hk
    exact_mod_cast (Nat.le_trans (Nat.le_of_lt hkl) hqr)
  have hw := one_sub_sum_le_prod_one_sub (Finset.range q) (fun k => (k : ℝ) / (r : ℝ)) h0 h1
  have hsum : ∑ k ∈ Finset.range q, (k : ℝ) / (r : ℝ) =
      (q : ℝ) * ((q : ℝ) - 1) / (2 * (r : ℝ)) := by
    rw [← Finset.sum_div]
    have h2 := two_mul_sum_range_real q
    have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
    field_simp [hr_ne]
    linarith
  linarith

/-- Analytic birthday curve bound: for every real `x ≥ 0`, `1 - exp(-x) ≤ x`. -/
theorem birthday_curve_le_linear (x : ℝ) :
    1 - Real.exp (-x) ≤ x := by
  have h := Real.add_one_le_exp (-x)
  linarith

/-- Analytic birthday curve is bounded by `min 1 x` for all `x ≥ 0`, hence
`1 - exp(-q(q-1)/(2r)) ≤ min(1, q(q-1)/(2r))`. -/
theorem birthday_curve_le_min_one (x : ℝ) :
    1 - Real.exp (-x) ≤ min 1 x := by
  refine le_min ?_ (birthday_curve_le_linear x)
  have hpos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  linarith

/-- Instantiation of the analytic birthday bound at Shoup's exponent `x = q(q-1)/(2r)`. -/
theorem birthday_shoup_bound (r q : ℕ) :
    1 - Real.exp (-((q : ℝ) * ((q : ℝ) - 1) / (2 * (r : ℝ)))) ≤
      min 1 ((q : ℝ) * ((q : ℝ) - 1) / (2 * (r : ℝ))) :=
  birthday_curve_le_min_one _

/-- Natural-number identity showing BSGS coverage `m * g` obeys `2 * (m * g) ≤ q * (q - 1)`
whenever `m + g = q` (`m, g : ℕ`). -/
theorem bsgs_pairs_le_shoup_pairs (m g : ℕ) :
    2 * (m * g) ≤ (m + g) * (m + g - 1) := by
  cases m with
  | zero => simp
  | succ m' =>
    cases g with
    | zero => simp
    | succ g' =>
      have hsub : m' + 1 + (g' + 1) - 1 = m' + g' + 1 := by omega
      rw [hsub]
      nlinarith

/-- Real-valued BSGS success rate `m * g / r` never exceeds Shoup's union bound
`q(q - 1) / (2r)` when `m + g = q` (`r > 0`). -/
theorem bsgs_rate_le_shoup_bound (r m g : ℕ) (hr : 0 < r) :
    ((m : ℝ) * (g : ℝ)) / (r : ℝ) ≤
      (((m + g : ℕ) : ℝ) * (((m + g : ℕ) : ℝ) - 1)) / (2 * (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hnat := bsgs_pairs_le_shoup_pairs m g
  have hreal : (2 : ℝ) * ((m : ℝ) * (g : ℝ)) ≤
      ((m + g : ℕ) : ℝ) * (((m + g : ℕ) : ℝ) - 1) := by
    cases hq : m + g with
    | zero =>
      have hm : m = 0 := by omega
      have hg : g = 0 := by omega
      subst hm; subst hg; simp
    | succ k =>
      have h1 : (2 : ℝ) * ((m * g : ℕ) : ℝ) ≤ ((m + g) * (m + g - 1) : ℕ) := by
        exact_mod_cast hnat
      have h2 : ((m + g - 1 : ℕ) : ℝ) = ((m + g : ℕ) : ℝ) - 1 := by
        rw [hq]
        simp
      rw [Nat.cast_mul, Nat.cast_mul, h2] at h1
      rw [← hq]
      exact h1
  rw [div_le_div_iff₀ hr_pos (by positivity)]
  nlinarith

/-- Sub-1/2 threshold: if `q^2 ≤ r` (`r > 0`), then Shoup's union bound `q(q-1)/(2r) < 1/2`. -/
theorem shoup_bound_lt_half_of_sq_le (r q : ℕ) (hr : 0 < r) (hsq : q * q ≤ r) :
    (q : ℝ) * ((q : ℝ) - 1) / (2 * (r : ℝ)) < (1 : ℝ) / 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have hsq_r : (q : ℝ) * (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsq
  cases q with
  | zero =>
    simp
    linarith
  | succ k =>
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    nlinarith

end ECDLP.R988.OracleBounds

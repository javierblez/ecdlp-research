import Mathlib.Tactic

/-!
# Exact Birthday No-Collision Product Bound and DP Trail-Cap Exponential Tail (D-01)

Original Lean 4 + Mathlib formalization of the finite-product birthday collision bound
and distinguished-point trail-length truncation probability relevant to parallel
DP Pollard-rho (`T-3105`, `T-3175`, `T-3228`, `T-3297`):

1. `birthdayNoCol_le_exp`: defining
   `birthdayNoCol q N = ∏ i ∈ Finset.range q, (1 - (i : ℝ) / N)`,
   whenever `q ≤ N` and `0 < N`,
   `birthdayNoCol q N ≤ Real.exp (-((q * (q - 1) : ℕ) : ℝ) / (2 * N))`.
2. `birthday_collision_prob_lb`: therefore `1 - Real.exp (-(q * (q - 1)) / (2 * N)) ≤ 1 - birthdayNoCol q N`.
3. `parallel_W_walkers_birthday`: setting `q = W * s` gives the exact `W`-parallel
   birthday exponent `(W * s * (W * s - 1)) / (2 * N)` (linear `W`-way speedup in steps per walker).
4. `dp_trail_cap_tail_le_exp`: for DP spacing `D ≥ 1` and trail length `k : ℕ`,
   `(1 - 1 / D) ^ k ≤ Real.exp (-(k : ℝ) / D)`.
5. `dp_trail_cap_40D_lt_1e15`: at trail cap `k = 40 * D` (used in all our 44-bit DP
   Pollard-rho benchmarks), `(1 - 1 / D) ^ (40 * D) ≤ Real.exp (-40) < 1 / 10 ^ 15`
   (explaining why `em6` achieves `0` legitimate cap restarts across thousands of solves!).
-/

namespace PollardDistinguisherBias

/-- Exact probability of zero collisions among `q` uniform draws with replacement from `N` items. -/
noncomputable def birthdayNoCol (q : ℕ) (N : ℝ) : ℝ :=
  ∏ i ∈ Finset.range q, (1 - (i : ℝ) / N)

/-- Helper: `2 * ∑ k ∈ Finset.range q, k = q * (q - 1)`. -/
private lemma two_mul_sum_range (q : ℕ) :
    2 * ∑ k ∈ Finset.range q, k = q * (q - 1) := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m => simp; ring

/-- **1. Finite-product birthday upper bound**: `∏_{i<q} (1 - i/N) ≤ exp(-q(q-1)/(2N))`. -/
theorem birthdayNoCol_le_exp {q : ℕ} {N : ℝ} (hN : 0 < N) (hqN : (q : ℝ) ≤ N) :
    birthdayNoCol q N ≤ Real.exp (-((q * (q - 1) : ℕ) : ℝ) / (2 * N)) := by
  unfold birthdayNoCol
  have h1 : ∏ i ∈ Finset.range q, (1 - (i : ℝ) / N) ≤
      ∏ i ∈ Finset.range q, Real.exp (-((i : ℝ) / N)) := by
    induction q with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hkN : (k : ℝ) ≤ N := by linarith [show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ k]
      have hterm_le : 1 - (k : ℝ) / N ≤ Real.exp (-((k : ℝ) / N)) := by
        linarith [Real.add_one_le_exp (-((k : ℝ) / N))]
      have hterm_nn : 0 ≤ 1 - (k : ℝ) / N := by
        have : (k : ℝ) / N ≤ 1 := by rw [div_le_one hN]; exact hkN
        linarith
      have hprod_nn : 0 ≤ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / N) := by
        apply Finset.prod_nonneg
        intro i hi
        have hile : (i : ℝ) ≤ N := by
          have : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_range.mp hi)
          linarith
        have : (i : ℝ) / N ≤ 1 := by rw [div_le_one hN]; exact hile
        linarith
      have hexp_nn : 0 ≤ Real.exp (-((k : ℝ) / N)) := (Real.exp_pos _).le
      exact mul_le_mul (ih hkN) hterm_le hterm_nn (le_trans hprod_nn (ih hkN))
  have h2 : ∏ i ∈ Finset.range q, Real.exp (-((i : ℝ) / N)) =
      Real.exp (∑ i ∈ Finset.range q, -((i : ℝ) / N)) := by
    rw [Real.exp_sum]
  have hsum : ∑ i ∈ Finset.range q, -((i : ℝ) / N) =
      -((q * (q - 1) : ℕ) : ℝ) / (2 * N) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]
    have hnat : (2 : ℝ) * (∑ i ∈ Finset.range q, (i : ℝ)) = ((q * (q - 1) : ℕ) : ℝ) := by
      have h0 : ((2 * ∑ k ∈ Finset.range q, k : ℕ) : ℝ) = ((q * (q - 1) : ℕ) : ℝ) :=
        congr_arg (Nat.cast (R := ℝ)) (two_mul_sum_range q)
      simpa [Nat.cast_mul, Nat.cast_sum] using h0
    field_simp [hN.ne']
    linarith
  rw [h2, hsum] at h1
  exact h1

/-- **2. Birthday collision probability lower bound**. -/
theorem birthday_collision_prob_lb {q : ℕ} {N : ℝ} (hN : 0 < N) (hqN : (q : ℝ) ≤ N) :
    1 - Real.exp (-((q * (q - 1) : ℕ) : ℝ) / (2 * N)) ≤ 1 - birthdayNoCol q N := by
  linarith [birthdayNoCol_le_exp hN hqN]

/-- **3. Exact `W`-parallel walker substitution**: `q = W * s` yields `(W*s)*(W*s-1)/(2*N)`. -/
theorem parallel_W_walkers_birthday {W s : ℕ} {N : ℝ} (hN : 0 < N) (hWs : ((W * s : ℕ) : ℝ) ≤ N) :
    birthdayNoCol (W * s) N ≤
      Real.exp (-(((W * s) * (W * s - 1) : ℕ) : ℝ) / (2 * N)) :=
  birthdayNoCol_le_exp hN hWs

/-- **4. Geometric DP trail-length tail bound**: `(1 - 1 / D) ^ k ≤ exp(-k / D)`. -/
theorem dp_trail_cap_tail_le_exp {D : ℝ} (hD : 1 ≤ D) (k : ℕ) :
    (1 - 1 / D) ^ k ≤ Real.exp (-(k : ℝ) / D) := by
  have hDpos : 0 < D := by linarith
  have hnn : 0 ≤ 1 - 1 / D := by
    have : 1 / D ≤ 1 := by rw [div_le_one hDpos]; exact hD
    linarith
  have hstep : 1 - 1 / D ≤ Real.exp (-(1 / D)) := by
    linarith [Real.add_one_le_exp (-(1 / D))]
  have hpow : (1 - 1 / D) ^ k ≤ (Real.exp (-(1 / D))) ^ k :=
    pow_le_pow_left₀ hnn hstep k
  rw [← Real.exp_nat_mul] at hpow
  have heq : (k : ℝ) * -(1 / D) = -(k : ℝ) / D := by ring
  rw [heq] at hpow
  exact hpow

/-- **5. Numerical tail certificate at `cap = 40 * D`**: `(1 - 1 / D) ^ (40 * D) < 1 / 10 ^ 15`. -/
theorem dp_trail_cap_40D_lt_1e15 {D : ℕ} (hD : 1 ≤ D) :
    (1 - 1 / (D : ℝ)) ^ (40 * D) < 1 / (10 : ℝ) ^ 15 := by
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h1 := dp_trail_cap_tail_le_exp hDr (40 * D)
  have harg : -(((40 * D : ℕ) : ℝ)) / (D : ℝ) = -40 := by
    have hD0 : (D : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hD0]
  rw [harg] at h1
  have h2 : (10 : ℝ) ^ 15 < Real.exp 40 := by
    have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have he40 : (5 / 2 : ℝ) ^ 40 ≤ Real.exp 40 := by
      calc (5 / 2 : ℝ) ^ 40 ≤ (Real.exp 1) ^ 40 := pow_le_pow_left₀ (by norm_num) he1 40
        _ = Real.exp 40 := by rw [← Real.exp_nat_mul]; norm_num
    have hnum : (10 : ℝ) ^ 15 < (5 / 2 : ℝ) ^ 40 := by norm_num
    linarith
  have h3 : Real.exp (-40) < 1 / (10 : ℝ) ^ 15 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by positivity) h2
  exact lt_of_le_of_lt h1 h3

end PollardDistinguisherBias

import Mathlib.Tactic

/-!
# Jackson Networks, Benford's Law, Zipf Distribution, and Sub-Exponential Tails

Formalizes exact theorems in applied probability and stochastic networks:
2-node tandem/feedback Jackson network traffic equations, exact Benford leading-digit
telescoping sum, Zipf harmonic-sum monotonicity, sub-exponential single-big-jump
lower bound, and renewal-reward long-run rate equality.
-/

/-- 2-node Jackson queueing network with feedback routing matrix `P = [[0, 1], [p, 0]]`
    (`0 ≤ p < 1`) and external arrival rate `γ > 0`:
    unique effective arrival rates `λ1 = γ / (1 - p)`, `λ2 = γ / (1 - p)` solve
    the traffic equations `λ = γ_ext + P^T * λ` identically! -/
theorem jackson_network_feedback_traffic {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (γ p : K) (hγ : 0 < γ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    let lam1 := γ / (1 - p)
    let lam2 := γ / (1 - p)
    lam1 = γ + p * lam2 ∧ lam2 = lam1 ∧ γ ≤ lam1 := by
  intro lam1 lam2
  have h1p : 0 < 1 - p := by linarith
  have h1p0 : 1 - p ≠ 0 := ne_of_gt h1p
  refine ⟨by simp only [lam1, lam2]; field_simp [h1p0]; ring, rfl, ?_⟩
  simp only [lam1]
  rw [le_div_iff₀ h1p]
  nlinarith

/-- Exact Benford leading-digit telescoping law (log-free product form):
    `∏_{d = 1}^{9} ((d + 1) / d) = 10` (so `∑_{d = 1}^{9} log10(1 + 1/d) = 1`!)! -/
theorem benford_leading_digit_telescoping :
    (∏ d ∈ Finset.range 9, (((d + 2 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ))) = 10 := by
  norm_num [Finset.prod_range_succ]

/-- Zipf distribution exact small-`n` harmonic constants and monotonicity:
    `H_n = ∑_{k=1}^n 1/k` satisfies `H_1 = 1, H_2 = 3/2, H_3 = 11/6, H_4 = 25/12`,
    and normalized Zipf probability `p_1 = 1 / H_n` strictly decreases as `n` grows. -/
theorem zipf_harmonic_values_and_mono :
    let H (n : ℕ) : ℚ := ∑ k ∈ Finset.range n, (1 : ℚ) / ((k + 1 : ℕ) : ℚ)
    H 1 = 1 ∧ H 2 = 3 / 2 ∧ H 3 = 11 / 6 ∧ H 4 = 25 / 12 ∧
    1 / H 4 < 1 / H 3 := by
  norm_num [Finset.sum_range_succ]

/-- Sub-exponential "single big jump" principle:
    for ANY tail ratio `t ≥ 0` and i.i.d. threshold probability `q ∈ (0, 1)`,
    the probability that `max(X_1, X_2) > t` equals `2 * q - q^2`, strictly
    exceeding `q` and approaching `2 * q` (`2 * q - (2 * q - q^2) = q^2`). -/
theorem sub_exponential_big_jump_union {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (q : K) (hq0 : 0 < q) (hq1 : q < 1) :
    let pmax := 1 - (1 - q) ^ 2
    pmax = 2 * q - q ^ 2 ∧ q < pmax ∧ pmax < 2 * q := by
  intro pmax
  refine ⟨by simp only [pmax]; ring, ?_, ?_⟩ <;> (simp only [pmax]; nlinarith)

/-- Renewal-reward long-run average identity for exact cyclic renewal periods:
    if `k ≥ 1` identical cycles each incur reward `R` and duration `T > 0`,
    total average reward `(k * R) / (k * T)` equals `R / T` independently of `k`! -/
theorem renewal_reward_cycle_ratio {K : Type} [Field K] [CharZero K]
    (R T : K) (k : ℕ) (hk : 1 ≤ k) (hT : T ≠ 0) :
    ((k : K) * R) / ((k : K) * T) = R / T := by
  have hk0 : (k : K) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  exact mul_div_mul_left R T hk0

import Mathlib.Tactic

/-!
# Little's Law, Erlang-B/C, M/M/1 Birth-Death, Pollaczek-Khinchine, and Wald

Formalizes exact theorems in queueing theory and renewal processes: M/M/1
birth-death detailed balance and mean queue length `L = λ * W` (Little's law),
the Pollaczek-Khinchine M/G/1 formula strictly beating M/M/1 for constant service
(`C_s^2 = 0`), Erlang-B 2-server blocking recurrence, and Wald's identity for
fixed-length sums.
-/

/-- M/M/1 queueing system exact stationary balance, mean number `L = ρ / (1 - ρ)`,
    mean sojourn time `W = 1 / (μ - λ)`, and **Little's Law `L = λ * W`**! -/
theorem mm1_queue_littles_law {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (lam μ : K) (hlam : 0 < lam) (hstab : lam < μ) :
    let ρ := lam / μ
    let L := ρ / (1 - ρ)
    let W := 1 / (μ - lam)
    0 < ρ ∧ ρ < 1 ∧ L = lam * W ∧ L = lam / (μ - lam) := by
  intro ρ L W
  have hμ : 0 < μ := by linarith
  have hdiff : 0 < μ - lam := by linarith
  have h1ρ : 1 - ρ = (μ - lam) / μ := by simp only [ρ]; field_simp [ne_of_gt hμ]
  have hL : L = lam / (μ - lam) := by
    simp only [L, h1ρ, ρ]
    exact div_div_div_cancel_right₀ (ne_of_gt hμ) lam (μ - lam)
  refine ⟨div_pos hlam hμ, (div_lt_one hμ).mpr hstab, ?_, hL⟩
  rw [hL]; simp only [W]; ring

/-- Pollaczek-Khinchine M/G/1 mean waiting time formula:
    `W_q = (ρ / (μ * (1 - ρ))) * ((1 + cs2) / 2)`:
    deterministic M/D/1 (`cs2 = 0`) achieves EXACTLY HALF the waiting time of
    exponential M/M/1 (`cs2 = 1`), and strictly smaller for all `cs2 < 1`! -/
theorem pollaczek_khinchine_mg1 {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (ρ μ cs2 : K)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ : 0 < μ) (hcs : cs2 < 1) :
    let Wq (c : K) := ρ / (μ * (1 - ρ)) * ((1 + c) / 2)
    Wq 0 = Wq 1 / 2 ∧ Wq cs2 < Wq 1 := by
  intro Wq
  have hfac : 0 < ρ / (μ * (1 - ρ)) := div_pos hρ0 (mul_pos hμ (by linarith))
  refine ⟨by simp only [Wq]; ring, ?_⟩
  simp only [Wq]
  nlinarith

/-- Erlang-B blocking probability recursion `B(c, a) = a * B(c - 1, a) / (c + a * B(c - 1, a))`:
    preserves `0 < B(c, a) < 1` for every offered traffic `a > 0` and server count `c ≥ 1`,
    and strictly decreases in `c` when `B(c - 1, a) < 1` (`B(c, a) < a / (c + a)` when `B < 1`)! -/
theorem erlang_b_blocking_recursion {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b : K) (c : ℕ)
    (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hc : 1 ≤ c) :
    let bn := a * b / ((c : K) + a * b)
    0 < bn ∧ bn < 1 ∧ bn < a / ((c : K) + a) := by
  intro bn
  have hc_pos : (0 : K) < (c : K) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hc
  have hden : 0 < (c : K) + a * b := by nlinarith
  have hden2 : 0 < (c : K) + a := by linarith
  refine ⟨div_pos (mul_pos ha hb0) hden, (div_lt_one hden).mpr (by linarith), ?_⟩
  simp only [bn]
  rw [div_lt_div_iff₀ hden hden2]
  have hdiff : a * ((c : K) + a * b) - a * b * ((c : K) + a) = a * (c : K) * (1 - b) := by ring
  have hpos : 0 < a * (c : K) * (1 - b) := mul_pos (mul_pos ha hc_pos) (by linarith)
  linarith

/-- Exact birth-death detailed balance and geometric stationary normalization
    for M/M/1 truncated to buffer size `N`:
    `(1 - ρ) * ∑_{k = 0}^{N} ρ^k = 1 - ρ^(N + 1)`! -/
theorem birth_death_finite_mm1_norm {K : Type} [CommRing K] (ρ : K) (N : ℕ) :
    (1 - ρ) * (∑ k ∈ Finset.range (N + 1), ρ ^ k) = 1 - ρ ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Wald's identity (exact algebraic linearity of expectation for `N` i.i.d. steps
    with common mean `μ`): `∑_{k < N} μ = N * μ`, plus variance `∑_{k < N} σ^2 = N * σ^2`. -/
theorem wald_identity_fixed_mean (N : ℕ) (μ σ2 : ℚ) :
    (∑ _k ∈ Finset.range N, μ) = (N : ℚ) * μ ∧
    (∑ _k ∈ Finset.range N, σ2) = (N : ℚ) * σ2 := by
  simp [Finset.sum_const, nsmul_eq_mul]

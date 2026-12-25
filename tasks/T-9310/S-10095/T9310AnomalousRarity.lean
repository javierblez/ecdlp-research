import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace ECDLP.R1065.AnomalousRarity

section HasseIntervalUniqueness

/-- For every `p > 17`, the Hasse interval width `4 * √p` is strictly less than `p`
(equivalently `16 * p < p^2`). -/
theorem hasse_width_lt_p {p : ℕ} (hp17 : 17 < p) :
    16 * p < p ^ 2 := by
  nlinarith

/-- Real-valued Hasse width inequality: for `p > 17`, `4 * Real.sqrt p < p`. -/
theorem hasse_width_real_lt_p {p : ℕ} (hp17 : 17 < p) :
    4 * Real.sqrt p < p := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hsq : (4 * Real.sqrt p) ^ 2 < (p : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hp_pos)]
    have hnat : (16 * p : ℝ) < (p : ℝ) ^ 2 := by
      exact_mod_cast hasse_width_lt_p hp17
    linarith
  have hnn : 0 ≤ 4 * Real.sqrt p := by positivity
  nlinarith

/-- Sharp uniqueness of the multiple of `p` in the Hasse interval:
for every `p ≥ 6` (and hence every `p > 17`), if `N : ℤ` lies in the Hasse interval
`(p + 1 - N)^2 ≤ 4 * p` and `p ∣ N`, then `N = p` (equivalently trace `t = p + 1 - N = 1`). -/
theorem unique_multiple_of_p_in_hasse_ge6 {p : ℕ} (hp6 : 6 ≤ p) {N : ℤ}
    (hhasse : ((p : ℤ) + 1 - N) ^ 2 ≤ 4 * p)
    (hdvd : (p : ℤ) ∣ N) :
    N = p := by
  rcases hdvd with ⟨k, rfl⟩
  have hpz : (6 : ℤ) ≤ p := by exact_mod_cast hp6
  have hk_gt0 : 0 < k := by
    by_contra h
    have hkle : k ≤ 0 := by omega
    have hdiff : (p : ℤ) + 1 ≤ (p : ℤ) + 1 - (p : ℤ) * k := by nlinarith
    nlinarith
  have hk_lt2 : k < 2 := by
    by_contra h
    have hkge : 2 ≤ k := by omega
    have hdiff : (p : ℤ) - 1 ≤ (p : ℤ) * k - ((p : ℤ) + 1) := by nlinarith
    nlinarith
  have hk1 : k = 1 := by omega
  rw [hk1, mul_one]

/-- Main uniqueness theorem for `p > 17`: the Hasse interval `[p+1-2√p, p+1+2√p]`
contains `p` itself (trace `t = 1`) and NO other multiple of `p`. -/
theorem hasse_unique_anomalous_multiple {p : ℕ} (hp17 : 17 < p) :
    (((p : ℤ) + 1 - p) ^ 2 ≤ 4 * p ∧ (p : ℤ) ∣ (p : ℤ)) ∧
    (∀ N : ℤ, ((p : ℤ) + 1 - N) ^ 2 ≤ 4 * p → (p : ℤ) ∣ N → N = p) := by
  refine ⟨⟨?_, dvd_refl _⟩, fun N hh hd => unique_multiple_of_p_in_hasse_ge6 (by omega) hh hd⟩
  have hpz : (0 : ℤ) ≤ p := by positivity
  nlinarith

/-- At-most-one corollary: any two multiples `N1, N2` of `p` in the Hasse interval for `p > 17`
must be equal (both equal `p`). -/
theorem hasse_at_most_one_multiple_of_p {p : ℕ} (hp17 : 17 < p) {N1 N2 : ℤ}
    (h1 : ((p : ℤ) + 1 - N1) ^ 2 ≤ 4 * p) (hd1 : (p : ℤ) ∣ N1)
    (h2 : ((p : ℤ) + 1 - N2) ^ 2 ≤ 4 * p) (hd2 : (p : ℤ) ∣ N2) :
    N1 = N2 := by
  rw [unique_multiple_of_p_in_hasse_ge6 (by omega) h1 hd1,
      unique_multiple_of_p_in_hasse_ge6 (by omega) h2 hd2]

/-- Real-interval form matching `[p + 1 - 2*√p, p + 1 + 2*√p]` verbatim:
for `p > 17`, any integer `N` with `p + 1 - 2*√p ≤ N ≤ p + 1 + 2*√p` and `p ∣ N` equals `p`. -/
theorem hasse_real_interval_unique_multiple {p : ℕ} (hp17 : 17 < p) {N : ℤ}
    (hlo : (p : ℝ) + 1 - 2 * Real.sqrt p ≤ (N : ℝ))
    (hhi : (N : ℝ) ≤ (p : ℝ) + 1 + 2 * Real.sqrt p)
    (hdvd : (p : ℤ) ∣ N) :
    N = p := by
  have hp_nn : (0 : ℝ) ≤ p := by positivity
  have hsq_real : ((p : ℝ) + 1 - (N : ℝ)) ^ 2 ≤ 4 * (p : ℝ) := by
    have habs : -2 * Real.sqrt p ≤ (p : ℝ) + 1 - (N : ℝ) ∧
        (p : ℝ) + 1 - (N : ℝ) ≤ 2 * Real.sqrt p := ⟨by linarith, by linarith⟩
    have h1 : ((p : ℝ) + 1 - (N : ℝ)) ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by
      nlinarith
    rw [mul_pow, Real.sq_sqrt hp_nn] at h1
    linarith
  have hsq_int : ((p : ℤ) + 1 - N) ^ 2 ≤ 4 * p := by
    exact_mod_cast hsq_real
  exact unique_multiple_of_p_in_hasse_ge6 (by omega) hsq_int hdvd

end HasseIntervalUniqueness

section AnomalousTraceCountAndDensityBarrier

/-- The Finset of integer Frobenius traces in the Hasse interval
`[-2 * ⌊√p⌋, 2 * ⌊√p⌋]`. -/
def hasseTraceFinset (p : ℕ) : Finset ℤ :=
  Finset.Icc (-(2 * (Nat.sqrt p : ℤ))) (2 * (Nat.sqrt p : ℤ))

/-- Every integer trace `t ∈ hasseTraceFinset p` satisfies Hasse's bound `t^2 ≤ 4 * p`. -/
theorem mem_hasseTraceFinset_sq_le (p : ℕ) {t : ℤ} (ht : t ∈ hasseTraceFinset p) :
    t ^ 2 ≤ 4 * p := by
  unfold hasseTraceFinset at ht
  rw [Finset.mem_Icc] at ht
  have hsq_nat : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
  have hsq_int : (Nat.sqrt p : ℤ) ^ 2 ≤ p := by
    have : ((Nat.sqrt p * Nat.sqrt p : ℕ) : ℤ) ≤ p := by exact_mod_cast hsq_nat
    push_cast at this
    linarith
  nlinarith

/-- Exact cardinality of `hasseTraceFinset p` is `4 * ⌊√p⌋ + 1`. -/
theorem hasseTraceFinset_card (p : ℕ) :
    (hasseTraceFinset p).card = 4 * Nat.sqrt p + 1 := by
  unfold hasseTraceFinset
  rw [Int.card_Icc]
  omega

/-- For every `p > 17`, the anomalous trace `t = 1` lies in `hasseTraceFinset p` and is
the UNIQUE trace in `hasseTraceFinset p` with `p ∣ (p + 1 - t)`. -/
theorem anomalous_trace_unique_in_finset {p : ℕ} (hp17 : 17 < p) :
    (1 : ℤ) ∈ hasseTraceFinset p ∧
    ∀ t ∈ hasseTraceFinset p, (p : ℤ) ∣ ((p : ℤ) + 1 - t) → t = 1 := by
  have hsqrt_ge4 : 4 ≤ Nat.sqrt p := by
    rw [Nat.le_sqrt]
    omega
  refine ⟨?_, ?_⟩
  · unfold hasseTraceFinset
    rw [Finset.mem_Icc]
    omega
  · intro t ht hdvd
    have hsq : t ^ 2 ≤ 4 * p := mem_hasseTraceFinset_sq_le p ht
    have hh : ((p : ℤ) + 1 - ((p : ℤ) + 1 - t)) ^ 2 ≤ 4 * p := by
      have heq : (p : ℤ) + 1 - ((p : ℤ) + 1 - t) = t := by ring
      rw [heq]
      exact hsq
    have hN : (p : ℤ) + 1 - t = p := unique_multiple_of_p_in_hasse_ge6 (by omega) hh hdvd
    omega

/-- Exact `O(1/√p)` trace-density upper bound: out of `4*⌊√p⌋ + 1` admissible Hasse traces,
the unique anomalous trace `t = 1` has fraction `1 / (4*⌊√p⌋ + 1) ≤ 1 / (2*√p)` for every `p ≥ 1`. -/
theorem anomalous_trace_density_O_inv_sqrt {p : ℕ} (hp1 : 1 ≤ p) :
    (1 : ℝ) / ((hasseTraceFinset p).card : ℝ) ≤ 1 / (2 * Real.sqrt p) := by
  rw [hasseTraceFinset_card]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt p :=
    Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < p by omega))
  have hs_ge1 : 1 ≤ Nat.sqrt p := by
    rw [Nat.le_sqrt]
    omega
  have hlt : Real.sqrt p < (Nat.sqrt p : ℝ) + 1 := by
    have hnat : p < (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := Nat.lt_succ_sqrt p
    have hreal : (p : ℝ) < ((Nat.sqrt p : ℝ) + 1) ^ 2 := by
      have : ((p : ℕ) : ℝ) < (((Nat.sqrt p + 1) * (Nat.sqrt p + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at this
      linarith
    have hnn : (0 : ℝ) ≤ (Nat.sqrt p : ℝ) + 1 := by positivity
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ p by positivity)]
  have hden : 2 * Real.sqrt p ≤ (4 * Nat.sqrt p + 1 : ℕ) := by
    push_cast
    have hs1r : (1 : ℝ) ≤ (Nat.sqrt p : ℝ) := by exact_mod_cast hs_ge1
    linarith
  exact one_div_le_one_div_of_le (by positivity) hden

/-- General ECDLP hybrid-solver barrier:
if anomalous curves have density `δ ≤ C / √p` among random short Weierstrass curves
(so `δ ≤ 1/2` once `4 * C^2 ≤ p`), and every non-anomalous curve incurs at least the
square-root baseline cost `T_gen ≥ c0 * √p` (since Smart's `p`-adic homomorphism vanishes
on non-anomalous curves), then the expected cost over random curves satisfies
`E[T] ≥ (1 - δ) * T_gen ≥ (c0 / 2) * √p = Ω(√p)`, yielding NO general `o(√r)` speedup. -/
theorem hybrid_smart_no_general_speedup
    {p : ℕ} {δ C c0 T_gen T_avg : ℝ}
    (hp : 0 < p) (hC : 0 ≤ C) (hc0 : 0 ≤ c0)
    (hδ_bound : δ ≤ C / Real.sqrt p)
    (hp_large : 4 * C ^ 2 ≤ (p : ℝ))
    (hTgen : c0 * Real.sqrt p ≤ T_gen)
    (hTavg : (1 - δ) * T_gen ≤ T_avg) :
    (c0 / 2) * Real.sqrt p ≤ T_avg := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt p :=
    Real.sqrt_pos.mpr (by exact_mod_cast hp)
  have h2C : 2 * C ≤ Real.sqrt p := by
    have hsq : (2 * C) ^ 2 ≤ (Real.sqrt p) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt (by exact_mod_cast hp))]
      linarith
    nlinarith
  have hδ_half : δ ≤ 1 / 2 := by
    have h1 : C / Real.sqrt p ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  have h1m : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
  have hTgen_nn : 0 ≤ T_gen := le_trans (by positivity) hTgen
  calc
    (c0 / 2) * Real.sqrt p = (1 / 2) * (c0 * Real.sqrt p) := by ring
    _ ≤ (1 / 2) * T_gen := mul_le_mul_of_nonneg_left hTgen (by norm_num)
    _ ≤ (1 - δ) * T_gen := mul_le_mul_of_nonneg_right h1m hTgen_nn
    _ ≤ T_avg := hTavg

end AnomalousTraceCountAndDensityBarrier

end ECDLP.R1065.AnomalousRarity

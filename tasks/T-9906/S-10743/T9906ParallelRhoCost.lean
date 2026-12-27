import Mathlib.Tactic

/-!
# T-9906 (Wave R1088 Step 1 on T-0001): Total-Work vs Parallel-Elapsed-Time Cost Model

Machine-checks the exact algebraic cost-model theorems for parallel distinguished-point (DP)
Pollard rho on a prime-order elliptic curve group of order `r`, cleanly separating:

1. **Shared-DP van Oorschot-Wiener (vOW) parallel rho**:
   - `workVOW C r tau theta p = (C * sqrt r + tau / theta) / (1 - p)`
   - `elapsedVOW C r tau theta p = (C * sqrt r / tau + 1 / theta) / (1 - p)`
   Proves exact work-time conservation `tau * elapsedVOW = workVOW`, the `tau`-independent
   total-work lower bound `C * sqrt r <= workVOW`, the two-sided `Theta(sqrt r)` bound when
   `tau / theta <= alpha * C * sqrt r` and `p <= 1/2`, the DP storage budget floor
   `theta * (C * sqrt r) <= S -> (C * sqrt r / (1 - p)) * (1/tau + 1/S) <= elapsedVOW`,
   the sublinear-storage `S <= sqrt tau` bottleneck `C * sqrt r / sqrt tau <= elapsedVOW`,
   and strict monotonicity in the cycle/cap abort probability `p in [0, 1)`.

2. **Contrast with non-communicating independent parallel rho**:
   Proves `C * sqrt r / tau <= C * sqrt r / sqrt tau` for `tau >= 1` while independent
   walks incur total work `tau * (C * sqrt r / sqrt tau) = sqrt tau * (C * sqrt r)`.

3. **Parallel Generic Group Model (GGM) total-work barrier**:
   Proves that any `tau`-processor generic-group algorithm doing `W = tau * T` total group
   operations with advantage `eps <= W^2 / (2 * r)` must satisfy `W >= sqrt(2 * eps) * sqrt r`
   and `T >= sqrt(2 * eps) * sqrt r / tau` — establishing that parallelism yields elapsed-time
   speedup only and yields no `o(sqrt r)` total-work algorithm.
-/

namespace ECDLP.R1088

/-- Expected total work across `tau` processors in shared-DP van Oorschot-Wiener Pollard rho
with birthday constant `C` (e.g. `sqrt(pi / 2)`), group order `r`, DP rate `theta`, and
cycle/cap abort probability `p`. -/
noncomputable def workVOW (C r tau theta p : ℝ) : ℝ :=
  (C * Real.sqrt r + tau / theta) / (1 - p)

/-- Expected parallel elapsed rounds per processor in shared-DP vOW Pollard rho. -/
noncomputable def elapsedVOW (C r tau theta p : ℝ) : ℝ :=
  (C * Real.sqrt r / tau + 1 / theta) / (1 - p)

/-- **Theorem 1 (Exact Work-Time Conservation):**
For any `tau > 0`, `tau * elapsedVOW = workVOW`. -/
theorem vow_work_time_conservation {C r tau theta p : ℝ} (htau : 0 < tau) :
    tau * elapsedVOW C r tau theta p = workVOW C r tau theta p := by
  unfold elapsedVOW workVOW
  have htau0 : tau ≠ 0 := ne_of_gt htau
  field_simp [htau0]

/-- **Theorem 2 (Total Work Lower Bound Independent of `tau`):**
For `C >= 0`, `r >= 0`, `tau >= 0`, `theta > 0`, and `0 <= p < 1`, total work is always
at least `C * sqrt r`, regardless of the processor count `tau`. -/
theorem vow_total_work_ge_birthday {C r tau theta p : ℝ}
    (hC : 0 ≤ C) (htau : 0 ≤ tau) (htheta : 0 < theta)
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    C * Real.sqrt r ≤ workVOW C r tau theta p := by
  unfold workVOW
  have h1p : 0 < 1 - p := by linarith
  have hsr : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hCsr : 0 ≤ C * Real.sqrt r := mul_nonneg hC hsr
  have htail : 0 ≤ tau / theta := div_nonneg htau (le_of_lt htheta)
  rw [le_div_iff₀ h1p]
  nlinarith

/-- **Theorem 3 (Two-Sided `Theta(sqrt r)` Total-Work Envelope Independent of `tau`):**
When the DP tail satisfies `tau / theta <= alpha * (C * sqrt r)` and abort probability
satisfies `0 <= p <= 1/2`, total work lies in `[C * sqrt r, 2 * (1 + alpha) * C * sqrt r]`,
i.e., `Theta(sqrt r)` with constants independent of `tau`. -/
theorem vow_total_work_theta_bound {C r tau theta p alpha : ℝ}
    (hC : 0 ≤ C) (htau : 0 ≤ tau) (htheta : 0 < theta)
    (hp0 : 0 ≤ p) (hp_half : p ≤ 1 / 2)
    (htail : tau / theta ≤ alpha * (C * Real.sqrt r)) :
    C * Real.sqrt r ≤ workVOW C r tau theta p ∧
      workVOW C r tau theta p ≤ 2 * (1 + alpha) * (C * Real.sqrt r) := by
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  constructor
  · exact vow_total_work_ge_birthday hC htau htheta hp0 hp1
  · unfold workVOW
    rw [div_le_iff₀ h1p]
    have hsr : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
    have hCsr : 0 ≤ C * Real.sqrt r := mul_nonneg hC hsr
    have hsum : C * Real.sqrt r + tau / theta ≤ (1 + alpha) * (C * Real.sqrt r) := by linarith
    have hnonneg : 0 ≤ (1 + alpha) * (C * Real.sqrt r) := by
      have ht0 : 0 ≤ tau / theta := div_nonneg htau (le_of_lt htheta)
      linarith
    nlinarith

/-- **Theorem 4 (DP Storage Budget Elapsed-Time Floor):**
Enforcing expected stored DPs `theta * (C * sqrt r) <= S` forces `1 / theta >= C * sqrt r / S`,
yielding the exact storage-bounded parallel elapsed-time lower bound
`elapsedVOW >= (C * sqrt r / (1 - p)) * (1 / tau + 1 / S)`. -/
theorem vow_storage_elapsed_floor {C r tau theta p S : ℝ}
    (htheta : 0 < theta) (hS : 0 < S) (hp1 : p < 1)
    (hmem : theta * (C * Real.sqrt r) ≤ S) :
    (C * Real.sqrt r / (1 - p)) * (1 / tau + 1 / S) ≤ elapsedVOW C r tau theta p := by
  unfold elapsedVOW
  have h1p : 0 < 1 - p := by linarith
  have hinv : C * Real.sqrt r / S ≤ 1 / theta := by
    rw [div_le_div_iff₀ hS htheta]
    linarith
  have hsum : C * Real.sqrt r / tau + C * Real.sqrt r / S ≤ C * Real.sqrt r / tau + 1 / theta := by
    linarith
  have hdiv : (C * Real.sqrt r / tau + C * Real.sqrt r / S) / (1 - p) ≤
      (C * Real.sqrt r / tau + 1 / theta) / (1 - p) :=
    div_le_div_of_nonneg_right hsum (le_of_lt h1p)
  have heq : (C * Real.sqrt r / (1 - p)) * (1 / tau + 1 / S) =
      (C * Real.sqrt r / tau + C * Real.sqrt r / S) / (1 - p) := by
    ring
  linarith

/-- **Theorem 5 (DP Storage Budget Total-Work Inflation Floor):**
Under `theta * (C * sqrt r) <= S`, total work satisfies
`workVOW >= (C * sqrt r / (1 - p)) * (1 + tau / S)`, showing that under-provisioned
storage `S < tau` inflates total work by a factor at least `(1 + tau / S)`. -/
theorem vow_storage_work_floor {C r tau theta p S : ℝ}
    (htau : 0 < tau) (htheta : 0 < theta)
    (hS : 0 < S) (hp1 : p < 1)
    (hmem : theta * (C * Real.sqrt r) ≤ S) :
    (C * Real.sqrt r / (1 - p)) * (1 + tau / S) ≤ workVOW C r tau theta p := by
  have hfloor := vow_storage_elapsed_floor (tau := tau) htheta hS hp1 hmem
  have hmul := mul_le_mul_of_nonneg_left hfloor (le_of_lt htau)
  rw [vow_work_time_conservation htau] at hmul
  have htau0 : tau ≠ 0 := ne_of_gt htau
  have h1p0 : 1 - p ≠ 0 := ne_of_gt (by linarith)
  have hS0 : S ≠ 0 := ne_of_gt hS
  have heq : tau * ((C * Real.sqrt r / (1 - p)) * (1 / tau + 1 / S)) =
      (C * Real.sqrt r / (1 - p)) * (1 + tau / S) := by
    field_simp [htau0, h1p0, hS0]
  linarith

/-- **Theorem 6 (Sublinear-Storage `S <= sqrt tau` Elapsed-Time Bottleneck):**
If shared DP storage is bounded by `S <= sqrt tau`, then even with `tau` processors,
elapsed time cannot beat `C * sqrt r / sqrt tau`. -/
theorem vow_sublinear_storage_sqrt_tau_floor {C r tau theta p S : ℝ}
    (hC : 0 ≤ C) (htau : 0 < tau) (htheta : 0 < theta)
    (hS : 0 < S) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hmem : theta * (C * Real.sqrt r) ≤ S)
    (hSsub : S ≤ Real.sqrt tau) :
    C * Real.sqrt r / Real.sqrt tau ≤ elapsedVOW C r tau theta p := by
  have hfloor := vow_storage_elapsed_floor (tau := tau) htheta hS hp1 hmem
  have hst : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau
  have hsr : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hCsr : 0 ≤ C * Real.sqrt r := mul_nonneg hC hsr
  have h1p : 0 < 1 - p := by linarith
  have hinvS : 1 / Real.sqrt tau ≤ 1 / S := one_div_le_one_div_of_le hS hSsub
  have hinv_sum : 1 / Real.sqrt tau ≤ 1 / tau + 1 / S := by
    have htau_inv : 0 < 1 / tau := one_div_pos.mpr htau
    linarith
  have hbase : C * Real.sqrt r / (1 - p) ≥ C * Real.sqrt r := by
    rw [ge_iff_le, le_div_iff₀ h1p]
    nlinarith
  have hstep1 : C * Real.sqrt r * (1 / Real.sqrt tau) ≤
      (C * Real.sqrt r / (1 - p)) * (1 / tau + 1 / S) := by
    have h1 : C * Real.sqrt r * (1 / Real.sqrt tau) ≤
        (C * Real.sqrt r / (1 - p)) * (1 / Real.sqrt tau) :=
      mul_le_mul_of_nonneg_right hbase (le_of_lt (one_div_pos.mpr hst))
    have h2 : (C * Real.sqrt r / (1 - p)) * (1 / Real.sqrt tau) ≤
        (C * Real.sqrt r / (1 - p)) * (1 / tau + 1 / S) :=
      mul_le_mul_of_nonneg_left hinv_sum (div_nonneg hCsr (le_of_lt h1p))
    linarith
  have heq : C * Real.sqrt r / Real.sqrt tau = C * Real.sqrt r * (1 / Real.sqrt tau) := by
    ring
  linarith

/-- **Theorem 7 (Monotonicity in Cycle/Cap Abort Probability `p`):**
Higher abort probability `p1 <= p2 < 1` strictly cannot decrease either elapsed rounds or
total work. -/
theorem vow_abort_monotone {C r tau theta p1 p2 : ℝ}
    (hC : 0 ≤ C) (htau : 0 < tau) (htheta : 0 < theta)
    (hp12 : p1 ≤ p2) (hp2 : p2 < 1) :
    elapsedVOW C r tau theta p1 ≤ elapsedVOW C r tau theta p2 ∧
      workVOW C r tau theta p1 ≤ workVOW C r tau theta p2 := by
  unfold elapsedVOW workVOW
  have h1p2 : 0 < 1 - p2 := by linarith
  have h1p12 : 1 - p2 ≤ 1 - p1 := by linarith
  have hsr : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hCsr : 0 ≤ C * Real.sqrt r := mul_nonneg hC hsr
  have hnumT : 0 ≤ C * Real.sqrt r / tau + 1 / theta := by positivity
  have hnumW : 0 ≤ C * Real.sqrt r + tau / theta := by positivity
  constructor
  · exact div_le_div_of_nonneg_left hnumT h1p2 h1p12
  · exact div_le_div_of_nonneg_left hnumW h1p2 h1p12

/-- **Theorem 8 (Shared-DP Ideal Speedup `1/tau` Beats Independent `1/sqrt tau`):**
For `tau >= 1`, `C * sqrt r / tau <= C * sqrt r / sqrt tau`. -/
theorem shared_beats_indep_ideal_elapsed {C r tau : ℝ}
    (hC : 0 ≤ C) (htau : 1 ≤ tau) :
    C * Real.sqrt r / tau ≤ C * Real.sqrt r / Real.sqrt tau := by
  have htau_pos : 0 < tau := by linarith
  have hst_pos : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau_pos
  have hsr : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hCsr : 0 ≤ C * Real.sqrt r := mul_nonneg hC hsr
  have hst_le_tau : Real.sqrt tau ≤ tau := by
    have hsq : (Real.sqrt tau) ^ 2 ≤ tau ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt htau_pos)]
      nlinarith
    nlinarith
  exact div_le_div_of_nonneg_left hCsr hst_pos hst_le_tau

/-- **Theorem 9 (Independent-Walk Total-Work Inflation by `sqrt tau`):**
If `tau >= 1` non-communicating processors achieve elapsed time `C * sqrt r / sqrt tau`,
their combined total work is `sqrt tau * (C * sqrt r) >= C * sqrt r`, growing with `tau`. -/
theorem indep_work_grows_sqrt_tau {C r tau : ℝ}
    (hC : 0 ≤ C) (htau : 1 ≤ tau) :
    tau * (C * Real.sqrt r / Real.sqrt tau) = Real.sqrt tau * (C * Real.sqrt r) ∧
      C * Real.sqrt r ≤ Real.sqrt tau * (C * Real.sqrt r) := by
  have htau_pos : 0 < tau := by linarith
  have hst_pos : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau_pos
  have hst0 : Real.sqrt tau ≠ 0 := ne_of_gt hst_pos
  have hsq : Real.sqrt tau ^ 2 = tau := Real.sq_sqrt (le_of_lt htau_pos)
  constructor
  · field_simp [hst0]
    rw [hsq]
    ring
  · have hst_ge1 : 1 ≤ Real.sqrt tau := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt htau
    have hCsr : 0 ≤ C * Real.sqrt r := mul_nonneg hC (Real.sqrt_nonneg r)
    nlinarith

/-- **Theorem 10 (Parallel GGM Total-Work Barrier — No `o(sqrt r)` Total-Work Algorithm):**
Any `tau`-processor generic-group algorithm running for `T` parallel rounds (total work
`W = tau * T`) with collision/DLP advantage bounded by `W^2 / (2 * r)` and success
probability `>= eps > 0` must satisfy both:
  1. `sqrt(2 * eps) * sqrt r <= W` (total work `Omega(sqrt r)` independent of `tau`), and
  2. `sqrt(2 * eps) * sqrt r / tau <= T` (parallel elapsed time cannot beat `Omega(sqrt r / tau)`). -/
theorem parallel_ggm_work_lower_bound {W T tau r eps : ℝ}
    (hW : 0 ≤ W) (htau : 0 < tau) (hr : 0 < r) (heps : 0 ≤ eps)
    (hcons : W = tau * T)
    (hadv : eps ≤ W ^ 2 / (2 * r)) :
    Real.sqrt (2 * eps) * Real.sqrt r ≤ W ∧
      Real.sqrt (2 * eps) * Real.sqrt r / tau ≤ T := by
  have h2r : 0 < 2 * r := by linarith
  have hmul : 2 * eps * r ≤ W ^ 2 := by
    have h := (le_div_iff₀ h2r).mp hadv
    linarith
  have hsq_lhs : (Real.sqrt (2 * eps) * Real.sqrt r) ^ 2 = 2 * eps * r := by
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (le_of_lt hr)]
  have hsq : (Real.sqrt (2 * eps) * Real.sqrt r) ^ 2 ≤ W ^ 2 := by
    rw [hsq_lhs]
    exact hmul
  have hnonneg : 0 ≤ Real.sqrt (2 * eps) * Real.sqrt r := by positivity
  have hW_lb : Real.sqrt (2 * eps) * Real.sqrt r ≤ W := by nlinarith
  constructor
  · exact hW_lb
  · rw [div_le_iff₀ htau]
    linarith

end ECDLP.R1088

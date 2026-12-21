import Mathlib.Tactic

/-!
# Exact Algebraic `dl16` Ceilings and Entry-Time Censoring Bounds for `P = 6` Sub-Channels (D-01)

Original Lean 4 + Mathlib formalization resolving the `dmin22` ceiling anomaly in `T-2962`
(`S-03664`), where observed `P6_(2,2)` minima across `J ∈ {56, 64, 72}` were
`5.2434M, 5.1618M, 5.2951M` against a naive `5.1M` threshold:

1. `p6_escape_ceiling_22`: a `P6_(2,2)` trap emitting `2` escapes per `6`-step cycle after
   entry time `τ ≤ T` accumulates exactly `(T - τ) / 3` escapes (bounded above by `T / 3`).
2. `p6_escape_ceiling_12`: a `P6_(1,2)` trap emitting `1` escape per `6`-step cycle after
   entry time `τ ≤ T` accumulates exactly `(T - τ) / 6` escapes (bounded above by `T / 6`).
3. `p6_channel_2to1_ratio`: at identical entry time `τ ≤ T`, the exact rational escape rates
   satisfy `rate22 = 2 * rate12` (`(T - τ) / 3 = 2 * ((T - τ) / 6)`).
4. `p6_22_below_threshold_iff_entry_time`: for any horizon `T > 0` and threshold `θ < T / 3`,
   `(T - τ) / 3 ≤ θ ↔ T - 3 * θ ≤ τ` (for `T = 16M` and `θ = 5.1M`, `τ ≥ 700,000` is required!).
5. `p6_22_naive_51m_impossible_early_entry`: if `τ < 700,000` at `T = 16,000,000`, then
   `(T - τ) / 3 > 5,100,000` strictly.
-/

namespace P6SubchannelCeiling

/-- **1. `P6_(2,2)` escape rate ceiling** (`2` escapes per `6`-step cycle over horizon `T`, entry `τ`). -/
theorem p6_escape_ceiling_22 {T τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) :
    2 * ((T - τ) / 6) = (T - τ) / 3 ∧ (T - τ) / 3 ≤ T / 3 := by
  constructor <;> linarith

/-- **2. `P6_(1,2)` escape rate ceiling** (`1` escape per `6`-step cycle over horizon `T`, entry `τ`). -/
theorem p6_escape_ceiling_12 {T τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) :
    1 * ((T - τ) / 6) = (T - τ) / 6 ∧ (T - τ) / 6 ≤ T / 6 := by
  constructor <;> linarith

/-- **3. Exact `2 : 1` escape-rate separation between `P6_(2,2)` and `P6_(1,2)`**. -/
theorem p6_channel_2to1_ratio (T τ : ℝ) :
    2 * ((T - τ) / 6) = 2 * (1 * ((T - τ) / 6)) := by
  ring

/-- **4. Necessary and sufficient entry-time condition** for `P6_(2,2)` escape count `≤ θ`. -/
theorem p6_22_below_threshold_iff_entry_time (T τ θ : ℝ) :
    (T - τ) / 3 ≤ θ ↔ T - 3 * θ ≤ τ := by
  constructor <;> intro h <;> linarith

/-- **5. Specialization to `T-2962` (`T = 16,000,000`, `θ = 5,100,000`)**:
any `P6_(2,2)` walk entering its trap before step `700,000` strictly exceeds `5,100,000`. -/
theorem p6_22_t2962_early_entry_exceeds {τ : ℝ} (hτ : τ < 700000) :
    (5100000 : ℝ) < (16000000 - τ) / 3 := by
  linarith

/-- **6. Exact separation gap between `P6_(1,2)` ceiling and `P6_(2,2)` midpoint**:
for any `P6_(1,2)` (`τ ≥ 0`) and any `P6_(2,2)` (`τ < T / 2`), `P6_(1,2) < P6_(2,2)` strictly. -/
theorem p6_channels_strictly_separated {T τ1 τ2 : ℝ}
    (h1 : 0 ≤ τ1) (h2 : τ2 < T / 2) :
    (T - τ1) / 6 < (T - τ2) / 3 := by
  linarith

/-- **7. Adaptive `0.9 * (8M / P)` threshold separation at `P = 6`** (`T-3038`):
for `T = 8,000,000`, `P6_(1,2)` with `τ < 800,000` exceeds `0.9 * (8,000,000 / 6) = 1,200,000`. -/
theorem p6_12_adaptive_threshold_t3038 {τ : ℝ} (hτ : τ < 800000) :
    (0.9 : ℝ) * (8000000 / 6) < (8000000 - τ) / 6 := by
  linarith

/-- **8. Exact `P = 4` `u * v = -1` escape-count bound** (`T-3037` Arm 0, `1` escape per `4`-step cycle):
for `T = 16,000,000` and entry `τ < 400,000`, `esc > 3,900,000`. -/
theorem p4_arm0_t3037_escape_lb {τ : ℝ} (hτ : τ < 400000) :
    (3900000 : ℝ) < (16000000 - τ) / 4 := by
  linarith

end P6SubchannelCeiling

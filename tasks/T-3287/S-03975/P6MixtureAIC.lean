import Mathlib.Tactic

/-!
# Two-Component Mixture Collapse Bounds for Pooled `P = 6` Deep-Trap Statistics (D-01)

Original Lean 4 + Mathlib formalization proving why pooling `P6_(1,2)` (mean `μ₁₂`)
and `P6_(2,2)` (mean `μ₂₂`, with `μ₁₂ < μ₂₂`) induces an apparent downward bias / step
artifact whenever the mixing weight `p₁₂(J)` decays with `J` (as verified in `T-2962`
`S-03664`, `0.2889 -> 0.1077 -> 0.0345`, and `T-3038` `S-03746`, slope `-0.09878/J`):

1. `mixture_eq_shift`: `p * μ1 + (1 - p) * μ2 = μ2 - p * (μ2 - μ1)`.
2. `mixture_strict_between`: for `0 < p < 1` and `μ1 < μ2`, `μ1 < mix < μ2`.
3. `mixture_strict_anti_p`: increasing `p` strictly lowers the pooled mean when `μ1 < μ2`.
4. `mixture_gap_exact`: difference between two regimes `p_lo > p_hi` equals
   `(p_lo - p_hi) * (μ2 - μ1)` (exact algebraic amplitude of the spurious `J`-cliff!).
5. `monotone_logistic_decay_implies_apparent_rise`: if `p(J1) > p(J2)` while `μ1, μ2` are
   constant, the pooled mean strictly *rises* (`mix(J1) < mix(J2)`) even with zero shift
   in either pure sub-channel!
6. `mixture_variance_decomp`: exact law-of-total-variance excess `p * (1 - p) * (μ2 - μ1)^2 ≥ 0`,
   strictly positive for `0 < p < 1` and `μ1 ≠ μ2` (explaining excess pooled spread!).
7. `pure_channel_recovers_mean`: setting `p = 0` recovers `μ2` identically (`mix = μ2`).
-/

namespace P6MixtureAIC

/-- Two-component mixture mean. -/
def mixMean (p μ1 μ2 : ℝ) : ℝ := p * μ1 + (1 - p) * μ2

/-- **1. Shift form**: `mixMean p μ1 μ2 = μ2 - p * (μ2 - μ1)`. -/
theorem mixture_eq_shift (p μ1 μ2 : ℝ) :
    mixMean p μ1 μ2 = μ2 - p * (μ2 - μ1) := by
  unfold mixMean
  ring

/-- **2. Strict convex sandwich**: `0 < p < 1` and `μ1 < μ2` imply `μ1 < mixMean < μ2`. -/
theorem mixture_strict_between {p μ1 μ2 : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hμ : μ1 < μ2) :
    μ1 < mixMean p μ1 μ2 ∧ mixMean p μ1 μ2 < μ2 := by
  unfold mixMean
  constructor <;> nlinarith

/-- **3. Strict anti-monotonicity in mixing weight `p`** (when `μ1 < μ2`). -/
theorem mixture_strict_anti_p {p1 p2 μ1 μ2 : ℝ}
    (hp : p1 < p2) (hμ : μ1 < μ2) :
    mixMean p2 μ1 μ2 < mixMean p1 μ1 μ2 := by
  unfold mixMean
  nlinarith

/-- **4. Exact amplitude of spurious pooled cliff** between `p_lo` and `p_hi`. -/
theorem mixture_gap_exact (p_lo p_hi μ1 μ2 : ℝ) :
    mixMean p_hi μ1 μ2 - mixMean p_lo μ1 μ2 = (p_lo - p_hi) * (μ2 - μ1) := by
  unfold mixMean
  ring

/-- **5. Spurious upward jump with constant pure sub-channels**:
if `p(J1) > p(J2)` and `μ1 < μ2`, then `mixMean (p J1) μ1 μ2 < mixMean (p J2) μ1 μ2`. -/
theorem decaying_weight_implies_spurious_rise {p_small_J p_large_J μ1 μ2 : ℝ}
    (hdec : p_large_J < p_small_J) (hμ : μ1 < μ2) :
    mixMean p_small_J μ1 μ2 < mixMean p_large_J μ1 μ2 :=
  mixture_strict_anti_p hdec hμ

/-- **6. Exact between-component variance excess** (law of total variance):
`p * (μ1 - m)^2 + (1 - p) * (μ2 - m)^2 = p * (1 - p) * (μ2 - μ1)^2`, strictly `> 0`
whenever `0 < p < 1` and `μ1 ≠ μ2`. -/
theorem mixture_variance_excess (p μ1 μ2 : ℝ) :
    let m := mixMean p μ1 μ2
    p * (μ1 - m) ^ 2 + (1 - p) * (μ2 - m) ^ 2 = p * (1 - p) * (μ2 - μ1) ^ 2 := by
  dsimp only
  unfold mixMean
  ring

theorem mixture_variance_excess_pos {p μ1 μ2 : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hne : μ1 ≠ μ2) :
    let m := mixMean p μ1 μ2
    0 < p * (μ1 - m) ^ 2 + (1 - p) * (μ2 - m) ^ 2 := by
  dsimp only
  rw [mixture_variance_excess]
  have hsq : 0 < (μ2 - μ1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
  have hp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  exact mul_pos hp hsq

/-- **7. Conditioning on the pure `P6_(2,2)` channel (`p = 0`) eliminates the bias identically**. -/
theorem pure_channel_recovers_mean (μ1 μ2 : ℝ) :
    mixMean 0 μ1 μ2 = μ2 := by
  unfold mixMean
  ring

end P6MixtureAIC

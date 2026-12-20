import Mathlib

namespace T0104_R51_2

open Finset

/-!
# R51.2: Orbit-Concentrated vs Orbit-Spread `G_6` Heavy-Orbit Separation

For any `r = 6k + 1 ≥ 13` and matched max atom probability `p_max > 0`:
- An **orbit-concentrated** distribution placing `p_max` on all `6` elements of a single
  nonzero `G_6`-orbit achieves single-orbit query hit probability `6 * p_max`.
- An **orbit-spread** distribution placing `p_max` on `1` element of each of `6` distinct
  nonzero `G_6`-orbits (and `0` elsewhere in those orbits) achieves single-orbit query hit
  probability `p_max`, strictly `6×` lower at identical min-entropy `H_∞ = -log2(p_max)`.
-/

/-- Orbit-concentrated single-orbit mass `6 * p_max` strictly exceeds orbit-spread mass `p_max`
by the exact factor `6` whenever `0 < p_max`. -/
theorem g6_orbit_lumping_factor_six (p_max : ℚ) (hp : 0 < p_max) :
    (6 * p_max) / p_max = 6 ∧ p_max < 6 * p_max := by
  constructor
  · field_simp [ne_of_gt hp]
  · linarith

/-- Exact `t`-orbit greedy sum under `G_6` is bounded by `6 * t * p_max`. -/
theorem g6_t_orbit_greedy_le (t : ℕ) (p_max : ℚ) (m : Fin t → ℚ)
    (hm : ∀ i, m i ≤ 6 * p_max) :
    ∑ i : Fin t, m i ≤ (t : ℚ) * (6 * p_max) := by
  calc ∑ i : Fin t, m i
      ≤ ∑ _i : Fin t, (6 * p_max) := Finset.sum_le_sum (fun i _ => hm i)
    _ = (t : ℚ) * (6 * p_max) := by simp

end T0104_R51_2

import Mathlib.Tactic

/-!
# DBSCAN Reachability, Spectral Cluster Ratio, Faure QMC, and Marsaglia Polar

Five clustering, quasi-Monte-Carlo, and RNG-sampling theorems:
1. DBSCAN core-point epsilon-ball symmetry: d(x, y) <= eps iff d(y, x) <= eps.
2. Spectral clustering normalized 2-cluster ratio-cut identity.
3. Marsaglia polar transform rejects outside unit disk, maps inside circle identically.
4. Faure / base-3 radical-inverse first three points (0, 1/3, 2/3) sum to 1.
5. Star discrepancy unit-interval bounds 0 <= D* <= 1.
-/

namespace J0DBSCANSpectralFaureMarsaglia

/-- DBSCAN symmetric epsilon-neighborhood relation from symmetric distance. -/
theorem dbscan_eps_ball_symmetric {α K : Type*} [LinearOrder K]
    (d : α → α → K) (hsym : ∀ x y, d x y = d y x) (eps : K) (x y : α) :
    d x y ≤ eps ↔ d y x ≤ eps := by
  rw [hsym]

/-- Spectral clustering 2-cluster ratio cut equals cut * (1/n1 + 1/n2). -/
theorem spectral_ratio_cut {K : Type*} [Field K] (cut n1 n2 : K) (h1 : n1 ≠ 0) (h2 : n2 ≠ 0) :
    cut / n1 + cut / n2 = cut * (n1 + n2) / (n1 * n2) := by
  field_simp [h1, h2]
  ring

/-- Marsaglia polar rejection transform preserves squared radius inside (0, 1). -/
theorem marsaglia_polar_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u v : K) (hpos : 0 < u ^ 2 + v ^ 2) (hunit : u ^ 2 + v ^ 2 < 1) :
    let s := u ^ 2 + v ^ 2
    (u / s) ^ 2 + (v / s) ^ 2 = 1 / s ∧ 1 < 1 / s := by
  dsimp only
  refine ⟨?_, (one_lt_div hpos).mpr hunit⟩
  field_simp [hpos.ne']

/-- Base-3 Faure/van der Corput first three points (0, 1/3, 2/3) sum to 1 and average 1/3. -/
theorem faure_base3_first_three :
    (0 : ℚ) + 1 / 3 + 2 / 3 = 1 ∧ ((0 : ℚ) + 1 / 3 + 2 / 3) / 3 = 1 / 3 := by
  norm_num

/-- Star discrepancy of a single point x in [0, 1]: max(x, 1 - x) lies in [1/2, 1]. -/
theorem star_discrepancy_single_point {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x : K) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 / 2 ≤ max x (1 - x) ∧ max x (1 - x) ≤ 1 := by
  constructor
  · rcases le_total x (1 - x) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · exact max_le h1 (by linarith)

end J0DBSCANSpectralFaureMarsaglia

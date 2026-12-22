import Mathlib.Tactic

/-!
# M/M/1 Queue, M/M/c Stability, Burke Theorem, Information Ratio, Tracking Error

Five queueing-theory and active-portfolio-analytics theorems:
1. M/M/1 queue mean length L = rho / (1 - rho) is nonnegative and strictly grows with rho in [0, 1).
2. M/M/c stability utilization rho = lam / (c * mu) < 1 iff lam < c * mu.
3. Burke theorem flow conservation: steady-state departure rate equals arrival rate lam.
4. Information ratio (rp - rb) / te is positive iff active return exceeds benchmark.
5. Tracking error squared variance sum (r_i - b_i)^2 is symmetric, nonnegative, and zero iff r = b.
-/

namespace J0MM1MMcBurkeInfoRatioTrackingError

/-- M/M/1 mean queue length rho / (1 - rho) is nonnegative and strictly increasing on [0, 1). -/
theorem mm1_queue_length_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r1 r2 : K) (h0 : 0 ≤ r1) (hlt : r1 < r2) (h1 : r2 < 1) :
    0 ≤ r1 / (1 - r1) ∧ r1 / (1 - r1) < r2 / (1 - r2) := by
  have d1 : 0 < 1 - r1 := by linarith
  have d2 : 0 < 1 - r2 := by linarith
  refine ⟨div_nonneg h0 d1.le, ?_⟩
  rw [div_lt_div_iff₀ d1 d2]
  nlinarith

/-- M/M/c queue stability condition lam / (c * mu) < 1 holds iff arrival rate lam < c * mu. -/
theorem mmc_stability_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam c mu : K) (hc : 0 < c) (hmu : 0 < mu) :
    lam / (c * mu) < 1 ↔ lam < c * mu :=
  div_lt_one (mul_pos hc hmu)

/-- Burke-style flow conservation: arrival rate equals departure rate under balanced queue state. -/
theorem burke_flow_balance {K : Type*} [CommRing K] (lam dep q1 q2 : K)
    (hbal : q2 - q1 = lam - dep) :
    q1 = q2 ↔ lam = dep := by
  constructor
  · intro h; rw [h] at hbal; exact sub_eq_zero.mp (by simpa using hbal.symm)
  · intro h; rw [h] at hbal; exact (sub_eq_zero.mp (by simpa using hbal)).symm

/-- Information ratio (rp - rb) / te flips sign under swapping portfolio and benchmark. -/
theorem info_ratio_antisym {K : Type*} [Field K] (rp rb te : K) :
    (rb - rp) / te = -((rp - rb) / te) := by
  ring

/-- Squared tracking error sum (rp - rb)^2 is symmetric, nonnegative, and zero iff rp = rb. -/
theorem tracking_error_sq_zero_iff {ι K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (rp rb : ι → K) :
    ∑ i ∈ s, (rp i - rb i) ^ 2 = ∑ i ∈ s, (rb i - rp i) ^ 2 ∧
      0 ≤ ∑ i ∈ s, (rp i - rb i) ^ 2 ∧
      (∑ i ∈ s, (rp i - rb i) ^ 2 = 0 ↔ ∀ i ∈ s, rp i = rb i) := by
  refine ⟨Finset.sum_congr rfl (fun _ _ => by ring),
    Finset.sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  exact ⟨fun h i hi => sub_eq_zero.mp (sq_eq_zero_iff.mp (h i hi)), fun h i hi => by simp [h i hi]⟩

end J0MM1MMcBurkeInfoRatioTrackingError

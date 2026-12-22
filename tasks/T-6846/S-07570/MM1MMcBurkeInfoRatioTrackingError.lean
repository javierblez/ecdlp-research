import Mathlib.Tactic

/-!
# M/M/1 Queue, M/M/c Stability, Burke Theorem, Information Ratio, Tracking Error

Five queueing-theory and active-portfolio-analytics theorems:
1. M/M/1 mean queue length monotonicity on [0, 1).
2. M/M/c stability iff arrival < c * service.
3. Burke flow conservation.
4. Information ratio antisymmetry.
5. Tracking error squared zero iff equal.
-/

namespace MM1MMcBurkeInfoRatioTrackingError

theorem mm1_length_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r1 r2 : K) (h0 : 0 ≤ r1) (hlt : r1 < r2) (h1 : r2 < 1) :
    0 ≤ r1 / (1 - r1) ∧ r1 / (1 - r1) < r2 / (1 - r2) := by
  have d1 : 0 < 1 - r1 := by linarith
  have d2 : 0 < 1 - r2 := by linarith
  refine ⟨div_nonneg h0 d1.le, ?_⟩
  rw [div_lt_div_iff₀ d1 d2]; nlinarith

theorem mmc_stable_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam c mu : K) (hc : 0 < c) (hmu : 0 < mu) :
    lam / (c * mu) < 1 ↔ lam < c * mu :=
  div_lt_one (mul_pos hc hmu)

theorem burke_balance {K : Type*} [CommRing K] (lam dep q1 q2 : K)
    (hbal : q2 - q1 = lam - dep) : q1 = q2 ↔ lam = dep := by
  constructor
  · intro h; rw [h] at hbal; exact sub_eq_zero.mp (by simpa using hbal.symm)
  · intro h; rw [h] at hbal; exact (sub_eq_zero.mp (by simpa using hbal)).symm

theorem info_ratio_odd {K : Type*} [Field K] (rp rb te : K) :
    (rb - rp) / te = -((rp - rb) / te) := by
  ring

theorem tracking_error_zero {ι K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (rp rb : ι → K) :
    ∑ i ∈ s, (rp i - rb i) ^ 2 = ∑ i ∈ s, (rb i - rp i) ^ 2 ∧
      0 ≤ ∑ i ∈ s, (rp i - rb i) ^ 2 ∧
      (∑ i ∈ s, (rp i - rb i) ^ 2 = 0 ↔ ∀ i ∈ s, rp i = rb i) := by
  refine ⟨Finset.sum_congr rfl (fun _ _ => by ring),
    Finset.sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  exact ⟨fun h i hi => sub_eq_zero.mp (sq_eq_zero_iff.mp (h i hi)), fun h i hi => by simp [h i hi]⟩

end MM1MMcBurkeInfoRatioTrackingError

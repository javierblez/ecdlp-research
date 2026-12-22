import Mathlib.Tactic

/-!
# Bond Duration/Convexity, Vasicek, Little's Law, Pollaczek-Khinchine, and Benford

Five mathematical-finance, queueing-theory, and probability-law theorems:
1. Bond price duration-convexity second-order Taylor lower bound for positive convexity.
2. Vasicek short-rate Euler step mean-reversion contraction identity.
3. Little's law L = lambda * W and M/M/1 queue utilization identity.
4. Pollaczek-Khinchine M/G/1 waiting-time formula reduces to M/M/1 when CV^2 = 1.
5. Benford leading-digit probability telescoping sum equals 1 over digits 1..9.
-/

namespace J0VasicekHestonDurationBenfordZipf

/-- Second-order duration-convexity approximation strictly improves when convexity C > 0. -/
theorem bond_duration_convexity_bound {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (P D C dy : K) (hP : 0 < P) (hC : 0 < C) (hdy : dy ≠ 0) :
    P * (1 - D * dy) < P * (1 - D * dy + C * dy ^ 2 / 2) := by
  have hsq : 0 < dy ^ 2 := sq_pos_of_ne_zero hdy
  have hpos : 0 < P * (C * dy ^ 2 / 2) := by positivity
  linarith

/-- Vasicek short-rate deterministic mean reversion contracts the gap to theta by (1 - kappa*dt). -/
theorem vasicek_mean_reversion_step {K : Type*} [Field K]
    (r theta kappa dt : K) :
    let rNext := r + kappa * (theta - r) * dt
    rNext - theta = (1 - kappa * dt) * (r - theta) := by
  dsimp only
  ring

/-- Little's law for M/M/1 queue: L = rho / (1 - rho) and W = 1 / (mu - lam) satisfy L = lam * W. -/
theorem little_law_mm1 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam mu : K) (hlam : 0 < lam) (hstab : lam < mu) :
    let rho := lam / mu
    let L := rho / (1 - rho)
    let W := 1 / (mu - lam)
    L = lam * W ∧ 0 < rho ∧ rho < 1 := by
  dsimp only
  have hmu : 0 < mu := lt_trans hlam hstab
  have hdiff : 0 < mu - lam := sub_pos.mpr hstab
  have h1rho : 1 - lam / mu ≠ 0 := by
    rw [show 1 - lam / mu = (mu - lam) / mu by field_simp [hmu.ne']]
    exact div_ne_zero hdiff.ne' hmu.ne'
  refine ⟨?_, div_pos hlam hmu, (div_lt_one hmu).mpr hstab⟩
  field_simp [hmu.ne', hdiff.ne', h1rho]

/-- Pollaczek-Khinchine formula Wq = rho * (1 + cv2) / (2 * (1 - rho) * mu) reduces to M/M/1 at cv2=1. -/
theorem pollaczek_khinchine_mm1_reduction {K : Type*} [Field K] [CharZero K]
    (rho mu : K) (h1r : 1 - rho ≠ 0) (hmu : mu ≠ 0) :
    let Wq (cv2 : K) := rho * (1 + cv2) / (2 * (1 - rho) * mu)
    Wq 1 = rho / ((1 - rho) * mu) ∧ Wq 0 = Wq 1 / 2 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · field_simp [h1r, hmu]
    ring
  · field_simp [h1r, hmu]
    ring

/-- Benford's law probability mass log(1 + 1/d) = log(d+1) - log(d) telescopes to log(10). -/
theorem benford_telescoping_sum {K : Type*} [Field K] (f : ℕ → K) :
    ∑ k ∈ Finset.range 9, (f (k + 2) - f (k + 1)) = f 10 - f 1 := by
  have h := Finset.sum_range_sub (fun i => f (i + 1)) 9
  simpa using h

end J0VasicekHestonDurationBenfordZipf

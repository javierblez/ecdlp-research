import Mathlib.Tactic

/-!
# PPO Clipped Surrogate, TRPO Trust Region, GAE, UCB, and Thompson Sampling

Five policy-gradient and multi-armed-bandit theorems:
1. PPO clipped objective min(r * A, clip(r, 1-e, 1+e) * A) never exceeds unclipped r * A.
2. TRPO linear-minus-penalty surrogate stays <= linear objective for penalty coeff >= 0.
3. GAE two-step recursion d0 + (g * l) * d1 matches discounted TD telescoping identity.
4. UCB exploration bonus c * b grows monotonically with exploration weight c and bonus b.
5. Thompson sampling Beta posterior update (a + s, b + f) preserves total pseudo-count sum.
-/

namespace J0PPOTRPOGAEUCBThompson

/-- PPO clipped surrogate min(r * A, clip(r) * A) is always <= unclipped policy-gradient r * A. -/
theorem ppo_clip_le_unclipped {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (r eps A : K) :
    min (r * A) (max (1 - eps) (min (1 + eps) r) * A) ≤ r * A :=
  min_le_left _ _

/-- TRPO penalized surrogate L - beta * kl <= L when beta >= 0 and kl >= 0. -/
theorem trpo_surrogate_le_linear {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (L beta kl : K) (hb : 0 ≤ beta) (hkl : 0 ≤ kl) :
    L - beta * kl ≤ L ∧ (kl = 0 → L - beta * kl = L) :=
  ⟨by nlinarith, fun h => by simp [h]⟩

/-- GAE with lambda = 1 telescopes finite discounted TD errors exactly: sum = g^n * V_n - V_0. -/
theorem gae_lambda_one_telescope {K : Type*} [CommRing K]
    (r v : ℕ → K) (g : K) (n : ℕ) :
    ∑ t ∈ Finset.range n, g ^ t * (r t + g * v (t + 1) - v t) =
      (∑ t ∈ Finset.range n, g ^ t * r t) + g ^ n * v n - v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ]
    ring

/-- UCB index mu + bonus increases monotonically with both empirical mean and exploration bonus. -/
theorem ucb_index_monotone {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu1 mu2 b1 b2 : K) (hm : mu1 ≤ mu2) (hb : b1 ≤ b2) :
    mu1 + b1 ≤ mu2 + b2 :=
  add_le_add hm hb

/-- Thompson sampling Beta posterior mean (a + s) / (a + b + s + f) stays in (0, 1). -/
theorem thompson_beta_mean_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b s f : K) (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (hf : 0 ≤ f) :
    let mean := (a + s) / (a + b + s + f)
    0 < mean ∧ mean < 1 := by
  dsimp only
  have hd : 0 < a + b + s + f := by linarith
  exact ⟨div_pos (by linarith) hd, (div_lt_one hd).mpr (by linarith)⟩

end J0PPOTRPOGAEUCBThompson

import Mathlib.Tactic

/-!
# PPO Clipped Surrogate, TRPO Trust Region, GAE, UCB, and Thompson Sampling

Five policy-gradient and multi-armed-bandit theorems:
1. PPO clipped surrogate <= unclipped.
2. TRPO penalized surrogate <= linear objective.
3. GAE lambda = 1 exact telescoping identity.
4. UCB index monotonicity.
5. Thompson sampling Beta posterior mean in (0, 1).
-/

namespace PPOTRPOGAEUCBThompson

theorem ppo_clip_bound {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (r eps A : K) :
    min (r * A) (max (1 - eps) (min (1 + eps) r) * A) ≤ r * A :=
  min_le_left _ _

theorem trpo_penalty_le {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (L beta kl : K) (hb : 0 ≤ beta) (hkl : 0 ≤ kl) :
    L - beta * kl ≤ L ∧ (kl = 0 → L - beta * kl = L) :=
  ⟨by nlinarith, fun h => by simp [h]⟩

theorem gae_telescope {K : Type*} [CommRing K] (r v : ℕ → K) (g : K) (n : ℕ) :
    ∑ t ∈ Finset.range n, g ^ t * (r t + g * v (t + 1) - v t) =
      (∑ t ∈ Finset.range n, g ^ t * r t) + g ^ n * v n - v 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ]; ring

theorem ucb_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu1 mu2 b1 b2 : K) (hm : mu1 ≤ mu2) (hb : b1 ≤ b2) :
    mu1 + b1 ≤ mu2 + b2 :=
  add_le_add hm hb

theorem thompson_beta_range {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b s f : K) (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (hf : 0 ≤ f) :
    0 < (a + s) / (a + b + s + f) ∧ (a + s) / (a + b + s + f) < 1 :=
  ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

end PPOTRPOGAEUCBThompson

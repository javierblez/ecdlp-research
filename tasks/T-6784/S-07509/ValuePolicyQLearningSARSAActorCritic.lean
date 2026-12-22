import Mathlib.Tactic

/-!
# Value Iteration, Policy Iteration, Q-Learning, SARSA, and Actor-Critic

Five reinforcement-learning and Markov-decision-process theorems:
1. Bellman contraction bound.
2. Policy iteration monotonicity.
3. Q-learning update convex bounds.
4. SARSA TD error zero iff Bellman equality.
5. Actor-critic baseline subtraction invariance.
-/

namespace ValuePolicyQLearningSARSAActorCritic

theorem vi_contraction {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (g r u v : K) (hg0 : 0 ≤ g) (hg1 : g < 1) :
    |(r + g * u) - (r + g * v)| = g * |u - v| ∧
      (u ≠ v → |(r + g * u) - (r + g * v)| < |u - v|) := by
  rw [show (r + g * u) - (r + g * v) = g * (u - v) by ring, abs_mul, abs_of_nonneg hg0]
  exact ⟨rfl, fun hne => by nlinarith [abs_pos.mpr (sub_ne_zero.mpr hne)]⟩

theorem pi_monotone {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (r g v1 v2 : K) (hg : 0 ≤ g) (hle : v1 ≤ v2) :
    r + g * v1 ≤ r + g * v2 := by
  nlinarith

theorem q_update_range {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a q tgt : K) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    min q tgt ≤ (1 - a) * q + a * tgt ∧ (1 - a) * q + a * tgt ≤ max q tgt :=
  ⟨by nlinarith [min_le_left q tgt, min_le_right q tgt],
    by nlinarith [le_max_left q tgt, le_max_right q tgt]⟩

theorem sarsa_td_zero {K : Type*} [CommRing K] (r g q qNext : K) :
    r + g * qNext - q = 0 ↔ q = r + g * qNext :=
  ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩

theorem ac_baseline_inv {ι K : Type*} [CommRing K]
    (s : Finset ι) (grad adv : ι → K) (b : K) (hzero : ∑ i ∈ s, grad i = 0) :
    ∑ i ∈ s, grad i * (adv i - b) = ∑ i ∈ s, grad i * adv i := by
  simp_rw [show ∀ i, grad i * (adv i - b) = grad i * adv i - b * grad i from fun _ => by ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero]

end ValuePolicyQLearningSARSAActorCritic

import Mathlib.Tactic

/-!
# Value Iteration, Policy Iteration, Q-Learning, SARSA, and Actor-Critic

Five reinforcement-learning and Markov-decision-process theorems:
1. Bellman value-iteration operator is a gamma-contraction: |T(u) - T(v)| <= gamma * |u - v|.
2. Policy iteration monotonicity: v_new >= v_old yields discounted gain across horizon steps.
3. Q-learning convex blend (1 - a) * q + a * target stays inside [min q target, max q target].
4. SARSA temporal-difference error delta = r + g * q' - q vanishes at fixed point.
5. Actor-critic advantage baseline subtraction E[g * (Q - b)] leaves zero-mean baseline invariant.
-/

namespace J0ValuePolicyQLearningSARSAActorCritic

/-- Bellman contraction bound: if |u' - v'| <= |u - v| and 0 <= g < 1, |g*u' - g*v'| < |u - v|. -/
theorem value_iteration_contraction {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (g r u v : K) (hg0 : 0 ≤ g) (hg1 : g < 1) :
    |(r + g * u) - (r + g * v)| = g * |u - v| ∧
      (u ≠ v → |(r + g * u) - (r + g * v)| < |u - v|) := by
  have heq : (r + g * u) - (r + g * v) = g * (u - v) := by ring
  rw [heq, abs_mul, abs_of_nonneg hg0]
  exact ⟨rfl, fun hne => by nlinarith [abs_pos.mpr (sub_ne_zero.mpr hne)]⟩

/-- Policy iteration discounted improvement: v1 <= v2 implies r + g * v1 <= r + g * v2. -/
theorem policy_iteration_monotone {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (r g v1 v2 : K) (hg : 0 ≤ g) (hle : v1 ≤ v2) :
    r + g * v1 ≤ r + g * v2 := by
  nlinarith

/-- Q-learning update (1 - a) * q + a * tgt stays between min q tgt and max q tgt. -/
theorem q_learning_update_bounds {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a q tgt : K) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    min q tgt ≤ (1 - a) * q + a * tgt ∧ (1 - a) * q + a * tgt ≤ max q tgt :=
  ⟨by nlinarith [min_le_left q tgt, min_le_right q tgt],
    by nlinarith [le_max_left q tgt, le_max_right q tgt]⟩

/-- SARSA TD error delta = r + g * qNext - q vanishes iff q satisfies the Bellman equation. -/
theorem sarsa_td_error_zero_iff {K : Type*} [CommRing K] (r g q qNext : K) :
    r + g * qNext - q = 0 ↔ q = r + g * qNext :=
  ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩

/-- Actor-critic baseline invariance: subtracting constant baseline b when sum grad = 0 preserves sum. -/
theorem actor_critic_baseline_invariant {ι K : Type*} [CommRing K]
    (s : Finset ι) (grad adv : ι → K) (b : K)
    (hzero : ∑ i ∈ s, grad i = 0) :
    ∑ i ∈ s, grad i * (adv i - b) = ∑ i ∈ s, grad i * adv i := by
  have hexp : ∀ i, grad i * (adv i - b) = grad i * adv i - b * grad i := fun i => by ring
  simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero]

end J0ValuePolicyQLearningSARSAActorCritic

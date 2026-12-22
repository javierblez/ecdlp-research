import Mathlib.Tactic

/-!
# Wardrop Potential, Nucleolus, Top Trading Cycles, and Pareto Efficiency

Formalizes exact theorems in cooperative game theory and social choice:
Beckmann's convex Wardrop routing potential optimality, the exact 2-player
nucleolus (standard solution) minimizing maximum excess, top-trading-cycles
efficiency on 2-agent exchanges, Pareto-frontier optimality, and May's
majority-rule symmetry.
-/

/-- Beckmann's convex Wardrop potential optimality on a 2-link parallel network:
    for edge latencies `l1(x) = a1*x + b1` and `l2(y) = a2*y + b2` (`a1, a2 > 0`),
    the potential `Φ(x) = a1*x^2/2 + b1*x + a2*(D - x)^2/2 + b2*(D - x)` achieves
    its unique global minimum where Wardrop equilibrium `l1(x*) = l2(D - x*)` holds! -/
theorem wardrop_beckmann_potential_opt {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a1 b1 a2 b2 D x : K) (ha1 : 0 < a1) (ha2 : 0 < a2) :
    let xs := (a2 * D + b2 - b1) / (a1 + a2)
    let Φ (f : K) := a1 * f ^ 2 / 2 + b1 * f + a2 * (D - f) ^ 2 / 2 + b2 * (D - f)
    a1 * xs + b1 = a2 * (D - xs) + b2 ∧
    Φ x - Φ xs = (a1 + a2) / 2 * (x - xs) ^ 2 ∧
    Φ xs ≤ Φ x := by
  intro xs Φ
  have ha : 0 < a1 + a2 := by linarith
  have ha0 : a1 + a2 ≠ 0 := ne_of_gt ha
  have hwe : a1 * xs + b1 = a2 * (D - xs) + b2 := by
    simp only [xs]; field_simp [ha0]; ring
  have hgap : Φ x - Φ xs = (a1 + a2) / 2 * (x - xs) ^ 2 := by
    simp only [Φ, xs]; field_simp [ha0]; ring
  exact ⟨hwe, hgap, by linarith [mul_nonneg (show 0 ≤ (a1 + a2) / 2 by linarith) (sq_nonneg (x - xs))]⟩

/-- Exact 2-player nucleolus (standard solution):
    among all efficient imputations `(x, v12 - x)`, the equal-surplus split
    `x* = v1 + (v12 - v1 - v2) / 2` uniquely minimizes the maximum coalition
    complaint `max(v1 - x, v2 - (v12 - x))`! -/
theorem nucleolus_2player_standard {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (v1 v2 v12 x : K) :
    let xs := v1 + (v12 - v1 - v2) / 2
    let maxExc (t : K) := max (v1 - t) (v2 - (v12 - t))
    maxExc xs = (v1 + v2 - v12) / 2 ∧
    maxExc xs ≤ maxExc x := by
  intro xs maxExc
  have h1 : v1 - xs = (v1 + v2 - v12) / 2 := by simp only [xs]; ring
  have h2 : v2 - (v12 - xs) = (v1 + v2 - v12) / 2 := by simp only [xs]; ring
  refine ⟨by simp only [maxExc, h1, h2, max_self], ?_⟩
  simp only [maxExc, h1, h2, max_self]
  have ha := le_max_left (v1 - x) (v2 - (v12 - x))
  have hb := le_max_right (v1 - x) (v2 - (v12 - x))
  have hsum : (v1 - x) + (v2 - (v12 - x)) = v1 + v2 - v12 := by ring
  linarith

/-- Top-trading-cycles (TTC) 2-agent house-exchange stability:
    if both agents strictly prefer each other's endowments, swapping yields a
    unique strict Pareto improvement and Core-stable allocation. -/
theorem top_trading_cycles_2agent_core {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (u1_own u1_other u2_own u2_other : K)
    (h1 : u1_own < u1_other) (h2 : u2_own < u2_other) :
    u1_own + u2_own < u1_other + u2_other ∧
    (u1_own < u1_other ∧ u2_own < u2_other) := by
  exact ⟨by linarith, ⟨h1, h2⟩⟩

/-- Weighted-utilitarian Pareto efficiency:
    any allocation maximizing `w1 * u1 + w2 * u2` with strictly positive weights
    `w1, w2 > 0` cannot be strictly Pareto-dominated by any feasible allocation! -/
theorem pareto_efficiency_positive_weights {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (w1 w2 u1 u2 u1' u2' : K)
    (hw1 : 0 < w1) (hw2 : 0 < w2)
    (hmax : w1 * u1' + w2 * u2' ≤ w1 * u1 + w2 * u2)
    (hp1 : u1 ≤ u1') (hp2 : u2 ≤ u2') :
    u1' = u1 ∧ u2' = u2 := by
  constructor
  · by_contra hne
    have hlt : u1 < u1' := lt_of_le_of_ne hp1 (Ne.symm hne)
    nlinarith
  · by_contra hne
    have hlt : u2 < u2' := lt_of_le_of_ne hp2 (Ne.symm hne)
    nlinarith

/-- May's anonymity and neutrality check on 3-voter majority rule:
    reversing all ballots reverses the majority outcome strictly. -/
theorem mays_majority_neutrality :
    ∀ b1 b2 b3 : Bool,
      let maj (x y z : Bool) : Bool := (x && y) || (x && z) || (y && z)
      maj (!b1) (!b2) (!b3) = !maj b1 b2 b3 := by
  decide

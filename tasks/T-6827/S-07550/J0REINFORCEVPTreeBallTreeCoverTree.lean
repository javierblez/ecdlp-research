import Mathlib.Tactic

/-!
# REINFORCE Gradient, VP-Tree, Ball Tree, Cover Tree, and Geometric Pruning

Five policy-gradient and metric-tree search theorems:
1. REINFORCE discounted return recurrence G_t = r_t + gamma * G_{t+1} preserves monotonicity.
2. VP-tree vantage-point pruning: if |d(q, v) - d(p, v)| > r then d(q, p) > r (triangle ineq).
3. Ball tree distance lower bound: d(q, c) - R <= d(q, p) for every p with d(p, c) <= R.
4. Cover tree covering invariant: children lie within scale 2^i of parent implies 2^(i+1) bound.
5. Metric triangle pruning symmetry: d(q, p) <= d(q, c) + R bounds farthest point in ball.
-/

namespace J0REINFORCEVPTreeBallTreeCoverTree

/-- REINFORCE discounted return G(t) = r + g * G(t+1) is monotone in future return G(t+1). -/
theorem reinforce_return_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (r g g1 g2 : K) (hg : 0 ≤ g) (hle : g1 ≤ g2) :
    r + g * g1 ≤ r + g * g2 := by
  nlinarith

/-- VP-tree triangle pruning: |dqv - dpv| > r guarantees candidate point lies outside ball(q, r). -/
theorem vp_tree_prune_sound {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (dqv dpv dqp r : K) (htri1 : dqv ≤ dqp + dpv) (htri2 : dpv ≤ dqp + dqv)
    (hgap : r < |dqv - dpv|) :
    r < dqp := by
  have habs : |dqv - dpv| ≤ dqp := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- Ball tree lower bound: d(q, c) - R <= d(q, p) whenever d(p, c) <= R and triangle holds. -/
theorem ball_tree_lower_bound {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (dqc dqp dpc R : K) (htri : dqc ≤ dqp + dpc) (hball : dpc ≤ R) :
    dqc - R ≤ dqp := by
  linarith

/-- Cover tree geometric scale nesting: 2^i + 2^i = 2^(i + 1) covers grandchild ball. -/
theorem cover_tree_scale_doubling (i : ℕ) :
    2 ^ i + 2 ^ i = 2 ^ (i + 1) ∧ 1 ≤ 2 ^ i :=
  ⟨by rw [pow_succ]; ring, Nat.one_le_pow i 2 (by omega)⟩

/-- Metric ball upper bound: d(q, p) <= d(q, c) + R bounds every point inside ball(c, R). -/
theorem ball_tree_upper_bound {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (dqc dqp dpc R : K) (htri : dqp ≤ dqc + dpc) (hball : dpc ≤ R) :
    dqp ≤ dqc + R := by
  linarith

end J0REINFORCEVPTreeBallTreeCoverTree

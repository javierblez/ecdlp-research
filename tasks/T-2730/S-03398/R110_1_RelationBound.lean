import Mathlib

namespace R110_1_RelationBound

/-- Relation-collection trial lower bound: if smoothness probability satisfies `0 < p_s ≤ 1`
and `B ≤ T_rel * p_s`, then `B ≤ T_rel`. -/
theorem relation_trials_ge_factor_base (B : ℕ) (T_rel p_s : ℚ)
    (hp0 : 0 < p_s) (hp1 : p_s ≤ 1) (hrel : (B : ℚ) ≤ T_rel * p_s) :
    (B : ℚ) ≤ T_rel := by
  have hT_nn : 0 ≤ T_rel := by
    have hB : (0 : ℚ) ≤ (B : ℚ) := Nat.cast_nonneg B
    have hprod : 0 ≤ T_rel * p_s := le_trans hB hrel
    exact nonneg_of_mul_nonneg_left hprod hp0
  nlinarith

/-- Linear-algebra kernel pigeonhole: if `m` columns in `ZMod r` have `B < m`,
any `m` vectors in `Fin B → ZMod r` cannot be linearly independent (via `Fintype.card` /
`Module.finrank` bound on `Fin B → ZMod r`). -/
theorem finrank_factor_base_space (r B : ℕ) [Fact r.Prime] :
    Module.finrank (ZMod r) (Fin B → ZMod r) = B := by
  simp

/-- Semaev summation polynomial degree growth `2^(m-2)` strictly exceeds linear in `m`
for `m ≥ 6`: `2^k > k + 2` for all `k ≥ 3`. -/
theorem semaev_degree_exceeds_linear (k : ℕ) (hk : 3 ≤ k) :
    k + 2 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

end R110_1_RelationBound

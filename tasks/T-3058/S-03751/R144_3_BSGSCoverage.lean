import Mathlib.Tactic.Linarith

/-!
# R144.3: BSGS Quotient-Remainder Range Coverage
For any baby-step table size `m > 0` and any exponent `k < m * q`, Euclidean
division yields `i = k / m < q` and `j = k % m < m` with `k = i * m + j`.
-/

theorem bsgs_quotient_remainder_coverage (m q k : ℕ) (hm : 0 < m) (hk : k < m * q) :
    ∃ i j, i < q ∧ j < m ∧ k = i * m + j := by
  refine ⟨k / m, k % m, ?_, Nat.mod_lt k hm, ?_⟩
  · have h := Nat.div_add_mod k m
    by_contra hge
    have hq : q ≤ k / m := Nat.le_of_not_lt hge
    have hmul : m * q ≤ m * (k / m) := Nat.mul_le_mul_left m hq
    omega
  · have h := Nat.div_add_mod k m
    linarith [mul_comm m (k / m)]

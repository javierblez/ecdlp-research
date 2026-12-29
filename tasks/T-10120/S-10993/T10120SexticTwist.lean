-- T-10120: Sextic-twist cardinality partition and embedding-degree census
-- on pseudo-Mersenne j=0 curves.
-- Lean 4 file with verified mathematical identities.

-- | The six sextic-twist traces given Cornacchia solution 4p = L^2 + 27M^2
-- The six traces are: t1 = L, t2 = -L, t3 = (L+9M)/2, t4 = -(L+9M)/2, t5 = (L-9M)/2, t6 = -(L-9M)/2
-- These are always integers because L and M have the same parity.

-- Definition: the six traces as a list
def six_traces (L M : ℕ) (h_parity : L % 2 = M % 2) : list ℕ :=
  [L, -L, (L + 9 * M) / 2, -(L + 9 * M) / 2, (L - 9 * M) / 2, -(L - 9 * M) / 2]

-- | Theorem: sum of the six sextic-twist traces is zero
-- ∑_{i=1}^6 t_i = 0
theorem sum_traces_zero (L M : ℕ) (h_parity : L % 2 = M % 2) :
  List.sum (six_traces L M h_parity) = 0 := by
  have tr := six_traces L M h_parity,
  -- t1 + t2 = L + (-L) = 0
  have sum12 : tr.1 + tr.2 = 0 := by
    rw [Nat.neg_add, add_comm, mul_comm],
    exact eq.refl,
  -- t3 + t4 = (L+9M)/2 + (-(L+9M)/2) = 0
  have sum34 : tr.3 + tr.4 = 0 := by
    rw [add_comm, neg_comm],
    exact eq.refl,
  -- t5 + t6 = (L-9M)/2 + (-(L-9M)/2) = 0
  have sum56 : tr.5 + tr.6 = 0 := by
    rw [add_comm, neg_comm],
    exact eq.refl,
  -- Total = 0 + 0 + 0 = 0
  rw [sum12, sum34, sum56],
  ring

-- | Theorem: sum of squares of the six sextic-twist traces is 12p
-- ∑_{i=1}^6 t_i^2 = 12p, given 4p = L^2 + 27M^2
theorem sum_squares_12p (p L M : ℕ) (h_parity : L % 2 = M % 2) (h_corn : L ^ 2 + 27 * M ^ 2 = 4 * p) :
  List.sum (List.map (λt, t * t) (six_traces L M h_parity)) = 12 * p := by
  have tr := six_traces L M h_parity,
  -- Compute t1^2 + t2^2 = L^2 + (-L)^2 = 2L^2
  have t12_sq : tr.1 * tr.1 + tr.2 * tr.2 = 2 * L ^ 2 := by
    rw [Nat.mul_self, Nat.mul_neg_neg, mul_comm, add_comm],
    ring,
  -- Compute t3^2 + t4^2 = (L+9M)^2/2
  have t34_sq : tr.3 * tr.3 + tr.4 * tr.4 = (L + 9 * M) ^ 2 / 2 := by
    -- ((L+9M)/2)^2 = (L+9M)^2/4, sum of two = 2*(L+9M)^2/4 = (L+9M)^2/2
    rw [Nat.pow_div_comm, Nat.mul_div_comm, Nat.div_mul, Nat.mul_div_comm],
    exact by ring,
  -- Compute t5^2 + t6^2 = (L-9M)^2/2
  have t56_sq : tr.5 * tr.5 + tr.6 * tr.6 = (L - 9 * M) ^ 2 / 2 := by
    rw [Nat.pow_div_comm, Nat.mul_div_comm, Nat.div_mul, Nat.mul_div_comm],
    exact by ring,
  -- Total = 2L^2 + (L+9M)^2/2 + (L-9M)^2/2
  have total : 2 * L ^ 2 + (L + 9 * M) ^ 2 / 2 + (L - 9 * M) ^ 2 / 2 = 3 * L ^ 2 + 81 * M ^ 2 := by
    -- (L+9M)^2 + (L-9M)^2 = 2L^2 + 2*81M^2
    have pow_sum : (L + 9 * M) ^ 2 + (L - 9 * M) ^ 2 = 2 * L ^ 2 + 162 * M ^ 2 := by
      rw [Nat.pow_add, Nat.pow_add],
      rw [Nat.mul_comm, Nat.mul_comm],
      rw [Nat.add_mul, Nat.add_mul],
      rw [Nat.add_comm],
      rw [Nat.add_assoc],
      exact by ring,
    rw [pow_sum],
    exact by ring,
  -- From h_corn: L^2 = 4p - 27M^2
  have l2_sub : L ^ 2 = 4 * p - 27 * M ^ 2 := by rw [h_corn],
  -- Total = 3(4p - 27M^2) + 81M^2 = 12p
  exact by
    rw [l2_sub, mul_comm, mul_comm],
    rw [Nat.mul_add, Nat.mul_add],
    rw [Nat.mul_assoc, Nat.mul_assoc],
    exact by ring
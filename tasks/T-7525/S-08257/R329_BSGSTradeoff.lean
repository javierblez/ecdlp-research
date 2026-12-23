import Mathlib.Tactic

namespace ECDLP.R329

private theorem amgm_sq_nat (x y : ℕ) : 4 * x * y ≤ (x + y) ^ 2 := by
  have hsq : (0 : ℤ) ≤ ((x : ℤ) - y) ^ 2 := sq_nonneg _
  have h' : (4 : ℤ) * x * y ≤ ((x : ℤ) + y) ^ 2 := by nlinarith
  exact_mod_cast h'

/-- BSGS coverage: every exponent `k < r` decomposes as `j + i*M` with
`0 ≤ j < M` and `0 ≤ i < L` whenever `r ≤ M*L`. -/
theorem bsgs_decomp_exists (k r M L : ℕ) (hM : 0 < M)
    (hML : r ≤ M * L) (hk : k < r) :
    ∃ i j : ℕ, i < L ∧ j < M ∧ k = j + i * M := by
  refine ⟨k / M, k % M, ?_, Nat.mod_lt k hM, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hM]
    have hkr : k < M * L := lt_of_lt_of_le hk hML
    simpa [mul_comm] using hkr
  · rw [mul_comm (k / M) M, add_comm]
    exact (Nat.div_add_mod k M).symm

/-- BSGS collision uniqueness: two representations `j + i*M` with
`0 ≤ j < M`, `0 ≤ i < L` and `M*L ≤ r` are congruent modulo `r` only when
they are identical. -/
theorem bsgs_collision_unique (r M L i1 j1 i2 j2 : ℕ)
    (hM : 0 < M) (_hL : 0 < L)
    (hi1 : i1 < L) (hj1 : j1 < M) (hi2 : i2 < L) (hj2 : j2 < M)
    (hML : M * L ≤ r)
    (hcong : (j1 + i1 * M) % r = (j2 + i2 * M) % r) :
    i1 = i2 ∧ j1 = j2 := by
  have hbound : ∀ i j : ℕ, i < L → j < M → j + i * M < M * L := by
    intro i j hi hj
    have hstep : j + i * M < M + i * M := Nat.add_lt_add_right hj _
    have hrewrite : M + i * M = (i + 1) * M := by ring
    have hle : (i + 1) * M ≤ L * M :=
      Nat.mul_le_mul_right M (Nat.succ_le_of_lt hi)
    have : j + i * M < L * M := lt_of_lt_of_le (hrewrite ▸ hstep) hle
    simpa [mul_comm] using this
  have ha_lt : j1 + i1 * M < r :=
    lt_of_lt_of_le (hbound i1 j1 hi1 hj1) hML
  have hb_lt : j2 + i2 * M < r :=
    lt_of_lt_of_le (hbound i2 j2 hi2 hj2) hML
  have heq : j1 + i1 * M = j2 + i2 * M := by
    rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hcong
    exact hcong
  have hdiv1 : (j1 + i1 * M) / M = i1 := by
    rw [show j1 + i1 * M = M * i1 + j1 by ring, Nat.mul_add_div hM,
      Nat.div_eq_of_lt hj1, add_zero]
  have hdiv2 : (j2 + i2 * M) / M = i2 := by
    rw [show j2 + i2 * M = M * i2 + j2 by ring, Nat.mul_add_div hM,
      Nat.div_eq_of_lt hj2, add_zero]
  have hi_eq : i1 = i2 := by rw [← hdiv1, heq, hdiv2]
  have hmod1 : (j1 + i1 * M) % M = j1 := by
    rw [show j1 + i1 * M = M * i1 + j1 by ring, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hj1]
  have hmod2 : (j2 + i2 * M) % M = j2 := by
    rw [show j2 + i2 * M = M * i2 + j2 by ring, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hj2]
  have hj_eq : j1 = j2 := by rw [← hmod1, heq, hmod2]
  exact ⟨hi_eq, hj_eq⟩

/-- Single-target BSGS space-time AM-GM barrier: if `r ≤ M*L`, then
`(M + L)^2 ≥ 4r`, so the optimal balance has `M,L = Θ(√r)`. -/
theorem bsgs_spacetime_amgm (r M L : ℕ) (hML : r ≤ M * L) :
    4 * r ≤ (M + L) ^ 2 := by
  calc
    4 * r ≤ 4 * (M * L) := Nat.mul_le_mul_left 4 hML
    _ = 4 * M * L := by ring
    _ ≤ (M + L) ^ 2 := amgm_sq_nat M L

/-- Memory barrier: with baby-step table size `B > 0` and `L` giant steps
covering `r` exponents (`r ≤ B*L`), at least `r / B` giant steps are needed. -/
theorem bsgs_memory_barrier (r B L : ℕ) (hB : 0 < B) (hcover : r ≤ B * L) :
    r ≤ B * L ∧ r / B ≤ L := by
  refine ⟨hcover, ?_⟩
  have hlt : r / B < L + 1 := by
    rw [Nat.div_lt_iff_lt_mul hB]
    calc
      r ≤ B * L := hcover
      _ < B * (L + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self L) hB
      _ = (L + 1) * B := by ring
  exact Nat.lt_succ_iff.mp hlt

/-- Multi-target batch BSGS bound: with one shared baby-step table of size
`M` and `N` targets each requiring giant-step range `L` with `r ≤ M*L`,
total work satisfies `(M + N*L)^2 ≥ 4*N*r`, optimized at
`M* = Θ(√(N*r))`. -/
theorem bsgs_multi_target_bound (r M L N : ℕ) (hML : r ≤ M * L) :
    4 * N * r ≤ (M + N * L) ^ 2 := by
  calc
    4 * N * r ≤ 4 * N * (M * L) := Nat.mul_le_mul_left (4 * N) hML
    _ = 4 * M * (N * L) := by ring
    _ ≤ (M + N * L) ^ 2 := amgm_sq_nat M (N * L)

/-- Packaged BSGS tradeoff synthesis. -/
theorem main (r M L N : ℕ) (hM : 0 < M) (hL : 0 < L)
    (hML : r ≤ M * L) (hMLle : M * L ≤ r) (hB : 0 < M) :
    (∀ k : ℕ, k < r → ∃ i j : ℕ, i < L ∧ j < M ∧ k = j + i * M) ∧
    (∀ i1 j1 i2 j2 : ℕ, i1 < L → j1 < M → i2 < L → j2 < M →
      (j1 + i1 * M) % r = (j2 + i2 * M) % r → i1 = i2 ∧ j1 = j2) ∧
    (4 * r ≤ (M + L) ^ 2) ∧
    (r ≤ M * L ∧ r / M ≤ L) ∧
    (4 * N * r ≤ (M + N * L) ^ 2) := by
  exact ⟨fun k hk => bsgs_decomp_exists k r M L hM hML hk,
    fun i1 j1 i2 j2 hi1 hj1 hi2 hj2 hcong =>
      bsgs_collision_unique r M L i1 j1 i2 j2 hM hL hi1 hj1 hi2 hj2 hMLle hcong,
    bsgs_spacetime_amgm r M L hML,
    bsgs_memory_barrier r M L hB hML,
    bsgs_multi_target_bound r M L N hML⟩

end ECDLP.R329

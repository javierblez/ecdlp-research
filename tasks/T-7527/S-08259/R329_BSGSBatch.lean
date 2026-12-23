import Mathlib.Tactic

namespace ECDLP.R329

private theorem amgm_sq_nat (x y : ℕ) : 4 * x * y ≤ (x + y) ^ 2 := by
  have hsq : (0 : ℤ) ≤ ((x : ℤ) - y) ^ 2 := sq_nonneg _
  have h' : (4 : ℤ) * x * y ≤ ((x : ℤ) + y) ^ 2 := by nlinarith
  exact_mod_cast h'

/-- Multi-target batch BSGS AM-GM: a shared baby-step table of size `M`
serving `N` targets with giant-step range `L` and `r ≤ M*L` satisfies
`(M + N*L)^2 ≥ 4*N*r`, with optimum `M = sqrt(N*r/2)` and amortized
per-target cost `Θ(√(r/N))`. -/
theorem batch_bsgs_amgm (r M L N : ℕ) (hML : r ≤ M * L) :
    4 * N * r ≤ (M + N * L) ^ 2 := by
  calc
    4 * N * r ≤ 4 * N * (M * L) := Nat.mul_le_mul_left (4 * N) hML
    _ = 4 * M * (N * L) := by ring
    _ ≤ (M + N * L) ^ 2 := amgm_sq_nat M (N * L)

/-- Amortized per-target form: if total work `T = M + N*L`, then
`4*r*N ≤ T^2`, so `T/N` scales as `√(2r/N)`. -/
theorem batch_bsgs_amortized (r M L N : ℕ) (hN : 0 < N)
    (hML : r ≤ M * L) :
    4 * N * r ≤ (M + N * L) ^ 2 ∧
    (4 * r * N : ℚ) ≤ ((M + N * L : ℚ) / N) ^ 2 * N ^ 2 := by
  have h := batch_bsgs_amgm r M L N hML
  refine ⟨h, ?_⟩
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  have hcast : (4 * (r : ℚ) * N) ≤ ((M : ℚ) + (N : ℚ) * (L : ℚ)) ^ 2 := by
    have hc : (4 * (N : ℚ) * (r : ℚ)) ≤
        ((M : ℚ) + (N : ℚ) * (L : ℚ)) ^ 2 := by
      exact_mod_cast h
    simpa [mul_assoc, mul_comm, mul_left_comm] using hc
  have hrewrite : (((M : ℚ) + (N : ℚ) * (L : ℚ)) / N) ^ 2 * N ^ 2 =
      ((M : ℚ) + (N : ℚ) * (L : ℚ)) ^ 2 := by
    field_simp
  rw [hrewrite]
  exact hcast

/-- Kernel-checked optimal table-size certificates
`2*(M*)^2 ≥ N*r` for `N ∈ {1,4,16,64}` on `r = 8392207`, with
`M* ∈ {2049, 4097, 8194, 16388}`. -/
theorem batch_opt_table_sizes :
    2 * 2049 ^ 2 ≥ 1 * 8392207 ∧
    2 * 4097 ^ 2 ≥ 4 * 8392207 ∧
    2 * 8194 ^ 2 ≥ 16 * 8392207 ∧
    2 * 16388 ^ 2 ≥ 64 * 8392207 := by
  norm_num

/-- Packaged batch-BSGS support facts. -/
theorem main (r M L N : ℕ) (_hN : 0 < N) (hML : r ≤ M * L) :
    (4 * N * r ≤ (M + N * L) ^ 2) ∧
    (2 * 2049 ^ 2 ≥ 1 * 8392207 ∧
      2 * 4097 ^ 2 ≥ 4 * 8392207 ∧
      2 * 8194 ^ 2 ≥ 16 * 8392207 ∧
      2 * 16388 ^ 2 ≥ 64 * 8392207) := by
  exact ⟨batch_bsgs_amgm r M L N hML, batch_opt_table_sizes⟩

end ECDLP.R329

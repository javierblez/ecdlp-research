import Mathlib

namespace ECDLP.PhiNormBarrier

/-- Eisenstein norm of `a + b * rho`, where `rho ^ 2 + rho + 1 = 0`.
For Eisenstein integers the norm is `a ^ 2 - a * b + b ^ 2`. -/
def eisensteinNorm (a b : ℤ) : ℤ :=
  a ^ 2 - a * b + b ^ 2

/-- The Eisenstein norm is nonnegative, with equality only at zero. -/
theorem eisensteinNorm_pos_of_ne_zero {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    0 < eisensteinNorm a b := by
  unfold eisensteinNorm
  rcases h with ha | hb
  · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg (a - b), sq_nonneg b]
  · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg (a - b), sq_nonneg a]

/-- The norm of `lambda - rho` is the familiar j = 0 eigenvalue polynomial. -/
theorem eisensteinNorm_lambda_sub_rho (lam : ℤ) :
    eisensteinNorm lam (-1) = lam ^ 2 + lam + 1 := by
  unfold eisensteinNorm
  ring

/-- Phi-norm barrier for j = 0 curves over pseudo-Mersenne primes.

Statement context: `p = 2 ^ k - c` with `k = 2 (mod 3)` and small positive
`c`, prime subgroup order `r`, and an integer endomorphism eigenvalue
representative `lam` satisfying `lam ^ 2 + lam + 1 = 0 (mod r)`, i.e.
`r ∣ lam ^ 2 + lam + 1`.

Conclusion (stronger than the requested `N(lam) >= r / 2`, written in
integer form as `r <= 2 * N`): in fact `r <= N(lam - rho)`.

The pseudo-Mersenne and `k = 2 (mod 3)` hypotheses are included to match
the task statement, but the proof shows they are not needed: the bound
holds for every positive `r` and every integer `lam` with
`r ∣ lam ^ 2 + lam + 1`, because that polynomial is always positive.
Scope note: this bounds the norm of the single representative
`lam - rho`; by itself it does not rule out two-coefficient GLV lattice
decompositions with coefficients of size about `sqrt r`. -/
theorem phi_norm_barrier
    (p c r lam : ℤ) (k : ℕ)
    (_hp : p = 2 ^ k - c)
    (_hk : k % 3 = 2)
    (_hc : 0 < c)
    (_hrprime : Prime r)
    (_hr : 0 < r)
    (hlam : r ∣ lam ^ 2 + lam + 1) :
    r ≤ eisensteinNorm lam (-1) ∧
    r ≤ 2 * eisensteinNorm lam (-1) := by
  have hnorm : eisensteinNorm lam (-1) = lam ^ 2 + lam + 1 :=
    eisensteinNorm_lambda_sub_rho lam
  have hpos : 0 < lam ^ 2 + lam + 1 := by
    nlinarith [sq_nonneg (2 * lam + 1)]
  have hle : r ≤ lam ^ 2 + lam + 1 := Int.le_of_dvd hpos hlam
  constructor
  · rw [hnorm]; exact hle
  · rw [hnorm]; omega

/-- Corollary in the exact requested form over the rationals:
`N(lam - rho) >= r / 2`, under the eigenvalue congruence alone. -/
theorem phi_norm_ge_half (r lam : ℤ) (_hr : 0 < r)
    (hlam : r ∣ lam ^ 2 + lam + 1) :
    (r : ℚ) / 2 ≤ (eisensteinNorm lam (-1) : ℚ) := by
  have hpos : 0 < lam ^ 2 + lam + 1 := by
    nlinarith [sq_nonneg (2 * lam + 1)]
  have hle : r ≤ lam ^ 2 + lam + 1 := Int.le_of_dvd hpos hlam
  have hnorm : eisensteinNorm lam (-1) = lam ^ 2 + lam + 1 :=
    eisensteinNorm_lambda_sub_rho lam
  have hle2 : r ≤ 2 * eisensteinNorm lam (-1) := by omega
  have hle_q : (r : ℚ) ≤ 2 * (eisensteinNorm lam (-1) : ℚ) := by
    exact_mod_cast hle2
  linarith

end ECDLP.PhiNormBarrier

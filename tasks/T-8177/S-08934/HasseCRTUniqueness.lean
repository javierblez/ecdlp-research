import Mathlib.Tactic

namespace ECDLP.R356

/-- `ECDLP.R356.H1`: Hasse-CRT trace uniqueness bound.
For `p > 0`, any two integer candidate Frobenius traces `t1`, `t2` with
`t1^2 ≤ 4 p`, `t2^2 ≤ 4 p`, congruent modulo `M`, and `M^2 > 16 p`
must be equal. -/
theorem H1 (p t1 t2 M : ℤ) (_hp : 0 < p)
    (h1 : t1 ^ 2 ≤ 4 * p) (h2 : t2 ^ 2 ≤ 4 * p)
    (hdvd : M ∣ t1 - t2) (hM : 16 * p < M ^ 2) :
    t1 = t2 := by
  rcases hdvd with ⟨k, hk⟩
  by_contra hne
  have hk0 : k ≠ 0 := by
    intro hkz
    rw [hkz, mul_zero] at hk
    exact hne (by omega)
  have hsq : (t1 - t2) ^ 2 ≤ 16 * p := by
    nlinarith [sq_nonneg (t1 + t2)]
  have hk_one : (1 : ℤ) ≤ k ^ 2 := by
    have hkpos : 0 < k ^ 2 := by
      exact lt_of_le_of_ne (sq_nonneg k) (Ne.symm (pow_ne_zero 2 hk0))
    omega
  have hdiff : (t1 - t2) ^ 2 = M ^ 2 * k ^ 2 := by
    rw [hk]
    ring
  have hM2_nonneg : 0 ≤ M ^ 2 := sq_nonneg M
  have hmul : M ^ 2 ≤ M ^ 2 * k ^ 2 := by
    nlinarith
  nlinarith

end ECDLP.R356

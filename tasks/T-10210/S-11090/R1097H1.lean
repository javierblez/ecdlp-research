import Mathlib.Tactic

namespace ECDLP.R1097

/-- AM-GM identity over the integers:
`(T + N)^2 = (T - N)^2 + 4 * T * N`. -/
theorem am_gm_identity_int (T N : ℤ) : (T + N)^2 = (T - N)^2 + 4 * (T * N) := by ring

/-- Sharp integer AM-GM for natural numbers T and N:
`4 * (T * N) <= (T + N)^2`. -/
theorem am_gm_nat (T N : ℕ) : 4 * (T * N) ≤ (T + N)^2 := by
  have h := am_gm_identity_int (T : ℤ) (N : ℤ)
  have hsq : 0 ≤ ((T : ℤ) - (N : ℤ))^2 := sq_nonneg _
  have hle : 4 * ((T : ℤ) * (N : ℤ)) ≤ ((T : ℤ) + (N : ℤ)) ^ 2 := by nlinarith
  exact_mod_cast hle

/-- Target-amplification AM-GM barrier: whenever the collision threshold
`T * N >= r` holds, the total work `W = T + N` satisfies
`(T + N)^2 >= 4 * r`. -/
theorem H1 {T N r : ℕ} (hTN : T * N ≥ r) : (T + N)^2 ≥ 4 * r := by
  zify at hTN
  nlinarith [sq_nonneg ((T : ℤ) - (N : ℤ))]

end ECDLP.R1097

import Mathlib.Tactic

namespace ECDLP.R317

/-- Non-anomalous Smart-lift barrier: if `p` does not divide `t - 1`, then `p`
does not divide the curve order expression `p + 1 - t`. -/
theorem non_anomalous_barrier (p t : ℤ) (h : ¬ p ∣ t - 1) :
    ¬ p ∣ p + 1 - t := by
  intro hdiv
  apply h
  have hsub : p ∣ p - (p + 1 - t) := dvd_sub (dvd_refl p) hdiv
  have heq : p - (p + 1 - t) = t - 1 := by ring
  rwa [heq] at hsub

/-- Equivalence form: `p ∣ t - 1` iff `p ∣ p + 1 - t`, since their difference
is the multiple `p`. -/
theorem non_anomalous_barrier_iff (p t : ℤ) :
    ¬ p ∣ t - 1 ↔ ¬ p ∣ p + 1 - t := by
  constructor
  · exact non_anomalous_barrier p t
  · intro h hdiv
    apply h
    have hsub : p ∣ p - (t - 1) := dvd_sub (dvd_refl p) hdiv
    have heq : p - (t - 1) = p + 1 - t := by ring
    rwa [heq] at hsub

/-- Named order form: if `p` does not divide `t - 1` for the trace
`t = p + 1 - N`, then `p` does not divide the order `N`. -/
theorem non_anomalous_order_barrier (p N : ℕ)
    (h : ¬ (p : ℤ) ∣ (p : ℤ) + 1 - (N : ℤ) - 1) :
    ¬ (p : ℤ) ∣ (N : ℤ) := by
  have hbar := non_anomalous_barrier (p : ℤ) ((p : ℤ) + 1 - (N : ℤ)) h
  have hEq : (p : ℤ) + 1 - ((p : ℤ) + 1 - (N : ℤ)) = (N : ℤ) := by ring
  rwa [hEq] at hbar

/-- The secp256k1 field prime. -/
def secp256k1P : ℕ := 2 ^ 256 - 2 ^ 32 - 977

/-- The secp256k1 group order. -/
def secp256k1N : ℕ :=
  115792089237316195423570985008687907852837564279074904382605163141518161494337

/-- The secp256k1 Frobenius trace `p + 1 - n`. -/
def secp256k1Trace : ℤ := (secp256k1P : ℤ) + 1 - (secp256k1N : ℤ)

theorem secp256k1_trace_minus_one_not_dvd :
    ¬ (secp256k1P : ℤ) ∣ secp256k1Trace - 1 := by
  unfold secp256k1Trace secp256k1P secp256k1N
  norm_num

theorem secp256k1_non_anomalous_barrier :
    ¬ (secp256k1P : ℤ) ∣ (secp256k1P : ℤ) + 1 - secp256k1Trace :=
  non_anomalous_barrier (secp256k1P : ℤ) secp256k1Trace
    secp256k1_trace_minus_one_not_dvd

theorem secp256k1_order_not_dvd :
    ¬ (secp256k1P : ℤ) ∣ (secp256k1N : ℤ) := by
  unfold secp256k1P secp256k1N
  norm_num

end ECDLP.R317

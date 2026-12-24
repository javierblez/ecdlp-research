import Mathlib.Tactic

/-!
# T-8335 companion: sextic-tower Frobenius power law and conjugation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R401J0`
proving `ECDLP.R401J0.H2`: for all `k, j, m : ℕ`,
`w^6 = xi -> (w^j)^(6k+1) = (xi^k)^j * w^j`, and
`w^2 = v ∧ v^m = -1 -> w^(2m+1) = -w`.
-/

namespace ECDLP.R401J0

/-- **T-8335 target theorem `ECDLP.R401J0.H2`**: sextic-tower Frobenius power
law and order-2 conjugation law. -/
theorem H2 {R : Type*} [CommRing R] (w xi v : R) (k j m : ℕ)
    (hw6 : w ^ 6 = xi)
    (hw2 : w ^ 2 = v)
    (hvm : v ^ m = -1) :
    (w ^ j) ^ (6 * k + 1) = (xi ^ k) ^ j * w ^ j ∧
    w ^ (2 * m + 1) = -w := by
  constructor
  · have hstep : (w ^ j) ^ (6 * k + 1) = ((w ^ j) ^ 6) ^ k * w ^ j := by
      rw [pow_add, pow_mul, pow_one]
    have h6j : (w ^ j) ^ 6 = (w ^ 6) ^ j := by
      calc
        (w ^ j) ^ 6 = w ^ (j * 6) := by rw [← pow_mul]
        _ = w ^ (6 * j) := by rw [mul_comm]
        _ = (w ^ 6) ^ j := by rw [pow_mul]
    have hjk : (xi ^ j) ^ k = (xi ^ k) ^ j := by
      calc
        (xi ^ j) ^ k = xi ^ (j * k) := by rw [← pow_mul]
        _ = xi ^ (k * j) := by rw [mul_comm]
        _ = (xi ^ k) ^ j := by rw [pow_mul]
    rw [hstep, h6j, hw6, hjk]
  · calc
      w ^ (2 * m + 1) = (w ^ 2) ^ m * w := by
        rw [pow_add, pow_mul, pow_one]
      _ = v ^ m * w := by rw [hw2]
      _ = -w := by rw [hvm]; ring

/-- Frobenius scaling form: `(w^j)^(6k+1) / w^j = (xi^k)^j` when `w^j` is
formally cancelled by the power-law identity (pure power identity). -/
theorem sextic_power_law_comm {R : Type*} [CommRing R] (w xi : R) (k j : ℕ)
    (hw6 : w ^ 6 = xi) :
    (w ^ j) ^ (6 * k) = (xi ^ k) ^ j := by
  have hstep : (w ^ j) ^ (6 * k) = ((w ^ j) ^ 6) ^ k := by
    rw [pow_mul]
  have h6j : (w ^ j) ^ 6 = (w ^ 6) ^ j := by
    calc
      (w ^ j) ^ 6 = w ^ (j * 6) := by rw [← pow_mul]
      _ = w ^ (6 * j) := by rw [mul_comm]
      _ = (w ^ 6) ^ j := by rw [pow_mul]
  have hjk : (xi ^ j) ^ k = (xi ^ k) ^ j := by
    calc
      (xi ^ j) ^ k = xi ^ (j * k) := by rw [← pow_mul]
      _ = xi ^ (k * j) := by rw [mul_comm]
      _ = (xi ^ k) ^ j := by rw [pow_mul]
  rw [hstep, h6j, hw6, hjk]

end ECDLP.R401J0

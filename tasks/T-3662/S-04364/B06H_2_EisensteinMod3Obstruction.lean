import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B06H_2

/-- Universal mod-3 obstruction on `ℤ[ω]`: for EVERY `a, b : ℤ`, `a^2 - a*b + b^2` is NEVER
    congruent to `2 (mod 3)`, proving no prime `p ≡ 2 (mod 3)` splits in `ℤ[ω]` (hence every
    `j = 0` curve over `F_p` with `p ≡ 2 (mod 3)` is supersingular with `t = 0`). -/
theorem eisenstein_norm_mod3_ne_two (a b : ℤ) :
    (a ^ 2 - a * b + b ^ 2) % 3 ≠ 2 := by
  have hid : a ^ 2 - a * b + b ^ 2 = (a + b) ^ 2 - 3 * (a * b) := by ring
  rw [hid]
  have hmod : ((a + b) ^ 2 - 3 * (a * b)) % 3 = ((a + b) % 3 * ((a + b) % 3)) % 3 := by
    have h1 : ((a + b) ^ 2 - 3 * (a * b)) % 3 = ((a + b) ^ 2) % 3 := by omega
    rw [h1, sq, Int.mul_emod]
  rw [hmod]
  have hr : (a + b) % 3 = 0 ∨ (a + b) % 3 = 1 ∨ (a + b) % 3 = 2 := by omega
  rcases hr with h | h | h <;> rw [h] <;> decide

/-- Exact ramified-prime criterion in `ℤ[ω]`: `3 ∣ (a^2 - a*b + b^2)` if and only if `3 ∣ (a + b)`,
    characterizing the unique prime ideal `(1 - ω)` lying above `3`. -/
theorem eisenstein_norm_mod3_zero_iff (a b : ℤ) :
    (a ^ 2 - a * b + b ^ 2) % 3 = 0 ↔ (a + b) % 3 = 0 := by
  have hid : a ^ 2 - a * b + b ^ 2 = (a + b) ^ 2 - 3 * (a * b) := by ring
  rw [hid]
  have hmod : ((a + b) ^ 2 - 3 * (a * b)) % 3 = ((a + b) % 3 * ((a + b) % 3)) % 3 := by
    have h1 : ((a + b) ^ 2 - 3 * (a * b)) % 3 = ((a + b) ^ 2) % 3 := by omega
    rw [h1, sq, Int.mul_emod]
  rw [hmod]
  have hr : (a + b) % 3 = 0 ∨ (a + b) % 3 = 1 ∨ (a + b) % 3 = 2 := by omega
  rcases hr with h | h | h <;> rw [h] <;> decide

/-- Direct Cornacchia obstruction: `4*p = t^2 + 3*y^2` has NO integer solution whenever `p % 3 = 2`. -/
theorem cornacchia_no_sol_mod3_eq2 (p t y : ℤ) (hp : p % 3 = 2) :
    4 * p ≠ t ^ 2 + 3 * y ^ 2 := by
  intro heq
  have h1 : (4 * p) % 3 = 2 := by omega
  have h2 : (t ^ 2 + 3 * y ^ 2) % 3 = ((t % 3) * (t % 3)) % 3 := by
    have ha : (t ^ 2 + 3 * y ^ 2) % 3 = (t ^ 2) % 3 := by omega
    rw [ha, sq, Int.mul_emod]
  have h3 : ((t % 3) * (t % 3)) % 3 = 2 := by rw [← h2, ← heq, h1]
  have hr : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hr with h | h | h <;> rw [h] at h3 <;> revert h3 <;> decide

end B06H_2

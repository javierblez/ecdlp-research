import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B17G_2

/-- Pohlig-Hellman prime-power lifting speedup (`e * √p ≤ √(p^e)` squared):
    for EVERY `p ≥ 4` and EVERY exponent `e ≥ 1`, `e^2 * p ≤ p^e`, proving that lifting
    a discrete log modulo `p^e` via `e` calls to `O(√p)` BSGS/rho NEVER exceeds naive `O(√(p^e))`
    and gains an exponential speedup for `e ≥ 2`. -/
theorem pohlig_hellman_prime_power_speedup (p : ℕ) (hp : 4 ≤ p) :
    ∀ e : ℕ, 1 ≤ e → e ^ 2 * p ≤ p ^ e
  | 0, h => by omega
  | 1, _ => by simp
  | e + 1, _ => by
      cases e with
      | zero => simp
      | succ k =>
          have ih : (k + 1) ^ 2 * p ≤ p ^ (k + 1) :=
            pohlig_hellman_prime_power_speedup p hp (k + 1) (Nat.succ_pos k)
          have hstep : (k + 2) ^ 2 ≤ (k + 1) ^ 2 * 4 := by nlinarith
          calc (k + 2) ^ 2 * p
              ≤ ((k + 1) ^ 2 * 4) * p := Nat.mul_le_mul_right p hstep
            _ = ((k + 1) ^ 2 * p) * 4 := by ring
            _ ≤ p ^ (k + 1) * 4 := Nat.mul_le_mul_right 4 ih
            _ ≤ p ^ (k + 1) * p := Nat.mul_le_mul_left (p ^ (k + 1)) hp
            _ = p ^ (k + 2) := by ring

/-- Pohlig-Hellman CRT factor-splitting speedup (`√a + √b ≤ √(a*b)` squared):
    for any factor orders `a, b ≥ 4`, `0 ≤ a * b - a - b` and `4 * a * b ≤ (a * b - a - b)^2`,
    certifying `√a + √b ≤ √(a * b)` (equality at `a = b = 4`). -/
theorem pohlig_hellman_crt_splitting_bound (a b : ℤ) (ha : 4 ≤ a) (hb : 4 ≤ b) :
    (0 ≤ a * b - a - b) ∧ (4 * a * b ≤ (a * b - a - b) ^ 2) := by
  set u := a - 4
  set v := b - 4
  have hu : 0 ≤ u := by omega
  have hv : 0 ≤ v := by omega
  have ha' : a = u + 4 := by omega
  have hb' : b = v + 4 := by omega
  rw [ha', hb']
  constructor
  · nlinarith
  · have hid : ((u + 4) * (v + 4) - (u + 4) - (v + 4)) ^ 2 - 4 * (u + 4) * (v + 4) =
        u ^ 2 * v ^ 2 + 6 * u ^ 2 * v + 6 * u * v ^ 2 + 9 * u ^ 2 + 30 * u * v + 9 * v ^ 2 +
        32 * u + 32 * v := by ring
    have hnn : 0 ≤ u ^ 2 * v ^ 2 + 6 * u ^ 2 * v + 6 * u * v ^ 2 + 9 * u ^ 2 + 30 * u * v +
        9 * v ^ 2 + 32 * u + 32 * v := by
      have h1 : 0 ≤ u * v := mul_nonneg hu hv
      have h2 : 0 ≤ u ^ 2 := sq_nonneg u
      have h3 : 0 ≤ v ^ 2 := sq_nonneg v
      have h4 : 0 ≤ u ^ 2 * v := mul_nonneg h2 hv
      have h5 : 0 ≤ u * v ^ 2 := mul_nonneg hu h3
      have h6 : 0 ≤ u ^ 2 * v ^ 2 := mul_nonneg h2 h3
      linarith
    linarith

/-- Pollard's Kangaroo (Lambda) Method optimal mean step-size AM-GM balance over ANY `CommRing R` / `ℤ`:
    for interval width `W` and mean step size `α`,
    `(2 * α^2 + W)^2 - 8 * W * α^2 = (2 * α^2 - W)^2 ≥ 0`,
    proving expected work `(2*α + W/α)` is minimized uniquely at `2 * α^2 = W` (`α = √(W/2)`). -/
theorem pollard_kangaroo_optimal_step_amgm (W α : ℤ) :
    ((2 * α ^ 2 + W) ^ 2 - 8 * W * α ^ 2 = (2 * α ^ 2 - W) ^ 2) ∧
    (8 * W * α ^ 2 ≤ (2 * α ^ 2 + W) ^ 2) ∧
    ((2 * α ^ 2 + W) ^ 2 = 8 * W * α ^ 2 ↔ 2 * α ^ 2 = W) := by
  have hid : (2 * α ^ 2 + W) ^ 2 - 8 * W * α ^ 2 = (2 * α ^ 2 - W) ^ 2 := by ring
  refine ⟨hid, ?_, ?_⟩
  · have hsq : 0 ≤ (2 * α ^ 2 - W) ^ 2 := sq_nonneg _
    linarith
  · constructor
    · intro heq
      have h0 : (2 * α ^ 2 - W) ^ 2 = 0 := by linarith
      have hsub : 2 * α ^ 2 - W = 0 := sq_eq_zero_iff.mp h0
      linarith
    · intro h2
      have : 2 * α ^ 2 - W = 0 := by linarith
      rw [this] at hid
      linarith

end B17G_2

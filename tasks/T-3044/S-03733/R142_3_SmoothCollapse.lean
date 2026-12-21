import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R142.3: Smooth-Order Complexity Collapse k * p <= p ^ k
For any prime factor `p >= 2` and exponent `k >= 1`, `k * p <= p ^ k`.
-/

theorem pohlig_smooth_order_collapse (p k : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k) :
    k * p ≤ p ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ j =>
      have hj : 1 ≤ j + 1 := by omega
      have hih := ih hj
      have hpow : p ^ (j + 1 + 1) = p * p ^ (j + 1) := by rw [pow_succ, mul_comm]
      rw [hpow]
      calc (j + 1 + 1) * p
          ≤ 2 * ((j + 1) * p) := by nlinarith
        _ ≤ p * ((j + 1) * p) := Nat.mul_le_mul_right ((j + 1) * p) hp
        _ ≤ p * p ^ (j + 1) := Nat.mul_le_mul_left p hih

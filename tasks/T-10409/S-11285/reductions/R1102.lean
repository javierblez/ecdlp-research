-- Lean 4 formalization: ECDLP.R1102.H1
-- Short-Interval (Pollard Kangaroo) Reduction and Two-Walk AM-GM Bound
--
-- Proves, for all a, n, L, T, W : Nat with a <= n, n <= a + L, and T * W >= L:
--   1. n - a <= L
--   2. a + (n - a) = n
--   3. (T + W)^2 >= 4 * L
--
-- Here (1) and (2) formalize lossless interval shifting Q' = Q - [a]P = [n - a]P
-- for a scalar n in the promised interval [a, a + L], and (3) is the sharp
-- two-walk (tame/wild) kangaroo AM-GM lower bound (T + W)^2 >= 4 * L under
-- T * W >= L, giving T + W >= 2 * sqrt(L) group operations.

import Mathlib

/-- Interval-shift reduction and two-walk kangaroo AM-GM bound (ECDLP.R1102.H1).

For all `a, n, L, T, W : ℕ` with `a ≤ n ≤ a + L` and `T * W ≥ L`:
* `n - a ≤ L` (the shifted scalar lies in the reduced width-`L` window),
* `a + (n - a) = n` (the shift `Q - [a]P = [n - a]P` is lossless over `ℕ`),
* `(T + W) ^ 2 ≥ 4 * L` (the two-walk AM-GM lower bound `T + W ≥ 2 sqrt(L)`). -/
theorem H1 (a n L T W : ℕ)
  (han : a ≤ n)
  (hnL : n ≤ a + L)
  (hTW : T * W ≥ L) :
  n - a ≤ L ∧ a + (n - a) = n ∧ (T + W) ^ 2 ≥ 4 * L := by
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · -- Prove the AM-GM inequality over ℤ by casting, then cast back to ℕ.
    have hTWz : (↑L : ℤ) ≤ (↑T : ℤ) * (↑W : ℤ) := by
      have hcast : ((T * W : ℕ) : ℤ) = (↑T : ℤ) * (↑W : ℤ) := by norm_cast
      have hle : (↑L : ℤ) ≤ ((T * W : ℕ) : ℤ) := by exact_mod_cast hTW
      linarith
    have hsq : (0 : ℤ) ≤ ((↑T : ℤ) - (↑W : ℤ)) ^ 2 := sq_nonneg _
    have ham : (4 : ℤ) * (↑T : ℤ) * (↑W : ℤ) ≤ ((↑T : ℤ) + (↑W : ℤ)) ^ 2 := by
      nlinarith
    have hmain : (4 : ℤ) * (↑L : ℤ) ≤ ((↑T : ℤ) + (↑W : ℤ)) ^ 2 := by
      nlinarith
    have hcast2 : ((↑T : ℤ) + (↑W : ℤ)) ^ 2 = (((T + W : ℕ) ^ 2 : ℕ) : ℤ) := by
      push_cast
      ring
    have hmain2 : ((4 * L : ℕ) : ℤ) ≤ (((T + W : ℕ) ^ 2 : ℕ) : ℤ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hmain2

-- Compatibility aliases for downstream composition into ECDLP.R1102.main.
theorem ECDLP_R1102_H1 (a n L T W : ℕ)
  (han : a ≤ n)
  (hnL : n ≤ a + L)
  (hTW : T * W ≥ L) :
  n - a ≤ L ∧ a + (n - a) = n ∧ (T + W) ^ 2 ≥ 4 * L :=
  H1 a n L T W han hnL hTW

namespace ECDLP
namespace R1102
theorem H1 (a n L T W : ℕ)
  (han : a ≤ n)
  (hnL : n ≤ a + L)
  (hTW : T * W ≥ L) :
  n - a ≤ L ∧ a + (n - a) = n ∧ (T + W) ^ 2 ≥ 4 * L :=
  _root_.H1 a n L T W han hnL hTW
end R1102
end ECDLP

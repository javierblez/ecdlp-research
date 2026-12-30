-- Lean 4 formalization: ECDLP.R1102.H1 and ECDLP.R1102.H3
-- Short-Interval (Pollard Kangaroo) Reduction, Two-Walk AM-GM Bound, and Full-Range Collapse
--
-- Part 1 (H1, proven in T-10409 / S-11285):
--   For all a, n, L, T, W : Nat with a <= n, n <= a + L, and T * W >= L:
--     1. n - a <= L
--     2. a + (n - a) = n
--     3. (T + W)^2 >= 4 * L
--   Here (1) and (2) formalize lossless interval shifting Q' = Q - [a]P = [n - a]P
--   for a scalar n in the promised interval [a, a + L], and (3) is the sharp
--   two-walk (tame/wild) kangaroo AM-GM lower bound (T + W)^2 >= 4 * L under
--   T * W >= L, giving T + W >= 2 * sqrt(L) group operations.
--
-- Part 2 (H3, proven in T-10411):
--   For all L, r, C : Nat with C ^ 2 >= 4 * L:
--     1. C ^ 2 < r  ->  4 * L < r
--        (sub-square-root work C^2 < r is only possible on a promised short interval L < r/4)
--     2. 4 * L >= r ->  C ^ 2 >= r
--        (on full-range or wider instances 4 * L >= r, work collapses to C >= sqrt(r),
--         i.e. Omega(sqrt(r)) total work on general prime-field ECDLP)
--   Both implications follow by transitivity from 4 * L <= C ^ 2.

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

/-- Full-range collapse (ECDLP.R1102.H3).

For all `L, r, C : ℕ` with `C ^ 2 ≥ 4 * L`:
* `C ^ 2 < r → 4 * L < r` : sub-square-root work `C² < r` is only possible on a
  promised short interval `L < r/4`;
* `4 * L ≥ r → C ^ 2 ≥ r` : on full-range (or wider) instances `4 * L ≥ r`, the
  work collapses to `C ≥ √r`, i.e. `Ω(√r)` total work on general prime-field
  ECDLP.

Both implications follow by transitivity of `≤`/`<` from `4 * L ≤ C ^ 2`. -/
theorem H3 {L r C : ℕ} (h : C ^ 2 ≥ 4 * L) :
  (C ^ 2 < r → 4 * L < r) ∧ (4 * L ≥ r → C ^ 2 ≥ r) := by
  constructor
  · -- Sub-square-root work forces a short interval: 4 * L ≤ C ^ 2 < r ⇒ 4 * L < r.
    intro hC
    linarith
  · -- Full range (or wider) collapses to Ω(√r): C ^ 2 ≥ 4 * L ≥ r ⇒ C ^ 2 ≥ r.
    intro h4L
    linarith

-- Compatibility aliases for downstream composition into ECDLP.R1102.main.
theorem ECDLP_R1102_H3 {L r C : ℕ} (h : C ^ 2 ≥ 4 * L) :
  (C ^ 2 < r → 4 * L < r) ∧ (4 * L ≥ r → C ^ 2 ≥ r) :=
  H3 h

namespace ECDLP
namespace R1102
theorem H3 {L r C : ℕ} (h : C ^ 2 ≥ 4 * L) :
  (C ^ 2 < r → 4 * L < r) ∧ (4 * L ≥ r → C ^ 2 ≥ r) :=
  _root_.H3 h
end R1102
end ECDLP

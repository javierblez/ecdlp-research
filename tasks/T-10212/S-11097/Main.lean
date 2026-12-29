import Mathlib
import Mathlib.Tactic

open Nat

namespace ECDLP.R1097

theorem H3 {N r W : ℕ} (hN : 1 ≤ N) (hW : W * W ≥ N * r) : W * W ≥ r := by
  have h₁ : r ≤ N * r := by
    calc
      r = r * 1 := by ring
      _ ≤ r * N := @Nat.mul_le_mul_left 1 N r hN
      _ = N * r := by ring
  -- W² ≥ N·r and N·r ≥ r, so W² ≥ r by transitivity of ≥.
  linarith

end ECDLP.R1097

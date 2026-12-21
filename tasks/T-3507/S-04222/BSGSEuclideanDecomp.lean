import Mathlib

theorem bsgs_euclidean_decomp (x mN : ℕ) (hm : 0 < mN) :
    x = mN * (x / mN) + x % mN ∧ x % mN < mN := by
  constructor
  · calc
      x = x % mN + mN * (x / mN) := (Nat.mod_add_div x mN).symm
      _ = mN * (x / mN) + x % mN := add_comm _ _
  · exact Nat.mod_lt x hm

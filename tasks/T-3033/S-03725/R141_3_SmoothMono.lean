import Mathlib.Data.Nat.Prime.Basic

/-!
# R141.3: Monotonicity of B-Smoothness in the Factor-Base Bound
If `B1 <= B2` and `n` is `B1`-smooth, then `n` is `B2`-smooth.
-/

def IsBSmooth (B n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ B

theorem smooth_bound_monotone (B1 B2 n : ℕ)
    (hle : B1 ≤ B2) (hs : IsBSmooth B1 n) :
    IsBSmooth B2 n := by
  intro p hp hdiv
  exact le_trans (hs p hp hdiv) hle

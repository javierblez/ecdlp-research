import Mathlib.Data.Nat.Prime.Basic

/-!
# R141.2: B-Smoothness Closure Under Powers
If `a` is `B`-smooth, then `a ^ k` is `B`-smooth for every `k : ℕ`.
-/

def IsBSmooth (B n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ B

theorem smooth_power_closed (B a k : ℕ)
    (ha : IsBSmooth B a) :
    IsBSmooth B (a ^ k) := by
  intro p hp hdiv
  exact ha p hp (hp.dvd_of_dvd_pow hdiv)

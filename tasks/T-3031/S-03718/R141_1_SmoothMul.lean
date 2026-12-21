import Mathlib.Data.Nat.Prime.Basic

/-!
# R141.1: B-Smoothness Multiplicative Closure
If `a` and `b` are `B`-smooth (all prime divisors `<= B`), then `a * b` is `B`-smooth.
-/

def IsBSmooth (B n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ B

theorem smooth_product_closed (B a b : ℕ)
    (ha : IsBSmooth B a) (hb : IsBSmooth B b) :
    IsBSmooth B (a * b) := by
  intro p hp hdiv
  rcases hp.dvd_mul.mp hdiv with hpa | hpb
  · exact ha p hp hpa
  · exact hb p hp hpb

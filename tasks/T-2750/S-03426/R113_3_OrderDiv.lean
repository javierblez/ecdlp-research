import Mathlib

namespace R113_3_OrderDiv

/-- Exact multiplicative-order divisibility in any monoid: if `x^k = 1`, then `orderOf x ∣ k`. -/
theorem order_dvd_of_pow_one {M : Type*} [Monoid M] (x : M) (k : ℕ) (h : x ^ k = 1) :
    orderOf x ∣ k :=
  orderOf_dvd_of_pow_eq_one h

/-- For any unit `u : (ZMod r)ˣ` (prime `r`), `orderOf u ∣ r - 1`. -/
theorem unit_order_dvd_r_sub_one (r : ℕ) [Fact r.Prime] (u : (ZMod r)ˣ) :
    orderOf u ∣ r - 1 := by
  have hcard : Fintype.card (ZMod r)ˣ = r - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  rw [← hcard]
  exact orderOf_dvd_card

end R113_3_OrderDiv

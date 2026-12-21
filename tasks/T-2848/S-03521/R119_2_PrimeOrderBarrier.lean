import Mathlib

namespace R119_2_PrimeOrderBarrier

/-- Prime-order Pohlig-Hellman obstruction: for any prime `r`, every divisor `q ∣ r`
is trivial (`q = 1`) or full (`q = r`), so Pohlig-Hellman leaves the max prime-factor size equal to `r`. -/
theorem prime_order_no_proper_factor (r : ℕ) (hr : r.Prime) (q : ℕ) (hdvd : q ∣ r) :
    q = 1 ∨ q = r :=
  (Nat.dvd_prime hr).mp hdvd

/-- Prime-order largest-factor work equality: if `q = r`, then `sqrt`-cost squared `q = r`. -/
theorem prime_order_max_factor_eq (r : ℕ) (hr : r.Prime) :
    r.minFac = r :=
  hr.minFac_eq

end R119_2_PrimeOrderBarrier

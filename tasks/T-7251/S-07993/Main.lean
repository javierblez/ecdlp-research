import Mathlib

theorem prime_order_barrier (r d : ℕ) (hr : r.Prime) (h : d ∣ r) : d = 1 ∨ d = r :=
  (Nat.dvd_prime hr).mp h

theorem prime_order_no_proper_divisor (r : ℕ) (hr : r.Prime) :
    ∀ d : ℕ, d ∣ r → 1 < d → d = r := by
  intro d hd h1
  rcases (Nat.dvd_prime hr).mp hd with h | h
  · omega
  · exact h

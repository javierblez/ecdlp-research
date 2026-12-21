import Mathlib.Tactic

/-!
# Stein's Binary GCD Algorithm: Exact Algebraic Invariants & Measure Decrease (D-03)

Original Lean 4 + Mathlib formalization of the exact mathematical laws of
Stein's (1967) division-free binary GCD algorithm (core primitive of
constant-time modular inversion for affine elliptic-curve operations, `T-0001`):

1. `stein_even_even`: `Nat.gcd (2 * a) (2 * b) = 2 * Nat.gcd a b`.
2. `stein_even_odd`: if `b % 2 = 1`, `Nat.gcd (2 * a) b = Nat.gcd a b`.
3. `stein_odd_even`: if `a % 2 = 1`, `Nat.gcd a (2 * b) = Nat.gcd a b`.
4. `stein_odd_odd_sub`: if `a % 2 = 1`, `b % 2 = 1`, and `b ≤ a`,
   `Nat.gcd a b = Nat.gcd ((a - b) / 2) b` (exact halving step!).
5. `stein_step_decreases`: for `0 < b ≤ a` with both odd, `(a - b) / 2 + b < a + b`
   (strict termination measure decrease on every odd-odd step!).
6. `stein_zero_base`: `Nat.gcd 0 b = b` and `Nat.gcd a 0 = a`.
-/

namespace BinarySteinGCD

/-- **1. Even-even reduction**: `gcd(2*a, 2*b) = 2 * gcd(a, b)`. -/
theorem stein_even_even (a b : ℕ) :
    Nat.gcd (2 * a) (2 * b) = 2 * Nat.gcd a b :=
  Nat.gcd_mul_left 2 a b

/-- **2. Even-odd reduction**: `b` odd implies `gcd(2*a, b) = gcd(a, b)`. -/
theorem stein_even_odd (a b : ℕ) (hb : b % 2 = 1) :
    Nat.gcd (2 * a) b = Nat.gcd a b := by
  have hcop : Nat.Coprime 2 b := by
    apply (Nat.prime_two.coprime_iff_not_dvd).mpr
    omega
  exact hcop.gcd_mul_left_cancel a

/-- **3. Odd-even reduction**: `a` odd implies `gcd(a, 2*b) = gcd(a, b)`. -/
theorem stein_odd_even (a b : ℕ) (ha : a % 2 = 1) :
    Nat.gcd a (2 * b) = Nat.gcd a b := by
  rw [Nat.gcd_comm, stein_even_odd b a ha, Nat.gcd_comm]

/-- **4. Odd-odd halving step**: `a, b` odd with `b ≤ a` gives `gcd(a, b) = gcd((a - b)/2, b)`. -/
theorem stein_odd_odd_sub {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (hle : b ≤ a) :
    Nat.gcd a b = Nat.gcd ((a - b) / 2) b := by
  have hsub : Nat.gcd a b = Nat.gcd (a - b) b := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.dvd_sub (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
        (Nat.gcd_dvd_right a b)
    · have h1 : Nat.gcd (a - b) b ∣ a := by
        have := Nat.dvd_add (Nat.gcd_dvd_left (a - b) b) (Nat.gcd_dvd_right (a - b) b)
        rwa [Nat.sub_add_cancel hle] at this
      exact Nat.dvd_gcd h1 (Nat.gcd_dvd_right (a - b) b)
  have heven : a - b = 2 * ((a - b) / 2) := by omega
  rw [hsub]
  conv_lhs => rw [heven]
  exact stein_even_odd ((a - b) / 2) b hb

/-- **5. Strict measure decrease** on every odd-odd step (`0 < b ≤ a`). -/
theorem stein_step_decreases {a b : ℕ} (hb0 : 0 < b) (hle : b ≤ a) :
    (a - b) / 2 + b < a + b := by
  omega

/-- **6. Base cases**: `gcd(0, b) = b` and `gcd(a, 0) = a`. -/
theorem stein_zero_base (a b : ℕ) :
    Nat.gcd 0 b = b ∧ Nat.gcd a 0 = a :=
  ⟨Nat.gcd_zero_left b, Nat.gcd_zero_right a⟩

end BinarySteinGCD
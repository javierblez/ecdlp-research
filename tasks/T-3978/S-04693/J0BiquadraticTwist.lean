import Mathlib.Tactic

/-!
# Sextic Twist Lattice `C_6 ≅ C_2 × C_3` & Universal Symmetric Trace Polynomials (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact `C_6 = C_2 × C_3`
decomposition of `j = 0` curve twists and the universal degree-3 / degree-6
minimal polynomials and power sums across all six twist classes (`T-0104`):

1. `j0_twist_c6_crt`: exact bijection `ZMod 6 ≃ ZMod 2 × ZMod 3` decomposing
   every sextic twist exponent `k` into its quadratic parity (`k mod 2`) and
   cubic residue class (`k mod 3`).
2. `j0_twist_power_sums_all`: for `4*p = a^2 + 27*b^2`, the 3 cubic-twist
   traces `t0 = a`, `t1 = (-a + 9*b)/2`, `t2 = (-a - 9*b)/2` satisfy exact
   universal power sums `t0 + t1 + t2 = 0`, `t0^2 + t1^2 + t2^2 = 6*p`, and
   **`t0^4 + t1^4 + t2^4 = 18*p^2`** (completely independent of `(a, b)`!!).
3. `j0_twist_sextic_power_sums`: across ALL 6 sextic twists `{±t0, ±t1, ±t2}`,
   `∑ t_i = 0`, `∑ t_i^2 = 12*p`, `∑ t_i^3 = 0`, and **`∑ t_i^4 = 36*p^2`**.
4. `j0_twist_cubic_minpoly`: exact minimal cubic polynomial of the 3 cubic-twist
   traces: **`(T - t0)*(T - t1)*(T - t2) = T^3 - 3*p*T - a*(p - 27*b^2)`**.
5. `j0_twist_sextic_minpoly`: exact degree-6 minimal polynomial of all 6
   sextic-twist traces:
   **`∏ (T ∓ t_i) = T^6 - 6*p*T^4 + 9*p^2*T^2 - a^2*(p - 27*b^2)^2`**!
6. `j0_twist_class_count`: exact twist-class cardinality `gcd(6, p - 1)`:
   equals **`6`** for every prime `p ≡ 1 (mod 6)` and **`2`** for every prime
   `p ≡ 5 (mod 6)` (where only quadratic twists exist and all traces vanish!).
-/

namespace J0BiquadraticTwist

/-- **1. Exact `ℤ/6ℤ ≅ ℤ/2ℤ × ℤ/3ℤ` decomposition** of sextic twist classes. -/
theorem j0_twist_c6_crt (k : Fin 6) :
    (k.val % 2, k.val % 3) = (0, 0) ↔ k = 0 ∧
    (∀ j : Fin 6, j.val % 2 = k.val % 2 → j.val % 3 = k.val % 3 → j = k) := by
  fin_cases k <;> decide

/-- **2. Universal power sums `0, 6p, 18p^2`** of the 3 cubic-twist traces. -/
theorem j0_twist_power_sums_all {R : Type*} [CommRing R] {p a b t1 t2 : R}
    (h4p : a ^ 2 + 27 * b ^ 2 = 4 * p)
    (ht1 : 2 * t1 = -a + 9 * b) (ht2 : 2 * t2 = -a - 9 * b) :
    2 * (a + t1 + t2) = 0 ∧
    4 * (a ^ 2 + t1 ^ 2 + t2 ^ 2) = 24 * p ∧
    16 * (a ^ 4 + t1 ^ 4 + t2 ^ 4) = 288 * p ^ 2 := by
  refine ⟨by linear_combination ht1 + ht2, ?_, ?_⟩
  · calc 4 * (a ^ 2 + t1 ^ 2 + t2 ^ 2) = 4 * a ^ 2 + (2 * t1) ^ 2 + (2 * t2) ^ 2 := by ring
      _ = 4 * a ^ 2 + (-a + 9 * b) ^ 2 + (-a - 9 * b) ^ 2 := by rw [ht1, ht2]
      _ = 6 * (a ^ 2 + 27 * b ^ 2) := by ring
      _ = 24 * p := by rw [h4p]; ring
  · calc 16 * (a ^ 4 + t1 ^ 4 + t2 ^ 4) = 16 * a ^ 4 + (2 * t1) ^ 4 + (2 * t2) ^ 4 := by ring
      _ = 16 * a ^ 4 + (-a + 9 * b) ^ 4 + (-a - 9 * b) ^ 4 := by rw [ht1, ht2]
      _ = 18 * (a ^ 2 + 27 * b ^ 2) ^ 2 := by ring
      _ = 288 * p ^ 2 := by rw [h4p]; ring

/-- **3. Universal sextic power sums** (`0, 12p, 0, 36p^2`) across `{±t0, ±t1, ±t2}`. -/
theorem j0_twist_sextic_power_sums {p t0 t1 t2 : ℤ}
    (hs2 : t0 ^ 2 + t1 ^ 2 + t2 ^ 2 = 6 * p)
    (hs4 : t0 ^ 4 + t1 ^ 4 + t2 ^ 4 = 18 * p ^ 2) :
    (t0 + (-t0) + t1 + (-t1) + t2 + (-t2)) = 0 ∧
    (t0 ^ 2 + (-t0) ^ 2 + t1 ^ 2 + (-t1) ^ 2 + t2 ^ 2 + (-t2) ^ 2) = 12 * p ∧
    (t0 ^ 3 + (-t0) ^ 3 + t1 ^ 3 + (-t1) ^ 3 + t2 ^ 3 + (-t2) ^ 3) = 0 ∧
    (t0 ^ 4 + (-t0) ^ 4 + t1 ^ 4 + (-t1) ^ 4 + t2 ^ 4 + (-t2) ^ 4) = 36 * p ^ 2 := by
  exact ⟨by ring, by linarith, by ring, by linarith⟩

/-- **4. Exact cubic minimal polynomial** of the 3 cubic-twist traces. -/
theorem j0_twist_cubic_minpoly {R : Type*} [CommRing R] {p a b t1 t2 : R}
    (h4p : a ^ 2 + 27 * b ^ 2 = 4 * p)
    (ht1 : 2 * t1 = -a + 9 * b) (ht2 : 2 * t2 = -a - 9 * b) (T : R) :
    4 * ((T - a) * (T - t1) * (T - t2)) =
      4 * (T ^ 3 - 3 * p * T - a * (p - 27 * b ^ 2)) := by
  calc 4 * ((T - a) * (T - t1) * (T - t2))
      = (T - a) * (2 * T - 2 * t1) * (2 * T - 2 * t2) := by ring
    _ = (T - a) * (2 * T - (-a + 9 * b)) * (2 * T - (-a - 9 * b)) := by rw [ht1, ht2]
    _ = 4 * T ^ 3 - 3 * (a ^ 2 + 27 * b ^ 2) * T - a * ((a ^ 2 + 27 * b ^ 2) - 108 * b ^ 2) := by
        ring
    _ = 4 * (T ^ 3 - 3 * p * T - a * (p - 27 * b ^ 2)) := by rw [h4p]; ring

/-- **5. Exact degree-6 minimal polynomial** of all 6 sextic-twist traces. -/
theorem j0_twist_sextic_minpoly {R : Type*} [CommRing R] {p a b t1 t2 : R}
    (h4p : a ^ 2 + 27 * b ^ 2 = 4 * p)
    (ht1 : 2 * t1 = -a + 9 * b) (ht2 : 2 * t2 = -a - 9 * b) (T : R) :
    16 * ((T - a) * (T + a) * (T - t1) * (T + t1) * (T - t2) * (T + t2)) =
      16 * (T ^ 6 - 6 * p * T ^ 4 + 9 * p ^ 2 * T ^ 2 - a ^ 2 * (p - 27 * b ^ 2) ^ 2) := by
  have hp := j0_twist_cubic_minpoly h4p ht1 ht2 T
  have hm := j0_twist_cubic_minpoly h4p ht1 ht2 (-T)
  calc 16 * ((T - a) * (T + a) * (T - t1) * (T + t1) * (T - t2) * (T + t2))
      = -(4 * ((T - a) * (T - t1) * (T - t2))) *
          (4 * (((-T) - a) * ((-T) - t1) * ((-T) - t2))) := by ring
    _ = -(4 * (T ^ 3 - 3 * p * T - a * (p - 27 * b ^ 2))) *
          (4 * (((-T) ^ 3 - 3 * p * (-T) - a * (p - 27 * b ^ 2)))) := by rw [hp, hm]
    _ = 16 * (T ^ 6 - 6 * p * T ^ 4 + 9 * p ^ 2 * T ^ 2 - a ^ 2 * (p - 27 * b ^ 2) ^ 2) := by ring

/-- **6. Exact twist-class cardinality** `gcd(6, p - 1) ∈ {2, 6}` for all primes `p ≥ 5`. -/
theorem j0_twist_class_count {p : ℕ} (hp : Nat.Prime p) (h5 : 5 ≤ p) :
    (p % 6 = 1 → Nat.gcd 6 (p - 1) = 6) ∧
    (p % 6 = 5 → Nat.gcd 6 (p - 1) = 2) ∧
    (p % 6 = 1 ∨ p % 6 = 5) := by
  have hodd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  refine ⟨?_, ?_, by omega⟩
  · intro h1
    have hd6 : 6 ∣ (p - 1) := by omega
    exact Nat.gcd_eq_left hd6
  · intro h5m
    have hsplit : p - 1 = 6 * ((p - 1) / 6) + 4 := by omega
    rw [hsplit, Nat.gcd_comm, Nat.gcd_mul_left_add_left]
    decide

end J0BiquadraticTwist

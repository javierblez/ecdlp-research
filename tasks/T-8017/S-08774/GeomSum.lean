import Mathlib

/-!
# T-8017 companion: finite geometric sum identities over rings and division rings

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) defining
`geomSum n x = ∑_{i<n} x^i` and proving:

1. `geomSum_mul_sub_one`: `geomSum n x * (x - 1) = x^n - 1` in any `Ring`;
2. `sub_one_mul_geomSum`: `(x - 1) * geomSum n x = x^n - 1` in any `CommRing`;
3. `geomSum_eq_div`: for `x ≠ 1` in a `DivisionRing`,
   `geomSum n x = (x^n - 1)/(x - 1)`;
4. `geomSum_eq_zero_of_pow_eq_one`: if `x ≠ 1` and `x^n = 1` in a
   `DivisionRing`, then `geomSum n x = 0`;
5. `geomSum_one_int`: `geomSum n (1 : ℤ) = n`;
6. `geomSum_two`: `geomSum n (2 : R) = 2^n - 1` in any `Ring`.
-/

namespace GeomSum

section Definition

variable {R : Type*} [Semiring R]

/-- Finite geometric sum `1 + x + ... + x^(n-1)`. -/
def geomSum (n : ℕ) (x : R) : R :=
  Finset.sum (Finset.range n) (fun i => x ^ i)

end Definition

section Rings

variable {R : Type*} [Ring R]

/-- **Geometric sum identity (right multiplication)**: in any (possibly
noncommutative) ring, `geomSum n x * (x - 1) = x^n - 1`. -/
theorem geomSum_mul_sub_one (n : ℕ) (x : R) :
    geomSum n x * (x - 1) = x ^ n - 1 := by
  induction n with
  | zero =>
      simp [geomSum]
  | succ n ih =>
      rw [geomSum, Finset.sum_range_succ]
      calc
        (geomSum n x + x ^ n) * (x - 1)
            = geomSum n x * (x - 1) + x ^ n * (x - 1) := by
              rw [add_mul]
        _ = (x ^ n - 1) + (x ^ n * x - x ^ n) := by
              rw [ih, mul_sub, mul_one]
        _ = x ^ (n + 1) - 1 := by
              rw [pow_succ]
              abel

/-- **Geometric sum of 2**: in any ring, `geomSum n 2 = 2^n - 1`. -/
theorem geomSum_two (n : ℕ) :
    geomSum n (2 : R) = 2 ^ n - 1 := by
  have h := geomSum_mul_sub_one n (2 : R)
  have h21 : (2 : R) - 1 = 1 := by
    have h2 : (2 : R) = 1 + 1 := by norm_num
    rw [h2]
    simp
  rw [h21, mul_one] at h
  exact h

end Rings

section CommRings

variable {R : Type*} [CommRing R]

/-- **Geometric sum identity (left multiplication)**: in any commutative
ring, `(x - 1) * geomSum n x = x^n - 1`. -/
theorem sub_one_mul_geomSum (n : ℕ) (x : R) :
    (x - 1) * geomSum n x = x ^ n - 1 := by
  rw [mul_comm, geomSum_mul_sub_one]

end CommRings

section Integer

/-- Geometric sum of ones in `ℤ` equals the natural number `n`. -/
theorem geomSum_one_int (n : ℕ) : geomSum n (1 : ℤ) = (n : ℤ) := by
  simp [geomSum]

end Integer

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- **Closed form over a division ring**: for `x ≠ 1`,
`geomSum n x = (x^n - 1)/(x - 1)`. -/
theorem geomSum_eq_div (n : ℕ) (x : K) (hx : x ≠ 1) :
    geomSum n x = (x ^ n - 1) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have h := geomSum_mul_sub_one n x
  rw [div_eq_mul_inv, ← h, mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- **Vanishing geometric sum**: if `x ≠ 1` and `x^n = 1` in a division
ring, then `geomSum n x = 0`. -/
theorem geomSum_eq_zero_of_pow_eq_one (n : ℕ) (x : K)
    (hx : x ≠ 1) (hpow : x ^ n = 1) :
    geomSum n x = 0 := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have h := geomSum_mul_sub_one n x
  rw [hpow] at h
  have hzero : geomSum n x * (x - 1) = 0 := by simpa using h
  rcases mul_eq_zero.mp hzero with h0 | h0
  · exact h0
  · exact (hne h0).elim

end DivisionRing

end GeomSum

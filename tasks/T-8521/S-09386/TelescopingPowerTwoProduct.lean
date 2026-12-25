import Mathlib.Tactic

namespace TelescopingPowerTwoProduct

/-- Recursively defined powers-of-two product P_n(x) = prod_{i=0}^{n-1} (1 + x^(2^i))
over any commutative ring R. -/
def prodP {R : Type*} [CommRing R] (x : R) : ℕ → R
  | 0 => 1
  | n + 1 => prodP x n * (1 + x ^ (2 ^ n))

/-- Exact equivalence between the recursive definition `prodP x n` and the `Finset.range` product. -/
theorem prodP_eq_finset_prod {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    prodP x n = ∏ i ∈ Finset.range n, (1 + x ^ (2 ^ i)) := by
  induction n with
  | zero =>
      simp [prodP]
  | succ n ih =>
      rw [prodP, Finset.prod_range_succ, ih]

/-- Core telescoping identity over any commutative ring R:
(x - 1) * P_n(x) = x^(2^n) - 1 for all x in R and all n in N. -/
theorem telescoping_pow2_product {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (x - 1) * prodP x n = x ^ (2 ^ n) - 1 := by
  induction n with
  | zero =>
      simp [prodP]
  | succ n ih =>
      rw [prodP, ← mul_assoc, ih]
      have hpow : x ^ (2 ^ (n + 1)) = (x ^ (2 ^ n)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [hpow]
      ring

/-- Finset product form of the telescoping identity over any commutative ring R. -/
theorem telescoping_pow2_finset_prod {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (x - 1) * (∏ i ∈ Finset.range n, (1 + x ^ (2 ^ i))) = x ^ (2 ^ n) - 1 := by
  rw [← prodP_eq_finset_prod]
  exact telescoping_pow2_product x n

/-- Explicit integer specialization over Z: (x - 1) * P_n(x) = x^(2^n) - 1. -/
theorem telescoping_pow2_product_int (x : ℤ) (n : ℕ) :
    (x - 1) * prodP x n = x ^ (2 ^ n) - 1 :=
  telescoping_pow2_product x n

/-- Field quotient corollary: over any Field K, whenever x != 1,
P_n(x) = (x^(2^n) - 1) / (x - 1). -/
theorem telescoping_pow2_product_field_quot {K : Type*} [Field K] (x : K) (n : ℕ)
    (hx : x ≠ 1) :
    prodP x n = (x ^ (2 ^ n) - 1) / (x - 1) := by
  have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hmul : (x - 1) * prodP x n = x ^ (2 ^ n) - 1 := telescoping_pow2_product x n
  field_simp [hsub]
  linear_combination hmul

/-- Boundary evaluation at x = 1: P_n(1) = 2^n over any CommRing R. -/
theorem prodP_at_one {R : Type*} [CommRing R] (n : ℕ) :
    prodP (1 : R) n = (2 : R) ^ n := by
  induction n with
  | zero =>
      simp [prodP]
  | succ n ih =>
      rw [prodP, ih, one_pow, pow_succ]
      ring

/-- Boundary evaluation at x = -1: P_{n+1}(-1) = 0 over any CommRing R. -/
theorem prodP_at_neg_one_succ {R : Type*} [CommRing R] (n : ℕ) :
    prodP (-1 : R) (n + 1) = 0 := by
  induction n with
  | zero =>
      simp [prodP]
  | succ n ih =>
      rw [prodP, ih, zero_mul]

/-- Binary-expansion geometric sum equivalence: P_n(x) = sum_{k=0}^{2^n - 1} x^k. -/
theorem prodP_eq_geom_sum {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    prodP x n = ∑ k ∈ Finset.range (2 ^ n), x ^ k := by
  induction n with
  | zero =>
      simp [prodP]
  | succ n ih =>
      rw [prodP, ih, pow_succ, mul_two, Finset.sum_range_add]
      have hshift :
          (∑ k ∈ Finset.range (2 ^ n), x ^ (2 ^ n + k)) =
            (∑ k ∈ Finset.range (2 ^ n), x ^ k) * x ^ (2 ^ n) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_add, mul_comm]
      rw [hshift]
      ring

end TelescopingPowerTwoProduct

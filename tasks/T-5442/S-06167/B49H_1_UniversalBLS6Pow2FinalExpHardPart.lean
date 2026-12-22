import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B49H_1

open Finset

private theorem prod_sum_pow2_mul_sub {R : Type*} [CommRing R] (u p : R) (m : ℕ) :
    (p - u) * (∏ i ∈ range m, (u ^ (2 ^ i) + p ^ (2 ^ i))) = p ^ (2 ^ m) - u ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ← mul_assoc, ih]
    rw [pow_succ, pow_mul, pow_mul]
    ring

/-- Universal `BLS-(6 * 2^m)` (`m = 1`: `BLS12`, `m = 2`: `BLS24`, `m = 3`: `BLS48`, ...)
    Final-Exponentiation Hard-Part Exact Algebraic Factorization over ANY `CommRing R`. -/
theorem universal_bls_6pow2_final_exp_hard_part {R : Type*} [CommRing R]
    (u p : R) (m : ℕ)
    (hp : 3 * p = (u - 1) ^ 2 * (u ^ (2 ^ (m + 1)) - u ^ (2 ^ m) + 1) + 3 * u) :
    let r := u ^ (2 ^ (m + 1)) - u ^ (2 ^ m) + 1
    let hard3 := 3 + (u - 1) ^ 2 * (∏ i ∈ range m, (u ^ (2 ^ i) + p ^ (2 ^ i))) * (u ^ (2 ^ m) + p ^ (2 ^ m) - 1)
    3 * (p ^ (2 ^ (m + 1)) - p ^ (2 ^ m) + 1) = r * hard3 := by
  dsimp only
  set r := u ^ (2 ^ (m + 1)) - u ^ (2 ^ m) + 1
  have hpu : 3 * (p - u) = (u - 1) ^ 2 * r := by
    calc 3 * (p - u) = 3 * p - 3 * u := by ring
      _ = ((u - 1) ^ 2 * r + 3 * u) - 3 * u := by rw [hp]
      _ = (u - 1) ^ 2 * r := by ring
  have hdiff : (p ^ (2 ^ (m + 1)) - p ^ (2 ^ m) + 1) - r =
      (p ^ (2 ^ m) - u ^ (2 ^ m)) * (u ^ (2 ^ m) + p ^ (2 ^ m) - 1) := by
    dsimp only [r]
    rw [pow_succ 2 m, pow_mul p (2 ^ m) 2, pow_mul u (2 ^ m) 2]
    ring
  calc 3 * (p ^ (2 ^ (m + 1)) - p ^ (2 ^ m) + 1)
      = 3 * r + 3 * ((p ^ (2 ^ (m + 1)) - p ^ (2 ^ m) + 1) - r) := by ring
    _ = 3 * r + 3 * ((p ^ (2 ^ m) - u ^ (2 ^ m)) * (u ^ (2 ^ m) + p ^ (2 ^ m) - 1)) := by rw [hdiff]
    _ = 3 * r + (3 * (p - u)) * (∏ i ∈ range m, (u ^ (2 ^ i) + p ^ (2 ^ i))) * (u ^ (2 ^ m) + p ^ (2 ^ m) - 1) := by
          rw [← prod_sum_pow2_mul_sub u p m]; ring
    _ = 3 * r + ((u - 1) ^ 2 * r) * (∏ i ∈ range m, (u ^ (2 ^ i) + p ^ (2 ^ i))) * (u ^ (2 ^ m) + p ^ (2 ^ m) - 1) := by
          rw [hpu]
    _ = r * (3 + (u - 1) ^ 2 * (∏ i ∈ range m, (u ^ (2 ^ i) + p ^ (2 ^ i))) * (u ^ (2 ^ m) + p ^ (2 ^ m) - 1)) := by
          ring

/-- Exact Integer Final-Exponentiation Hard-Part Cofactor for `u = 3*k + 1` in ALL `BLS-(6 * 2^m)`
    Curves & Explicit Specializations to `BLS12` (`m = 1`) and `BLS24` (`m = 2`). -/
theorem universal_bls_6pow2_int_hard_part (k p : ℤ) (m : ℕ)
    (hp : p = 3 * k ^ 2 * ((3 * k + 1) ^ (2 ^ (m + 1)) - (3 * k + 1) ^ (2 ^ m) + 1) + (3 * k + 1)) :
    let u := 3 * k + 1
    let r := u ^ (2 ^ (m + 1)) - u ^ (2 ^ m) + 1
    p ^ (2 ^ (m + 1)) - p ^ (2 ^ m) + 1 =
      r * (1 + 3 * k ^ 2 * (∏ i ∈ range m, (u ^ (2 ^ i) + p ^ (2 ^ i))) * (u ^ (2 ^ m) + p ^ (2 ^ m) - 1)) := by
  dsimp only
  have hp3 : 3 * p = ((3 * k + 1) - 1) ^ 2 * ((3 * k + 1) ^ (2 ^ (m + 1)) - (3 * k + 1) ^ (2 ^ m) + 1) + 3 * (3 * k + 1) := by
    rw [hp]; ring
  have hmain := universal_bls_6pow2_final_exp_hard_part (3 * k + 1) p m hp3
  dsimp only at hmain
  have h3eq : 3 * (p ^ (2 ^ (m + 1)) - p ^ (2 ^ m) + 1) =
      3 * (((3 * k + 1) ^ (2 ^ (m + 1)) - (3 * k + 1) ^ (2 ^ m) + 1) *
        (1 + 3 * k ^ 2 * (∏ i ∈ range m, ((3 * k + 1) ^ (2 ^ i) + p ^ (2 ^ i))) *
          ((3 * k + 1) ^ (2 ^ m) + p ^ (2 ^ m) - 1))) := by
    rw [hmain]; ring
  exact Int.eq_of_mul_eq_mul_left (by decide : (3 : ℤ) ≠ 0) h3eq

end B49H_1

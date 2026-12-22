import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B51H_2

open Finset

private theorem prod_cubic_pow3_mul_sub {R : Type*} [CommRing R] (u p : R) (b : ℕ) :
    (p - u) * (∏ i ∈ range b, (p ^ (2 * 3 ^ i) + p ^ (3 ^ i) * u ^ (3 ^ i) + u ^ (2 * 3 ^ i))) =
      p ^ (3 ^ b) - u ^ (3 ^ b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [prod_range_succ, ← mul_assoc, ih]
    have hp2 : p ^ (2 * 3 ^ b) = (p ^ (3 ^ b)) ^ 2 := by rw [← pow_mul, mul_comm 2]
    have hu2 : u ^ (2 * 3 ^ b) = (u ^ (3 ^ b)) ^ 2 := by rw [← pow_mul, mul_comm 2]
    have hp3 : p ^ (3 ^ (b + 1)) = (p ^ (3 ^ b)) ^ 3 := by rw [pow_succ, pow_mul]
    have hu3 : u ^ (3 ^ (b + 1)) = (u ^ (3 ^ b)) ^ 3 := by rw [pow_succ, pow_mul]
    rw [hp2, hu2, hp3, hu3]; ring

/-- Universal Complete Odd 3-Power `BLS-(3^(b+1))` (`BLS3, BLS9, BLS27, BLS81, ...`)
    Easy-Part + Hard-Part Full Final-Exponentiation Factorization `(p^(3^(b+1)) - 1) / r` over ANY `CommRing R`. -/
theorem universal_odd_3power_bls_final_exp_factorization {R : Type*} [CommRing R]
    (u p : R) (b : ℕ)
    (hp : 3 * p = (u - 1) ^ 2 * (u ^ (2 * 3 ^ b) + u ^ (3 ^ b) + 1) + 3 * u) :
    let r := u ^ (2 * 3 ^ b) + u ^ (3 ^ b) + 1
    let hard3 := 3 + (u - 1) ^ 2 *
      (∏ i ∈ range b, (p ^ (2 * 3 ^ i) + p ^ (3 ^ i) * u ^ (3 ^ i) + u ^ (2 * 3 ^ i))) *
      (p ^ (3 ^ b) + u ^ (3 ^ b) + 1)
    (p ^ (3 ^ (b + 1)) - 1 = (p ^ (3 ^ b) - 1) * (p ^ (2 * 3 ^ b) + p ^ (3 ^ b) + 1)) ∧
    (3 * (p ^ (3 ^ (b + 1)) - 1) = r * ((p ^ (3 ^ b) - 1) * hard3)) := by
  dsimp only
  have hp2 : p ^ (2 * 3 ^ b) = (p ^ (3 ^ b)) ^ 2 := by rw [← pow_mul, mul_comm 2]
  have hu2 : u ^ (2 * 3 ^ b) = (u ^ (3 ^ b)) ^ 2 := by rw [← pow_mul, mul_comm 2]
  have hp3 : p ^ (3 ^ (b + 1)) = (p ^ (3 ^ b)) ^ 3 := by rw [pow_succ, pow_mul]
  have heasy : p ^ (3 ^ (b + 1)) - 1 = (p ^ (3 ^ b) - 1) * (p ^ (2 * 3 ^ b) + p ^ (3 ^ b) + 1) := by
    rw [hp3, hp2]; ring
  set r := u ^ (2 * 3 ^ b) + u ^ (3 ^ b) + 1
  have hpu : 3 * (p - u) = (u - 1) ^ 2 * r := by
    calc 3 * (p - u) = 3 * p - 3 * u := by ring
      _ = ((u - 1) ^ 2 * r + 3 * u) - 3 * u := by rw [hp]
      _ = (u - 1) ^ 2 * r := by ring
  have hdiff : (p ^ (2 * 3 ^ b) + p ^ (3 ^ b) + 1) - r =
      (p ^ (3 ^ b) - u ^ (3 ^ b)) * (p ^ (3 ^ b) + u ^ (3 ^ b) + 1) := by
    dsimp only [r]; rw [hp2, hu2]; ring
  have hhard : 3 * (p ^ (2 * 3 ^ b) + p ^ (3 ^ b) + 1) =
      r * (3 + (u - 1) ^ 2 *
        (∏ i ∈ range b, (p ^ (2 * 3 ^ i) + p ^ (3 ^ i) * u ^ (3 ^ i) + u ^ (2 * 3 ^ i))) *
        (p ^ (3 ^ b) + u ^ (3 ^ b) + 1)) := by
    calc 3 * (p ^ (2 * 3 ^ b) + p ^ (3 ^ b) + 1)
        = 3 * r + 3 * ((p ^ (2 * 3 ^ b) + p ^ (3 ^ b) + 1) - r) := by ring
      _ = 3 * r + 3 * ((p ^ (3 ^ b) - u ^ (3 ^ b)) * (p ^ (3 ^ b) + u ^ (3 ^ b) + 1)) := by rw [hdiff]
      _ = 3 * r + (3 * (p - u)) *
            (∏ i ∈ range b, (p ^ (2 * 3 ^ i) + p ^ (3 ^ i) * u ^ (3 ^ i) + u ^ (2 * 3 ^ i))) *
            (p ^ (3 ^ b) + u ^ (3 ^ b) + 1) := by rw [← prod_cubic_pow3_mul_sub u p b]; ring
      _ = 3 * r + ((u - 1) ^ 2 * r) *
            (∏ i ∈ range b, (p ^ (2 * 3 ^ i) + p ^ (3 ^ i) * u ^ (3 ^ i) + u ^ (2 * 3 ^ i))) *
            (p ^ (3 ^ b) + u ^ (3 ^ b) + 1) := by rw [hpu]
      _ = r * (3 + (u - 1) ^ 2 *
            (∏ i ∈ range b, (p ^ (2 * 3 ^ i) + p ^ (3 ^ i) * u ^ (3 ^ i) + u ^ (2 * 3 ^ i))) *
            (p ^ (3 ^ b) + u ^ (3 ^ b) + 1)) := by ring
  refine ⟨heasy, ?_⟩
  calc 3 * (p ^ (3 ^ (b + 1)) - 1)
      = (p ^ (3 ^ b) - 1) * (3 * (p ^ (2 * 3 ^ b) + p ^ (3 ^ b) + 1)) := by rw [heasy]; ring
    _ = (p ^ (3 ^ b) - 1) * (r * (3 + (u - 1) ^ 2 *
          (∏ i ∈ range b, (p ^ (2 * 3 ^ i) + p ^ (3 ^ i) * u ^ (3 ^ i) + u ^ (2 * 3 ^ i))) *
          (p ^ (3 ^ b) + u ^ (3 ^ b) + 1))) := by rw [hhard]
    _ = r * ((p ^ (3 ^ b) - 1) * (3 + (u - 1) ^ 2 *
          (∏ i ∈ range b, (p ^ (2 * 3 ^ i) + p ^ (3 ^ i) * u ^ (3 ^ i) + u ^ (2 * 3 ^ i))) *
          (p ^ (3 ^ b) + u ^ (3 ^ b) + 1))) := by ring

/-- Exact Integer Full Final Exponent `(p^(3^(b+1)) - 1) / r` for ALL `u = 3*k + 1` in `ℤ`. -/
theorem universal_odd_3power_bls_int_final_exp (k p : ℤ) (b : ℕ)
    (hp : p = 3 * k ^ 2 * ((3 * k + 1) ^ (2 * 3 ^ b) + (3 * k + 1) ^ (3 ^ b) + 1) + (3 * k + 1)) :
    let u := 3 * k + 1
    let r := u ^ (2 * 3 ^ b) + u ^ (3 ^ b) + 1
    p ^ (3 ^ (b + 1)) - 1 =
      r * ((p ^ (3 ^ b) - 1) * (1 + 3 * k ^ 2 *
        (∏ i ∈ range b, (p ^ (2 * 3 ^ i) + p ^ (3 ^ i) * u ^ (3 ^ i) + u ^ (2 * 3 ^ i))) *
        (p ^ (3 ^ b) + u ^ (3 ^ b) + 1))) := by
  dsimp only
  have hp3 : 3 * p = ((3 * k + 1) - 1) ^ 2 * ((3 * k + 1) ^ (2 * 3 ^ b) + (3 * k + 1) ^ (3 ^ b) + 1) + 3 * (3 * k + 1) := by
    rw [hp]; ring
  have hmain := (universal_odd_3power_bls_final_exp_factorization (3 * k + 1) p b hp3).2
  have h3eq : 3 * (p ^ (3 ^ (b + 1)) - 1) =
      3 * (((3 * k + 1) ^ (2 * 3 ^ b) + (3 * k + 1) ^ (3 ^ b) + 1) *
        ((p ^ (3 ^ b) - 1) * (1 + 3 * k ^ 2 *
          (∏ i ∈ range b, (p ^ (2 * 3 ^ i) + p ^ (3 ^ i) * (3 * k + 1) ^ (3 ^ i) + (3 * k + 1) ^ (2 * 3 ^ i))) *
          (p ^ (3 ^ b) + (3 * k + 1) ^ (3 ^ b) + 1)))) := by
    rw [hmain]; ring
  exact Int.eq_of_mul_eq_mul_left (by decide : (3 : ℤ) ≠ 0) h3eq

end B51H_2

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B50H_1

open Finset

private theorem prod_sum_pow2_mul_sub {R : Type*} [CommRing R] (u p : R) (m : ℕ) :
    (p - u) * (∏ i ∈ range m, (u ^ (2 ^ i) + p ^ (2 ^ i))) = p ^ (2 ^ m) - u ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ← mul_assoc, ih, pow_succ, pow_mul, pow_mul]
    ring

/-- Universal Complete `BLS-(6 * 2^m)` (`m = 0, 1, 2, 3, ...`: `BLS6, BLS12, BLS24, BLS48, ...`)
    Easy-Part + Hard-Part Full Final-Exponentiation Factorization `(p^(6*2^m) - 1) / r` over ANY `CommRing R`. -/
theorem universal_complete_bls_final_exp_factorization {R : Type*} [CommRing R]
    (u p : R) (m : ℕ)
    (hp : 3 * p = (u - 1) ^ 2 * (u ^ (2 ^ (m + 1)) - u ^ (2 ^ m) + 1) + 3 * u) :
    let r := u ^ (2 ^ (m + 1)) - u ^ (2 ^ m) + 1
    let easy := (p ^ (3 * 2 ^ m) - 1) * (p ^ (2 ^ m) + 1)
    let hard3 := 3 + (u - 1) ^ 2 * (∏ i ∈ range m, (u ^ (2 ^ i) + p ^ (2 ^ i))) * (u ^ (2 ^ m) + p ^ (2 ^ m) - 1)
    (p ^ (6 * 2 ^ m) - 1 = easy * (p ^ (2 ^ (m + 1)) - p ^ (2 ^ m) + 1)) ∧
    (3 * (p ^ (6 * 2 ^ m) - 1) = r * (easy * hard3)) := by
  dsimp only
  have heasy : p ^ (6 * 2 ^ m) - 1 =
      (p ^ (3 * 2 ^ m) - 1) * (p ^ (2 ^ m) + 1) * (p ^ (2 ^ (m + 1)) - p ^ (2 ^ m) + 1) := by
    have h6 : p ^ (6 * 2 ^ m) = (p ^ (2 ^ m)) ^ 6 := by rw [← pow_mul, mul_comm 6]
    have h3 : p ^ (3 * 2 ^ m) = (p ^ (2 ^ m)) ^ 3 := by rw [← pow_mul, mul_comm 3]
    have h2 : p ^ (2 ^ (m + 1)) = (p ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
    rw [h6, h3, h2]; ring
  set r := u ^ (2 ^ (m + 1)) - u ^ (2 ^ m) + 1
  have hpu : 3 * (p - u) = (u - 1) ^ 2 * r := by
    calc 3 * (p - u) = 3 * p - 3 * u := by ring
      _ = ((u - 1) ^ 2 * r + 3 * u) - 3 * u := by rw [hp]
      _ = (u - 1) ^ 2 * r := by ring
  have hdiff : (p ^ (2 ^ (m + 1)) - p ^ (2 ^ m) + 1) - r =
      (p ^ (2 ^ m) - u ^ (2 ^ m)) * (u ^ (2 ^ m) + p ^ (2 ^ m) - 1) := by
    dsimp only [r]
    rw [pow_succ 2 m, pow_mul p (2 ^ m) 2, pow_mul u (2 ^ m) 2]; ring
  have hhard : 3 * (p ^ (2 ^ (m + 1)) - p ^ (2 ^ m) + 1) =
      r * (3 + (u - 1) ^ 2 * (∏ i ∈ range m, (u ^ (2 ^ i) + p ^ (2 ^ i))) * (u ^ (2 ^ m) + p ^ (2 ^ m) - 1)) := by
    calc 3 * (p ^ (2 ^ (m + 1)) - p ^ (2 ^ m) + 1)
        = 3 * r + 3 * ((p ^ (2 ^ (m + 1)) - p ^ (2 ^ m) + 1) - r) := by ring
      _ = 3 * r + 3 * ((p ^ (2 ^ m) - u ^ (2 ^ m)) * (u ^ (2 ^ m) + p ^ (2 ^ m) - 1)) := by rw [hdiff]
      _ = 3 * r + (3 * (p - u)) * (∏ i ∈ range m, (u ^ (2 ^ i) + p ^ (2 ^ i))) * (u ^ (2 ^ m) + p ^ (2 ^ m) - 1) := by
            rw [← prod_sum_pow2_mul_sub u p m]; ring
      _ = 3 * r + ((u - 1) ^ 2 * r) * (∏ i ∈ range m, (u ^ (2 ^ i) + p ^ (2 ^ i))) * (u ^ (2 ^ m) + p ^ (2 ^ m) - 1) := by
            rw [hpu]
      _ = r * (3 + (u - 1) ^ 2 * (∏ i ∈ range m, (u ^ (2 ^ i) + p ^ (2 ^ i))) * (u ^ (2 ^ m) + p ^ (2 ^ m) - 1)) := by
            ring
  refine ⟨heasy, ?_⟩
  calc 3 * (p ^ (6 * 2 ^ m) - 1)
      = (p ^ (3 * 2 ^ m) - 1) * (p ^ (2 ^ m) + 1) * (3 * (p ^ (2 ^ (m + 1)) - p ^ (2 ^ m) + 1)) := by
          rw [heasy]; ring
    _ = (p ^ (3 * 2 ^ m) - 1) * (p ^ (2 ^ m) + 1) *
        (r * (3 + (u - 1) ^ 2 * (∏ i ∈ range m, (u ^ (2 ^ i) + p ^ (2 ^ i))) * (u ^ (2 ^ m) + p ^ (2 ^ m) - 1))) := by
          rw [hhard]
    _ = r * ((p ^ (3 * 2 ^ m) - 1) * (p ^ (2 ^ m) + 1) *
        (3 + (u - 1) ^ 2 * (∏ i ∈ range m, (u ^ (2 ^ i) + p ^ (2 ^ i))) * (u ^ (2 ^ m) + p ^ (2 ^ m) - 1))) := by
          ring

/-- Exact Integer Full Final Exponent `(p^(6*2^m) - 1) / r` for ALL `u = 3*k + 1` in `ℤ`. -/
theorem universal_complete_bls_int_final_exp (k p : ℤ) (m : ℕ)
    (hp : p = 3 * k ^ 2 * ((3 * k + 1) ^ (2 ^ (m + 1)) - (3 * k + 1) ^ (2 ^ m) + 1) + (3 * k + 1)) :
    let u := 3 * k + 1
    let r := u ^ (2 ^ (m + 1)) - u ^ (2 ^ m) + 1
    p ^ (6 * 2 ^ m) - 1 =
      r * ((p ^ (3 * 2 ^ m) - 1) * (p ^ (2 ^ m) + 1) *
        (1 + 3 * k ^ 2 * (∏ i ∈ range m, (u ^ (2 ^ i) + p ^ (2 ^ i))) * (u ^ (2 ^ m) + p ^ (2 ^ m) - 1))) := by
  dsimp only
  have hp3 : 3 * p = ((3 * k + 1) - 1) ^ 2 * ((3 * k + 1) ^ (2 ^ (m + 1)) - (3 * k + 1) ^ (2 ^ m) + 1) + 3 * (3 * k + 1) := by
    rw [hp]; ring
  have hmain := (universal_complete_bls_final_exp_factorization (3 * k + 1) p m hp3).2
  have h3eq : 3 * (p ^ (6 * 2 ^ m) - 1) =
      3 * (((3 * k + 1) ^ (2 ^ (m + 1)) - (3 * k + 1) ^ (2 ^ m) + 1) *
        ((p ^ (3 * 2 ^ m) - 1) * (p ^ (2 ^ m) + 1) *
          (1 + 3 * k ^ 2 * (∏ i ∈ range m, ((3 * k + 1) ^ (2 ^ i) + p ^ (2 ^ i))) *
            ((3 * k + 1) ^ (2 ^ m) + p ^ (2 ^ m) - 1)))) := by
    rw [hmain]; ring
  exact Int.eq_of_mul_eq_mul_left (by decide : (3 : ℤ) ≠ 0) h3eq

end B50H_1

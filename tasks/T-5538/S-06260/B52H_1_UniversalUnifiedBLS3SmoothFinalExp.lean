import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B52H_1

open Finset

private theorem prod_pow2_mul_sub {R : Type*} [CommRing R] (u p : R) (m : ℕ) :
    (p - u) * (∏ i ∈ range m, (p ^ (2 ^ i) + u ^ (2 ^ i))) = p ^ (2 ^ m) - u ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ← mul_assoc, ih]
    have hp : p ^ (2 ^ (m + 1)) = (p ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
    have hu : u ^ (2 ^ (m + 1)) = (u ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
    rw [hp, hu]; ring

private theorem prod_pow3_mul_sub {R : Type*} [CommRing R] (U P : R) (b : ℕ) :
    (P - U) * (∏ j ∈ range b, (P ^ (2 * 3 ^ j) + P ^ (3 ^ j) * U ^ (3 ^ j) + U ^ (2 * 3 ^ j))) =
      P ^ (3 ^ b) - U ^ (3 ^ b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [prod_range_succ, ← mul_assoc, ih]
    have hp2 : P ^ (2 * 3 ^ b) = (P ^ (3 ^ b)) ^ 2 := by rw [← pow_mul, mul_comm 2]
    have hu2 : U ^ (2 * 3 ^ b) = (U ^ (3 ^ b)) ^ 2 := by rw [← pow_mul, mul_comm 2]
    have hp3 : P ^ (3 ^ (b + 1)) = (P ^ (3 ^ b)) ^ 3 := by rw [pow_succ, pow_mul]
    have hu3 : U ^ (3 ^ (b + 1)) = (U ^ (3 ^ b)) ^ 3 := by rw [pow_succ, pow_mul]
    rw [hp2, hu2, hp3, hu3]; ring

def tele3Smooth {R : Type*} [CommRing R] (u p : R) (m b : ℕ) : R :=
  (∏ i ∈ range m, (p ^ (2 ^ i) + u ^ (2 ^ i))) *
  (∏ j ∈ range b, ((p ^ (2 ^ m)) ^ (2 * 3 ^ j) + (p ^ (2 ^ m)) ^ (3 ^ j) * (u ^ (2 ^ m)) ^ (3 ^ j) + (u ^ (2 ^ m)) ^ (2 * 3 ^ j)))

private theorem tele3Smooth_mul_sub {R : Type*} [CommRing R] (u p : R) (m b : ℕ) :
    (p - u) * tele3Smooth u p m b = p ^ (2 ^ m * 3 ^ b) - u ^ (2 ^ m * 3 ^ b) := by
  unfold tele3Smooth
  rw [← mul_assoc, prod_pow2_mul_sub u p m, prod_pow3_mul_sub (u ^ (2 ^ m)) (p ^ (2 ^ m)) b]
  rw [← pow_mul, ← pow_mul]

/-- Grand Unified 3-Smooth `BLS-(6 * 2^m * 3^b)` (`BLS6, 12, 18, 24, 36, 48, 54, 72, ...`)
    Complete Easy+Hard Final-Exponentiation Factorization `(p^(6*2^m*3^b) - 1) / r` over ANY `CommRing R`. -/
theorem universal_unified_bls_3smooth_final_exp {R : Type*} [CommRing R]
    (u p : R) (m b : ℕ)
    (hp : 3 * p = (u - 1) ^ 2 * (u ^ (2 * (2 ^ m * 3 ^ b)) - u ^ (2 ^ m * 3 ^ b) + 1) + 3 * u) :
    let n := 2 ^ m * 3 ^ b
    let r := u ^ (2 * n) - u ^ n + 1
    let hard3 := 3 + (u - 1) ^ 2 * tele3Smooth u p m b * (p ^ n + u ^ n - 1)
    (p ^ (6 * n) - 1 = (p ^ (3 * n) - 1) * (p ^ n + 1) * (p ^ (2 * n) - p ^ n + 1)) ∧
    (3 * (p ^ (6 * n) - 1) = r * ((p ^ (3 * n) - 1) * (p ^ n + 1) * hard3)) := by
  dsimp only
  set n := 2 ^ m * 3 ^ b
  set r := u ^ (2 * n) - u ^ n + 1
  have hp2 : p ^ (2 * n) = (p ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2]
  have hu2 : u ^ (2 * n) = (u ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2]
  have hp3 : p ^ (3 * n) = (p ^ n) ^ 3 := by rw [← pow_mul, mul_comm 3]
  have hp6 : p ^ (6 * n) = (p ^ n) ^ 6 := by rw [← pow_mul, mul_comm 6]
  have heasy : p ^ (6 * n) - 1 = (p ^ (3 * n) - 1) * (p ^ n + 1) * (p ^ (2 * n) - p ^ n + 1) := by
    rw [hp6, hp3, hp2]; ring
  have hpu : 3 * (p - u) = (u - 1) ^ 2 * r := by
    calc 3 * (p - u) = 3 * p - 3 * u := by ring
      _ = ((u - 1) ^ 2 * r + 3 * u) - 3 * u := by rw [hp]
      _ = (u - 1) ^ 2 * r := by ring
  have hdiff : (p ^ (2 * n) - p ^ n + 1) - r = (p ^ n - u ^ n) * (p ^ n + u ^ n - 1) := by
    dsimp only [r]; rw [hp2, hu2]; ring
  have hhard : 3 * (p ^ (2 * n) - p ^ n + 1) =
      r * (3 + (u - 1) ^ 2 * tele3Smooth u p m b * (p ^ n + u ^ n - 1)) := by
    calc 3 * (p ^ (2 * n) - p ^ n + 1)
        = 3 * r + 3 * ((p ^ (2 * n) - p ^ n + 1) - r) := by ring
      _ = 3 * r + 3 * ((p ^ n - u ^ n) * (p ^ n + u ^ n - 1)) := by rw [hdiff]
      _ = 3 * r + (3 * (p - u)) * tele3Smooth u p m b * (p ^ n + u ^ n - 1) := by
            rw [← tele3Smooth_mul_sub u p m b]; ring
      _ = 3 * r + ((u - 1) ^ 2 * r) * tele3Smooth u p m b * (p ^ n + u ^ n - 1) := by rw [hpu]
      _ = r * (3 + (u - 1) ^ 2 * tele3Smooth u p m b * (p ^ n + u ^ n - 1)) := by ring
  refine ⟨heasy, ?_⟩
  calc 3 * (p ^ (6 * n) - 1)
      = (p ^ (3 * n) - 1) * (p ^ n + 1) * (3 * (p ^ (2 * n) - p ^ n + 1)) := by rw [heasy]; ring
    _ = (p ^ (3 * n) - 1) * (p ^ n + 1) *
          (r * (3 + (u - 1) ^ 2 * tele3Smooth u p m b * (p ^ n + u ^ n - 1))) := by rw [hhard]
    _ = r * ((p ^ (3 * n) - 1) * (p ^ n + 1) *
          (3 + (u - 1) ^ 2 * tele3Smooth u p m b * (p ^ n + u ^ n - 1))) := by ring

/-- Exact Integer Complete Final Exponent `(p^(6*2^m*3^b) - 1) / r` for ALL `u = 3*c + 1` in `ℤ`. -/
theorem universal_unified_bls_3smooth_int_final_exp (c p : ℤ) (m b : ℕ)
    (hp : p = 3 * c ^ 2 * ((3 * c + 1) ^ (2 * (2 ^ m * 3 ^ b)) - (3 * c + 1) ^ (2 ^ m * 3 ^ b) + 1) + (3 * c + 1)) :
    let u := 3 * c + 1
    let n := 2 ^ m * 3 ^ b
    let r := u ^ (2 * n) - u ^ n + 1
    p ^ (6 * n) - 1 =
      r * ((p ^ (3 * n) - 1) * (p ^ n + 1) *
        (1 + 3 * c ^ 2 * tele3Smooth u p m b * (p ^ n + u ^ n - 1))) := by
  dsimp only
  set u := 3 * c + 1
  set n := 2 ^ m * 3 ^ b
  have hp3 : 3 * p = (u - 1) ^ 2 * (u ^ (2 * n) - u ^ n + 1) + 3 * u := by
    dsimp only [u, n]; rw [hp]; ring
  have hmain := (universal_unified_bls_3smooth_final_exp u p m b hp3).2
  have h3eq : 3 * (p ^ (6 * n) - 1) =
      3 * ((u ^ (2 * n) - u ^ n + 1) * ((p ^ (3 * n) - 1) * (p ^ n + 1) *
        (1 + 3 * c ^ 2 * tele3Smooth u p m b * (p ^ n + u ^ n - 1)))) := by
    rw [hmain]; dsimp only [u]; ring
  exact Int.eq_of_mul_eq_mul_left (by decide : (3 : ℤ) ≠ 0) h3eq

end B52H_1

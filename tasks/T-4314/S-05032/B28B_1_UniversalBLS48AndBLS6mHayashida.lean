import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace B28B_1

open Finset

private lemma mul_fsum {R : Type*} [CommRing R] (b : R) (S : Finset ℕ) (f : ℕ → R) :
    b * ∑ i ∈ S, f i = ∑ i ∈ S, b * f i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, mul_add, ih, sum_insert ha]

private lemma geom_sub_pow {R : Type*} [CommRing R] (a b : R) (m : ℕ) :
    (a - b) * ∑ i ∈ range m, a ^ i * b ^ (m - 1 - i) = a ^ m - b ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add]
    have hlast : (a - b) * (a ^ k * b ^ (k - k)) = a ^ (k + 1) - a ^ k * b := by
      simp only [Nat.sub_self, pow_zero, mul_one, pow_succ]; ring
    have hshift : ∑ i ∈ range k, a ^ i * b ^ (k - i) =
        b * ∑ i ∈ range k, a ^ i * b ^ (k - 1 - i) := by
      rw [mul_fsum]
      refine sum_congr rfl fun i hi => ?_
      have hik : i < k := mem_range.mp hi
      have hsub : k - i = (k - 1 - i) + 1 := by omega
      rw [hsub, pow_succ]; ring
    calc (a - b) * ∑ i ∈ range k, a ^ i * b ^ (k - i) + (a - b) * (a ^ k * b ^ (k - k))
        = b * ((a - b) * ∑ i ∈ range k, a ^ i * b ^ (k - 1 - i)) + (a ^ (k + 1) - a ^ k * b) := by
            rw [hshift, hlast]; ring
      _ = b * (a ^ k - b ^ k) + (a ^ (k + 1) - a ^ k * b) := by rw [ih]
      _ = a ^ (k + 1) - b ^ (k + 1) := by rw [pow_succ]; ring

private lemma bls48_alg {R : Type*} [CommRing R] (u p : R) :
    (p - 3 * u) * (3 * u + p) * (9 * u ^ 2 + p ^ 2) * (81 * u ^ 4 + p ^ 4) *
      (6561 * u ^ 8 + p ^ 8 - 6561) + 43046721 * (u ^ 16 - u ^ 8 + 1) =
    p ^ 16 - 6561 * p ^ 8 + 43046721 := by ring

private lemma bls48_dist {R : Type*} [CommRing R] (r a x c : R) :
    r * (a * x + c) = (a * r) * x + c * r := by ring

/-- Universal `BLS48` Binary-Product Hayashida (2020) Final Exp & Unified `BLS-(6*m)` Hard-Part
    Final-Exponentiation Factorization Theorem (`∀ m : ℕ`) over ANY `CommRing R`. -/
theorem universal_bls48_and_bls6m_hayashida {R : Type*} [CommRing R] (u : R) (m : ℕ) :
    let r48 := u ^ 16 - u ^ 8 + 1
    let p48 := (u - 1) ^ 2 * r48 + 3 * u
    let rm := u ^ (2 * m) - u ^ m + 1
    let pm := (u - 1) ^ 2 * rm + 3 * u
    let Sm := ∑ i ∈ range m, pm ^ i * (3 * u) ^ (m - 1 - i)
    (r48 * ((u - 1) ^ 2 * (3 * u + p48) * (9 * u ^ 2 + p48 ^ 2) * (81 * u ^ 4 + p48 ^ 4) *
      (6561 * u ^ 8 + p48 ^ 8 - 6561) + 43046721) = p48 ^ 16 - 6561 * p48 ^ 8 + 43046721) ∧
    (rm * ((u - 1) ^ 2 * Sm * (pm ^ m + (3 * u) ^ m - 3 ^ m) + 3 ^ (2 * m)) =
      pm ^ (2 * m) - 3 ^ m * pm ^ m + 3 ^ (2 * m)) := by
  dsimp only
  constructor
  · set r48 := u ^ 16 - u ^ 8 + 1
    set p48 := (u - 1) ^ 2 * r48 + 3 * u
    have hp : (u - 1) ^ 2 * r48 = p48 - 3 * u := by dsimp only [p48]; ring
    have hmul : r48 * ((u - 1) ^ 2 * (3 * u + p48) * (9 * u ^ 2 + p48 ^ 2) * (81 * u ^ 4 + p48 ^ 4) *
          (6561 * u ^ 8 + p48 ^ 8 - 6561) + 43046721) =
        ((u - 1) ^ 2 * r48) * ((3 * u + p48) * (9 * u ^ 2 + p48 ^ 2) * (81 * u ^ 4 + p48 ^ 4) *
          (6561 * u ^ 8 + p48 ^ 8 - 6561)) + 43046721 * r48 := by
      have hreassoc : (u - 1) ^ 2 * (3 * u + p48) * (9 * u ^ 2 + p48 ^ 2) * (81 * u ^ 4 + p48 ^ 4) *
            (6561 * u ^ 8 + p48 ^ 8 - 6561) =
          (u - 1) ^ 2 * ((3 * u + p48) * (9 * u ^ 2 + p48 ^ 2) * (81 * u ^ 4 + p48 ^ 4) *
            (6561 * u ^ 8 + p48 ^ 8 - 6561)) := by simp only [mul_assoc]
      rw [hreassoc]
      exact bls48_dist r48 ((u - 1) ^ 2) _ 43046721
    rw [hmul, hp]
    simpa only [mul_assoc] using bls48_alg u p48
  · set rm := u ^ (2 * m) - u ^ m + 1
    set pm := (u - 1) ^ 2 * rm + 3 * u
    set Sm := ∑ i ∈ range m, pm ^ i * (3 * u) ^ (m - 1 - i)
    have hsub : (u - 1) ^ 2 * rm = pm - 3 * u := by dsimp only [pm]; ring
    have hg : (pm - 3 * u) * Sm = pm ^ m - (3 * u) ^ m := geom_sub_pow pm (3 * u) m
    have h2m_p : pm ^ (2 * m) = (pm ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    have h2m_u : u ^ (2 * m) = (u ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    have h2m_3 : (3 : R) ^ (2 * m) = ((3 : R) ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    have h3u : (3 * u) ^ m = 3 ^ m * u ^ m := mul_pow 3 u m
    calc rm * ((u - 1) ^ 2 * Sm * (pm ^ m + (3 * u) ^ m - 3 ^ m) + 3 ^ (2 * m))
        = ((u - 1) ^ 2 * rm) * Sm * (pm ^ m + (3 * u) ^ m - 3 ^ m) + 3 ^ (2 * m) * rm := by ring
      _ = ((pm - 3 * u) * Sm) * (pm ^ m + (3 * u) ^ m - 3 ^ m) + 3 ^ (2 * m) * rm := by rw [hsub]
      _ = (pm ^ m - (3 * u) ^ m) * (pm ^ m + (3 * u) ^ m - 3 ^ m) + 3 ^ (2 * m) * rm := by rw [hg]
      _ = (pm ^ m) ^ 2 - 3 ^ m * pm ^ m + ((3 : R) ^ m) ^ 2 := by
            dsimp only [rm]; rw [h2m_u, h2m_3, h3u]; ring
      _ = pm ^ (2 * m) - 3 ^ m * pm ^ m + 3 ^ (2 * m) := by rw [← h2m_p, ← h2m_3]

end B28B_1

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B53H_2

open Finset

def threePOddBLS {R : Type*} [CommRing R] (u : R) (n : ℕ) : R :=
  (u - 1) ^ 2 * (u ^ (2 * n) + u ^ n + 1) + 3 * u

def altGeomSumOdd {R : Type*} [CommRing R] (u : R) (m : ℕ) : R :=
  ∑ j ∈ range (2 * m + 1), (-1 : R) ^ j * u ^ j

def betaOddBLS {R : Type*} [CommRing R] (u : R) (m : ℕ) : R :=
  -(((u - 1) ^ 2 * u ^ (2 * m + 1) - (u - 1)) * altGeomSumOdd u m + (u + 1))

def qOddBLS {R : Type*} [CommRing R] (u : R) (m : ℕ) : R :=
  1 - (u - 1) * altGeomSumOdd u m + (u - 1) ^ 2 * (altGeomSumOdd u m) ^ 2

private theorem altGeomSumOdd_mul {R : Type*} [CommRing R] (u : R) (m : ℕ) :
    (u + 1) * altGeomSumOdd u m = u ^ (2 * m + 1) + 1 := by
  unfold altGeomSumOdd
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
    rw [h2, sum_range_succ, sum_range_succ, mul_add, mul_add, ih]
    have hodd : (-1 : R) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have hev : (-1 : R) ^ (2 * m + 2) = 1 := by
      rw [pow_succ, hodd]; ring
    rw [hodd, hev, pow_succ, pow_succ]; ring

/-- Universal Odd `BLS-(3*n)` (`∀ n : ℕ`: `BLS3, BLS9, BLS15, BLS21, BLS27, BLS81, ...`)
    Eisenstein-Norm Base-Field CM Cube Root & Division-Free Closed-Form `BLS-(6*m + 3)` Polynomial `β_odd`. -/
theorem universal_odd_bls_cm_base_field_cube_root :
    (∀ {R : Type*} [CommRing R] (u : R) (n : ℕ),
      let A := (u - 1) * u ^ n - 1
      A ^ 2 + (u + 1) * A + (u + 1) ^ 2 = threePOddBLS u n) ∧
    (∀ {F : Type*} [Field F] (u : F) (n : ℕ),
      threePOddBLS u n = 0 → u + 1 ≠ 0 →
      let β := ((u - 1) * u ^ n - 1) / (u + 1)
      β ^ 2 + β + 1 = 0 ∧ β ^ 3 = 1) ∧
    (∀ {R : Type*} [CommRing R] (u : R) (m : ℕ),
      betaOddBLS u m ^ 2 + betaOddBLS u m + 1 = qOddBLS u m * threePOddBLS u (2 * m + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ u n
    unfold threePOddBLS
    have hu2 : u ^ (2 * n) = (u ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2]
    rw [hu2]; ring
  · intro F _ u n hp0 hu1
    dsimp only
    have hnorm : ((u - 1) * u ^ n - 1) ^ 2 + (u + 1) * ((u - 1) * u ^ n - 1) + (u + 1) ^ 2 = 0 := by
      rw [← hp0]; unfold threePOddBLS
      have hu2 : u ^ (2 * n) = (u ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2]
      rw [hu2]; ring
    have hq : (((u - 1) * u ^ n - 1) / (u + 1)) ^ 2 + (((u - 1) * u ^ n - 1) / (u + 1)) + 1 = 0 := by
      rw [show (((u - 1) * u ^ n - 1) / (u + 1)) ^ 2 + (((u - 1) * u ^ n - 1) / (u + 1)) + 1 =
            (((u - 1) * u ^ n - 1) ^ 2 + (u + 1) * ((u - 1) * u ^ n - 1) + (u + 1) ^ 2) / (u + 1) ^ 2 by
            field_simp [hu1], hnorm, zero_div]
    refine ⟨hq, ?_⟩
    set β := ((u - 1) * u ^ n - 1) / (u + 1)
    calc β ^ 3 = (β - 1) * (β ^ 2 + β + 1) + 1 := by ring
      _ = (β - 1) * 0 + 1 := by rw [hq]
      _ = 1 := by ring
  · intro R _ u m
    unfold betaOddBLS qOddBLS threePOddBLS
    have hS : u ^ (2 * m + 1) = (u + 1) * altGeomSumOdd u m - 1 := by
      have h := altGeomSumOdd_mul u m
      calc u ^ (2 * m + 1) = (u ^ (2 * m + 1) + 1) - 1 := by ring
        _ = (u + 1) * altGeomSumOdd u m - 1 := by rw [← h]
    have h2n : u ^ (2 * (2 * m + 1)) = (u ^ (2 * m + 1)) ^ 2 := by rw [← pow_mul, mul_comm 2]
    rw [h2n, hS]; ring

end B53H_2

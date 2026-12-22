import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B52H_2

open Finset

def threePBLS {R : Type*} [CommRing R] (u : R) (n : ℕ) : R :=
  (u - 1) ^ 2 * (u ^ (2 * n) - u ^ n + 1) + 3 * u

def altGeomSum {R : Type*} [CommRing R] (u : R) (m : ℕ) : R :=
  ∑ j ∈ range (2 * m), (-1 : R) ^ j * u ^ j

def betaBLS12m {R : Type*} [CommRing R] (u : R) (m : ℕ) : R :=
  ((u - 1) ^ 2 * u ^ (2 * m) + (u - 1)) * altGeomSum u m - (u + 1)

def qBLS12m {R : Type*} [CommRing R] (u : R) (m : ℕ) : R :=
  1 - (u - 1) * altGeomSum u m + (u - 1) ^ 2 * (altGeomSum u m) ^ 2

private theorem altGeomSum_mul {R : Type*} [CommRing R] (u : R) (m : ℕ) :
    (u + 1) * altGeomSum u m = 1 - u ^ (2 * m) := by
  unfold altGeomSum
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, sum_range_succ, sum_range_succ, mul_add, mul_add, ih]
    have hev : (-1 : R) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    have hodd : (-1 : R) ^ (2 * m + 1) = -1 := by rw [pow_succ, hev]; ring
    rw [hev, hodd, pow_succ, pow_succ]; ring

/-- Universal `BLS-(6*n)` (`∀ n : ℕ`) Eisenstein-Norm Base-Field CM Cube Root &
    Division-Free Closed-Form `BLS-(12*m)` (`∀ m : ℕ`) Cube-Root Polynomial `β_m(u)`. -/
theorem universal_bls_cm_base_field_cube_root :
    (∀ {R : Type*} [CommRing R] (u : R) (n : ℕ),
      let A := (u - 1) * u ^ n + 1
      A ^ 2 - (u + 1) * A + (u + 1) ^ 2 = threePBLS u n) ∧
    (∀ {F : Type*} [Field F] (u : F) (n : ℕ),
      threePBLS u n = 0 → u + 1 ≠ 0 →
      let β := -((u - 1) * u ^ n + 1) / (u + 1)
      β ^ 2 + β + 1 = 0 ∧ β ^ 3 = 1) ∧
    (∀ {R : Type*} [CommRing R] (u : R) (m : ℕ),
      betaBLS12m u m ^ 2 + betaBLS12m u m + 1 = qBLS12m u m * threePBLS u (2 * m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ u n
    unfold threePBLS
    have hu2 : u ^ (2 * n) = (u ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2]
    rw [hu2]; ring
  · intro F _ u n hp0 hu1
    dsimp only
    have hnorm : ((u - 1) * u ^ n + 1) ^ 2 - (u + 1) * ((u - 1) * u ^ n + 1) + (u + 1) ^ 2 = 0 := by
      rw [← hp0]; unfold threePBLS
      have hu2 : u ^ (2 * n) = (u ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2]
      rw [hu2]; ring
    have hq : (-((u - 1) * u ^ n + 1) / (u + 1)) ^ 2 + (-((u - 1) * u ^ n + 1) / (u + 1)) + 1 = 0 := by
      rw [show (-((u - 1) * u ^ n + 1) / (u + 1)) ^ 2 + (-((u - 1) * u ^ n + 1) / (u + 1)) + 1 =
            (((u - 1) * u ^ n + 1) ^ 2 - (u + 1) * ((u - 1) * u ^ n + 1) + (u + 1) ^ 2) / (u + 1) ^ 2 by
            field_simp [hu1]; ring, hnorm, zero_div]
    refine ⟨hq, ?_⟩
    set β := -((u - 1) * u ^ n + 1) / (u + 1)
    calc β ^ 3 = (β - 1) * (β ^ 2 + β + 1) + 1 := by ring
      _ = (β - 1) * 0 + 1 := by rw [hq]
      _ = 1 := by ring
  · intro R _ u m
    unfold betaBLS12m qBLS12m threePBLS
    have hS : u ^ (2 * m) = 1 - (u + 1) * altGeomSum u m := by
      have h := altGeomSum_mul u m
      calc u ^ (2 * m) = 1 - (1 - u ^ (2 * m)) := by ring
        _ = 1 - (u + 1) * altGeomSum u m := by rw [← h]
    have h4m : u ^ (2 * (2 * m)) = (u ^ (2 * m)) ^ 2 := by rw [← pow_mul, mul_comm 2]
    rw [h4m, hS]; ring

end B52H_2

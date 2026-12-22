import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace B41H_2

open Finset

def ateExp (T p : ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ range k, T ^ (k - 1 - i) * p ^ i

private theorem sub_dvd_pow_sub_pow_z (a b : ℤ) (n : ℕ) :
    (a - b) ∣ (a ^ n - b ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + b ^ n * (a - b) := by
      rw [pow_succ, pow_succ]; ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_mul_left (a - b) (b ^ n))

private theorem ateExp_succ (T p : ℤ) (k : ℕ) :
    ateExp T p (k + 1) = T * ateExp T p k + p ^ k := by
  unfold ateExp
  rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hik : i < k := mem_range.mp hi
  have hexp : k - i = (k - 1 - i) + 1 := by omega
  rw [hexp, pow_succ]; ring

private theorem ateExp_telescope (T p : ℤ) (k : ℕ) :
    (p - T) * ateExp T p k = p ^ k - T ^ k := by
  induction k with
  | zero => unfold ateExp; simp
  | succ k ih =>
    rw [ateExp_succ]
    calc (p - T) * (T * ateExp T p k + p ^ k)
        = T * ((p - T) * ateExp T p k) + (p - T) * p ^ k := by ring
      _ = T * (p ^ k - T ^ k) + (p - T) * p ^ k := by rw [ih]
      _ = p ^ (k + 1) - T ^ (k + 1) := by rw [pow_succ, pow_succ]; ring

private theorem ateExp_mod (r T p : ℤ) (h : r ∣ (p - T)) (k : ℕ) :
    k ≥ 1 → r ∣ (ateExp T p k - (k : ℤ) * T ^ (k - 1)) := by
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _
    by_cases hk0 : k = 0
    · subst hk0; unfold ateExp; simp
    · have hk1 : k ≥ 1 := by omega
      have ih' := ih hk1
      rw [ateExp_succ, Nat.add_sub_cancel]
      have hpk : r ∣ (p ^ k - T ^ k) := dvd_trans h (sub_dvd_pow_sub_pow_z p T k)
      have hsplit : T * ateExp T p k + p ^ k - ((k + 1 : ℕ) : ℤ) * T ^ k =
          T * (ateExp T p k - (k : ℤ) * T ^ (k - 1)) + (p ^ k - T ^ k) := by
        have htk : T * T ^ (k - 1) = T ^ k := by
          have : k = (k - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ]
          ring
        push_cast
        calc T * ateExp T p k + p ^ k - ((k : ℤ) + 1) * T ^ k
            = T * ateExp T p k - (k : ℤ) * (T * T ^ (k - 1)) + (p ^ k - T ^ k) := by rw [htk]; ring
          _ = T * (ateExp T p k - (k : ℤ) * T ^ (k - 1)) + (p ^ k - T ^ k) := by ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_right ih' T) hpk

/-- Universal `j = 0` Tate-to-Ate Pairing Power Relation (`e_Ate^c = e_Tate^(k*T^(k-1))`) &
    Exact `BLS`/`BN` Non-Degeneracy Coprimality Criterion over ANY `CommGroup GT`. -/
theorem universal_j0_tate_to_ate_power_relation
    {GT : Type*} [CommGroup GT] (r T p : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    ((p - T) * ateExp T p k = p ^ k - T ^ k) ∧
    (r ∣ (p - T) →
      r ∣ (ateExp T p k - (k : ℤ) * T ^ (k - 1)) ∧
      (∀ g : GT, g ^ r = 1 → g ^ (ateExp T p k) = g ^ ((k : ℤ) * T ^ (k - 1)))) ∧
    (r ∣ (p - T) → r ∣ (T ^ k - 1) →
      r ∣ (T * ateExp T p k - (k : ℤ)) ∧
      (IsCoprime (k : ℤ) r → IsCoprime (ateExp T p k) r)) := by
  refine ⟨ateExp_telescope T p k, ?_, ?_⟩
  · intro hpt
    have hmod := ateExp_mod r T p hpt k hk
    refine ⟨hmod, fun g hgr => ?_⟩
    rcases hmod with ⟨q, hq⟩
    have heq : ateExp T p k = (k : ℤ) * T ^ (k - 1) + r * q := by linarith
    rw [heq, zpow_add, zpow_mul g r q, hgr, one_zpow, mul_one]
  · intro hpt htk
    have hmod := ateExp_mod r T p hpt k hk
    have hTmul : r ∣ (T * ateExp T p k - (k : ℤ)) := by
      have htk1 : T * T ^ (k - 1) = T ^ k := by
        have : k = (k - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ]
        ring
      have hsplit : T * ateExp T p k - (k : ℤ) =
          T * (ateExp T p k - (k : ℤ) * T ^ (k - 1)) + (k : ℤ) * (T ^ k - 1) := by
        calc T * ateExp T p k - (k : ℤ)
            = T * ateExp T p k - (k : ℤ) * (T * T ^ (k - 1)) + (k : ℤ) * (T ^ k - 1) := by
              rw [htk1]; ring
          _ = T * (ateExp T p k - (k : ℤ) * T ^ (k - 1)) + (k : ℤ) * (T ^ k - 1) := by ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_right hmod T) (dvd_mul_of_dvd_right htk _)
    refine ⟨hTmul, fun hcop => ?_⟩
    rcases hTmul with ⟨q, hq⟩
    rcases hcop with ⟨a, b, hab⟩
    refine ⟨a * T, b - a * q, ?_⟩
    linear_combination hab + a * hq

end B41H_2

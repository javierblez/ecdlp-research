import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

namespace B46H_1

open Finset

private theorem prod_zpow_eq_zpow_sum {GT : Type*} [CommGroup GT]
    (d : ℕ) (g : GT) (f : ℕ → ℤ) :
    ∏ i ∈ range d, g ^ (f i) = g ^ (∑ i ∈ range d, f i) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, sum_range_succ, ih, zpow_add]

/-- Vercauteren (IEEE TIT 2010) Universal Optimal Ate Pairing Short-Vector Product-to-Tate Power Law,
    Order-`r` Reduction & Non-Degeneracy Criterion over ANY `CommGroup GT`. -/
theorem vercauteren_optimal_ate_short_vector_power_law
    {GT : Type*} [CommGroup GT] (d : ℕ) (p : ℤ) (c : ℕ → ℤ) (g : GT) :
    let m : ℤ := ∑ i ∈ range d, c i * p ^ i
    let eOpt : GT := ∏ i ∈ range d, (g ^ (p ^ i)) ^ (c i)
    (eOpt = g ^ m) ∧
    (∀ (r q rem : ℤ), g ^ r = 1 → m = q * r + rem → eOpt = g ^ rem) ∧
    (∀ (r : ℤ), g ^ r = 1 → g ≠ 1 → IsCoprime r m → eOpt ≠ 1) := by
  dsimp only
  have hpow : ∏ i ∈ range d, (g ^ (p ^ i)) ^ (c i) = g ^ (∑ i ∈ range d, c i * p ^ i) := by
    have hrew : ∏ i ∈ range d, (g ^ (p ^ i)) ^ (c i) = ∏ i ∈ range d, g ^ (c i * p ^ i) := by
      refine prod_congr rfl fun i _ => ?_
      rw [← zpow_mul, mul_comm]
    rw [hrew, prod_zpow_eq_zpow_sum]
  refine ⟨hpow, ?_, ?_⟩
  · intro r q rem hgr hm
    rw [hpow, hm, zpow_add, mul_comm q r, zpow_mul, hgr, one_zpow, one_mul]
  · intro r hgr hne1 hcop he1
    rw [hpow] at he1
    rcases hcop with ⟨u, v, huv⟩
    apply hne1
    calc g = g ^ (1 : ℤ) := (zpow_one g).symm
      _ = g ^ (u * r + v * (∑ i ∈ range d, c i * p ^ i)) := by rw [huv]
      _ = (g ^ r) ^ u * (g ^ (∑ i ∈ range d, c i * p ^ i)) ^ v := by
          rw [zpow_add, mul_comm u r, mul_comm v _, zpow_mul, zpow_mul]
      _ = 1 ^ u * 1 ^ v := by rw [hgr, he1]
      _ = 1 := by simp

end B46H_1

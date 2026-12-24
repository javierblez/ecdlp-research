import Mathlib

namespace FiniteFieldInverseSum

/-- Sum of the nonzero elements of `ZMod p` over the unit group is zero for odd primes. -/
theorem sum_units_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ u : (ZMod p)ˣ, (u : ZMod p)) = 0 := by
  have h := FiniteField.sum_pow_units (K := ZMod p) 1
  simp only [pow_one, ZMod.card p] at h
  have hndvd : ¬ (p - 1) ∣ 1 := by
    intro hd
    have hle : p - 1 ≤ 1 := Nat.le_of_dvd (by norm_num) hd
    have hpge : 3 ≤ p := by
      have hp := (Fact.out : p.Prime)
      have h2le : 2 ≤ p := hp.two_le
      omega
    omega
  rw [ite_eq_right hndvd] at h
  exact h

/-- Sum of the additive inverses of all units is zero for odd primes. -/
theorem sum_inv_units_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ u : (ZMod p)ˣ, ((u : ZMod p)⁻¹)) = 0 := by
  have hbij : Function.Bijective (fun u : (ZMod p)ˣ => u⁻¹) :=
    Function.Involutive.bijective inv_involutive
  have hsum : (∑ u : (ZMod p)ˣ, ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) =
      ∑ u : (ZMod p)ˣ, (u : ZMod p) :=
    Fintype.sum_bijective (fun u : (ZMod p)ˣ => u⁻¹) hbij
      (fun u => ((u⁻¹ : (ZMod p)ˣ) : ZMod p))
      (fun u => (u : ZMod p)) (fun _ => rfl)
  have hrewrite : (∑ u : (ZMod p)ˣ, ((u : ZMod p)⁻¹)) =
      ∑ u : (ZMod p)ˣ, ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := by
    apply Finset.sum_congr rfl
    intro u _
    exact (Units.val_inv_eq_inv_val u).symm
  rw [hrewrite, hsum, sum_units_eq_zero hp2]

/-- Sum of all elements of `ZMod p` is zero for odd primes. -/
theorem sum_all_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ x : ZMod p, x) = 0 := by
  have h := FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) 1 (by
    rw [ZMod.card p]
    have hpge : 3 ≤ p := by
      have hp := (Fact.out : p.Prime)
      have h2le : 2 ≤ p := hp.two_le
      omega
    omega)
  simpa [ZMod.card p] using h

/-- The sum of all nonzero field elements equals the sum of their inverses. -/
theorem sum_nonzero_eq_sum_inv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ x : ZMod p, x) = (∑ u : (ZMod p)ˣ, ((u : ZMod p)⁻¹)) := by
  rw [sum_all_eq_zero hp2, sum_inv_units_eq_zero hp2]

end FiniteFieldInverseSum

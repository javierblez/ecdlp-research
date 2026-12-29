import Mathlib

namespace ECDLP.T10151

/-- If `G` is a finite additive group of prime order `r` and `H` is a finite
additive group whose order is coprime to `r`, then every additive homomorphism
`f : G →+ H` is identically zero. -/
theorem hom_zero_of_coprime_orders
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H]
    (r : ℕ) (_hr : r.Prime) (hG : Nat.card G = r)
    (hcop : Nat.Coprime r (Nat.card H))
    (f : G →+ H) :
    f = 0 := by
  ext x
  have hxG : addOrderOf x ∣ r := by
    rw [← hG]
    exact addOrderOf_dvd_natCard x
  have hxH : addOrderOf (f x) ∣ Nat.card H :=
    addOrderOf_dvd_natCard (f x)
  have hfx_dvd_x : addOrderOf (f x) ∣ addOrderOf x :=
    addOrderOf_map_dvd f x
  have hfx_dvd_r : addOrderOf (f x) ∣ r := dvd_trans hfx_dvd_x hxG
  have hfx_dvd_gcd : addOrderOf (f x) ∣ Nat.gcd r (Nat.card H) :=
    Nat.dvd_gcd hfx_dvd_r hxH
  have hgcd : Nat.gcd r (Nat.card H) = 1 := hcop.gcd_eq_one
  have horder_one : addOrderOf (f x) = 1 :=
    Nat.dvd_one.mp (hgcd ▸ hfx_dvd_gcd)
  exact AddMonoid.addOrderOf_eq_one_iff.mp horder_one

/-- Pointwise form of the coprime-order homomorphism vanishing theorem. -/
theorem hom_apply_eq_zero_of_coprime_orders
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H]
    (r : ℕ) (hr : r.Prime) (hG : Nat.card G = r)
    (hcop : Nat.Coprime r (Nat.card H))
    (f : G →+ H) (x : G) :
    f x = 0 := by
  have hzero := hom_zero_of_coprime_orders r hr hG hcop f
  simpa using congrArg (fun g : G →+ H => g x) hzero

end ECDLP.T10151

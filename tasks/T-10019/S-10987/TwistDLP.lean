import Mathlib

namespace TwistDLP

variable {G H : Type*} [Group G] [Group H] {f : G →* H}

/-- Key arithmetic fact: if the order of every element of G divides r, and
the order of every element of H divides N, and gcd(r, N) = 1, then
every group homomorphism G ->* H sends every element to the identity. -/
theorem hom_trivial_of_coprime
    {r N : Nat} (hCop : Nat.Coprime r N)
    (hx : ∀ x : G, orderOf x ∣ r)
    (hy : ∀ y : H, orderOf y ∣ N) :
    ∀ x : G, f x = 1 := by
  intro x
  by_contra h
  have h1 : orderOf (f x) ∣ r := (orderOf_map_dvd f x).trans (hx x)
  have h2 : orderOf (f x) ∣ N := hy (f x)
  have hgcd : orderOf (f x) ∣ Nat.gcd r N := Nat.dvd_gcd h1 h2
  have hgcd1 : Nat.gcd r N = 1 := Nat.Coprime.gcd_eq_one hCop
  rw [hgcd1] at hgcd
  have hord : orderOf (f x) = 1 := Nat.dvd_one.mp hgcd
  exact h (orderOf_eq_one_iff.mp hord)

end TwistDLP

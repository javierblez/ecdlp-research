import Mathlib

open scoped Classical

namespace PrimeOrderGroups

/-- A subgroup of a finite group of prime order is trivial or the whole group. -/
theorem subgroup_eq_bot_or_top_of_prime_card
    {G : Type*} [Group G] [Fintype G] {p : ℕ} [hp : Fact (Nat.Prime p)]
    (hcard : Fintype.card G = p) (H : Subgroup G) :
    H = ⊥ ∨ H = ⊤ := by
  have hdvd : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at hdvd
  rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | hp'
  · left
    exact H.eq_bot_of_card_eq (by simpa [Nat.card_eq_fintype_card] using h1)
  · right
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hp', hcard]

/-- Every non-identity element of a finite group of prime order generates the
whole group. -/
theorem zpowers_eq_top_of_ne_one
    {G : Type*} [Group G] [Fintype G] {p : ℕ} [hp : Fact (Nat.Prime p)]
    (hcard : Fintype.card G = p) {x : G} (hx : x ≠ 1) :
    Subgroup.zpowers x = ⊤ := by
  have hsub := subgroup_eq_bot_or_top_of_prime_card (G := G) (p := p) hcard
    (Subgroup.zpowers x)
  rcases hsub with hbot | htop
  · exfalso
    have hmem : x ∈ Subgroup.zpowers x := Subgroup.mem_zpowers x
    rw [hbot] at hmem
    exact hx (Subgroup.mem_bot.mp hmem)
  · exact htop

/-- A finite group of prime order is cyclic. -/
theorem isCyclic_of_prime_card'
    {G : Type*} [Group G] [Fintype G] {p : ℕ} [hp : Fact (Nat.Prime p)]
    (hcard : Fintype.card G = p) : IsCyclic G := by
  have hnat : Nat.card G = p := by
    rw [Nat.card_eq_fintype_card, hcard]
  exact isCyclic_of_prime_card hnat

end PrimeOrderGroups

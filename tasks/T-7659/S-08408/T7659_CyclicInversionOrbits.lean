import Mathlib

open scoped BigOperators

/-!
# Cyclic Group Inversion Orbit Count and Square Roots of Unity

This standalone Lean 4 + Mathlib formalization proves:
1. The general Burnside orbit-count formula for any involution `σ : Equiv.Perm X` (`σ ^ 2 = 1`)
   on a finite type `X`, including the identity case `σ = 1`:
     `2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) X) = Nat.card X + Nat.card {x : X // σ x = x}`.
2. For group inversion `invPerm G := Equiv.inv G` (`x ↦ x⁻¹`) on any finite commutative group `G`:
   `invPerm G` is an involution, its fixed points satisfy `x * x = 1`, and
     `2 * #orbits = |G| + #{x : G | x * x = 1}`.
3. For any finite cyclic commutative group `G` (`[IsCyclic G]`):
   using Mathlib's `IsCyclic.card_powMonoidHom_ker`,
     `#{x : G | x * x = 1} = Nat.gcd |G| 2`,
   yielding `2 * #orbits = |G| + Nat.gcd |G| 2` together with the explicit odd-order
   `(|G| + 1) / 2` and even-order `|G| / 2 + 1` corollaries.

Pure finite-group algebra; no named-curve parameters and no security or attack claim.
-/

namespace CyclicInversionOrbits

section InvolutionBurnside

/-- General Burnside orbit-count identity for an arbitrary involution `σ : Equiv.Perm X`
(`σ ^ 2 = 1`) on a finite type `X`, including the identity case `σ = 1`:
`2 * #orbits(⟨σ⟩, X) = |X| + |Fix(σ)|`. -/
theorem two_mul_card_orbits_involution {X : Type*} [Fintype X]
    (σ : Equiv.Perm X) (hσ : σ ^ 2 = 1) :
    2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) X) =
      Nat.card X + Nat.card {x : X // σ x = x} := by
  classical
  let H := Subgroup.zpowers σ
  have : Fintype (MulAction.orbitRel.Quotient H X) := Fintype.ofFinite _
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  by_cases h1 : σ = 1
  · subst h1
    have hcardH : Fintype.card H = 1 := by
      have hz : Fintype.card H = orderOf (1 : Equiv.Perm X) := Fintype.card_zpowers
      rw [hz, orderOf_one]
    have huniq : Unique H := Fintype.card_eq_one_iff_nonempty_unique.mp hcardH |>.some
    have hsum : (∑ g : H, Fintype.card (MulAction.fixedBy X g)) = Fintype.card X := by
      rw [Fintype.sum_unique]
      have hdefault : (default : H) = 1 := Subsingleton.elim _ _
      rw [hdefault]
      refine Fintype.card_congr
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, by simp⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
    have horb : Fintype.card (MulAction.orbitRel.Quotient H X) = Fintype.card X := by
      rw [hsum, hcardH, mul_one] at hburn
      exact hburn.symm
    have hfix : Fintype.card {x : X // (1 : Equiv.Perm X) x = x} = Fintype.card X := by
      refine Fintype.card_congr
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, rfl⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
    rw [horb, hfix]
    omega
  · have hord_dvd : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one hσ
    have hord_ne1 : orderOf σ ≠ 1 := by
      intro ho
      exact h1 (orderOf_eq_one_iff.mp ho)
    have hord_pos : 0 < orderOf σ := Nat.pos_of_dvd_of_pos hord_dvd (by decide)
    have hord_le : orderOf σ ≤ 2 := Nat.le_of_dvd (by decide) hord_dvd
    have hord : orderOf σ = 2 := by omega
    have hcardH : Fintype.card H = 2 := by
      have hz : Fintype.card H = orderOf σ := Fintype.card_zpowers
      rw [hz, hord]
    let e1 : H := 1
    let eσ : H := ⟨σ, Subgroup.mem_zpowers σ⟩
    have hne : e1 ≠ eσ := by
      intro heq
      apply h1
      have : (1 : Equiv.Perm X) = σ := congrArg Subtype.val heq
      exact this.symm
    have huniv : (Finset.univ : Finset H) = {e1, eσ} := by
      have hcard_pair : ({e1, eσ} : Finset H).card = 2 := Finset.card_pair hne
      have hsub : ({e1, eσ} : Finset H) ⊆ Finset.univ := Finset.subset_univ _
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_univ, hcardH, hcard_pair])).symm
    have hsum :
        (∑ g : H, Fintype.card (MulAction.fixedBy X g)) =
          Fintype.card (MulAction.fixedBy X e1) + Fintype.card (MulAction.fixedBy X eσ) := by
      rw [huniv, Finset.sum_pair hne]
    have hfix1 : Fintype.card (MulAction.fixedBy X e1) = Fintype.card X := by
      refine Fintype.card_congr
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, by simp [e1]⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
    have hfixσ : Fintype.card (MulAction.fixedBy X eσ) = Fintype.card {x : X // σ x = x} := by
      refine Fintype.card_congr
        { toFun := fun x => ⟨x.1, x.2⟩
          invFun := fun x => ⟨x.1, x.2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
    rw [hsum, hfix1, hfixσ, hcardH] at hburn
    change Fintype.card X + Fintype.card {x : X // σ x = x} =
        Fintype.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) X) * 2 at hburn
    omega

end InvolutionBurnside

section GroupInversion

/-- Group inversion `x ↦ x⁻¹` packaged as a permutation of `G`. -/
def invPerm (G : Type*) [Group G] : Equiv.Perm G :=
  Equiv.inv G

@[simp] lemma invPerm_apply {G : Type*} [Group G] (x : G) :
    invPerm G x = x⁻¹ := rfl

/-- Inversion on any group is an involution: `(invPerm G) ^ 2 = 1`. -/
theorem invPerm_sq {G : Type*} [Group G] :
    (invPerm G) ^ 2 = 1 := by
  ext x
  simp [sq, invPerm]

/-- Fixed points of inversion are precisely square roots of unity: `x⁻¹ = x ↔ x * x = 1`. -/
theorem invPerm_fixed_iff {G : Type*} [Group G] (x : G) :
    invPerm G x = x ↔ x * x = 1 := by
  simp only [invPerm_apply]
  constructor
  · intro h
    calc x * x = x * x⁻¹ := by rw [h]
      _ = 1 := mul_inv_cancel x
  · intro h
    exact inv_eq_of_mul_eq_one_right h

/-- Equivalence between the fixed-point subtype of inversion and `{x : G // x * x = 1}`. -/
def invFixedEquivSqEqOne (G : Type*) [Group G] :
    {x : G // invPerm G x = x} ≃ {x : G // x * x = 1} where
  toFun x := ⟨x.1, (invPerm_fixed_iff x.1).mp x.2⟩
  invFun x := ⟨x.1, (invPerm_fixed_iff x.1).mpr x.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Burnside orbit-count identity for inversion on any finite commutative group `G`:
`2 * #orbits = |G| + #{x : G | x * x = 1}`. -/
theorem two_mul_card_inv_orbits_commGroup (G : Type*) [CommGroup G] [Fintype G] :
    2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (invPerm G)) G) =
      Nat.card G + Nat.card {x : G // x * x = 1} := by
  have h := two_mul_card_orbits_involution (invPerm G) (invPerm_sq (G := G))
  rw [Nat.card_congr (invFixedEquivSqEqOne G)] at h
  exact h

end GroupInversion

section CyclicInversion

/-- Equivalence between `{x : G // x * x = 1}` and `(powMonoidHom 2).ker` in a commutative group. -/
def sqEqOneEquivPowKer (G : Type*) [CommGroup G] :
    {x : G // x * x = 1} ≃ (powMonoidHom (α := G) 2).ker where
  toFun x := ⟨x.1, by simp [powMonoidHom, sq, x.2]⟩
  invFun x := ⟨x.1, by simpa [powMonoidHom, sq] using x.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- In any finite cyclic commutative group `G`, the number of square roots of unity
`#{x : G | x * x = 1}` equals `Nat.gcd |G| 2`, proved via `IsCyclic.card_powMonoidHom_ker`. -/
theorem card_sq_eq_one_cyclic (G : Type*) [CommGroup G] [Fintype G] [IsCyclic G] :
    Nat.card {x : G // x * x = 1} = Nat.gcd (Nat.card G) 2 := by
  have hker : Nat.card (powMonoidHom (α := G) 2).ker = Nat.gcd (Nat.card G) 2 :=
    IsCyclic.card_powMonoidHom_ker G 2
  rw [Nat.card_congr (sqEqOneEquivPowKer G), hker]

/-- `Fintype.card` form of the square-root-of-unity count in a finite cyclic commutative group. -/
theorem fintype_card_sq_eq_one_cyclic (G : Type*) [CommGroup G] [Fintype G] [IsCyclic G]
    [DecidablePred (fun x : G => x * x = 1)] :
    Fintype.card {x : G // x * x = 1} = Nat.gcd (Fintype.card G) 2 := by
  simpa [Nat.card_eq_fintype_card] using card_sq_eq_one_cyclic G

/-- **Main Cyclic Inversion Orbit-Count Theorem**: in any finite cyclic commutative group `G`,
`2 * #orbits(⟨inv⟩, G) = |G| + Nat.gcd |G| 2`. -/
theorem two_mul_card_inv_orbits_cyclic (G : Type*) [CommGroup G] [Fintype G] [IsCyclic G] :
    2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (invPerm G)) G) =
      Nat.card G + Nat.gcd (Nat.card G) 2 := by
  rw [two_mul_card_inv_orbits_commGroup G, card_sq_eq_one_cyclic G]

/-- Odd-order corollary: when `Odd |G|`, `Nat.gcd |G| 2 = 1` and
`#orbits(⟨inv⟩, G) = (|G| + 1) / 2`. -/
theorem card_inv_orbits_cyclic_odd (G : Type*) [CommGroup G] [Fintype G] [IsCyclic G]
    (hodd : Odd (Nat.card G)) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (invPerm G)) G) =
      (Nat.card G + 1) / 2 := by
  have hmain := two_mul_card_inv_orbits_cyclic G
  rcases hodd with ⟨k, hk⟩
  have hgcd : Nat.gcd (Nat.card G) 2 = 1 := by
    rw [hk, Nat.gcd_comm, show 2 * k + 1 = 1 + k * 2 by omega, Nat.gcd_add_mul_right_right]
    decide
  rw [hgcd] at hmain
  omega

/-- Even-order corollary: when `Even |G|`, `Nat.gcd |G| 2 = 2` and
`#orbits(⟨inv⟩, G) = |G| / 2 + 1`. -/
theorem card_inv_orbits_cyclic_even (G : Type*) [CommGroup G] [Fintype G] [IsCyclic G]
    (heven : Even (Nat.card G)) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (invPerm G)) G) =
      Nat.card G / 2 + 1 := by
  have hmain := two_mul_card_inv_orbits_cyclic G
  rcases heven with ⟨k, hk⟩
  have hgcd : Nat.gcd (Nat.card G) 2 = 2 := by
    have hdvd : 2 ∣ Nat.card G := ⟨k, by omega⟩
    exact Nat.gcd_eq_right hdvd
  rw [hgcd] at hmain
  omega

end CyclicInversion

end CyclicInversionOrbits

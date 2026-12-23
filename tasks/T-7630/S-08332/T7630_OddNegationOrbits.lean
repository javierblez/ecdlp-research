import Mathlib

open scoped Classical

namespace OddNegationOrbits

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def negPerm : Equiv.Perm G := Equiv.neg G

omit [Fintype G] [DecidableEq G] in
lemma negPerm_apply (x : G) : (negPerm (G := G)) x = -x := rfl

omit [Fintype G] [DecidableEq G] in
lemma negPerm_sq : (negPerm (G := G)) ^ 2 = 1 := by
  apply Equiv.ext
  intro x
  change -(-x) = x
  exact neg_neg x

omit [DecidableEq G] in
lemma odd_card_ne_zero (hodd : Odd (Fintype.card G)) (x : G)
    (h2x : (2 : ℕ) • x = 0) : x = 0 := by
  have hdvd : addOrderOf x ∣ 2 := (addOrderOf_dvd_iff_nsmul_eq_zero).mpr h2x
  have hdvd_card : addOrderOf x ∣ Fintype.card G := addOrderOf_dvd_card
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvd with h1 | h2
  · exact AddMonoid.addOrderOf_eq_one_iff.mp h1
  · exfalso
    rw [h2] at hdvd_card
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd_card)

lemma negPerm_ne_one (hodd : Odd (Fintype.card G)) (hcard1 : 1 < Fintype.card G) :
    (negPerm (G := G)) ≠ 1 := by
  intro h
  obtain ⟨x, hx⟩ : ∃ x : G, x ≠ 0 := by
    by_contra hall
    push Not at hall
    have : Fintype.card G = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨0, fun y => hall y⟩
    omega
  have hxneg : -x = x := by
    have := congrArg (fun f : Equiv.Perm G => f x) h
    simpa [negPerm_apply (G := G)] using this
  have h2x : (2 : ℕ) • x = 0 := by
    rw [two_nsmul]
    nth_rewrite 1 [hxneg.symm]
    exact neg_add_cancel x
  exact hx (odd_card_ne_zero hodd x h2x)

omit [DecidableEq G] in
lemma negPerm_fixed (hodd : Odd (Fintype.card G)) (x : G) :
    (negPerm (G := G)) x = x ↔ x = 0 := by
  constructor
  · intro hx
    have h2x : (2 : ℕ) • x = 0 := by
      rw [two_nsmul]
      have hxneg : -x = x := by simpa [negPerm_apply (G := G)] using hx
      nth_rewrite 1 [hxneg.symm]
      exact neg_add_cancel x
    exact odd_card_ne_zero hodd x h2x
  · intro hx
    rw [hx]
    simp [negPerm]

noncomputable def H : Subgroup (Equiv.Perm G) :=
  Subgroup.zpowers (negPerm (G := G))

lemma card_H (hodd : Odd (Fintype.card G)) (hcard1 : 1 < Fintype.card G) :
    Fintype.card (H (G := G)) = 2 := by
  have horder : orderOf (negPerm (G := G)) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    exact orderOf_eq_prime negPerm_sq (negPerm_ne_one hodd hcard1)
  change Fintype.card (Subgroup.zpowers (negPerm (G := G))) = 2
  rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, horder]

omit [Fintype G] [DecidableEq G] in
lemma mem_H_cases (g : H (G := G)) : g = 1 ∨ (g : Equiv.Perm G) = (negPerm (G := G)) := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.2
  have hkmod : (negPerm (G := G)) ^ k = (negPerm (G := G)) ^ (k % 2) :=
    zpow_eq_zpow_emod' k negPerm_sq
  have hkrange : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hkrange with h0 | h1
  · left
    apply Subtype.ext
    rw [← hk, hkmod, h0]
    simp
  · right
    rw [← hk, hkmod, h1]
    simp

omit [DecidableEq G] in
lemma fixedBy_nonid (hodd : Odd (Fintype.card G)) (g : H (G := G)) (hg : g ≠ 1)
    (x : G) (hx : g • x = x) : x = 0 := by
  rcases mem_H_cases g with h1 | h2
  · exact absurd h1 hg
  · have hneg : (negPerm (G := G)) x = x := by
      change (g : Equiv.Perm G) x = x at hx
      rw [h2] at hx
      exact hx
    exact (negPerm_fixed hodd x).mp hneg

omit [Fintype G] [DecidableEq G] in
lemma g_zero (g : H (G := G)) : g • (0 : G) = 0 := by
  change (g : Equiv.Perm G) 0 = 0
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.2
  have hfix : (0 : G) ∈ MulAction.fixedBy G (negPerm (G := G)) := by
    change (negPerm (G := G)) (0 : G) = 0
    simp [negPerm]
  have hkfix := MulAction.mem_fixedBy_zpow hfix k
  have hval : (g : Equiv.Perm G) 0 = (((negPerm (G := G)) ^ k : Equiv.Perm G) 0) := by rw [hk]
  rw [hval]
  exact hkfix

lemma burnside (hodd : Odd (Fintype.card G)) (hcard1 : 1 < Fintype.card G) :
    Fintype.card (Quotient (MulAction.orbitRel (H (G := G)) G)) * 2 =
      Fintype.card G + 1 := by
  have : ∀ g : H (G := G), Fintype (MulAction.fixedBy G g) := fun _ => Fintype.ofFinite _
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (G := H (G := G)) (X := G)
  rw [card_H hodd hcard1] at hburn
  have hfixed : ∀ g : H (G := G), Fintype.card (MulAction.fixedBy G g) =
      if g = 1 then Fintype.card G else 1 := by
    intro g
    by_cases hg : g = 1
    · subst hg
      rw [ite_eq_left rfl]
      let eqv : MulAction.fixedBy G (1 : H (G := G)) ≃ G :=
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, by simp []⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun x => rfl }
      rw [Fintype.card_congr eqv]
    · rw [ite_eq_right hg]
      have hzero : ∀ x : G, x ∈ MulAction.fixedBy G g → x = 0 := fun x hx =>
        fixedBy_nonid hodd g hg x hx
      have : Unique (MulAction.fixedBy G g) :=
        { default := ⟨0, by
              change g • (0 : G) = 0
              exact g_zero g⟩
          uniq := fun x => Subtype.ext (hzero x.1 x.2) }
      exact Fintype.card_unique
  have hsum : (∑ g : H (G := G), Fintype.card (MulAction.fixedBy G g)) =
      Fintype.card G + 1 := by
    calc (∑ g : H (G := G), Fintype.card (MulAction.fixedBy G g))
        = ∑ g : H (G := G), (if g = 1 then Fintype.card G else 1) :=
          Finset.sum_congr rfl fun g _ => hfixed g
      _ = ∑ g : H (G := G), (1 + if g = 1 then (Fintype.card G - 1) else 0) := by
          apply Finset.sum_congr rfl
          intro g _
          by_cases hg : g = 1
          · subst hg
            have hpos : 0 < Fintype.card G := Fintype.card_pos
            simp
            omega
          · simp [hg]
      _ = ∑ g : H (G := G), (1 : ℕ) +
            ∑ g : H (G := G), (if g = 1 then (Fintype.card G - 1) else 0) := by
          rw [Finset.sum_add_distrib]
      _ = Fintype.card (H (G := G)) + (Fintype.card G - 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          congr 1
          rw [Finset.sum_ite_eq']
          simp
      _ = 2 + (Fintype.card G - 1) := by rw [card_H hodd hcard1]
      _ = Fintype.card G + 1 := by
          have hpos : 0 < Fintype.card G := Fintype.card_pos
          omega
  exact hburn.symm.trans hsum

theorem negation_orbits (hodd : Odd (Fintype.card G)) (hcard1 : 1 < Fintype.card G) :
    Fintype.card (Quotient (MulAction.orbitRel (H (G := G)) G)) =
      (Fintype.card G + 1) / 2 := by
  have h := burnside hodd hcard1
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  omega

omit [Fintype G] [DecidableEq G] in
/-- Every nonzero element has an orbit equal to the pair `{x, -x}` under
the negation action. -/
theorem orbit_eq_pair {x : G} (hx : x ≠ 0) :
    MulAction.orbit (H (G := G)) x = ({x, (negPerm (G := G)) x} : Set G) := by
  have hmem : (negPerm (G := G)) x ∈ MulAction.orbit (H (G := G)) x := by
    refine ⟨⟨negPerm (G := G), Subgroup.mem_zpowers _⟩, ?_⟩
    rfl
  have h0mem : x ∈ MulAction.orbit (H (G := G)) x := ⟨1, by simp⟩
  apply Set.Subset.antisymm
  · intro y hy
    rcases hy with ⟨g, rfl⟩
    rcases mem_H_cases g with h1 | h2
    · left
      change (g : Equiv.Perm G) x = x
      rw [h1]
      rfl
    · right
      exact congrArg (fun f : Equiv.Perm G => f x) h2
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact h0mem
    · exact hmem

/-- Every nonzero element has an orbit of size 2 under the negation action. -/
theorem orbit_card_two_of_ne_zero (hodd : Odd (Fintype.card G)) {x : G} (hx : x ≠ 0) :
    Nat.card (MulAction.orbit (H (G := G)) x) = 2 := by
  have hnegx : (negPerm (G := G)) x ≠ x := by
    intro h
    exact hx ((negPerm_fixed hodd x).mp h)
  rw [orbit_eq_pair hx]
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  rw [Set.toFinset_insert, Set.toFinset_singleton, Finset.card_pair]
  exact Ne.symm hnegx

end OddNegationOrbits

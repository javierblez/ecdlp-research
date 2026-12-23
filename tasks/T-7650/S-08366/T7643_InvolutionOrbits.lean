import Mathlib

open scoped Classical

namespace InvolutionOrbits

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Burnside orbit-count formula for an involution `σ` (σ² = 1), allowing the
identity case: `2 * #orbits = |X| + |Fix(σ)|`. -/
theorem burnside_involution (σ : Equiv.Perm X) (hσ : σ ^ 2 = 1) :
    Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) X)) * 2 =
      Fintype.card X + Fintype.card (MulAction.fixedBy X σ) := by
  classical
  let H : Subgroup (Equiv.Perm X) := Subgroup.zpowers σ
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (G := H) (X := X)
  by_cases h1 : σ = 1
  · subst h1
    -- H = zpowers 1 = ⊥ (trivial subgroup), so Burnside sums one term.
    have hH : H = ⊥ := by
      ext g
      constructor
      · intro hg
        rw [Subgroup.mem_bot]
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg
        rw [← hk]
        simp
      · intro hg
        rw [Subgroup.mem_bot] at hg
        rw [hg]
        exact Subgroup.one_mem _
    have hcardH : Fintype.card H = 1 := by
      rw [← Nat.card_eq_fintype_card]
      rw [hH]
      simp
    rw [hcardH] at hburn
    have hfixone : Fintype.card (MulAction.fixedBy X (1 : H)) = Fintype.card X := by
      let e : MulAction.fixedBy X (1 : H) ≃ X :=
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, by simp []⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun x => rfl }
      exact Fintype.card_congr e
    have hsum : (∑ g : H, Fintype.card (MulAction.fixedBy X g)) =
        Fintype.card X := by
      have huniv : (Finset.univ : Finset H) = {1} := by
        obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp hcardH
        apply Finset.eq_singleton_iff_unique_mem.mpr
        constructor
        · exact Finset.mem_univ _
        · intro g _
          rw [ha g, ← ha 1]
      rw [huniv, Finset.sum_singleton]
      exact hfixone
    rw [hsum] at hburn
    have hfixperm : Fintype.card (MulAction.fixedBy X (1 : Equiv.Perm X)) =
        Fintype.card X := by
      let e : MulAction.fixedBy X (1 : Equiv.Perm X) ≃ X :=
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, by simp []⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun x => rfl }
      exact Fintype.card_congr e
    change Fintype.card (Quotient (MulAction.orbitRel H X)) * 2 =
      Fintype.card X + Fintype.card (MulAction.fixedBy X (1 : Equiv.Perm X))
    rw [hfixperm]
    omega
  · have horder : orderOf σ = 2 := by
      have hdvd : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one hσ
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvd with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) h1
      · exact h
    have hcardH : Fintype.card H = 2 := by
      change Fintype.card (Subgroup.zpowers σ) = 2
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, horder]
    rw [hcardH] at hburn
    let σH : H := ⟨σ, Subgroup.mem_zpowers σ⟩
    have hσHne : σH ≠ 1 := by
      intro h
      apply h1
      have h' := congrArg (fun g : H => (g : Equiv.Perm X)) h
      simpa [σH] using h'
    have hmem : ∀ g : H, g = 1 ∨ g = σH := by
      intro g
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.2
      have hkmod : σ ^ k = σ ^ (k % 2) := zpow_eq_zpow_emod' k hσ
      have hkrange : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hkrange with h0 | h1k
      · left
        apply Subtype.ext
        have h' : (g : Equiv.Perm X) = σ ^ k := hk.symm
        rw [h', hkmod, h0]
        simp
      · right
        apply Subtype.ext
        have h' : (g : Equiv.Perm X) = σ ^ k := hk.symm
        rw [h', hkmod, h1k]
        simp [σH]
    have hfix_one : Fintype.card (MulAction.fixedBy X (1 : H)) = Fintype.card X := by
      let e : MulAction.fixedBy X (1 : H) ≃ X :=
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, by simp []⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun x => rfl }
      exact Fintype.card_congr e
    have hfix_sigma : Fintype.card (MulAction.fixedBy X σH) =
        Fintype.card (MulAction.fixedBy X σ) := by
      let e : MulAction.fixedBy X σH ≃ MulAction.fixedBy X σ :=
        { toFun := fun x => ⟨x.1, by
            have hx : σH • x.1 = x.1 := x.2
            have hx' : (σH : Equiv.Perm X) x.1 = x.1 := hx
            simpa [σH] using hx'⟩
          invFun := fun x => ⟨x.1, by
            have hx : σ • x.1 = x.1 := x.2
            show σH • x.1 = x.1
            have hx' : (σH : Equiv.Perm X) x.1 = x.1 := by simpa [σH] using hx
            exact hx'⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun x => Subtype.ext rfl }
      exact Fintype.card_congr e
    have hsum : (∑ g : H, Fintype.card (MulAction.fixedBy X g)) =
        Fintype.card X + Fintype.card (MulAction.fixedBy X σ) := by
      have hterm : ∀ g : H, Fintype.card (MulAction.fixedBy X g) =
          if g = 1 then Fintype.card X else
            Fintype.card (MulAction.fixedBy X σ) := by
        intro g
        by_cases hg : g = 1
        · subst hg
          rw [ite_eq_left rfl]
          exact hfix_one
        · have hgs : g = σH := (hmem g).resolve_left hg
          rw [ite_eq_right hg, hgs]
          exact hfix_sigma
      have hpair : ({1, σH} : Finset H) = Finset.univ := by
        ext g
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
        exact hmem g
      calc (∑ g : H, Fintype.card (MulAction.fixedBy X g))
          = ∑ g : H, (if g = 1 then Fintype.card X else
              Fintype.card (MulAction.fixedBy X σ)) :=
            Finset.sum_congr rfl fun g _ => hterm g
        _ = Fintype.card X + Fintype.card (MulAction.fixedBy X σ) := by
            rw [← hpair, Finset.sum_pair (by
              exact fun h : (1 : H) = σH => hσHne h.symm)]
            simp [hσHne]
    rw [hsum] at hburn
    change Fintype.card (Quotient (MulAction.orbitRel H X)) * 2 =
      Fintype.card X + Fintype.card (MulAction.fixedBy X σ)
    exact hburn.symm

end InvolutionOrbits

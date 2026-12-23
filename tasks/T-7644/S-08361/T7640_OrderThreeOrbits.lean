import Mathlib

open scoped Classical

namespace OrderThreeOrbits

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A permutation of order dividing 3.  We count its orbits by Burnside's
lemma: orbits of size 1 are fixed points and all other orbits have size 3. -/
theorem burnside_order_three (σ : Equiv.Perm X)
    (hσ : σ ≠ 1) (hcube : σ ^ 3 = 1) :
    Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) X)) * 3 =
      Fintype.card X + 2 * Fintype.card (MulAction.fixedBy X σ) := by
  let H : Subgroup (Equiv.Perm X) := Subgroup.zpowers σ
  have hsq : σ ^ 2 ≠ 1 := by
    intro h2
    apply hσ
    have h3 : σ ^ 3 = σ := by
      calc σ ^ 3 = σ ^ 2 * σ := by rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ]
        _ = 1 * σ := by rw [h2]
        _ = σ := one_mul σ
    rw [h3] at hcube
    exact hcube
  have horder : orderOf σ = 3 := by
    have hdvd : orderOf σ ∣ 3 := orderOf_dvd_of_pow_eq_one hcube
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hσ
    · exact h3
  have hcardH : Fintype.card H = 3 := by
    change Fintype.card (Subgroup.zpowers σ) = 3
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, horder]
  have hmem : ∀ g : H, (g : Equiv.Perm X) = 1 ∨ (g : Equiv.Perm X) = σ ∨
      (g : Equiv.Perm X) = σ ^ 2 := by
    intro g
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.2
    have hkmod : σ ^ k = σ ^ (k % 3) := zpow_eq_zpow_emod' k hcube
    have hkrange : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hkrange with h0 | h1 | h2
    · left
      calc (g : Equiv.Perm X) = σ ^ k := hk.symm
        _ = σ ^ (k % 3) := hkmod
        _ = 1 := by rw [h0]; simp
    · right; left
      calc (g : Equiv.Perm X) = σ ^ k := hk.symm
        _ = σ ^ (k % 3) := hkmod
        _ = σ := by rw [h1]; simp
    · right; right
      calc (g : Equiv.Perm X) = σ ^ k := hk.symm
        _ = σ ^ (k % 3) := hkmod
        _ = σ ^ 2 := by rw [h2]; rfl
  let F : Type _ := {x : X // x ∈ MulAction.fixedBy X σ}
  have hfix_one : Fintype.card (MulAction.fixedBy X (1 : H)) = Fintype.card X := by
    let e : MulAction.fixedBy X (1 : H) ≃ X :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, by simp []⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => rfl }
    exact Fintype.card_congr e
  have hmemσ : σ ∈ H := Subgroup.mem_zpowers σ
  have hmemσ2 : σ ^ 2 ∈ H := by
    have := H.mul_mem hmemσ hmemσ
    simpa [pow_two] using this
  have hfix_sigma : Fintype.card (MulAction.fixedBy X
      (⟨σ, hmemσ⟩ : H)) = Fintype.card F := by
    let e : MulAction.fixedBy X (⟨σ, hmemσ⟩ : H) ≃ F :=
      { toFun := fun x => ⟨x.1, by
          have hx : (⟨σ, hmemσ⟩ : H) • x.1 = x.1 := x.2
          show σ • x.1 = x.1
          simpa [Subgroup.coe_mk] using hx⟩
        invFun := fun x => ⟨x.1, by
          have hx : σ • x.1 = x.1 := x.2
          show (⟨σ, hmemσ⟩ : H) • x.1 = x.1
          simpa [Subgroup.coe_mk] using hx⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => Subtype.ext rfl }
    exact Fintype.card_congr e
  have hfix_sigma2 : Fintype.card (MulAction.fixedBy X
      (⟨σ ^ 2, hmemσ2⟩ : H)) = Fintype.card F := by
    let e : MulAction.fixedBy X
        (⟨σ ^ 2, hmemσ2⟩ : H) ≃ F :=
      { toFun := fun x => ⟨x.1, by
          have hxH : (⟨σ ^ 2, hmemσ2⟩ : H) • x.1 = x.1 := x.2
          have hxP : (σ ^ 2) • x.1 = x.1 := by
            show ((⟨σ ^ 2, hmemσ2⟩ : H) : Equiv.Perm X) x.1 = x.1
            exact hxH
          have hx : σ (σ x.1) = x.1 := by
            simpa [pow_two, Equiv.Perm.mul_apply] using hxP
          have h2 : σ (σ (σ x.1)) = σ x.1 := congrArg σ hx
          have h3 : σ (σ (σ x.1)) = x.1 := by
            have := congrArg (fun f : Equiv.Perm X => f x.1) hcube
            simpa [pow_succ, Equiv.Perm.mul_apply] using this
          show σ • x.1 = x.1
          exact h2.symm.trans h3⟩
        invFun := fun x => ⟨x.1, by
          have hx : σ • x.1 = x.1 := x.2
          have hx' : σ x.1 = x.1 := hx
          show (⟨σ ^ 2, hmemσ2⟩ : H) • x.1 = x.1
          change (σ ^ 2) x.1 = x.1
          simp [pow_two, Equiv.Perm.mul_apply, hx']⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => Subtype.ext rfl }
    exact Fintype.card_congr e
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (G := H) (X := X)
  rw [hcardH] at hburn
  -- Evaluate the fixed-point sum over the three elements of H.
  have hsum : (∑ g : H, Fintype.card (MulAction.fixedBy X g)) =
      Fintype.card X + 2 * Fintype.card F := by
    let g1 : H := 1
    let gS : H := ⟨σ, hmemσ⟩
    let gS2 : H := ⟨σ ^ 2, hmemσ2⟩
    have hthree : (Finset.univ : Finset H) = {g1, gS, gS2} := by
      ext g
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton]
      have hcases := hmem g
      constructor
      · intro _
        rcases hcases with h | h | h
        · left; apply Subtype.ext; exact h
        · right; left; apply Subtype.ext; exact h
        · right; right; apply Subtype.ext; exact h
      · intro _
        trivial
    have hdistinct : ({g1, gS, gS2} : Finset H).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        intro h
        apply hsq
        have h' := congrArg (fun g : H => (g : Equiv.Perm X)) h
        have hσeq : σ = σ ^ 2 := by simpa [gS, gS2] using h'
        calc σ ^ 2 = σ * σ := by rw [pow_two]
          _ = σ ^ 2 * σ := congrArg (fun f : Equiv.Perm X => f * σ) hσeq
          _ = σ ^ 3 := by rw [← pow_succ]
          _ = 1 := hcube
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · intro h
          apply hσ
          have h' := congrArg (fun g : H => (g : Equiv.Perm X)) h
          simpa [g1, gS] using h'.symm
        · intro h
          apply hsq
          have h' := congrArg (fun g : H => (g : Equiv.Perm X)) h
          have h2 : σ ^ 2 = 1 := by simpa [g1, gS2] using h'.symm
          exact h2
    have hcardH3 : Fintype.card H = 3 := by
      rw [← Finset.card_univ]
      rw [hthree, hdistinct]
    -- rewrite the sum over the three elements
    have hsg : gS ≠ gS2 := by
      intro h
      apply hsq
      have h' := congrArg (fun g : H => (g : Equiv.Perm X)) h
      have hσeq : σ = σ ^ 2 := by simpa [gS, gS2] using h'
      calc σ ^ 2 = σ * σ := by rw [pow_two]
        _ = σ ^ 2 * σ := congrArg (fun f : Equiv.Perm X => f * σ) hσeq
        _ = σ ^ 3 := by rw [← pow_succ]
        _ = 1 := hcube
    have h1s : g1 ≠ gS := by
      intro h
      apply hσ
      have h' := congrArg (fun g : H => (g : Equiv.Perm X)) h
      simpa [g1, gS] using h'.symm
    have h1s2 : g1 ≠ gS2 := by
      intro h
      apply hsq
      have h' := congrArg (fun g : H => (g : Equiv.Perm X)) h
      have h2 : σ ^ 2 = 1 := by simpa [g1, gS2] using h'.symm
      exact h2
    have hsum3 : (∑ g : H, Fintype.card (MulAction.fixedBy X g)) =
        Fintype.card (MulAction.fixedBy X g1) +
        Fintype.card (MulAction.fixedBy X gS) +
        Fintype.card (MulAction.fixedBy X gS2) := by
      rw [hthree]
      simp [Finset.sum_insert, h1s, h1s2, hsg]
      omega
    rw [hsum3]
    have h1 : Fintype.card (MulAction.fixedBy X g1) = Fintype.card X := by
      change Fintype.card (MulAction.fixedBy X (1 : H)) = Fintype.card X
      exact hfix_one
    have h2 : Fintype.card (MulAction.fixedBy X gS) = Fintype.card F := by
      change Fintype.card (MulAction.fixedBy X (⟨σ, hmemσ⟩ : H)) = Fintype.card F
      exact hfix_sigma
    have h3 : Fintype.card (MulAction.fixedBy X gS2) = Fintype.card F := by
      change Fintype.card (MulAction.fixedBy X (⟨σ ^ 2, hmemσ2⟩ : H)) = Fintype.card F
      exact hfix_sigma2
    rw [h1, h2, h3]
    ring
  change Fintype.card (Quotient (MulAction.orbitRel H X)) * 3 =
    Fintype.card X + 2 * Fintype.card F
  rw [← hsum]
  exact hburn.symm

end OrderThreeOrbits

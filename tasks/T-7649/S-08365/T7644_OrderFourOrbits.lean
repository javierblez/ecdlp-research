import Mathlib

open scoped Classical

namespace OrderFourOrbits

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Burnside orbit-count formula for a permutation of exact order 4. -/
theorem burnside_order_four (σ : Equiv.Perm X)
    (hσ1 : σ ≠ 1) (hσ2 : σ ^ 2 ≠ 1) (hpow : σ ^ 4 = 1) :
    Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) X)) * 4 =
      Fintype.card X + 2 * Fintype.card (MulAction.fixedBy X σ) +
        Fintype.card (MulAction.fixedBy X (σ ^ 2)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  let H : Subgroup (Equiv.Perm X) := Subgroup.zpowers σ
  have horder : orderOf σ = 4 := by
    have h4 : (2 : ℕ) ^ (1 + 1) = 4 := by norm_num
    rw [← h4]
    refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
    · simpa using hσ2
    · simpa using hpow
  have hcardH : Fintype.card H = 4 := by
    change Fintype.card (Subgroup.zpowers σ) = 4
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, horder]
  have hmem : ∀ g : H, (g : Equiv.Perm X) = 1 ∨ (g : Equiv.Perm X) = σ ∨
      (g : Equiv.Perm X) = σ ^ 2 ∨ (g : Equiv.Perm X) = σ ^ 3 := by
    intro g
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.2
    have hkmod : σ ^ k = σ ^ (k % 4) := zpow_eq_zpow_emod' k hpow
    have hkrange : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hkrange with h0 | h1 | h2 | h3
    · left
      calc (g : Equiv.Perm X) = σ ^ k := hk.symm
        _ = σ ^ (k % 4) := hkmod
        _ = 1 := by rw [h0]; simp
    · right; left
      calc (g : Equiv.Perm X) = σ ^ k := hk.symm
        _ = σ ^ (k % 4) := hkmod
        _ = σ := by rw [h1]; simp
    · right; right; left
      calc (g : Equiv.Perm X) = σ ^ k := hk.symm
        _ = σ ^ (k % 4) := hkmod
        _ = σ ^ 2 := by rw [h2]; rfl
    · right; right; right
      calc (g : Equiv.Perm X) = σ ^ k := hk.symm
        _ = σ ^ (k % 4) := hkmod
        _ = σ ^ 3 := by rw [h3]; rfl
  have hmemσ : σ ∈ H := Subgroup.mem_zpowers σ
  have hmemσ2 : σ ^ 2 ∈ H := by
    have := H.mul_mem hmemσ hmemσ
    simpa [pow_two] using this
  have hmemσ3 : σ ^ 3 ∈ H := by
    have h1 := H.mul_mem hmemσ2 hmemσ
    simpa [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ] using h1
  let σ1 : H := 1
  let σA : H := ⟨σ, hmemσ⟩
  let σB : H := ⟨σ ^ 2, hmemσ2⟩
  let σC : H := ⟨σ ^ 3, hmemσ3⟩
  have hσ1ne : σ1 ≠ σA := by
    intro h
    apply hσ1
    have h' := congrArg (fun g : H => (g : Equiv.Perm X)) h
    simpa [σ1, σA] using h'.symm
  have hσ1neB : σ1 ≠ σB := by
    intro h
    apply hσ2
    have h' := congrArg (fun g : H => (g : Equiv.Perm X)) h
    simpa [σ1, σB, pow_two] using h'.symm
  have hσ1neC : σ1 ≠ σC := by
    intro h
    apply hσ1
    have h' := congrArg (fun g : H => (g : Equiv.Perm X)) h
    have h3 : σ ^ 3 = 1 := by simpa [σ1, σC] using h'.symm
    have h4 : σ ^ 4 = σ := by
      calc σ ^ 4 = σ ^ 3 * σ := by
            rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_succ]
        _ = 1 * σ := by rw [h3]
        _ = σ := one_mul σ
    rw [h4] at hpow
    exact hpow
  have hAneB : σA ≠ σB := by
    intro h
    apply hσ1
    have h' := congrArg (fun g : H => (g : Equiv.Perm X)) h
    have h2 : σ = σ ^ 2 := by simpa [σA, σB] using h'
    have hmul : σ * 1 = σ * σ := by
      rw [mul_one]
      calc σ = σ ^ 2 := h2
        _ = σ * σ := by rw [pow_two]
    exact (mul_left_cancel hmul).symm
  have hAneC : σA ≠ σC := by
    intro h
    apply hσ2
    have h' := congrArg (fun g : H => (g : Equiv.Perm X)) h
    have h3 : σ = σ ^ 3 := by simpa [σA, σC] using h'
    have hmul : σ * 1 = σ * σ ^ 2 := by
      rw [mul_one]
      calc σ = σ ^ 3 := h3
        _ = σ * σ ^ 2 := by
          rw [show (3 : ℕ) = 1 + 2 by norm_num, pow_add, pow_one]
    exact (mul_left_cancel hmul).symm
  have hBneC : σB ≠ σC := by
    intro h
    apply hσ1
    have h' := congrArg (fun g : H => (g : Equiv.Perm X)) h
    have h3 : σ ^ 2 = σ ^ 3 := by simpa [σB, σC] using h'
    have hmul : σ ^ 2 * 1 = σ ^ 2 * σ := by
      rw [mul_one]
      calc σ ^ 2 = σ ^ 3 := h3
        _ = σ ^ 2 * σ := by
          rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ]
    exact (mul_left_cancel hmul).symm
  have hfour : (Finset.univ : Finset H) = {σ1, σA, σB, σC} := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hcases := hmem g
    rcases hcases with h | h | h | h
    · left; apply Subtype.ext; exact h
    · right; left; apply Subtype.ext; exact h
    · right; right; left; apply Subtype.ext; exact h
    · right; right; right; apply Subtype.ext; exact h
  have hfix_one : Fintype.card (MulAction.fixedBy X (1 : H)) = Fintype.card X := by
    let e : MulAction.fixedBy X (1 : H) ≃ X :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, by simp []⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => rfl }
    exact Fintype.card_congr e
  have hfix_sigma : Fintype.card (MulAction.fixedBy X σA) =
      Fintype.card (MulAction.fixedBy X σ) := by
    let e : MulAction.fixedBy X σA ≃ MulAction.fixedBy X σ :=
      { toFun := fun x => ⟨x.1, by
          have hx : σA • x.1 = x.1 := x.2
          have hx' : (σA : Equiv.Perm X) x.1 = x.1 := hx
          simpa [σA] using hx'⟩
        invFun := fun x => ⟨x.1, by
          have hx : σ • x.1 = x.1 := x.2
          show σA • x.1 = x.1
          change σ x.1 = x.1
          exact hx⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => Subtype.ext rfl }
    exact Fintype.card_congr e
  have hfix_sigma2 : Fintype.card (MulAction.fixedBy X σB) =
      Fintype.card (MulAction.fixedBy X (σ ^ 2)) := by
    let e : MulAction.fixedBy X σB ≃ MulAction.fixedBy X (σ ^ 2) :=
      { toFun := fun x => ⟨x.1, by
          have hx : σB • x.1 = x.1 := x.2
          have hx' : (σB : Equiv.Perm X) x.1 = x.1 := hx
          simpa [σB] using hx'⟩
        invFun := fun x => ⟨x.1, by
          have hx : (σ ^ 2) • x.1 = x.1 := x.2
          show σB • x.1 = x.1
          change (σ ^ 2) x.1 = x.1
          exact hx⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => Subtype.ext rfl }
    exact Fintype.card_congr e
  have hfix_sigma3 : Fintype.card (MulAction.fixedBy X σC) =
      Fintype.card (MulAction.fixedBy X σ) := by
    let e : MulAction.fixedBy X σC ≃ MulAction.fixedBy X σ :=
      { toFun := fun x => ⟨x.1, by
          have hxH : σC • x.1 = x.1 := x.2
          have hx : (σ ^ 3) x.1 = x.1 := by
            have h' : (σC : Equiv.Perm X) x.1 = x.1 := hxH
            simpa [σC] using h'
          show σ • x.1 = x.1
          have hmul : σ (σ (σ (σ x.1))) = σ x.1 := congrArg σ hx
          have h5 : σ (σ (σ (σ x.1))) = x.1 := by
            have := congrArg (fun f : Equiv.Perm X => f x.1) hpow
            simpa [pow_succ, Equiv.Perm.mul_apply] using this
          exact hmul.symm.trans h5⟩
        invFun := fun x => ⟨x.1, by
          have hx : σ • x.1 = x.1 := x.2
          show σC • x.1 = x.1
          change (σ ^ 3) x.1 = x.1
          have hx' : σ x.1 = x.1 := hx
          simp [pow_succ, Equiv.Perm.mul_apply, hx']⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => Subtype.ext rfl }
    exact Fintype.card_congr e
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (G := H) (X := X)
  rw [hcardH] at hburn
  have hsum : (∑ g : H, Fintype.card (MulAction.fixedBy X g)) =
      Fintype.card X + 2 * Fintype.card (MulAction.fixedBy X σ) +
        Fintype.card (MulAction.fixedBy X (σ ^ 2)) := by
    rw [hfour]
    rw [Finset.sum_insert (by simp [hσ1ne, hσ1neB, hσ1neC])]
    rw [Finset.sum_insert (by simp [hAneB, hAneC])]
    rw [Finset.sum_insert (by simp [hBneC])]
    rw [Finset.sum_singleton]
    simp only [σ1, hfix_one, hfix_sigma, hfix_sigma2, hfix_sigma3]
    omega
  rw [hsum] at hburn
  change Fintype.card (Quotient (MulAction.orbitRel H X)) * 4 =
    Fintype.card X + 2 * Fintype.card (MulAction.fixedBy X σ) +
      Fintype.card (MulAction.fixedBy X (σ ^ 2))
  exact hburn.symm

end OrderFourOrbits

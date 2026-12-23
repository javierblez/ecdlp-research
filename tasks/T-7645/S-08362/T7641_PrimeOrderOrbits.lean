import Mathlib

open scoped Classical

namespace PrimeOrderOrbits

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Burnside orbit-count formula for a permutation of prime order `p > 1`:
non-identity group elements have the same fixed-point set as `σ`, so
`p * #orbits = |X| + (p - 1) * |Fix(σ)|`. -/
theorem burnside_order_prime {p : ℕ} (hp : Nat.Prime p)
    (σ : Equiv.Perm X) (hσ : σ ≠ 1) (hpow : σ ^ p = 1) :
    Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) X)) * p =
      Fintype.card X + (p - 1) * Fintype.card (MulAction.fixedBy X σ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let H : Subgroup (Equiv.Perm X) := Subgroup.zpowers σ
  let F : Type _ := {x : X // x ∈ MulAction.fixedBy X σ}
  have horder : orderOf σ = p := by
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hσ
    · exact hp_eq
  have hcardH : Fintype.card H = p := by
    change Fintype.card (Subgroup.zpowers σ) = p
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, horder]
  have hcardHnat : Nat.card H = p := by
    rw [Nat.card_eq_fintype_card, hcardH]
  have hmemσ : σ ∈ H := Subgroup.mem_zpowers σ
  let σH : H := ⟨σ, hmemσ⟩
  have hσHne : σH ≠ 1 := by
    intro h
    apply hσ
    have h' := congrArg (fun g : H => (g : Equiv.Perm X)) h
    simpa [σH] using h'
  have hfix_one : Fintype.card (MulAction.fixedBy X (1 : H)) = Fintype.card X := by
    let e : MulAction.fixedBy X (1 : H) ≃ X :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, by simp []⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => rfl }
    exact Fintype.card_congr e
  have hfix_nontriv : ∀ g : H, g ≠ 1 →
      Fintype.card (MulAction.fixedBy X g) = Fintype.card F := by
    intro g hg
    have hσHmem : σH ∈ Subgroup.zpowers g :=
      mem_zpowers_of_prime_card (G := H) hcardHnat hg
    have hfixset : (MulAction.fixedBy X g : Set X) = (MulAction.fixedBy X σ : Set X) := by
      ext x
      constructor
      · intro hx
        have hxPerm : (g : Equiv.Perm X) • x = x := by
          have hxH : g • x = x := hx
          simpa [Subgroup.smul_def] using hxH
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hσHmem
        have hmval : (g : Equiv.Perm X) ^ m = σ := by
          have h' := congrArg (fun h : H => (h : Equiv.Perm X)) hm
          simpa [σH] using h'
        have hz : x ∈ MulAction.fixedBy X ((g : Equiv.Perm X) ^ m) :=
          MulAction.mem_fixedBy_zpow hxPerm m
        rw [hmval] at hz
        exact hz
      · intro hx
        have hxPerm : σ • x = x := hx
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.2
        have hz : x ∈ MulAction.fixedBy X (σ ^ k) :=
          MulAction.mem_fixedBy_zpow hxPerm k
        rw [hk] at hz
        have hzH : (g : Equiv.Perm X) • x = x := hz
        have hzG : g • x = x := by
          simpa [Subgroup.smul_def] using hzH
        exact hzG
    let e : MulAction.fixedBy X g ≃ MulAction.fixedBy X σ :=
      { toFun := fun x => ⟨x.1, by
          have hxset : x.1 ∈ MulAction.fixedBy X σ := by
            rw [← hfixset]; exact x.2
          exact hxset⟩
        invFun := fun x => ⟨x.1, by
          have hxset : x.1 ∈ MulAction.fixedBy X g := by
            rw [hfixset]; exact x.2
          exact hxset⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => Subtype.ext rfl }
    have hcard : Fintype.card (MulAction.fixedBy X g) =
        Fintype.card (MulAction.fixedBy X σ) :=
      Fintype.card_congr e
    change Fintype.card (MulAction.fixedBy X g) = Fintype.card F
    exact hcard
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (G := H) (X := X)
  rw [hcardH] at hburn
  have hsum : (∑ g : H, Fintype.card (MulAction.fixedBy X g)) =
      Fintype.card X + (p - 1) * Fintype.card F := by
    have hterm : ∀ g : H, Fintype.card (MulAction.fixedBy X g) =
        if g = 1 then Fintype.card X else Fintype.card F := by
      intro g
      by_cases hg : g = 1
      · subst hg
        rw [ite_eq_left rfl]
        exact hfix_one
      · rw [ite_eq_right hg]
        exact hfix_nontriv g hg
    calc (∑ g : H, Fintype.card (MulAction.fixedBy X g))
        = ∑ g : H, (if g = 1 then Fintype.card X else Fintype.card F) :=
          Finset.sum_congr rfl fun g _ => hterm g
      _ = (if (1 : H) = 1 then Fintype.card X else Fintype.card F) +
          ∑ g ∈ Finset.univ.erase (1 : H),
            (if g = 1 then Fintype.card X else Fintype.card F) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : H))]
      _ = Fintype.card X + (p - 1) * Fintype.card F := by
          simp only [ite_true]
          have hconst : ∀ g ∈ Finset.univ.erase (1 : H),
              (if g = 1 then Fintype.card X else Fintype.card F) =
                Fintype.card F := by
            intro g hg
            have hgne : g ≠ 1 := Finset.ne_of_mem_erase hg
            simp [hgne]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
          have hcardErase : (Finset.univ.erase (1 : H)).card = p - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardH]
          rw [hcardErase]
  change Fintype.card (Quotient (MulAction.orbitRel H X)) * p =
    Fintype.card X + (p - 1) * Fintype.card F
  rw [← hsum]
  exact hburn.symm

end PrimeOrderOrbits

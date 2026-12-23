import Mathlib

open scoped Classical

namespace OrderSixOrbits

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Burnside orbit-count formula for a permutation of exact order 6. -/
theorem burnside_order_six (σ : Equiv.Perm X)
    (hσ1 : σ ≠ 1) (hσ2 : σ ^ 2 ≠ 1) (hσ3 : σ ^ 3 ≠ 1) (hpow : σ ^ 6 = 1) :
    Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) X)) * 6 =
      Fintype.card X + 2 * Fintype.card (MulAction.fixedBy X σ) +
        2 * Fintype.card (MulAction.fixedBy X (σ ^ 2)) +
        Fintype.card (MulAction.fixedBy X (σ ^ 3)) := by
  classical
  let H : Subgroup (Equiv.Perm X) := Subgroup.zpowers σ
  have horder : orderOf σ = 6 := by
    have hne1 : orderOf σ ≠ 1 := fun h => hσ1 (orderOf_eq_one_iff.mp h)
    have hne2 : orderOf σ ≠ 2 := by
      intro h
      apply hσ2
      have hp := pow_orderOf_eq_one σ
      simpa [h] using hp
    have hne3 : orderOf σ ≠ 3 := by
      intro h
      apply hσ3
      have hp := pow_orderOf_eq_one σ
      simpa [h] using hp
    have hdvd : orderOf σ ∣ 6 := orderOf_dvd_of_pow_eq_one hpow
    have hmul : orderOf σ ∣ 2 * 3 := by simpa using hdvd
    rcases (Nat.dvd_mul).mp hmul with ⟨a, b, ha, hb, hab⟩
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp ha with rfl | rfl
    · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hb with rfl | rfl
      · have h1 : orderOf σ = 1 := by simpa using hab.symm
        exact absurd h1 hne1
      · have h3 : orderOf σ = 3 := by simpa using hab.symm
        exact absurd h3 hne3
    · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hb with rfl | rfl
      · have h2 : orderOf σ = 2 := by simpa using hab.symm
        exact absurd h2 hne2
      · exact hab.symm
  have hcardH : Fintype.card H = 6 := by
    change Fintype.card (Subgroup.zpowers σ) = 6
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, horder]
  let φ : Fin 6 → H := fun n =>
    ⟨σ ^ (n : ℕ), by
      rw [Subgroup.mem_zpowers_iff]
      exact ⟨(n : ℕ), by simp⟩⟩
  have hφinj : Function.Injective φ := by
    intro i j hij
    have hval : (φ i : Equiv.Perm X) = (φ j : Equiv.Perm X) := congrArg Subtype.val hij
    have hpow_eq : σ ^ (i : ℕ) = σ ^ (j : ℕ) := hval
    have hmod := (pow_inj_mod).mp hpow_eq
    rw [horder] at hmod
    have hi : (i : ℕ) % 6 = i := Nat.mod_eq_of_lt i.isLt
    have hj : (j : ℕ) % 6 = j := Nat.mod_eq_of_lt j.isLt
    rw [hi, hj] at hmod
    exact Fin.ext hmod
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hφinj, by simp [hcardH]⟩
  let e : Fin 6 ≃ H := Equiv.ofBijective φ hbij
  have he_apply : ∀ n : Fin 6, (e n : Equiv.Perm X) = σ ^ (n : ℕ) := by
    intro n
    rfl
  have hfix_n : ∀ n : Fin 6, Fintype.card (MulAction.fixedBy X (e n)) =
      Fintype.card (MulAction.fixedBy X (σ ^ (n : ℕ))) := by
    intro n
    let eqv : MulAction.fixedBy X (e n) ≃ MulAction.fixedBy X (σ ^ (n : ℕ)) :=
      { toFun := fun x => ⟨x.1, by
          have hxH : (e n) • x.1 = x.1 := x.2
          have hx : (e n : Equiv.Perm X) x.1 = x.1 := by
            simpa [Subgroup.smul_def] using hxH
          show (σ ^ (n : ℕ)) x.1 = x.1
          rw [← he_apply n]
          exact hx⟩
        invFun := fun x => ⟨x.1, by
          have hx : (σ ^ (n : ℕ)) • x.1 = x.1 := x.2
          show (e n) • x.1 = x.1
          change ((e n : Equiv.Perm X) x.1 = x.1)
          rw [he_apply n]
          exact hx⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => Subtype.ext rfl }
    exact Fintype.card_congr eqv
  have hfix_zero : Fintype.card (MulAction.fixedBy X (e 0)) = Fintype.card X := by
    have h0 : ((e 0 : H) : Equiv.Perm X) = 1 := by
      rw [he_apply 0]
      simp
    let eqv : MulAction.fixedBy X (e 0) ≃ X :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, by
          have hxH : (e 0) • x = x := by
            have hx : ((e 0 : H) : Equiv.Perm X) x = x := by rw [h0]; simp
            exact hx
          change ((e 0 : H) • x) = x at hxH
          simpa [Subgroup.smul_def] using hxH⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => rfl }
    exact Fintype.card_congr eqv
  have hfix_four : Fintype.card (MulAction.fixedBy X (σ ^ 4)) =
      Fintype.card (MulAction.fixedBy X (σ ^ 2)) := by
    let eqv : MulAction.fixedBy X (σ ^ 4) ≃ MulAction.fixedBy X (σ ^ 2) :=
      { toFun := fun x => ⟨x.1, by
          have hx : (σ ^ 4) x.1 = x.1 := x.2
          show (σ ^ 2) x.1 = x.1
          have h6 := congrArg (fun f : Equiv.Perm X => f x.1) hpow
          have hmul : (σ ^ 2) ((σ ^ 4) x.1) = (σ ^ 6) x.1 := by
            have h26 : σ ^ 2 * σ ^ 4 = σ ^ 6 := by rw [← pow_add]
            have := congrArg (fun f : Equiv.Perm X => f x.1) h26
            simpa [Equiv.Perm.mul_apply] using this
          rw [hx] at hmul
          rw [h6] at hmul
          exact hmul⟩
        invFun := fun x => ⟨x.1, by
          have hx : (σ ^ 2) x.1 = x.1 := x.2
          show (σ ^ 4) x.1 = x.1
          have h4 : σ ^ 4 = σ ^ 2 * σ ^ 2 := by
            rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add]
          rw [h4]
          simp [Equiv.Perm.mul_apply, hx]⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => Subtype.ext rfl }
    exact Fintype.card_congr eqv
  have hfix_five : Fintype.card (MulAction.fixedBy X (σ ^ 5)) =
      Fintype.card (MulAction.fixedBy X σ) := by
    let eqv : MulAction.fixedBy X (σ ^ 5) ≃ MulAction.fixedBy X σ :=
      { toFun := fun x => ⟨x.1, by
          have hx : (σ ^ 5) x.1 = x.1 := x.2
          show σ x.1 = x.1
          have hmul : σ * σ ^ 5 = σ ^ 6 := by
            rw [show (6 : ℕ) = 1 + 5 by norm_num, pow_add, pow_one]
          have h6 := congrArg (fun f : Equiv.Perm X => f x.1) hpow
          have hmulx : σ ((σ ^ 5) x.1) = (σ ^ 6) x.1 := by
            have hcomp := congrArg (fun f : Equiv.Perm X => f x.1) hmul
            simpa [Equiv.Perm.mul_apply] using hcomp
          rw [hx, h6] at hmulx
          exact hmulx⟩
        invFun := fun x => ⟨x.1, by
          have hx : σ x.1 = x.1 := x.2
          show (σ ^ 5) x.1 = x.1
          have hfix_all : ∀ n : ℕ, (σ ^ n) x.1 = x.1 := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
                rw [pow_succ, Equiv.Perm.mul_apply, hx, ih]
          exact hfix_all 5⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => Subtype.ext rfl }
    exact Fintype.card_congr eqv
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (G := H) (X := X)
  rw [hcardH] at hburn
  have hsum : (∑ g : H, Fintype.card (MulAction.fixedBy X g)) =
      Fintype.card X + 2 * Fintype.card (MulAction.fixedBy X σ) +
        2 * Fintype.card (MulAction.fixedBy X (σ ^ 2)) +
        Fintype.card (MulAction.fixedBy X (σ ^ 3)) := by
    have hsum_comp : (∑ g : H, Fintype.card (MulAction.fixedBy X g)) =
        ∑ i : Fin 6, Fintype.card (MulAction.fixedBy X (e i)) := by
      exact (Equiv.sum_comp e (fun g => Fintype.card (MulAction.fixedBy X g))).symm
    rw [hsum_comp]
    let f : Fin 6 → ℕ := fun i => Fintype.card (MulAction.fixedBy X (e i))
    have hsum_fin : (∑ i : Fin 6, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
      simp [Fin.sum_univ_succ]
      omega
    change (∑ i : Fin 6, f i) =
      Fintype.card X + 2 * Fintype.card (MulAction.fixedBy X σ) +
        2 * Fintype.card (MulAction.fixedBy X (σ ^ 2)) +
        Fintype.card (MulAction.fixedBy X (σ ^ 3))
    rw [hsum_fin]
    have h0 : f 0 = Fintype.card X := by simpa [f] using hfix_zero
    have h1 : f 1 = Fintype.card (MulAction.fixedBy X σ) := by
      simpa [f] using hfix_n 1
    have h2 : f 2 = Fintype.card (MulAction.fixedBy X (σ ^ 2)) := by
      simpa [f] using hfix_n 2
    have h3 : f 3 = Fintype.card (MulAction.fixedBy X (σ ^ 3)) := by
      simpa [f] using hfix_n 3
    have h4 : f 4 = Fintype.card (MulAction.fixedBy X (σ ^ 2)) := by
      calc f 4 = Fintype.card (MulAction.fixedBy X (σ ^ 4)) := by
            simpa [f] using hfix_n 4
        _ = Fintype.card (MulAction.fixedBy X (σ ^ 2)) := hfix_four
    have h5 : f 5 = Fintype.card (MulAction.fixedBy X σ) := by
      calc f 5 = Fintype.card (MulAction.fixedBy X (σ ^ 5)) := by
            simpa [f] using hfix_n 5
        _ = Fintype.card (MulAction.fixedBy X σ) := hfix_five
    rw [h0, h1, h2, h3, h4, h5]
    omega
  rw [hsum] at hburn
  change Fintype.card (Quotient (MulAction.orbitRel H X)) * 6 =
    Fintype.card X + 2 * Fintype.card (MulAction.fixedBy X σ) +
      2 * Fintype.card (MulAction.fixedBy X (σ ^ 2)) +
      Fintype.card (MulAction.fixedBy X (σ ^ 3))
  exact hburn.symm

end OrderSixOrbits

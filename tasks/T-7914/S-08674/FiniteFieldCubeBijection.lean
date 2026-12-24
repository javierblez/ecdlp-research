import Mathlib

namespace FiniteFieldCubeBijection

/-- For prime `p` with `p % 3 = 2`, the cube map `x ↦ x^3` is bijective on `ZMod p`. -/
theorem zmod_cube_bijective {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) :
    Function.Bijective (fun x : ZMod p => x ^ 3) := by
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hnotdvd : ¬ 3 ∣ p - 1 := by
    intro h
    have hmod : (p - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    omega
  have hcop : Nat.Coprime (Nat.card (ZMod p)ˣ) 3 := by
    rw [hcard, Nat.coprime_comm]
    exact (show Nat.Prime 3 by norm_num).coprime_iff_not_dvd.mpr hnotdvd
  have hcube_inj : Function.Injective (fun x : ZMod p => x ^ 3) := by
    intro a b hab
    by_cases ha : a = 0
    · subst a
      have hb : b ^ 3 = 0 := by simpa using hab.symm
      exact (eq_zero_of_pow_eq_zero hb).symm
    · by_cases hb : b = 0
      · subst b
        have ha3 : a ^ 3 = 0 := by simpa using hab
        exact eq_zero_of_pow_eq_zero ha3
      · let ua : (ZMod p)ˣ := Units.mk0 a ha
        let ub : (ZMod p)ˣ := Units.mk0 b hb
        have hu : ua ^ 3 = ub ^ 3 := by
          apply Units.ext
          simpa [ua, ub] using hab
        have hinjU : Function.Injective (fun u : (ZMod p)ˣ => u ^ 3) :=
          (Nat.Coprime.pow_left_bijective hcop).1
        have hua : ua = ub := hinjU hu
        simpa [ua, ub] using congrArg Units.val hua
  exact Finite.injective_iff_bijective.mp hcube_inj

/-- Reindexing a finite sum by the cube permutation when `p % 3 = 2`. -/
theorem zmod_sum_comp_cube {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2)
    {M : Type*} [AddCommMonoid M] (f : ZMod p → M) :
    (∑ x : ZMod p, f (x ^ 3)) = ∑ y : ZMod p, f y :=
  Fintype.sum_bijective (fun x : ZMod p => x ^ 3) (zmod_cube_bijective hp3)
    (fun x => f (x ^ 3)) f (fun _ => rfl)

/-- Reindexing by `x^3 + b` when `p % 3 = 2`. -/
theorem zmod_sum_comp_cube_add {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2)
    {M : Type*} [AddCommMonoid M] (b : ZMod p) (f : ZMod p → M) :
    (∑ x : ZMod p, f (x ^ 3 + b)) = ∑ y : ZMod p, f y := by
  have hcube : (∑ x : ZMod p, f (x ^ 3 + b)) = ∑ z : ZMod p, f (z + b) := by
    exact Fintype.sum_bijective (fun x : ZMod p => x ^ 3) (zmod_cube_bijective hp3)
      (fun x => f (x ^ 3 + b)) (fun z => f (z + b)) (fun _ => rfl)
  have htrans : Function.Bijective (fun z : ZMod p => z + b) := by
    apply Finite.injective_iff_bijective.mp
    intro z1 z2 h
    exact add_right_cancel h
  have hshift : (∑ z : ZMod p, f (z + b)) = ∑ y : ZMod p, f y :=
    Fintype.sum_bijective (fun z : ZMod p => z + b) htrans
      (fun z => f (z + b)) f (fun _ => rfl)
  rw [hcube, hshift]

/-- Every element of `ZMod p` has a unique cube root when `p % 3 = 2`. -/
theorem zmod_exists_unique_cube_root {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2)
    (a : ZMod p) : ∃! x : ZMod p, x ^ 3 = a := by
  have hbij := zmod_cube_bijective (p := p) hp3
  obtain ⟨x, hx⟩ := hbij.2 a
  exact ⟨x, hx, fun y hy => hbij.1 (hy.trans hx.symm)⟩

/-- The cube map sends zero to zero and is injective on `ZMod p` when `p % 3 = 2`. -/
theorem zmod_cube_injective_and_zero {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) :
    Function.Injective (fun x : ZMod p => x ^ 3) ∧ (0 : ZMod p) ^ 3 = 0 :=
  ⟨(zmod_cube_bijective hp3).1, by ring⟩

end FiniteFieldCubeBijection

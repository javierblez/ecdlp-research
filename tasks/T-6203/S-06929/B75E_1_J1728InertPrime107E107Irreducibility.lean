import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B75E_1

private theorem zmod107_char_c0 : ∀ x : Fin 54, (x.val : ZMod 107) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod107_char_c1 : ∀ x : Fin 53, ((x.val + 54 : ℕ) : ZMod 107) ^ 2 + 1 ≠ 0 := by decide

private theorem zmod107_char_ne_zero (t : ZMod 107) : t ^ 2 + 1 ≠ 0 := by
  by_cases h0 : t.val < 54
  · simpa [ZMod.natCast_zmod_val] using zmod107_char_c0 ⟨t.val, h0⟩
  ·
    have hc := zmod107_char_c1 ⟨t.val - 54, by have := t.val_lt; omega⟩
    have hv : t.val - 54 + 54 = t.val := by omega
    rw [hv, ZMod.natCast_zmod_val] at hc; exact hc

private theorem zmod107_cop_c0 : ∀ x : Fin 54, x.val ≠ 0 → Nat.Coprime x.val 107 := by decide
private theorem zmod107_cop_c1 : ∀ x : Fin 53, Nat.Coprime (x.val + 54) 107 := by decide

private theorem zmod107_coprime (x : ZMod 107) (hx : x ≠ 0) : Nat.Coprime x.val 107 := by
  have hxv : x.val ≠ 0 := by intro h0; exact hx (by rw [← ZMod.natCast_zmod_val x, h0]; rfl)
  by_cases h0 : x.val < 54
  · exact zmod107_cop_c0 ⟨x.val, h0⟩ hxv
  ·
    have hc := zmod107_cop_c1 ⟨x.val - 54, by have := x.val_lt; omega⟩
    have hv : x.val - 54 + 54 = x.val := by omega
    rwa [hv] at hc

private theorem zmod107_inv_exists (x : ZMod 107) (hx : x ≠ 0) : ∃ u : ZMod 107, u * x = 1 := by
  have hcop : Nat.Coprime x.val 107 := zmod107_coprime x hx
  have hgcd : (Nat.gcd x.val 107 : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
  refine ⟨(Nat.gcdA x.val 107 : ZMod 107), ?_⟩
  have hbez : (Nat.gcd x.val 107 : ℤ) = (x.val : ℤ) * Nat.gcdA x.val 107 + (107 : ℕ) * Nat.gcdB x.val 107 :=
    Nat.gcd_eq_gcd_ab x.val 107
  rw [hgcd] at hbez
  have hcast := congrArg (Int.cast : ℤ → ZMod 107) hbez
  have hL : ((107 : ℕ) : ZMod 107) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
             ZMod.natCast_zmod_val, hL, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod107_norm_ne_zero (a b : ZMod 107) (h : ¬ (a = 0 ∧ b = 0)) :
    a ^ 2 + b ^ 2 ≠ 0 := by
  intro hz
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := fun ha0 => h ⟨ha0, rfl⟩
    obtain ⟨u, hu⟩ := zmod107_inv_exists a ha
    have h1 : (1 : ZMod 107) = 0 := by
      calc (1 : ZMod 107) = (u * a) * (u * a) := by rw [hu, one_mul]
        _ = u ^ 2 * (a ^ 2 + 0 ^ 2) := by ring
        _ = 0 := by rw [hz, mul_zero]
    exact (by decide : (1 : ZMod 107) ≠ 0) h1
  · obtain ⟨u, hu⟩ := zmod107_inv_exists b hb
    have hq : (u * a) ^ 2 + 1 = 0 := by
      calc (u * a) ^ 2 + 1 = (u * a) ^ 2 + (u * b) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (a ^ 2 + b ^ 2) := by ring
        _ = 0 := by rw [hz, mul_zero]
    exact zmod107_char_ne_zero (u * a) hq

/-- `j = 1728` Safe Inert-Prime `l = 107` (`107 ≡ 3 mod 4`) `E[107]` `ℤ[i]`-Irreducibility & Free `G_4`-Orbits Theorem. -/
theorem j1728_inert_prime_107_e107_irreducibility
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ (k : ℤ) (P : G), (107 : ℤ) • P = 0 → φ P = k • P → P = 0) ∧
    (∀ (a b : ℤ) (P : G), (107 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((107 : ℤ) ∣ a ∧ (107 : ℤ) ∣ b) → P = 0) ∧
    (∀ P : G, (107 : ℤ) • P = 0 → P ≠ 0 →
      P ≠ φ P ∧ P ≠ -P ∧ P ≠ -φ P ∧
      φ P ≠ -P ∧ φ P ≠ -φ P ∧ -P ≠ -φ P) := by
  have hirred : ∀ (a b : ℤ) (P : G), (107 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((107 : ℤ) ∣ a ∧ (107 : ℤ) ∣ b) → P = 0 := by
    intro a b P h107P hrel hndiv
    have hnab : ¬ ((a : ZMod 107) = 0 ∧ (b : ZMod 107) = 0) := by
      rintro ⟨ha0, hb0⟩
      exact hndiv ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 107).mp ha0,
                   (ZMod.intCast_zmod_eq_zero_iff_dvd b 107).mp hb0⟩
    have hnorm_ne : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 107) ≠ 0 := by
      push_cast; exact zmod107_norm_ne_zero (a : ZMod 107) (b : ZMod 107) hnab
    obtain ⟨u, hu⟩ := zmod107_inv_exists ((a ^ 2 + b ^ 2 : ℤ) : ZMod 107) hnorm_ne
    set ui : ℤ := (u.val : ℤ)
    have hbez_zmod : ((ui * (a ^ 2 + b ^ 2) - 1 : ℤ) : ZMod 107) = 0 := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_one]
      have huval : (ui : ZMod 107) = u := by exact_mod_cast ZMod.natCast_zmod_val u
      rw [huval, hu, sub_self]
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 107).mp hbez_zmod
    have hbez : ui * (a ^ 2 + b ^ 2) = 1 + 107 * m := by omega
    have hnormP : (a ^ 2 + b ^ 2) • P = 0 := by
      have h1 : a • (a • P + b • φ P) - b • φ (a • P + b • φ P) = 0 := by
        rw [hrel, zsmul_zero, map_zero, zsmul_zero, sub_zero]
      rw [map_add, map_zsmul, map_zsmul, hcm P] at h1
      simp only [zsmul_add, zsmul_neg, ← mul_zsmul] at h1
      have h2 : (a ^ 2 + b ^ 2) • P = (a * a) • P + (a * b) • φ P - ((b * a) • φ P + -((b * b) • P)) := by
        have hP0 : (a * a) • P + (b * b) • P = (a ^ 2 + b ^ 2) • P := by
          rw [← add_zsmul]; congr 1; ring
        have hφ0 : (a * b) • φ P - (b * a) • φ P = 0 := by rw [mul_comm a b, sub_self]
        calc (a ^ 2 + b ^ 2) • P
            = ((a * a) • P + (b * b) • P) + ((a * b) • φ P - (b * a) • φ P) := by rw [hP0, hφ0, add_zero]
          _ = (a * a) • P + (a * b) • φ P - ((b * a) • φ P + -((b * b) • P)) := by abel
      rw [h2]; exact h1
    calc P = (1 : ℤ) • P := by rw [one_zsmul]
      _ = (1 + 107 * m) • P := by rw [add_zsmul, one_zsmul, mul_comm (107 : ℤ) m, mul_zsmul, h107P, zsmul_zero, add_zero]
      _ = (ui * (a ^ 2 + b ^ 2)) • P := by rw [hbez]
      _ = ui • ((a ^ 2 + b ^ 2) • P) := by rw [mul_zsmul]
      _ = 0 := by rw [hnormP, zsmul_zero]
  have heig : ∀ (k : ℤ) (P : G), (107 : ℤ) • P = 0 → φ P = k • P → P = 0 := by
    intro k P h107P hφ
    apply hirred k (-1) P h107P
    · rw [hφ, neg_one_zsmul]; abel
    · rintro ⟨_, hdiv⟩
      have hcast : ((-1 : ℤ) : ZMod 107) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-1) 107).mpr hdiv
      exact (by decide : ((-1 : ℤ) : ZMod 107) ≠ 0) hcast
  refine ⟨heig, hirred, ?_⟩
  intro P h107P hne
  have h1 : P ≠ φ P := fun h => hne (heig 1 P h107P (by rw [one_zsmul]; exact h.symm))
  have h2 : P ≠ -P := fun h => hne (hirred 2 0 P h107P
    (by rw [zero_zsmul, add_zero]; calc (2 : ℤ) • P = P + P := two_zsmul P
      _ = P + (-P) := by conv_rhs => rw [← h]
      _ = 0 := add_neg_cancel P)
    (by rintro ⟨hdiv, _⟩
        have hc : ((2 : ℤ) : ZMod 107) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 107).mpr hdiv
        exact (by decide : ((2 : ℤ) : ZMod 107) ≠ 0) hc))
  have h3 : P ≠ -φ P := fun h => hne (heig (-1) P h107P
    (by rw [neg_one_zsmul]; calc φ P = -(-φ P) := by abel
      _ = -P := by rw [← h]))
  have h4 : φ P ≠ -P := fun h => hne (heig (-1) P h107P (by rw [neg_one_zsmul]; exact h))
  have h5 : φ P ≠ -φ P := fun h => hne (by
    have h2phi : (2 : ℤ) • φ P = 0 := by
      calc (2 : ℤ) • φ P = φ P + φ P := two_zsmul (φ P)
        _ = φ P + (-φ P) := by conv_rhs => rw [← h]
        _ = 0 := add_neg_cancel (φ P)
    exact hirred 0 2 P h107P (by rw [zero_zsmul, zero_add]; exact h2phi)
      (by rintro ⟨_, hdiv⟩
          have hc : ((2 : ℤ) : ZMod 107) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 107).mpr hdiv
          exact (by decide : ((2 : ℤ) : ZMod 107) ≠ 0) hc))
  have h6 : -P ≠ -φ P := fun h => h1 (neg_inj.mp h)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end B75E_1

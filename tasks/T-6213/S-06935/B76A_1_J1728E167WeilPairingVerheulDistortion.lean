import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B76A_1

private theorem zmod167_char_c0 : ∀ x : Fin 56, (x.val : ZMod 167) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod167_char_c1 : ∀ x : Fin 56, ((x.val + 56 : ℕ) : ZMod 167) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod167_char_c2 : ∀ x : Fin 55, ((x.val + 112 : ℕ) : ZMod 167) ^ 2 + 1 ≠ 0 := by decide

private theorem zmod167_char_ne_zero (t : ZMod 167) : t ^ 2 + 1 ≠ 0 := by
  by_cases h0 : t.val < 56
  · simpa [ZMod.natCast_zmod_val] using zmod167_char_c0 ⟨t.val, h0⟩
  ·
    by_cases h1 : t.val < 112
    · have hc := zmod167_char_c1 ⟨t.val - 56, by omega⟩
      have hv : t.val - 56 + 56 = t.val := by omega
      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
    ·
      have hc := zmod167_char_c2 ⟨t.val - 112, by have := t.val_lt; omega⟩
      have hv : t.val - 112 + 112 = t.val := by omega
      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc

private theorem zmod167_cop_c0 : ∀ x : Fin 56, x.val ≠ 0 → Nat.Coprime x.val 167 := by decide
private theorem zmod167_cop_c1 : ∀ x : Fin 56, Nat.Coprime (x.val + 56) 167 := by decide
private theorem zmod167_cop_c2 : ∀ x : Fin 55, Nat.Coprime (x.val + 112) 167 := by decide

private theorem zmod167_coprime (x : ZMod 167) (hx : x ≠ 0) : Nat.Coprime x.val 167 := by
  have hxv : x.val ≠ 0 := by intro h0; exact hx (by rw [← ZMod.natCast_zmod_val x, h0]; rfl)
  by_cases h0 : x.val < 56
  · exact zmod167_cop_c0 ⟨x.val, h0⟩ hxv
  ·
    by_cases h1 : x.val < 112
    · have hc := zmod167_cop_c1 ⟨x.val - 56, by omega⟩
      have hv : x.val - 56 + 56 = x.val := by omega
      rwa [hv] at hc
    ·
      have hc := zmod167_cop_c2 ⟨x.val - 112, by have := x.val_lt; omega⟩
      have hv : x.val - 112 + 112 = x.val := by omega
      rwa [hv] at hc

private theorem zmod167_inv_exists (x : ZMod 167) (hx : x ≠ 0) : ∃ u : ZMod 167, u * x = 1 := by
  have hcop : Nat.Coprime x.val 167 := zmod167_coprime x hx
  have hgcd : (Nat.gcd x.val 167 : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
  refine ⟨(Nat.gcdA x.val 167 : ZMod 167), ?_⟩
  have hbez : (Nat.gcd x.val 167 : ℤ) = (x.val : ℤ) * Nat.gcdA x.val 167 + (167 : ℕ) * Nat.gcdB x.val 167 :=
    Nat.gcd_eq_gcd_ab x.val 167
  rw [hgcd] at hbez
  have hcast := congrArg (Int.cast : ℤ → ZMod 167) hbez
  have hL : ((167 : ℕ) : ZMod 167) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
             ZMod.natCast_zmod_val, hL, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod167_norm_zero (x y : ZMod 167) (h : x ^ 2 + y ^ 2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    by_cases hx : x = 0
    · exact ⟨hx, rfl⟩
    · exfalso
      obtain ⟨u, hu⟩ := zmod167_inv_exists x hx
      have h1 : (1 : ZMod 167) = 0 := by
        calc (1 : ZMod 167) = (u * x) * (u * x) := by rw [hu, one_mul]
          _ = u ^ 2 * (x ^ 2 + 0 ^ 2) := by ring
          _ = 0 := by rw [h, mul_zero]
      exact (by decide : (1 : ZMod 167) ≠ 0) h1
  · exfalso
    obtain ⟨u, hu⟩ := zmod167_inv_exists y hy
    have hq : (u * x) ^ 2 + 1 = 0 := by
      calc (u * x) ^ 2 + 1 = (u * x) ^ 2 + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 + y ^ 2) := by ring
        _ = 0 := by rw [h, mul_zero]
    exact zmod167_char_ne_zero (u * x) hq

/-- `j = 1728` Safe Inert-Prime `l = 167` (`167 ≡ 3 mod 4`) Symplectic Weil Pairing Verheul Distortion Theorem. -/
theorem j1728_e167_weil_pairing_verheul_distortion
    {G M : Type*} [AddCommGroup G] [CommGroup M]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P)
    (e : G → G → M)
    (halt : ∀ P : G, e P P = 1)
    (haddL : ∀ P Q R : G, e (P + Q) R = e P R * e Q R)
    (haddR : ∀ P Q R : G, e P (Q + R) = e P Q * e P R)
    (hsmulL : ∀ (k : ℤ) (P Q : G), e (k • P) Q = (e P Q) ^ k)
    (hsmulR : ∀ (k : ℤ) (P Q : G), e P (k • Q) = (e P Q) ^ k)
    (hadj : ∀ P Q : G, e (φ P) Q = e P (-φ Q)) :
    (∀ P Q : G, e (φ P) (φ Q) = e P Q) ∧
    (∀ (P0 : G) (a b : ℤ),
      e (a • P0 + b • φ P0) (φ (a • P0 + b • φ P0)) = (e P0 (φ P0)) ^ (a ^ 2 + b ^ 2)) ∧
    (∀ (P0 : G), (∀ k : ℤ, (e P0 (φ P0)) ^ k = 1 ↔ (167 : ℤ) ∣ k) →
      ∀ a b : ℤ,
        e (a • P0 + b • φ P0) (φ (a • P0 + b • φ P0)) = 1 ↔ (167 : ℤ) ∣ a ∧ (167 : ℤ) ∣ b) := by
  have hskew : ∀ P Q : G, e Q P = (e P Q)⁻¹ := fun P Q => by
    have h1 : e (P + Q) (P + Q) = 1 := halt (P + Q)
    rw [haddL, haddR, haddR, halt P, halt Q, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hisom : ∀ P Q : G, e (φ P) (φ Q) = e P Q := fun P Q => by
    rw [hadj P (φ Q), hcm Q, neg_neg]
  have hself : ∀ (P0 : G) (a b : ℤ),
      e (a • P0 + b • φ P0) (φ (a • P0 + b • φ P0)) = (e P0 (φ P0)) ^ (a ^ 2 + b ^ 2) := by
    intro P0 a b
    have hphi : φ (a • P0 + b • φ P0) = (-b) • P0 + a • φ P0 := by
      rw [map_add, map_zsmul, map_zsmul, hcm P0, zsmul_neg, neg_zsmul]; abel
    rw [hphi, haddL, haddR, haddR]
    simp only [hsmulL, hsmulR, halt P0, halt (φ P0), one_zpow, mul_one, one_mul]
    rw [hskew P0 (φ P0), inv_zpow, ← zpow_neg, ← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 1; ring
  refine ⟨hisom, hself, ?_⟩
  intro P0 hord a b
  rw [hself P0 a b, hord]
  constructor
  · intro hdiv
    have hz : ((a : ZMod 167)) ^ 2 + ((b : ZMod 167)) ^ 2 = 0 := by
      have hcast : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 167) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 167).mpr hdiv
      push_cast at hcast; exact hcast
    obtain ⟨ha0, hb0⟩ := zmod167_norm_zero (a : ZMod 167) (b : ZMod 167) hz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 167).mp ha0, (ZMod.intCast_zmod_eq_zero_iff_dvd b 167).mp hb0⟩
  · rintro ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩⟩
    exact ⟨167 * (ka ^ 2 + kb ^ 2), by ring⟩

end B76A_1

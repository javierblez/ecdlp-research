import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B73A_1

private theorem zmod139_char_c0 : ∀ x : Fin 47, (x.val : ZMod 139) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod139_char_c1 : ∀ x : Fin 47, ((x.val + 47 : ℕ) : ZMod 139) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod139_char_c2 : ∀ x : Fin 45, ((x.val + 94 : ℕ) : ZMod 139) ^ 2 + 1 ≠ 0 := by decide

private theorem zmod139_char_ne_zero (t : ZMod 139) : t ^ 2 + 1 ≠ 0 := by
  by_cases h0 : t.val < 47
  · simpa [ZMod.natCast_zmod_val] using zmod139_char_c0 ⟨t.val, h0⟩
  ·
    by_cases h1 : t.val < 94
    · have hc := zmod139_char_c1 ⟨t.val - 47, by omega⟩
      have hv : t.val - 47 + 47 = t.val := by omega
      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
    ·
      have hc := zmod139_char_c2 ⟨t.val - 94, by have := t.val_lt; omega⟩
      have hv : t.val - 94 + 94 = t.val := by omega
      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc

private theorem zmod139_cop_c0 : ∀ x : Fin 47, x.val ≠ 0 → Nat.Coprime x.val 139 := by decide
private theorem zmod139_cop_c1 : ∀ x : Fin 47, Nat.Coprime (x.val + 47) 139 := by decide
private theorem zmod139_cop_c2 : ∀ x : Fin 45, Nat.Coprime (x.val + 94) 139 := by decide

private theorem zmod139_coprime (x : ZMod 139) (hx : x ≠ 0) : Nat.Coprime x.val 139 := by
  have hxv : x.val ≠ 0 := by intro h0; exact hx (by rw [← ZMod.natCast_zmod_val x, h0]; rfl)
  by_cases h0 : x.val < 47
  · exact zmod139_cop_c0 ⟨x.val, h0⟩ hxv
  ·
    by_cases h1 : x.val < 94
    · have hc := zmod139_cop_c1 ⟨x.val - 47, by omega⟩
      have hv : x.val - 47 + 47 = x.val := by omega
      rwa [hv] at hc
    ·
      have hc := zmod139_cop_c2 ⟨x.val - 94, by have := x.val_lt; omega⟩
      have hv : x.val - 94 + 94 = x.val := by omega
      rwa [hv] at hc

private theorem zmod139_inv_exists (x : ZMod 139) (hx : x ≠ 0) : ∃ u : ZMod 139, u * x = 1 := by
  have hcop : Nat.Coprime x.val 139 := zmod139_coprime x hx
  have hgcd : (Nat.gcd x.val 139 : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
  refine ⟨(Nat.gcdA x.val 139 : ZMod 139), ?_⟩
  have hbez : (Nat.gcd x.val 139 : ℤ) = (x.val : ℤ) * Nat.gcdA x.val 139 + (139 : ℕ) * Nat.gcdB x.val 139 :=
    Nat.gcd_eq_gcd_ab x.val 139
  rw [hgcd] at hbez
  have hcast := congrArg (Int.cast : ℤ → ZMod 139) hbez
  have hL : ((139 : ℕ) : ZMod 139) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
             ZMod.natCast_zmod_val, hL, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod139_norm_zero (x y : ZMod 139) (h : x ^ 2 + y ^ 2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    by_cases hx : x = 0
    · exact ⟨hx, rfl⟩
    · exfalso
      obtain ⟨u, hu⟩ := zmod139_inv_exists x hx
      have h1 : (1 : ZMod 139) = 0 := by
        calc (1 : ZMod 139) = (u * x) * (u * x) := by rw [hu, one_mul]
          _ = u ^ 2 * (x ^ 2 + 0 ^ 2) := by ring
          _ = 0 := by rw [h, mul_zero]
      exact (by decide : (1 : ZMod 139) ≠ 0) h1
  · exfalso
    obtain ⟨u, hu⟩ := zmod139_inv_exists y hy
    have hq : (u * x) ^ 2 + 1 = 0 := by
      calc (u * x) ^ 2 + 1 = (u * x) ^ 2 + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 + y ^ 2) := by ring
        _ = 0 := by rw [h, mul_zero]
    exact zmod139_char_ne_zero (u * x) hq

/-- `j = 1728`  Inert-Prime `l = 139` (`139 ≡ 3 mod 4`) Symplectic Weil Pairing Verheul Distortion Theorem. -/
theorem j1728_e139_weil_pairing_verheul_distortion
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
    (∀ (P0 : G), (∀ k : ℤ, (e P0 (φ P0)) ^ k = 1 ↔ (139 : ℤ) ∣ k) →
      ∀ a b : ℤ,
        e (a • P0 + b • φ P0) (φ (a • P0 + b • φ P0)) = 1 ↔ (139 : ℤ) ∣ a ∧ (139 : ℤ) ∣ b) := by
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
    have hz : ((a : ZMod 139)) ^ 2 + ((b : ZMod 139)) ^ 2 = 0 := by
      have hcast : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 139) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 139).mpr hdiv
      push_cast at hcast; exact hcast
    obtain ⟨ha0, hb0⟩ := zmod139_norm_zero (a : ZMod 139) (b : ZMod 139) hz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 139).mp ha0, (ZMod.intCast_zmod_eq_zero_iff_dvd b 139).mp hb0⟩
  · rintro ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩⟩
    exact ⟨139 * (ka ^ 2 + kb ^ 2), by ring⟩

end B73A_1

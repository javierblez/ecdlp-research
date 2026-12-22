import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B71D_1

private theorem zmod251_char_c0 : ∀ x : Fin 51, (x.val : ZMod 251) ^ 2 + (x.val : ZMod 251) + 1 ≠ 0 := by decide
private theorem zmod251_char_c1 : ∀ x : Fin 51, ((x.val + 51 : ℕ) : ZMod 251) ^ 2 + ((x.val + 51 : ℕ) : ZMod 251) + 1 ≠ 0 := by decide
private theorem zmod251_char_c2 : ∀ x : Fin 51, ((x.val + 102 : ℕ) : ZMod 251) ^ 2 + ((x.val + 102 : ℕ) : ZMod 251) + 1 ≠ 0 := by decide
private theorem zmod251_char_c3 : ∀ x : Fin 51, ((x.val + 153 : ℕ) : ZMod 251) ^ 2 + ((x.val + 153 : ℕ) : ZMod 251) + 1 ≠ 0 := by decide
private theorem zmod251_char_c4 : ∀ x : Fin 47, ((x.val + 204 : ℕ) : ZMod 251) ^ 2 + ((x.val + 204 : ℕ) : ZMod 251) + 1 ≠ 0 := by decide

private theorem zmod251_char_ne_zero (t : ZMod 251) : t ^ 2 + t + 1 ≠ 0 := by
  by_cases h0 : t.val < 51
  · simpa [ZMod.natCast_zmod_val] using zmod251_char_c0 ⟨t.val, h0⟩
  ·
    by_cases h1 : t.val < 102
    · have hc := zmod251_char_c1 ⟨t.val - 51, by omega⟩
      have hv : t.val - 51 + 51 = t.val := by omega
      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
    ·
      by_cases h2 : t.val < 153
      · have hc := zmod251_char_c2 ⟨t.val - 102, by omega⟩
        have hv : t.val - 102 + 102 = t.val := by omega
        rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
      ·
        by_cases h3 : t.val < 204
        · have hc := zmod251_char_c3 ⟨t.val - 153, by omega⟩
          have hv : t.val - 153 + 153 = t.val := by omega
          rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
        ·
          have hc := zmod251_char_c4 ⟨t.val - 204, by have := t.val_lt; omega⟩
          have hv : t.val - 204 + 204 = t.val := by omega
          rw [hv, ZMod.natCast_zmod_val] at hc; exact hc

private theorem zmod251_cop_c0 : ∀ x : Fin 51, x.val ≠ 0 → Nat.Coprime x.val 251 := by decide
private theorem zmod251_cop_c1 : ∀ x : Fin 51, Nat.Coprime (x.val + 51) 251 := by decide
private theorem zmod251_cop_c2 : ∀ x : Fin 51, Nat.Coprime (x.val + 102) 251 := by decide
private theorem zmod251_cop_c3 : ∀ x : Fin 51, Nat.Coprime (x.val + 153) 251 := by decide
private theorem zmod251_cop_c4 : ∀ x : Fin 47, Nat.Coprime (x.val + 204) 251 := by decide

private theorem zmod251_coprime (x : ZMod 251) (hx : x ≠ 0) : Nat.Coprime x.val 251 := by
  have hxv : x.val ≠ 0 := by intro h0; exact hx (by rw [← ZMod.natCast_zmod_val x, h0]; rfl)
  by_cases h0 : x.val < 51
  · exact zmod251_cop_c0 ⟨x.val, h0⟩ hxv
  ·
    by_cases h1 : x.val < 102
    · have hc := zmod251_cop_c1 ⟨x.val - 51, by omega⟩
      have hv : x.val - 51 + 51 = x.val := by omega
      rwa [hv] at hc
    ·
      by_cases h2 : x.val < 153
      · have hc := zmod251_cop_c2 ⟨x.val - 102, by omega⟩
        have hv : x.val - 102 + 102 = x.val := by omega
        rwa [hv] at hc
      ·
        by_cases h3 : x.val < 204
        · have hc := zmod251_cop_c3 ⟨x.val - 153, by omega⟩
          have hv : x.val - 153 + 153 = x.val := by omega
          rwa [hv] at hc
        ·
          have hc := zmod251_cop_c4 ⟨x.val - 204, by have := x.val_lt; omega⟩
          have hv : x.val - 204 + 204 = x.val := by omega
          rwa [hv] at hc

private theorem zmod251_inv_exists (x : ZMod 251) (hx : x ≠ 0) : ∃ u : ZMod 251, u * x = 1 := by
  have hcop : Nat.Coprime x.val 251 := zmod251_coprime x hx
  have hgcd : (Nat.gcd x.val 251 : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
  refine ⟨(Nat.gcdA x.val 251 : ZMod 251), ?_⟩
  have hbez : (Nat.gcd x.val 251 : ℤ) = (x.val : ℤ) * Nat.gcdA x.val 251 + (251 : ℕ) * Nat.gcdB x.val 251 :=
    Nat.gcd_eq_gcd_ab x.val 251
  rw [hgcd] at hbez
  have hcast := congrArg (Int.cast : ℤ → ZMod 251) hbez
  have hL : ((251 : ℕ) : ZMod 251) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
             ZMod.natCast_zmod_val, hL, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod251_norm_zero (x y : ZMod 251) (h : x ^ 2 - x * y + y ^ 2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    by_cases hx : x = 0
    · exact ⟨hx, rfl⟩
    · exfalso
      obtain ⟨u, hu⟩ := zmod251_inv_exists x hx
      have h1 : (1 : ZMod 251) = 0 := by
        calc (1 : ZMod 251) = (u * x) * (u * x) := by rw [hu, one_mul]
          _ = u ^ 2 * (x ^ 2 - x * 0 + 0 ^ 2) := by ring
          _ = 0 := by rw [h, mul_zero]
      exact (by decide : (1 : ZMod 251) ≠ 0) h1
  · exfalso
    obtain ⟨u, hu⟩ := zmod251_inv_exists y hy
    have hq : (-(u * x)) ^ 2 + (-(u * x)) + 1 = 0 := by
      calc (-(u * x)) ^ 2 + (-(u * x)) + 1
          = (u * x) ^ 2 - (u * x) * (u * y) + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 - x * y + y ^ 2) := by ring
        _ = 0 := by rw [h, mul_zero]
    exact zmod251_char_ne_zero (-(u * x)) hq

/-- `j = 0`  Inert-Prime `l = 251` (`251 ≡ 2 mod 3`) Symplectic Weil Pairing Verheul Distortion Theorem. -/
theorem j0_e251_weil_pairing_verheul_distortion
    {G M : Type*} [AddCommGroup G] [CommGroup M]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0)
    (e : G → G → M)
    (halt : ∀ P : G, e P P = 1)
    (haddL : ∀ P Q R : G, e (P + Q) R = e P R * e Q R)
    (haddR : ∀ P Q R : G, e P (Q + R) = e P Q * e P R)
    (hsmulL : ∀ (k : ℤ) (P Q : G), e (k • P) Q = (e P Q) ^ k)
    (hsmulR : ∀ (k : ℤ) (P Q : G), e P (k • Q) = (e P Q) ^ k)
    (hadj : ∀ P Q : G, e (φ P) Q = e P (-Q - φ Q)) :
    (∀ P Q : G, e (φ P) (φ Q) = e P Q) ∧
    (∀ (P0 : G) (a b : ℤ),
      e (a • P0 + b • φ P0) (φ (a • P0 + b • φ P0)) = (e P0 (φ P0)) ^ (a ^ 2 - a * b + b ^ 2)) ∧
    (∀ (P0 : G), (∀ k : ℤ, (e P0 (φ P0)) ^ k = 1 ↔ (251 : ℤ) ∣ k) →
      ∀ a b : ℤ,
        e (a • P0 + b • φ P0) (φ (a • P0 + b • φ P0)) = 1 ↔ (251 : ℤ) ∣ a ∧ (251 : ℤ) ∣ b) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hskew : ∀ P Q : G, e Q P = (e P Q)⁻¹ := fun P Q => by
    have h1 : e (P + Q) (P + Q) = 1 := halt (P + Q)
    rw [haddL, haddR, haddR, halt P, halt Q, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hisom : ∀ P Q : G, e (φ P) (φ Q) = e P Q := fun P Q => by
    rw [hadj P (φ Q), hφ2 Q]
    congr 1; abel
  have hself : ∀ (P0 : G) (a b : ℤ),
      e (a • P0 + b • φ P0) (φ (a • P0 + b • φ P0)) = (e P0 (φ P0)) ^ (a ^ 2 - a * b + b ^ 2) := by
    intro P0 a b
    have hphi : φ (a • P0 + b • φ P0) = (-b) • P0 + (a - b) • φ P0 := by
      rw [map_add, map_zsmul, map_zsmul, hφ2 P0, zsmul_sub, zsmul_neg, sub_zsmul, neg_zsmul]; abel
    rw [hphi, haddL, haddR, haddR]
    simp only [hsmulL, hsmulR, halt P0, halt (φ P0), one_zpow, mul_one, one_mul]
    rw [hskew P0 (φ P0), inv_zpow, ← zpow_neg, ← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 1; ring
  refine ⟨hisom, hself, ?_⟩
  intro P0 hord a b
  rw [hself P0 a b, hord]
  constructor
  · intro hdiv
    have hz : ((a : ZMod 251)) ^ 2 - (a : ZMod 251) * (b : ZMod 251) + ((b : ZMod 251)) ^ 2 = 0 := by
      have hcast : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 251) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 251).mpr hdiv
      push_cast at hcast; exact hcast
    obtain ⟨ha0, hb0⟩ := zmod251_norm_zero (a : ZMod 251) (b : ZMod 251) hz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 251).mp ha0, (ZMod.intCast_zmod_eq_zero_iff_dvd b 251).mp hb0⟩
  · rintro ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩⟩
    exact ⟨251 * (ka ^ 2 - ka * kb + kb ^ 2), by ring⟩

end B71D_1

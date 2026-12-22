import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B87A_1

private theorem zmod283_char_c0 : ∀ x : Fin 64, (x.val : ZMod 283) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod283_char_c1 : ∀ x : Fin 64, ((x.val + 64 : ℕ) : ZMod 283) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod283_char_c2 : ∀ x : Fin 64, ((x.val + 128 : ℕ) : ZMod 283) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod283_char_c3 : ∀ x : Fin 64, ((x.val + 192 : ℕ) : ZMod 283) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod283_char_c4 : ∀ x : Fin 27, ((x.val + 256 : ℕ) : ZMod 283) ^ 2 + 1 ≠ 0 := by decide

private theorem zmod283_char_ne_zero (t : ZMod 283) : t ^ 2 + 1 ≠ 0 := by
  by_cases h0 : t.val < 64
  · simpa [ZMod.natCast_zmod_val] using zmod283_char_c0 ⟨t.val, h0⟩
  ·
    by_cases h1 : t.val < 128
    · have hc := zmod283_char_c1 ⟨t.val - 64, by omega⟩
      have hv : t.val - 64 + 64 = t.val := by omega
      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
    ·
      by_cases h2 : t.val < 192
      · have hc := zmod283_char_c2 ⟨t.val - 128, by omega⟩
        have hv : t.val - 128 + 128 = t.val := by omega
        rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
      ·
        by_cases h3 : t.val < 256
        · have hc := zmod283_char_c3 ⟨t.val - 192, by omega⟩
          have hv : t.val - 192 + 192 = t.val := by omega
          rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
        ·
          have hc := zmod283_char_c4 ⟨t.val - 256, by have := t.val_lt; omega⟩
          have hv : t.val - 256 + 256 = t.val := by omega
          rw [hv, ZMod.natCast_zmod_val] at hc; exact hc

private theorem zmod283_cop_c0 : ∀ x : Fin 64, x.val ≠ 0 → Nat.Coprime x.val 283 := by decide
private theorem zmod283_cop_c1 : ∀ x : Fin 64, Nat.Coprime (x.val + 64) 283 := by decide
private theorem zmod283_cop_c2 : ∀ x : Fin 64, Nat.Coprime (x.val + 128) 283 := by decide
private theorem zmod283_cop_c3 : ∀ x : Fin 64, Nat.Coprime (x.val + 192) 283 := by decide
private theorem zmod283_cop_c4 : ∀ x : Fin 27, Nat.Coprime (x.val + 256) 283 := by decide

private theorem zmod283_coprime (x : ZMod 283) (hx : x ≠ 0) : Nat.Coprime x.val 283 := by
  have hxv : x.val ≠ 0 := by intro h0; exact hx (by rw [← ZMod.natCast_zmod_val x, h0]; rfl)
  by_cases h0 : x.val < 64
  · exact zmod283_cop_c0 ⟨x.val, h0⟩ hxv
  ·
    by_cases h1 : x.val < 128
    · have hc := zmod283_cop_c1 ⟨x.val - 64, by omega⟩
      have hv : x.val - 64 + 64 = x.val := by omega
      rwa [hv] at hc
    ·
      by_cases h2 : x.val < 192
      · have hc := zmod283_cop_c2 ⟨x.val - 128, by omega⟩
        have hv : x.val - 128 + 128 = x.val := by omega
        rwa [hv] at hc
      ·
        by_cases h3 : x.val < 256
        · have hc := zmod283_cop_c3 ⟨x.val - 192, by omega⟩
          have hv : x.val - 192 + 192 = x.val := by omega
          rwa [hv] at hc
        ·
          have hc := zmod283_cop_c4 ⟨x.val - 256, by have := x.val_lt; omega⟩
          have hv : x.val - 256 + 256 = x.val := by omega
          rwa [hv] at hc

private theorem zmod283_inv_exists (x : ZMod 283) (hx : x ≠ 0) : ∃ u : ZMod 283, u * x = 1 := by
  have hcop : Nat.Coprime x.val 283 := zmod283_coprime x hx
  have hgcd : (Nat.gcd x.val 283 : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
  refine ⟨(Nat.gcdA x.val 283 : ZMod 283), ?_⟩
  have hbez : (Nat.gcd x.val 283 : ℤ) = (x.val : ℤ) * Nat.gcdA x.val 283 + (283 : ℕ) * Nat.gcdB x.val 283 :=
    Nat.gcd_eq_gcd_ab x.val 283
  rw [hgcd] at hbez
  have hcast := congrArg (Int.cast : ℤ → ZMod 283) hbez
  have hL : ((283 : ℕ) : ZMod 283) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
             ZMod.natCast_zmod_val, hL, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod283_norm_zero (x y : ZMod 283) (h : x ^ 2 + y ^ 2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    by_cases hx : x = 0
    · exact ⟨hx, rfl⟩
    · exfalso
      obtain ⟨u, hu⟩ := zmod283_inv_exists x hx
      have h1 : (1 : ZMod 283) = 0 := by
        calc (1 : ZMod 283) = (u * x) * (u * x) := by rw [hu, one_mul]
          _ = u ^ 2 * (x ^ 2 + 0 ^ 2) := by ring
          _ = 0 := by rw [h, mul_zero]
      exact (by decide : (1 : ZMod 283) ≠ 0) h1
  · exfalso
    obtain ⟨u, hu⟩ := zmod283_inv_exists y hy
    have hq : (u * x) ^ 2 + 1 = 0 := by
      calc (u * x) ^ 2 + 1 = (u * x) ^ 2 + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 + y ^ 2) := by ring
        _ = 0 := by rw [h, mul_zero]
    exact zmod283_char_ne_zero (u * x) hq

/-- `j = 1728`  Inert-Prime `l = 283` (`283 ≡ 3 mod 4`) Symplectic Weil Pairing Verheul Distortion Theorem. -/
theorem j1728_e283_weil_pairing_verheul_distortion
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
    (∀ (P0 : G), (∀ k : ℤ, (e P0 (φ P0)) ^ k = 1 ↔ (283 : ℤ) ∣ k) →
      ∀ a b : ℤ,
        e (a • P0 + b • φ P0) (φ (a • P0 + b • φ P0)) = 1 ↔ (283 : ℤ) ∣ a ∧ (283 : ℤ) ∣ b) := by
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
    have hz : ((a : ZMod 283)) ^ 2 + ((b : ZMod 283)) ^ 2 = 0 := by
      have hcast : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 283) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 283).mpr hdiv
      push_cast at hcast; exact hcast
    obtain ⟨ha0, hb0⟩ := zmod283_norm_zero (a : ZMod 283) (b : ZMod 283) hz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 283).mp ha0, (ZMod.intCast_zmod_eq_zero_iff_dvd b 283).mp hb0⟩
  · rintro ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩⟩
    exact ⟨283 * (ka ^ 2 + kb ^ 2), by ring⟩

end B87A_1

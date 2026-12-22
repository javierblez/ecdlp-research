import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B91D_1

private theorem zmod479_char_c0 : ∀ x : Fin 64, (x.val : ZMod 479) ^ 2 + (x.val : ZMod 479) + 1 ≠ 0 := by decide
private theorem zmod479_char_c1 : ∀ x : Fin 64, ((x.val + 64 : ℕ) : ZMod 479) ^ 2 + ((x.val + 64 : ℕ) : ZMod 479) + 1 ≠ 0 := by decide
private theorem zmod479_char_c2 : ∀ x : Fin 64, ((x.val + 128 : ℕ) : ZMod 479) ^ 2 + ((x.val + 128 : ℕ) : ZMod 479) + 1 ≠ 0 := by decide
private theorem zmod479_char_c3 : ∀ x : Fin 64, ((x.val + 192 : ℕ) : ZMod 479) ^ 2 + ((x.val + 192 : ℕ) : ZMod 479) + 1 ≠ 0 := by decide
private theorem zmod479_char_c4 : ∀ x : Fin 64, ((x.val + 256 : ℕ) : ZMod 479) ^ 2 + ((x.val + 256 : ℕ) : ZMod 479) + 1 ≠ 0 := by decide
private theorem zmod479_char_c5 : ∀ x : Fin 64, ((x.val + 320 : ℕ) : ZMod 479) ^ 2 + ((x.val + 320 : ℕ) : ZMod 479) + 1 ≠ 0 := by decide
private theorem zmod479_char_c6 : ∀ x : Fin 64, ((x.val + 384 : ℕ) : ZMod 479) ^ 2 + ((x.val + 384 : ℕ) : ZMod 479) + 1 ≠ 0 := by decide
private theorem zmod479_char_c7 : ∀ x : Fin 31, ((x.val + 448 : ℕ) : ZMod 479) ^ 2 + ((x.val + 448 : ℕ) : ZMod 479) + 1 ≠ 0 := by decide

private theorem zmod479_char_ne_zero (t : ZMod 479) : t ^ 2 + t + 1 ≠ 0 := by
  by_cases h0 : t.val < 64
  · simpa [ZMod.natCast_zmod_val] using zmod479_char_c0 ⟨t.val, h0⟩
  ·
    by_cases h1 : t.val < 128
    · have hc := zmod479_char_c1 ⟨t.val - 64, by omega⟩
      have hv : t.val - 64 + 64 = t.val := by omega
      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
    ·
      by_cases h2 : t.val < 192
      · have hc := zmod479_char_c2 ⟨t.val - 128, by omega⟩
        have hv : t.val - 128 + 128 = t.val := by omega
        rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
      ·
        by_cases h3 : t.val < 256
        · have hc := zmod479_char_c3 ⟨t.val - 192, by omega⟩
          have hv : t.val - 192 + 192 = t.val := by omega
          rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
        ·
          by_cases h4 : t.val < 320
          · have hc := zmod479_char_c4 ⟨t.val - 256, by omega⟩
            have hv : t.val - 256 + 256 = t.val := by omega
            rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
          ·
            by_cases h5 : t.val < 384
            · have hc := zmod479_char_c5 ⟨t.val - 320, by omega⟩
              have hv : t.val - 320 + 320 = t.val := by omega
              rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
            ·
              by_cases h6 : t.val < 448
              · have hc := zmod479_char_c6 ⟨t.val - 384, by omega⟩
                have hv : t.val - 384 + 384 = t.val := by omega
                rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
              ·
                have hc := zmod479_char_c7 ⟨t.val - 448, by have := t.val_lt; omega⟩
                have hv : t.val - 448 + 448 = t.val := by omega
                rw [hv, ZMod.natCast_zmod_val] at hc; exact hc

private theorem zmod479_cop_c0 : ∀ x : Fin 64, x.val ≠ 0 → Nat.Coprime x.val 479 := by decide
private theorem zmod479_cop_c1 : ∀ x : Fin 64, Nat.Coprime (x.val + 64) 479 := by decide
private theorem zmod479_cop_c2 : ∀ x : Fin 64, Nat.Coprime (x.val + 128) 479 := by decide
private theorem zmod479_cop_c3 : ∀ x : Fin 64, Nat.Coprime (x.val + 192) 479 := by decide
private theorem zmod479_cop_c4 : ∀ x : Fin 64, Nat.Coprime (x.val + 256) 479 := by decide
private theorem zmod479_cop_c5 : ∀ x : Fin 64, Nat.Coprime (x.val + 320) 479 := by decide
private theorem zmod479_cop_c6 : ∀ x : Fin 64, Nat.Coprime (x.val + 384) 479 := by decide
private theorem zmod479_cop_c7 : ∀ x : Fin 31, Nat.Coprime (x.val + 448) 479 := by decide

private theorem zmod479_coprime (x : ZMod 479) (hx : x ≠ 0) : Nat.Coprime x.val 479 := by
  have hxv : x.val ≠ 0 := by intro h0; exact hx (by rw [← ZMod.natCast_zmod_val x, h0]; rfl)
  by_cases h0 : x.val < 64
  · exact zmod479_cop_c0 ⟨x.val, h0⟩ hxv
  ·
    by_cases h1 : x.val < 128
    · have hc := zmod479_cop_c1 ⟨x.val - 64, by omega⟩
      have hv : x.val - 64 + 64 = x.val := by omega
      rwa [hv] at hc
    ·
      by_cases h2 : x.val < 192
      · have hc := zmod479_cop_c2 ⟨x.val - 128, by omega⟩
        have hv : x.val - 128 + 128 = x.val := by omega
        rwa [hv] at hc
      ·
        by_cases h3 : x.val < 256
        · have hc := zmod479_cop_c3 ⟨x.val - 192, by omega⟩
          have hv : x.val - 192 + 192 = x.val := by omega
          rwa [hv] at hc
        ·
          by_cases h4 : x.val < 320
          · have hc := zmod479_cop_c4 ⟨x.val - 256, by omega⟩
            have hv : x.val - 256 + 256 = x.val := by omega
            rwa [hv] at hc
          ·
            by_cases h5 : x.val < 384
            · have hc := zmod479_cop_c5 ⟨x.val - 320, by omega⟩
              have hv : x.val - 320 + 320 = x.val := by omega
              rwa [hv] at hc
            ·
              by_cases h6 : x.val < 448
              · have hc := zmod479_cop_c6 ⟨x.val - 384, by omega⟩
                have hv : x.val - 384 + 384 = x.val := by omega
                rwa [hv] at hc
              ·
                have hc := zmod479_cop_c7 ⟨x.val - 448, by have := x.val_lt; omega⟩
                have hv : x.val - 448 + 448 = x.val := by omega
                rwa [hv] at hc

private theorem zmod479_inv_exists (x : ZMod 479) (hx : x ≠ 0) : ∃ u : ZMod 479, u * x = 1 := by
  have hcop : Nat.Coprime x.val 479 := zmod479_coprime x hx
  have hgcd : (Nat.gcd x.val 479 : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
  refine ⟨(Nat.gcdA x.val 479 : ZMod 479), ?_⟩
  have hbez : (Nat.gcd x.val 479 : ℤ) = (x.val : ℤ) * Nat.gcdA x.val 479 + (479 : ℕ) * Nat.gcdB x.val 479 :=
    Nat.gcd_eq_gcd_ab x.val 479
  rw [hgcd] at hbez
  have hcast := congrArg (Int.cast : ℤ → ZMod 479) hbez
  have hL : ((479 : ℕ) : ZMod 479) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
             ZMod.natCast_zmod_val, hL, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod479_norm_zero (x y : ZMod 479) (h : x ^ 2 - x * y + y ^ 2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    by_cases hx : x = 0
    · exact ⟨hx, rfl⟩
    · exfalso
      obtain ⟨u, hu⟩ := zmod479_inv_exists x hx
      have h1 : (1 : ZMod 479) = 0 := by
        calc (1 : ZMod 479) = (u * x) * (u * x) := by rw [hu, one_mul]
          _ = u ^ 2 * (x ^ 2 - x * 0 + 0 ^ 2) := by ring
          _ = 0 := by rw [h, mul_zero]
      exact (by decide : (1 : ZMod 479) ≠ 0) h1
  · exfalso
    obtain ⟨u, hu⟩ := zmod479_inv_exists y hy
    have hq : (-(u * x)) ^ 2 + (-(u * x)) + 1 = 0 := by
      calc (-(u * x)) ^ 2 + (-(u * x)) + 1
          = (u * x) ^ 2 - (u * x) * (u * y) + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 - x * y + y ^ 2) := by ring
        _ = 0 := by rw [h, mul_zero]
    exact zmod479_char_ne_zero (-(u * x)) hq

/-- `j = 0` Safe  Inert-Prime `l = 479` (`479 ≡ 2 mod 3`) Symplectic Weil Pairing Verheul Distortion Theorem. -/
theorem j0_e479_weil_pairing_verheul_distortion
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
    (∀ (P0 : G), (∀ k : ℤ, (e P0 (φ P0)) ^ k = 1 ↔ (479 : ℤ) ∣ k) →
      ∀ a b : ℤ,
        e (a • P0 + b • φ P0) (φ (a • P0 + b • φ P0)) = 1 ↔ (479 : ℤ) ∣ a ∧ (479 : ℤ) ∣ b) := by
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
    have hz : ((a : ZMod 479)) ^ 2 - (a : ZMod 479) * (b : ZMod 479) + ((b : ZMod 479)) ^ 2 = 0 := by
      have hcast : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 479) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 479).mpr hdiv
      push_cast at hcast; exact hcast
    obtain ⟨ha0, hb0⟩ := zmod479_norm_zero (a : ZMod 479) (b : ZMod 479) hz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 479).mp ha0, (ZMod.intCast_zmod_eq_zero_iff_dvd b 479).mp hb0⟩
  · rintro ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩⟩
    exact ⟨479 * (ka ^ 2 - ka * kb + kb ^ 2), by ring⟩

end B91D_1

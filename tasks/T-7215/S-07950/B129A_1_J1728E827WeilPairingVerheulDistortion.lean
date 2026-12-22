import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B129A_1

private theorem zmod827_char_c0 : ∀ x : Fin 64, (x.val : ZMod 827) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod827_char_c1 : ∀ x : Fin 64, ((x.val + 64 : ℕ) : ZMod 827) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod827_char_c2 : ∀ x : Fin 64, ((x.val + 128 : ℕ) : ZMod 827) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod827_char_c3 : ∀ x : Fin 64, ((x.val + 192 : ℕ) : ZMod 827) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod827_char_c4 : ∀ x : Fin 64, ((x.val + 256 : ℕ) : ZMod 827) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod827_char_c5 : ∀ x : Fin 64, ((x.val + 320 : ℕ) : ZMod 827) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod827_char_c6 : ∀ x : Fin 64, ((x.val + 384 : ℕ) : ZMod 827) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod827_char_c7 : ∀ x : Fin 64, ((x.val + 448 : ℕ) : ZMod 827) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod827_char_c8 : ∀ x : Fin 64, ((x.val + 512 : ℕ) : ZMod 827) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod827_char_c9 : ∀ x : Fin 64, ((x.val + 576 : ℕ) : ZMod 827) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod827_char_c10 : ∀ x : Fin 64, ((x.val + 640 : ℕ) : ZMod 827) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod827_char_c11 : ∀ x : Fin 64, ((x.val + 704 : ℕ) : ZMod 827) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod827_char_c12 : ∀ x : Fin 59, ((x.val + 768 : ℕ) : ZMod 827) ^ 2 + 1 ≠ 0 := by decide

private theorem zmod827_char_ne_zero (t : ZMod 827) : t ^ 2 + 1 ≠ 0 := by
  by_cases h0 : t.val < 64
  · simpa [ZMod.natCast_zmod_val] using zmod827_char_c0 ⟨t.val, h0⟩
  ·
    by_cases h1 : t.val < 128
    · have hc := zmod827_char_c1 ⟨t.val - 64, by omega⟩
      have hv : t.val - 64 + 64 = t.val := by omega
      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
    ·
      by_cases h2 : t.val < 192
      · have hc := zmod827_char_c2 ⟨t.val - 128, by omega⟩
        have hv : t.val - 128 + 128 = t.val := by omega
        rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
      ·
        by_cases h3 : t.val < 256
        · have hc := zmod827_char_c3 ⟨t.val - 192, by omega⟩
          have hv : t.val - 192 + 192 = t.val := by omega
          rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
        ·
          by_cases h4 : t.val < 320
          · have hc := zmod827_char_c4 ⟨t.val - 256, by omega⟩
            have hv : t.val - 256 + 256 = t.val := by omega
            rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
          ·
            by_cases h5 : t.val < 384
            · have hc := zmod827_char_c5 ⟨t.val - 320, by omega⟩
              have hv : t.val - 320 + 320 = t.val := by omega
              rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
            ·
              by_cases h6 : t.val < 448
              · have hc := zmod827_char_c6 ⟨t.val - 384, by omega⟩
                have hv : t.val - 384 + 384 = t.val := by omega
                rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
              ·
                by_cases h7 : t.val < 512
                · have hc := zmod827_char_c7 ⟨t.val - 448, by omega⟩
                  have hv : t.val - 448 + 448 = t.val := by omega
                  rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
                ·
                  by_cases h8 : t.val < 576
                  · have hc := zmod827_char_c8 ⟨t.val - 512, by omega⟩
                    have hv : t.val - 512 + 512 = t.val := by omega
                    rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
                  ·
                    by_cases h9 : t.val < 640
                    · have hc := zmod827_char_c9 ⟨t.val - 576, by omega⟩
                      have hv : t.val - 576 + 576 = t.val := by omega
                      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
                    ·
                      by_cases h10 : t.val < 704
                      · have hc := zmod827_char_c10 ⟨t.val - 640, by omega⟩
                        have hv : t.val - 640 + 640 = t.val := by omega
                        rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
                      ·
                        by_cases h11 : t.val < 768
                        · have hc := zmod827_char_c11 ⟨t.val - 704, by omega⟩
                          have hv : t.val - 704 + 704 = t.val := by omega
                          rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
                        ·
                          have hc := zmod827_char_c12 ⟨t.val - 768, by have := t.val_lt; omega⟩
                          have hv : t.val - 768 + 768 = t.val := by omega
                          rw [hv, ZMod.natCast_zmod_val] at hc; exact hc

private theorem zmod827_cop_c0 : ∀ x : Fin 64, x.val ≠ 0 → Nat.Coprime x.val 827 := by decide
private theorem zmod827_cop_c1 : ∀ x : Fin 64, Nat.Coprime (x.val + 64) 827 := by decide
private theorem zmod827_cop_c2 : ∀ x : Fin 64, Nat.Coprime (x.val + 128) 827 := by decide
private theorem zmod827_cop_c3 : ∀ x : Fin 64, Nat.Coprime (x.val + 192) 827 := by decide
private theorem zmod827_cop_c4 : ∀ x : Fin 64, Nat.Coprime (x.val + 256) 827 := by decide
private theorem zmod827_cop_c5 : ∀ x : Fin 64, Nat.Coprime (x.val + 320) 827 := by decide
private theorem zmod827_cop_c6 : ∀ x : Fin 64, Nat.Coprime (x.val + 384) 827 := by decide
private theorem zmod827_cop_c7 : ∀ x : Fin 64, Nat.Coprime (x.val + 448) 827 := by decide
private theorem zmod827_cop_c8 : ∀ x : Fin 64, Nat.Coprime (x.val + 512) 827 := by decide
private theorem zmod827_cop_c9 : ∀ x : Fin 64, Nat.Coprime (x.val + 576) 827 := by decide
private theorem zmod827_cop_c10 : ∀ x : Fin 64, Nat.Coprime (x.val + 640) 827 := by decide
private theorem zmod827_cop_c11 : ∀ x : Fin 64, Nat.Coprime (x.val + 704) 827 := by decide
private theorem zmod827_cop_c12 : ∀ x : Fin 59, Nat.Coprime (x.val + 768) 827 := by decide

private theorem zmod827_coprime (x : ZMod 827) (hx : x ≠ 0) : Nat.Coprime x.val 827 := by
  have hxv : x.val ≠ 0 := by intro h0; exact hx (by rw [← ZMod.natCast_zmod_val x, h0]; rfl)
  by_cases h0 : x.val < 64
  · exact zmod827_cop_c0 ⟨x.val, h0⟩ hxv
  ·
    by_cases h1 : x.val < 128
    · have hc := zmod827_cop_c1 ⟨x.val - 64, by omega⟩
      have hv : x.val - 64 + 64 = x.val := by omega
      rwa [hv] at hc
    ·
      by_cases h2 : x.val < 192
      · have hc := zmod827_cop_c2 ⟨x.val - 128, by omega⟩
        have hv : x.val - 128 + 128 = x.val := by omega
        rwa [hv] at hc
      ·
        by_cases h3 : x.val < 256
        · have hc := zmod827_cop_c3 ⟨x.val - 192, by omega⟩
          have hv : x.val - 192 + 192 = x.val := by omega
          rwa [hv] at hc
        ·
          by_cases h4 : x.val < 320
          · have hc := zmod827_cop_c4 ⟨x.val - 256, by omega⟩
            have hv : x.val - 256 + 256 = x.val := by omega
            rwa [hv] at hc
          ·
            by_cases h5 : x.val < 384
            · have hc := zmod827_cop_c5 ⟨x.val - 320, by omega⟩
              have hv : x.val - 320 + 320 = x.val := by omega
              rwa [hv] at hc
            ·
              by_cases h6 : x.val < 448
              · have hc := zmod827_cop_c6 ⟨x.val - 384, by omega⟩
                have hv : x.val - 384 + 384 = x.val := by omega
                rwa [hv] at hc
              ·
                by_cases h7 : x.val < 512
                · have hc := zmod827_cop_c7 ⟨x.val - 448, by omega⟩
                  have hv : x.val - 448 + 448 = x.val := by omega
                  rwa [hv] at hc
                ·
                  by_cases h8 : x.val < 576
                  · have hc := zmod827_cop_c8 ⟨x.val - 512, by omega⟩
                    have hv : x.val - 512 + 512 = x.val := by omega
                    rwa [hv] at hc
                  ·
                    by_cases h9 : x.val < 640
                    · have hc := zmod827_cop_c9 ⟨x.val - 576, by omega⟩
                      have hv : x.val - 576 + 576 = x.val := by omega
                      rwa [hv] at hc
                    ·
                      by_cases h10 : x.val < 704
                      · have hc := zmod827_cop_c10 ⟨x.val - 640, by omega⟩
                        have hv : x.val - 640 + 640 = x.val := by omega
                        rwa [hv] at hc
                      ·
                        by_cases h11 : x.val < 768
                        · have hc := zmod827_cop_c11 ⟨x.val - 704, by omega⟩
                          have hv : x.val - 704 + 704 = x.val := by omega
                          rwa [hv] at hc
                        ·
                          have hc := zmod827_cop_c12 ⟨x.val - 768, by have := x.val_lt; omega⟩
                          have hv : x.val - 768 + 768 = x.val := by omega
                          rwa [hv] at hc

private theorem zmod827_inv_exists (x : ZMod 827) (hx : x ≠ 0) : ∃ u : ZMod 827, u * x = 1 := by
  have hcop : Nat.Coprime x.val 827 := zmod827_coprime x hx
  have hgcd : (Nat.gcd x.val 827 : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
  refine ⟨(Nat.gcdA x.val 827 : ZMod 827), ?_⟩
  have hbez : (Nat.gcd x.val 827 : ℤ) = (x.val : ℤ) * Nat.gcdA x.val 827 + (827 : ℕ) * Nat.gcdB x.val 827 :=
    Nat.gcd_eq_gcd_ab x.val 827
  rw [hgcd] at hbez
  have hcast := congrArg (Int.cast : ℤ → ZMod 827) hbez
  have hL : ((827 : ℕ) : ZMod 827) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
             ZMod.natCast_zmod_val, hL, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod827_norm_zero (x y : ZMod 827) (h : x ^ 2 + y ^ 2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    by_cases hx : x = 0
    · exact ⟨hx, rfl⟩
    · exfalso
      obtain ⟨u, hu⟩ := zmod827_inv_exists x hx
      have h1 : (1 : ZMod 827) = 0 := by
        calc (1 : ZMod 827) = (u * x) * (u * x) := by rw [hu, one_mul]
          _ = u ^ 2 * (x ^ 2 + 0 ^ 2) := by ring
          _ = 0 := by rw [h, mul_zero]
      exact (by decide : (1 : ZMod 827) ≠ 0) h1
  · exfalso
    obtain ⟨u, hu⟩ := zmod827_inv_exists y hy
    have hq : (u * x) ^ 2 + 1 = 0 := by
      calc (u * x) ^ 2 + 1 = (u * x) ^ 2 + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 + y ^ 2) := by ring
        _ = 0 := by rw [h, mul_zero]
    exact zmod827_char_ne_zero (u * x) hq

/-- `j = 1728` safe  Inert-Prime `l = 827` (`827 ≡ 3 mod 4`) Symplectic Weil Pairing Verheul Distortion Theorem. -/
theorem j1728_e827_weil_pairing_verheul_distortion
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
    (∀ (P0 : G), (∀ k : ℤ, (e P0 (φ P0)) ^ k = 1 ↔ (827 : ℤ) ∣ k) →
      ∀ a b : ℤ,
        e (a • P0 + b • φ P0) (φ (a • P0 + b • φ P0)) = 1 ↔ (827 : ℤ) ∣ a ∧ (827 : ℤ) ∣ b) := by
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
    have hz : ((a : ZMod 827)) ^ 2 + ((b : ZMod 827)) ^ 2 = 0 := by
      have hcast : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 827) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 827).mpr hdiv
      push_cast at hcast; exact hcast
    obtain ⟨ha0, hb0⟩ := zmod827_norm_zero (a : ZMod 827) (b : ZMod 827) hz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 827).mp ha0, (ZMod.intCast_zmod_eq_zero_iff_dvd b 827).mp hb0⟩
  · rintro ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩⟩
    exact ⟨827 * (ka ^ 2 + kb ^ 2), by ring⟩

end B129A_1

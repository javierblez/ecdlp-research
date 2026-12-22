import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B76D_1

private theorem zmod293_char_c0 : ∀ x : Fin 59, (x.val : ZMod 293) ^ 2 + (x.val : ZMod 293) + 1 ≠ 0 := by decide
private theorem zmod293_char_c1 : ∀ x : Fin 59, ((x.val + 59 : ℕ) : ZMod 293) ^ 2 + ((x.val + 59 : ℕ) : ZMod 293) + 1 ≠ 0 := by decide
private theorem zmod293_char_c2 : ∀ x : Fin 59, ((x.val + 118 : ℕ) : ZMod 293) ^ 2 + ((x.val + 118 : ℕ) : ZMod 293) + 1 ≠ 0 := by decide
private theorem zmod293_char_c3 : ∀ x : Fin 59, ((x.val + 177 : ℕ) : ZMod 293) ^ 2 + ((x.val + 177 : ℕ) : ZMod 293) + 1 ≠ 0 := by decide
private theorem zmod293_char_c4 : ∀ x : Fin 57, ((x.val + 236 : ℕ) : ZMod 293) ^ 2 + ((x.val + 236 : ℕ) : ZMod 293) + 1 ≠ 0 := by decide

private theorem zmod293_char_ne_zero (t : ZMod 293) : t ^ 2 + t + 1 ≠ 0 := by
  by_cases h0 : t.val < 59
  · simpa [ZMod.natCast_zmod_val] using zmod293_char_c0 ⟨t.val, h0⟩
  ·
    by_cases h1 : t.val < 118
    · have hc := zmod293_char_c1 ⟨t.val - 59, by omega⟩
      have hv : t.val - 59 + 59 = t.val := by omega
      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
    ·
      by_cases h2 : t.val < 177
      · have hc := zmod293_char_c2 ⟨t.val - 118, by omega⟩
        have hv : t.val - 118 + 118 = t.val := by omega
        rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
      ·
        by_cases h3 : t.val < 236
        · have hc := zmod293_char_c3 ⟨t.val - 177, by omega⟩
          have hv : t.val - 177 + 177 = t.val := by omega
          rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
        ·
          have hc := zmod293_char_c4 ⟨t.val - 236, by have := t.val_lt; omega⟩
          have hv : t.val - 236 + 236 = t.val := by omega
          rw [hv, ZMod.natCast_zmod_val] at hc; exact hc

private theorem zmod293_cop_c0 : ∀ x : Fin 59, x.val ≠ 0 → Nat.Coprime x.val 293 := by decide
private theorem zmod293_cop_c1 : ∀ x : Fin 59, Nat.Coprime (x.val + 59) 293 := by decide
private theorem zmod293_cop_c2 : ∀ x : Fin 59, Nat.Coprime (x.val + 118) 293 := by decide
private theorem zmod293_cop_c3 : ∀ x : Fin 59, Nat.Coprime (x.val + 177) 293 := by decide
private theorem zmod293_cop_c4 : ∀ x : Fin 57, Nat.Coprime (x.val + 236) 293 := by decide

private theorem zmod293_coprime (x : ZMod 293) (hx : x ≠ 0) : Nat.Coprime x.val 293 := by
  have hxv : x.val ≠ 0 := by intro h0; exact hx (by rw [← ZMod.natCast_zmod_val x, h0]; rfl)
  by_cases h0 : x.val < 59
  · exact zmod293_cop_c0 ⟨x.val, h0⟩ hxv
  ·
    by_cases h1 : x.val < 118
    · have hc := zmod293_cop_c1 ⟨x.val - 59, by omega⟩
      have hv : x.val - 59 + 59 = x.val := by omega
      rwa [hv] at hc
    ·
      by_cases h2 : x.val < 177
      · have hc := zmod293_cop_c2 ⟨x.val - 118, by omega⟩
        have hv : x.val - 118 + 118 = x.val := by omega
        rwa [hv] at hc
      ·
        by_cases h3 : x.val < 236
        · have hc := zmod293_cop_c3 ⟨x.val - 177, by omega⟩
          have hv : x.val - 177 + 177 = x.val := by omega
          rwa [hv] at hc
        ·
          have hc := zmod293_cop_c4 ⟨x.val - 236, by have := x.val_lt; omega⟩
          have hv : x.val - 236 + 236 = x.val := by omega
          rwa [hv] at hc

private theorem zmod293_inv_exists (x : ZMod 293) (hx : x ≠ 0) : ∃ u : ZMod 293, u * x = 1 := by
  have hcop : Nat.Coprime x.val 293 := zmod293_coprime x hx
  have hgcd : (Nat.gcd x.val 293 : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
  refine ⟨(Nat.gcdA x.val 293 : ZMod 293), ?_⟩
  have hbez : (Nat.gcd x.val 293 : ℤ) = (x.val : ℤ) * Nat.gcdA x.val 293 + (293 : ℕ) * Nat.gcdB x.val 293 :=
    Nat.gcd_eq_gcd_ab x.val 293
  rw [hgcd] at hbez
  have hcast := congrArg (Int.cast : ℤ → ZMod 293) hbez
  have hL : ((293 : ℕ) : ZMod 293) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
             ZMod.natCast_zmod_val, hL, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod293_norm_zero (x y : ZMod 293) (h : x ^ 2 - x * y + y ^ 2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    by_cases hx : x = 0
    · exact ⟨hx, rfl⟩
    · exfalso
      obtain ⟨u, hu⟩ := zmod293_inv_exists x hx
      have h1 : (1 : ZMod 293) = 0 := by
        calc (1 : ZMod 293) = (u * x) * (u * x) := by rw [hu, one_mul]
          _ = u ^ 2 * (x ^ 2 - x * 0 + 0 ^ 2) := by ring
          _ = 0 := by rw [h, mul_zero]
      exact (by decide : (1 : ZMod 293) ≠ 0) h1
  · exfalso
    obtain ⟨u, hu⟩ := zmod293_inv_exists y hy
    have hq : (-(u * x)) ^ 2 + (-(u * x)) + 1 = 0 := by
      calc (-(u * x)) ^ 2 + (-(u * x)) + 1
          = (u * x) ^ 2 - (u * x) * (u * y) + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 - x * y + y ^ 2) := by ring
        _ = 0 := by rw [h, mul_zero]
    exact zmod293_char_ne_zero (-(u * x)) hq

/-- `j = 0`  Inert-Prime `l = 293` (`293 ≡ 2 mod 3`) Symplectic Weil Pairing Verheul Distortion Theorem. -/
theorem j0_e293_weil_pairing_verheul_distortion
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
    (∀ (P0 : G), (∀ k : ℤ, (e P0 (φ P0)) ^ k = 1 ↔ (293 : ℤ) ∣ k) →
      ∀ a b : ℤ,
        e (a • P0 + b • φ P0) (φ (a • P0 + b • φ P0)) = 1 ↔ (293 : ℤ) ∣ a ∧ (293 : ℤ) ∣ b) := by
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
    have hz : ((a : ZMod 293)) ^ 2 - (a : ZMod 293) * (b : ZMod 293) + ((b : ZMod 293)) ^ 2 = 0 := by
      have hcast : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 293) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 293).mpr hdiv
      push_cast at hcast; exact hcast
    obtain ⟨ha0, hb0⟩ := zmod293_norm_zero (a : ZMod 293) (b : ZMod 293) hz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 293).mp ha0, (ZMod.intCast_zmod_eq_zero_iff_dvd b 293).mp hb0⟩
  · rintro ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩⟩
    exact ⟨293 * (ka ^ 2 - ka * kb + kb ^ 2), by ring⟩

end B76D_1

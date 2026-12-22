import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B58D_1

private theorem zmod107_char_lo :
    ∀ x : Fin 54, (x.val : ZMod 107) ^ 2 - (x.val : ZMod 107) + 1 ≠ 0 := by decide

private theorem zmod107_char_hi :
    ∀ x : Fin 53, ((x.val + 54 : ℕ) : ZMod 107) ^ 2 - ((x.val + 54 : ℕ) : ZMod 107) + 1 ≠ 0 := by decide

private theorem zmod107_char_ne_zero (t : ZMod 107) : t ^ 2 - t + 1 ≠ 0 := by
  by_cases h : t.val < 54
  · simpa [ZMod.natCast_zmod_val] using zmod107_char_lo ⟨t.val, h⟩
  · have h2 := zmod107_char_hi ⟨t.val - 54, by have := t.val_lt; omega⟩
    have hv : t.val - 54 + 54 = t.val := by omega
    rw [hv, ZMod.natCast_zmod_val] at h2; exact h2

private theorem zmod107_coprime_lo :
    ∀ x : Fin 54, x.val ≠ 0 → Nat.Coprime x.val 107 := by decide

private theorem zmod107_coprime_hi :
    ∀ x : Fin 53, Nat.Coprime (x.val + 54) 107 := by decide

private theorem zmod107_inv_exists (y : ZMod 107) (hy : y ≠ 0) : ∃ u : ZMod 107, u * y = 1 := by
  have hval : y.val ≠ 0 := by
    intro h0; exact hy (by rw [← ZMod.natCast_zmod_val y, h0]; simp)
  have hcop : Nat.Coprime y.val 107 := by
    by_cases h : y.val < 54
    · exact zmod107_coprime_lo ⟨y.val, h⟩ hval
    · have h2 := zmod107_coprime_hi ⟨y.val - 54, by have := y.val_lt; omega⟩
      have hv : y.val - 54 + 54 = y.val := by omega
      rwa [hv] at h2
  refine ⟨(Nat.gcdA y.val 107 : ZMod 107), ?_⟩
  have hgcd : (Nat.gcd y.val 107 : ℤ) = (y.val : ℤ) * Nat.gcdA y.val 107 + (107 : ℤ) * Nat.gcdB y.val 107 :=
    Nat.gcd_eq_gcd_ab y.val 107
  rw [hcop.gcd_eq_one] at hgcd
  have hcast := congrArg (Int.cast (R := ZMod 107)) hgcd
  have h107 : (107 : ZMod 107) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
             ZMod.natCast_zmod_val, h107, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod107_norm_zero (x y : ZMod 107) (h : x ^ 2 - x * y + y ^ 2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    by_cases hx : x = 0
    · exact ⟨hx, rfl⟩
    · exfalso
      obtain ⟨u, hu⟩ := zmod107_inv_exists x hx
      have h1 : (1 : ZMod 107) = 0 := by
        calc (1 : ZMod 107) = (u * x) * (u * x) := by rw [hu, one_mul]
          _ = u ^ 2 * (x ^ 2 - x * 0 + 0 ^ 2) := by ring
          _ = 0 := by rw [h, mul_zero]
      exact (by decide : (1 : ZMod 107) ≠ 0) h1
  · exfalso
    obtain ⟨u, hu⟩ := zmod107_inv_exists y hy
    have hq : (u * x) ^ 2 - (u * x) + 1 = 0 := by
      calc (u * x) ^ 2 - (u * x) + 1
          = (u * x) ^ 2 - (u * x) * (u * y) + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 - x * y + y ^ 2) := by ring
        _ = 0 := by rw [h, mul_zero]
    exact zmod107_char_ne_zero (u * x) hq

/-- `j = 0` Safe Inert-Prime `l = 107` (`107 ≡ 2 mod 3`) Symplectic Weil Pairing Verheul Distortion Theorem. -/
theorem j0_e107_weil_pairing_verheul_distortion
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
    (∀ (P0 : G), (∀ k : ℤ, (e P0 (φ P0)) ^ k = 1 ↔ (107 : ℤ) ∣ k) →
      ∀ a b : ℤ,
        e (a • P0 + b • φ P0) (φ (a • P0 + b • φ P0)) = 1 ↔ (107 : ℤ) ∣ a ∧ (107 : ℤ) ∣ b) := by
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
      rw [map_add, map_zsmul, map_zsmul, hφ2 P0, zsmul_sub, zsmul_neg, sub_zsmul, neg_zsmul]
      abel
    rw [hphi, haddL, haddR, haddR]
    simp only [hsmulL, hsmulR, halt P0, halt (φ P0), one_zpow, mul_one, one_mul]
    rw [hskew P0 (φ P0), inv_zpow, ← zpow_neg, ← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 1; ring
  refine ⟨hisom, hself, ?_⟩
  intro P0 hord a b
  rw [hself P0 a b, hord]
  constructor
  · intro hdiv
    have hz : ((a : ZMod 107)) ^ 2 - ((a : ZMod 107)) * ((b : ZMod 107)) + ((b : ZMod 107)) ^ 2 = 0 := by
      have hcast : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 107) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 107).mpr hdiv
      push_cast at hcast; exact hcast
    obtain ⟨ha0, hb0⟩ := zmod107_norm_zero (a : ZMod 107) (b : ZMod 107) hz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 107).mp ha0, (ZMod.intCast_zmod_eq_zero_iff_dvd b 107).mp hb0⟩
  · rintro ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩⟩
    exact ⟨107 * (ka ^ 2 - ka * kb + kb ^ 2), by ring⟩

end B58D_1

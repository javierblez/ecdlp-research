import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B61A_1

private theorem zmod31_char_ne_zero : ∀ t : ZMod 31, t ^ 2 + 1 ≠ 0 := by decide

private theorem zmod31_cop : ∀ x : Fin 31, x.val ≠ 0 → Nat.Coprime x.val 31 := by decide

private theorem zmod31_inv_exists (y : ZMod 31) (hy : y ≠ 0) : ∃ u : ZMod 31, u * y = 1 := by
  have hval : y.val ≠ 0 := by
    intro h0; exact hy (by rw [← ZMod.natCast_zmod_val y, h0]; simp)
  have hcop : Nat.Coprime y.val 31 := zmod31_cop ⟨y.val, y.val_lt⟩ hval
  refine ⟨(Nat.gcdA y.val 31 : ZMod 31), ?_⟩
  have hgcd : (Nat.gcd y.val 31 : ℤ) = (y.val : ℤ) * Nat.gcdA y.val 31 + (31 : ℤ) * Nat.gcdB y.val 31 :=
    Nat.gcd_eq_gcd_ab y.val 31
  rw [hcop.gcd_eq_one] at hgcd
  have hcast := congrArg (Int.cast (R := ZMod 31)) hgcd
  have h31 : (31 : ZMod 31) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
             ZMod.natCast_zmod_val, h31, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod31_sq_sum_zero (x y : ZMod 31) (h : x ^ 2 + y ^ 2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    by_cases hx : x = 0
    · exact ⟨hx, rfl⟩
    · exfalso
      obtain ⟨u, hu⟩ := zmod31_inv_exists x hx
      have h1 : (1 : ZMod 31) = 0 := by
        calc (1 : ZMod 31) = (u * x) * (u * x) := by rw [hu, one_mul]
          _ = u ^ 2 * (x ^ 2 + 0 ^ 2) := by ring
          _ = 0 := by rw [h, mul_zero]
      exact (by decide : (1 : ZMod 31) ≠ 0) h1
  · exfalso
    obtain ⟨u, hu⟩ := zmod31_inv_exists y hy
    have hq : (u * x) ^ 2 + 1 = 0 := by
      calc (u * x) ^ 2 + 1 = (u * x) ^ 2 + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 + y ^ 2) := by ring
        _ = 0 := by rw [h, mul_zero]
    exact zmod31_char_ne_zero (u * x) hq

/-- `j = 1728` Mersenne Inert-Prime `l = 31` (`31 ≡ 3 mod 4`) Symplectic Weil Pairing Verheul Distortion Theorem. -/
theorem j1728_e31_weil_pairing_verheul_distortion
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
    (∀ (P0 : G), (∀ k : ℤ, (e P0 (φ P0)) ^ k = 1 ↔ (31 : ℤ) ∣ k) →
      ∀ a b : ℤ,
        e (a • P0 + b • φ P0) (φ (a • P0 + b • φ P0)) = 1 ↔ (31 : ℤ) ∣ a ∧ (31 : ℤ) ∣ b) := by
  have hskew : ∀ P Q : G, e Q P = (e P Q)⁻¹ := fun P Q => by
    have h1 : e (P + Q) (P + Q) = 1 := halt (P + Q)
    rw [haddL, haddR, haddR, halt P, halt Q, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hisom : ∀ P Q : G, e (φ P) (φ Q) = e P Q := fun P Q => by
    rw [hadj P (φ Q), hcm Q, neg_neg]
  have hself : ∀ (P0 : G) (a b : ℤ),
      e (a • P0 + b • φ P0) (φ (a • P0 + b • φ P0)) = (e P0 (φ P0)) ^ (a ^ 2 + b ^ 2) := by
    intro P0 a b
    have hphi : φ (a • P0 + b • φ P0) = a • φ P0 + (-b) • P0 := by
      rw [map_add, map_zsmul, map_zsmul, hcm P0, neg_zsmul, zsmul_neg]
    rw [hphi, haddL, haddR, haddR]
    simp only [hsmulL, hsmulR, halt P0, halt (φ P0), one_zpow, mul_one, one_mul]
    rw [hskew P0 (φ P0), inv_zpow, ← zpow_neg, ← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 1; ring
  refine ⟨hisom, hself, ?_⟩
  intro P0 hord a b
  rw [hself P0 a b, hord]
  constructor
  · intro hdiv
    have hz : ((a : ZMod 31)) ^ 2 + ((b : ZMod 31)) ^ 2 = 0 := by
      have hcast : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 31) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr hdiv
      push_cast at hcast; exact hcast
    obtain ⟨ha0, hb0⟩ := zmod31_sq_sum_zero (a : ZMod 31) (b : ZMod 31) hz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 31).mp ha0, (ZMod.intCast_zmod_eq_zero_iff_dvd b 31).mp hb0⟩
  · rintro ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩⟩
    exact ⟨31 * (ka ^ 2 + kb ^ 2), by ring⟩

end B61A_1

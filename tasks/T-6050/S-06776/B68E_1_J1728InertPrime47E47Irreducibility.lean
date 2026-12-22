import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B68E_1

private theorem zmod47_char_ne_zero : ∀ t : ZMod 47, t ^ 2 + 1 ≠ 0 := by decide

private theorem zmod47_cop : ∀ x : Fin 47, x.val ≠ 0 → Nat.Coprime x.val 47 := by decide

private theorem zmod47_inv_exists (y : ZMod 47) (hy : y ≠ 0) : ∃ u : ZMod 47, u * y = 1 := by
  have hval : y.val ≠ 0 := by
    intro h0; exact hy (by rw [← ZMod.natCast_zmod_val y, h0]; simp)
  have hcop : Nat.Coprime y.val 47 := zmod47_cop ⟨y.val, y.val_lt⟩ hval
  refine ⟨(Nat.gcdA y.val 47 : ZMod 47), ?_⟩
  have hgcd : (Nat.gcd y.val 47 : ℤ) = (y.val : ℤ) * Nat.gcdA y.val 47 + (47 : ℤ) * Nat.gcdB y.val 47 :=
    Nat.gcd_eq_gcd_ab y.val 47
  rw [hcop.gcd_eq_one] at hgcd
  have hcast := congrArg (Int.cast (R := ZMod 47)) hgcd
  have h47 : (47 : ZMod 47) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
             ZMod.natCast_zmod_val, h47, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod47_norm_ne_zero (x y : ZMod 47) (h : ¬ (x = 0 ∧ y = 0)) :
    x ^ 2 + y ^ 2 ≠ 0 := by
  intro h0
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := fun hx0 => h ⟨hx0, rfl⟩
    obtain ⟨u, hu⟩ := zmod47_inv_exists x hx
    have h1 : (1 : ZMod 47) = 0 := by
      calc (1 : ZMod 47) = (u * x) * (u * x) := by rw [hu, one_mul]
        _ = u ^ 2 * (x ^ 2 + 0 ^ 2) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact (by decide : (1 : ZMod 47) ≠ 0) h1
  · obtain ⟨u, hu⟩ := zmod47_inv_exists y hy
    have hq : (u * x) ^ 2 + 1 = 0 := by
      calc (u * x) ^ 2 + 1 = (u * x) ^ 2 + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 + y ^ 2) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact zmod47_char_ne_zero (u * x) hq

private theorem int_inv_mod47 (n : ℤ) (hn : (n : ZMod 47) ≠ 0) :
    ∃ u v : ℤ, u * n + v * 47 = 1 := by
  obtain ⟨uz, huz⟩ := zmod47_inv_exists (n : ZMod 47) hn
  have hdiv : (47 : ℤ) ∣ ((uz.val : ℤ) * n - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 47).mp (by push_cast; rw [ZMod.natCast_zmod_val, huz, sub_self])
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨uz.val, -k, ?_⟩
  omega

/-- `j = 1728` Safe Inert-Prime `l = 47` (`47 ≡ 3 mod 4`) `E[47]` `ℤ[i]`-Irreducibility & Free `G_4`-Orbits Theorem. -/
theorem j1728_inert_prime_47_e47_irreducibility {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ (k : ℤ) (P : G), (47 : ℤ) • P = 0 → φ P = k • P → P = 0) ∧
    (∀ (a b : ℤ) (P : G), (47 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((47 : ℤ) ∣ a ∧ (47 : ℤ) ∣ b) → P = 0) ∧
    (∀ P : G, (47 : ℤ) • P = 0 → P ≠ 0 →
      P ≠ φ P ∧ P ≠ -P ∧ P ≠ -φ P ∧ φ P ≠ -P ∧ φ P ≠ -φ P ∧ -P ≠ -φ P) := by
  have hirred : ∀ (a b : ℤ) (P : G), (47 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((47 : ℤ) ∣ a ∧ (47 : ℤ) ∣ b) → P = 0 := by
    intro a b P h47 hab hndiv
    have hkill : (a ^ 2 + b ^ 2) • P = 0 := by
      have h1 : a • (a • P + b • φ P) - b • φ (a • P + b • φ P) = 0 := by
        rw [hab, zsmul_zero, map_zero, zsmul_zero, sub_self]
      rw [map_add, map_zsmul, map_zsmul, hcm P] at h1
      simp only [zsmul_add, zsmul_neg, ← mul_zsmul] at h1
      have hmid : (a ^ 2 + b ^ 2) • P =
          (a * a) • P + (a * b) • φ P - ((b * a) • φ P + -((b * b) • P)) := by
        have hP0 : (a * a) • P + (b * b) • P = (a ^ 2 + b ^ 2) • P := by
          rw [← add_zsmul]; congr 1; ring
        have hφ0 : (a * b) • φ P - (b * a) • φ P = 0 := by rw [mul_comm a b, sub_self]
        calc (a ^ 2 + b ^ 2) • P
            = ((a * a) • P + (b * b) • P) + ((a * b) • φ P - (b * a) • φ P) := by rw [hP0, hφ0, add_zero]
          _ = (a * a) • P + (a * b) • φ P - ((b * a) • φ P + -((b * b) • P)) := by abel
      rw [hmid]; exact h1
    have hnz : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 47) ≠ 0 := by
      push_cast
      refine zmod47_norm_ne_zero (a : ZMod 47) (b : ZMod 47) ?_
      intro ⟨ha0, hb0⟩
      exact hndiv ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 47).mp ha0,
                   (ZMod.intCast_zmod_eq_zero_iff_dvd b 47).mp hb0⟩
    obtain ⟨u, v, huv⟩ := int_inv_mod47 (a ^ 2 + b ^ 2) hnz
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (u * (a ^ 2 + b ^ 2) + v * 47) • P := by rw [huv]
      _ = u • ((a ^ 2 + b ^ 2) • P) + v • ((47 : ℤ) • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [hkill, h47, zsmul_zero, zsmul_zero, add_zero]
  have heig : ∀ (k : ℤ) (P : G), (47 : ℤ) • P = 0 → φ P = k • P → P = 0 := by
    intro k P h47 hφ
    refine hirred (-k) 1 P h47 ?_ (by intro ⟨_, h1⟩; norm_num at h1)
    rw [hφ, one_zsmul, neg_zsmul, neg_add_cancel]
  refine ⟨heig, hirred, ?_⟩
  intro P h47 hP
  have hne : ∀ a b : ℤ, ¬ ((47 : ℤ) ∣ a ∧ (47 : ℤ) ∣ b) → a • P + b • φ P = 0 → False :=
    fun a b hnd h0 => hP (hirred a b P h47 h0 hnd)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hne 1 (-1) (by omega) (by rw [one_zsmul, neg_one_zsmul]; calc P + -φ P = P - φ P := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 2 0 (by omega) (by rw [zero_zsmul, add_zero]; calc (2 : ℤ) • P = P - -P := by rw [two_zsmul]; abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 1 1 (by omega) (by rw [one_zsmul, one_zsmul]; calc P + φ P = P - -φ P := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 1 1 (by omega) (by rw [one_zsmul, one_zsmul]; calc P + φ P = φ P - -P := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 0 2 (by omega) (by rw [zero_zsmul, zero_add]; calc (2 : ℤ) • φ P = φ P - -φ P := by rw [two_zsmul]; abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne (-1) 1 (by omega) (by rw [neg_one_zsmul, one_zsmul]; calc -P + φ P = -P - -φ P := by abel
      _ = 0 := sub_eq_zero.mpr h)

end B68E_1

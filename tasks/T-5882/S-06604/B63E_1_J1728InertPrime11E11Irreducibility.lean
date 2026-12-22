import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B63E_1

private theorem zmod11_norm_ne_zero :
    ∀ x y : ZMod 11, ¬ (x = 0 ∧ y = 0) → x ^ 2 + y ^ 2 ≠ 0 := by decide

private theorem zmod11_inv_exists : ∀ y : ZMod 11, y ≠ 0 → ∃ u : ZMod 11, u * y = 1 := by decide

private theorem int_inv_mod11 (n : ℤ) (hn : (n : ZMod 11) ≠ 0) :
    ∃ u v : ℤ, u * n + v * 11 = 1 := by
  obtain ⟨uz, huz⟩ := zmod11_inv_exists (n : ZMod 11) hn
  have hdiv : (11 : ℤ) ∣ ((uz.val : ℤ) * n - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp (by push_cast; rw [ZMod.natCast_zmod_val, huz, sub_self])
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨uz.val, -k, ?_⟩
  omega

/-- `j = 1728` Inert-Prime `l = 11` (`11 ≡ 3 mod 4`) `E[11]` `ℤ[i]`-Irreducibility & Free `G_4`-Orbits Theorem. -/
theorem j1728_inert_prime_11_e11_irreducibility {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ (k : ℤ) (P : G), (11 : ℤ) • P = 0 → φ P = k • P → P = 0) ∧
    (∀ (a b : ℤ) (P : G), (11 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((11 : ℤ) ∣ a ∧ (11 : ℤ) ∣ b) → P = 0) ∧
    (∀ P : G, (11 : ℤ) • P = 0 → P ≠ 0 →
      P ≠ φ P ∧ P ≠ -P ∧ P ≠ -φ P ∧ φ P ≠ -P ∧ φ P ≠ -φ P ∧ -P ≠ -φ P) := by
  have hirred : ∀ (a b : ℤ) (P : G), (11 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((11 : ℤ) ∣ a ∧ (11 : ℤ) ∣ b) → P = 0 := by
    intro a b P h11 hab hndiv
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
    have hnz : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 11) ≠ 0 := by
      push_cast
      refine zmod11_norm_ne_zero (a : ZMod 11) (b : ZMod 11) ?_
      intro ⟨ha0, hb0⟩
      exact hndiv ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 11).mp ha0,
                   (ZMod.intCast_zmod_eq_zero_iff_dvd b 11).mp hb0⟩
    obtain ⟨u, v, huv⟩ := int_inv_mod11 (a ^ 2 + b ^ 2) hnz
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (u * (a ^ 2 + b ^ 2) + v * 11) • P := by rw [huv]
      _ = u • ((a ^ 2 + b ^ 2) • P) + v • ((11 : ℤ) • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [hkill, h11, zsmul_zero, zsmul_zero, add_zero]
  have heig : ∀ (k : ℤ) (P : G), (11 : ℤ) • P = 0 → φ P = k • P → P = 0 := by
    intro k P h11 hφ
    refine hirred (-k) 1 P h11 ?_ (by intro ⟨_, h1⟩; norm_num at h1)
    rw [hφ, one_zsmul, neg_zsmul, neg_add_cancel]
  refine ⟨heig, hirred, ?_⟩
  intro P h11 hP
  have hne : ∀ a b : ℤ, ¬ ((11 : ℤ) ∣ a ∧ (11 : ℤ) ∣ b) → a • P + b • φ P = 0 → False :=
    fun a b hnd h0 => hP (hirred a b P h11 h0 hnd)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hne 1 (-1) (by omega) (by rw [one_zsmul, neg_one_zsmul]; calc P + -φ P = P - φ P := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 2 0 (by omega) (by rw [zero_zsmul, add_zero]; calc (2 : ℤ) • P = P - (-P) := by rw [two_zsmul]; abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 1 1 (by omega) (by rw [one_zsmul, one_zsmul]; calc P + φ P = P - (-φ P) := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 1 1 (by omega) (by rw [one_zsmul, one_zsmul]; calc P + φ P = φ P - (-P) := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 0 2 (by omega) (by rw [zero_zsmul, zero_add]; calc (2 : ℤ) • φ P = φ P - (-φ P) := by rw [two_zsmul]; abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne (-1) 1 (by omega) (by rw [neg_one_zsmul, one_zsmul]; calc -P + φ P = (-P) - (-φ P) := by abel
      _ = 0 := sub_eq_zero.mpr h)

end B63E_1

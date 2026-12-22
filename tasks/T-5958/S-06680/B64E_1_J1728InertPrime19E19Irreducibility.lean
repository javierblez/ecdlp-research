import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B64E_1

private theorem zmod19_char_ne_zero : ∀ t : ZMod 19, t ^ 2 + 1 ≠ 0 := by decide

private theorem zmod19_inv_exists : ∀ y : ZMod 19, y ≠ 0 → ∃ u : ZMod 19, u * y = 1 := by decide

private theorem zmod19_norm_ne_zero (x y : ZMod 19) (h : ¬ (x = 0 ∧ y = 0)) :
    x ^ 2 + y ^ 2 ≠ 0 := by
  intro h0
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := fun hx0 => h ⟨hx0, rfl⟩
    obtain ⟨u, hu⟩ := zmod19_inv_exists x hx
    have h1 : (1 : ZMod 19) = 0 := by
      calc (1 : ZMod 19) = (u * x) * (u * x) := by rw [hu, one_mul]
        _ = u ^ 2 * (x ^ 2 + 0 ^ 2) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact (by decide : (1 : ZMod 19) ≠ 0) h1
  · obtain ⟨u, hu⟩ := zmod19_inv_exists y hy
    have hq : (u * x) ^ 2 + 1 = 0 := by
      calc (u * x) ^ 2 + 1 = (u * x) ^ 2 + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 + y ^ 2) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact zmod19_char_ne_zero (u * x) hq

private theorem int_inv_mod19 (n : ℤ) (hn : (n : ZMod 19) ≠ 0) :
    ∃ u v : ℤ, u * n + v * 19 = 1 := by
  obtain ⟨uz, huz⟩ := zmod19_inv_exists (n : ZMod 19) hn
  have hdiv : (19 : ℤ) ∣ ((uz.val : ℤ) * n - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).mp (by push_cast; rw [ZMod.natCast_zmod_val, huz, sub_self])
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨uz.val, -k, ?_⟩
  omega

/-- `j = 1728` Heegner Inert-Prime `l = 19` (`19 ≡ 3 mod 4`) `E[19]` `ℤ[i]`-Irreducibility & Free `G_4`-Orbits Theorem. -/
theorem j1728_inert_prime_19_e19_irreducibility {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ (k : ℤ) (P : G), (19 : ℤ) • P = 0 → φ P = k • P → P = 0) ∧
    (∀ (a b : ℤ) (P : G), (19 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((19 : ℤ) ∣ a ∧ (19 : ℤ) ∣ b) → P = 0) ∧
    (∀ P : G, (19 : ℤ) • P = 0 → P ≠ 0 →
      P ≠ φ P ∧ P ≠ -P ∧ P ≠ -φ P ∧ φ P ≠ -P ∧ φ P ≠ -φ P ∧ -P ≠ -φ P) := by
  have hirred : ∀ (a b : ℤ) (P : G), (19 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((19 : ℤ) ∣ a ∧ (19 : ℤ) ∣ b) → P = 0 := by
    intro a b P h19 hab hndiv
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
    have hnz : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 19) ≠ 0 := by
      push_cast
      refine zmod19_norm_ne_zero (a : ZMod 19) (b : ZMod 19) ?_
      intro ⟨ha0, hb0⟩
      exact hndiv ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 19).mp ha0,
                   (ZMod.intCast_zmod_eq_zero_iff_dvd b 19).mp hb0⟩
    obtain ⟨u, v, huv⟩ := int_inv_mod19 (a ^ 2 + b ^ 2) hnz
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (u * (a ^ 2 + b ^ 2) + v * 19) • P := by rw [huv]
      _ = u • ((a ^ 2 + b ^ 2) • P) + v • ((19 : ℤ) • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [hkill, h19, zsmul_zero, zsmul_zero, add_zero]
  have heig : ∀ (k : ℤ) (P : G), (19 : ℤ) • P = 0 → φ P = k • P → P = 0 := by
    intro k P h19 hφ
    refine hirred (-k) 1 P h19 ?_ (by intro ⟨_, h1⟩; norm_num at h1)
    rw [hφ, one_zsmul, neg_zsmul, neg_add_cancel]
  refine ⟨heig, hirred, ?_⟩
  intro P h19 hP
  have hne : ∀ a b : ℤ, ¬ ((19 : ℤ) ∣ a ∧ (19 : ℤ) ∣ b) → a • P + b • φ P = 0 → False :=
    fun a b hnd h0 => hP (hirred a b P h19 h0 hnd)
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

end B64E_1

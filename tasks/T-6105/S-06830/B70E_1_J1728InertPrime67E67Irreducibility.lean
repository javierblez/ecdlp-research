import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B70E_1

private theorem zmod67_char_c0 : ∀ x : Fin 34, (x.val : ZMod 67) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod67_char_c1 : ∀ x : Fin 33, ((x.val + 34 : ℕ) : ZMod 67) ^ 2 + 1 ≠ 0 := by decide

private theorem zmod67_char_ne_zero (t : ZMod 67) : t ^ 2 + 1 ≠ 0 := by
  by_cases h1 : t.val < 34
  · simpa [ZMod.natCast_zmod_val] using zmod67_char_c0 ⟨t.val, h1⟩
  · have hc := zmod67_char_c1 ⟨t.val - 34, by have := t.val_lt; omega⟩
    have hv : t.val - 34 + 34 = t.val := by omega
    rw [hv, ZMod.natCast_zmod_val] at hc; exact hc

private theorem zmod67_cop_c0 : ∀ x : Fin 34, x.val ≠ 0 → Nat.Coprime x.val 67 := by decide
private theorem zmod67_cop_c1 : ∀ x : Fin 33, Nat.Coprime (x.val + 34) 67 := by decide

private theorem zmod67_inv_exists (y : ZMod 67) (hy : y ≠ 0) : ∃ u : ZMod 67, u * y = 1 := by
  have hval : y.val ≠ 0 := by
    intro h0; exact hy (by rw [← ZMod.natCast_zmod_val y, h0]; simp)
  have hcop : Nat.Coprime y.val 67 := by
    by_cases h1 : y.val < 34
    · exact zmod67_cop_c0 ⟨y.val, h1⟩ hval
    · have hc := zmod67_cop_c1 ⟨y.val - 34, by have := y.val_lt; omega⟩
      have hv : y.val - 34 + 34 = y.val := by omega
      rwa [hv] at hc
  refine ⟨(Nat.gcdA y.val 67 : ZMod 67), ?_⟩
  have hgcd : (Nat.gcd y.val 67 : ℤ) = (y.val : ℤ) * Nat.gcdA y.val 67 + (67 : ℤ) * Nat.gcdB y.val 67 :=
    Nat.gcd_eq_gcd_ab y.val 67
  rw [hcop.gcd_eq_one] at hgcd
  have hcast := congrArg (Int.cast (R := ZMod 67)) hgcd
  have h67 : (67 : ZMod 67) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
             ZMod.natCast_zmod_val, h67, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod67_norm_ne_zero (x y : ZMod 67) (h : ¬ (x = 0 ∧ y = 0)) :
    x ^ 2 + y ^ 2 ≠ 0 := by
  intro h0
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := fun hx0 => h ⟨hx0, rfl⟩
    obtain ⟨u, hu⟩ := zmod67_inv_exists x hx
    have h1 : (1 : ZMod 67) = 0 := by
      calc (1 : ZMod 67) = (u * x) * (u * x) := by rw [hu, one_mul]
        _ = u ^ 2 * (x ^ 2 + 0 ^ 2) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact (by decide : (1 : ZMod 67) ≠ 0) h1
  · obtain ⟨u, hu⟩ := zmod67_inv_exists y hy
    have hq : (u * x) ^ 2 + 1 = 0 := by
      calc (u * x) ^ 2 + 1 = (u * x) ^ 2 + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 + y ^ 2) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact zmod67_char_ne_zero (u * x) hq

private theorem int_inv_mod67 (n : ℤ) (hn : (n : ZMod 67) ≠ 0) :
    ∃ u v : ℤ, u * n + v * 67 = 1 := by
  obtain ⟨uz, huz⟩ := zmod67_inv_exists (n : ZMod 67) hn
  have hdiv : (67 : ℤ) ∣ ((uz.val : ℤ) * n - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 67).mp (by push_cast; rw [ZMod.natCast_zmod_val, huz, sub_self])
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨uz.val, -k, ?_⟩
  omega

/-- `j = 1728` Heegner Inert-Prime `l = 67` (`67 ≡ 3 mod 4`) `E[67]` `ℤ[i]`-Irreducibility & Free `G_4`-Orbits Theorem. -/
theorem j1728_inert_prime_67_e67_irreducibility {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ (k : ℤ) (P : G), (67 : ℤ) • P = 0 → φ P = k • P → P = 0) ∧
    (∀ (a b : ℤ) (P : G), (67 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((67 : ℤ) ∣ a ∧ (67 : ℤ) ∣ b) → P = 0) ∧
    (∀ P : G, (67 : ℤ) • P = 0 → P ≠ 0 →
      P ≠ φ P ∧ P ≠ -P ∧ P ≠ -φ P ∧ φ P ≠ -P ∧ φ P ≠ -φ P ∧ -P ≠ -φ P) := by
  have hirred : ∀ (a b : ℤ) (P : G), (67 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((67 : ℤ) ∣ a ∧ (67 : ℤ) ∣ b) → P = 0 := by
    intro a b P h67 hab hndiv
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
    have hnz : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 67) ≠ 0 := by
      push_cast
      refine zmod67_norm_ne_zero (a : ZMod 67) (b : ZMod 67) ?_
      intro ⟨ha0, hb0⟩
      exact hndiv ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 67).mp ha0,
                   (ZMod.intCast_zmod_eq_zero_iff_dvd b 67).mp hb0⟩
    obtain ⟨u, v, huv⟩ := int_inv_mod67 (a ^ 2 + b ^ 2) hnz
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (u * (a ^ 2 + b ^ 2) + v * 67) • P := by rw [huv]
      _ = u • ((a ^ 2 + b ^ 2) • P) + v • ((67 : ℤ) • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [hkill, h67, zsmul_zero, zsmul_zero, add_zero]
  have heig : ∀ (k : ℤ) (P : G), (67 : ℤ) • P = 0 → φ P = k • P → P = 0 := by
    intro k P h67 hφ
    refine hirred (-k) 1 P h67 ?_ (by intro ⟨_, h1⟩; norm_num at h1)
    rw [hφ, one_zsmul, neg_zsmul, neg_add_cancel]
  refine ⟨heig, hirred, ?_⟩
  intro P h67 hP
  have hne : ∀ a b : ℤ, ¬ ((67 : ℤ) ∣ a ∧ (67 : ℤ) ∣ b) → a • P + b • φ P = 0 → False :=
    fun a b hnd h0 => hP (hirred a b P h67 h0 hnd)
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

end B70E_1

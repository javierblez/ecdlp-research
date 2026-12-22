import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B69F_1

private theorem zmod281_char_c0 :
    ∀ x : Fin 47, (x.val : ZMod 281) ^ 2 + (x.val : ZMod 281) + 1 ≠ 0 := by decide
private theorem zmod281_char_c1 :
    ∀ x : Fin 47, ((x.val + 47 : ℕ) : ZMod 281) ^ 2 + ((x.val + 47 : ℕ) : ZMod 281) + 1 ≠ 0 := by decide
private theorem zmod281_char_c2 :
    ∀ x : Fin 47, ((x.val + 94 : ℕ) : ZMod 281) ^ 2 + ((x.val + 94 : ℕ) : ZMod 281) + 1 ≠ 0 := by decide
private theorem zmod281_char_c3 :
    ∀ x : Fin 47, ((x.val + 141 : ℕ) : ZMod 281) ^ 2 + ((x.val + 141 : ℕ) : ZMod 281) + 1 ≠ 0 := by decide
private theorem zmod281_char_c4 :
    ∀ x : Fin 47, ((x.val + 188 : ℕ) : ZMod 281) ^ 2 + ((x.val + 188 : ℕ) : ZMod 281) + 1 ≠ 0 := by decide
private theorem zmod281_char_c5 :
    ∀ x : Fin 46, ((x.val + 235 : ℕ) : ZMod 281) ^ 2 + ((x.val + 235 : ℕ) : ZMod 281) + 1 ≠ 0 := by decide

private theorem zmod281_char_ne_zero (t : ZMod 281) : t ^ 2 + t + 1 ≠ 0 := by
  by_cases h1 : t.val < 47
  · simpa [ZMod.natCast_zmod_val] using zmod281_char_c0 ⟨t.val, h1⟩
  · by_cases h2 : t.val < 94
    · have hc := zmod281_char_c1 ⟨t.val - 47, by omega⟩
      have hv : t.val - 47 + 47 = t.val := by omega
      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
    · by_cases h3 : t.val < 141
      · have hc := zmod281_char_c2 ⟨t.val - 94, by omega⟩
        have hv : t.val - 94 + 94 = t.val := by omega
        rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
      · by_cases h4 : t.val < 188
        · have hc := zmod281_char_c3 ⟨t.val - 141, by omega⟩
          have hv : t.val - 141 + 141 = t.val := by omega
          rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
        · by_cases h5 : t.val < 235
          · have hc := zmod281_char_c4 ⟨t.val - 188, by omega⟩
            have hv : t.val - 188 + 188 = t.val := by omega
            rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
          · have hc := zmod281_char_c5 ⟨t.val - 235, by have := t.val_lt; omega⟩
            have hv : t.val - 235 + 235 = t.val := by omega
            rw [hv, ZMod.natCast_zmod_val] at hc; exact hc

private theorem zmod281_cop_c0 : ∀ x : Fin 47, x.val ≠ 0 → Nat.Coprime x.val 281 := by decide
private theorem zmod281_cop_c1 : ∀ x : Fin 47, Nat.Coprime (x.val + 47) 281 := by decide
private theorem zmod281_cop_c2 : ∀ x : Fin 47, Nat.Coprime (x.val + 94) 281 := by decide
private theorem zmod281_cop_c3 : ∀ x : Fin 47, Nat.Coprime (x.val + 141) 281 := by decide
private theorem zmod281_cop_c4 : ∀ x : Fin 47, Nat.Coprime (x.val + 188) 281 := by decide
private theorem zmod281_cop_c5 : ∀ x : Fin 46, Nat.Coprime (x.val + 235) 281 := by decide

private theorem zmod281_inv_exists (y : ZMod 281) (hy : y ≠ 0) : ∃ u : ZMod 281, u * y = 1 := by
  have hval : y.val ≠ 0 := by
    intro h0; exact hy (by rw [← ZMod.natCast_zmod_val y, h0]; simp)
  have hcop : Nat.Coprime y.val 281 := by
    by_cases h1 : y.val < 47
    · exact zmod281_cop_c0 ⟨y.val, h1⟩ hval
    · by_cases h2 : y.val < 94
      · have hc := zmod281_cop_c1 ⟨y.val - 47, by omega⟩
        have hv : y.val - 47 + 47 = y.val := by omega
        rwa [hv] at hc
      · by_cases h3 : y.val < 141
        · have hc := zmod281_cop_c2 ⟨y.val - 94, by omega⟩
          have hv : y.val - 94 + 94 = y.val := by omega
          rwa [hv] at hc
        · by_cases h4 : y.val < 188
          · have hc := zmod281_cop_c3 ⟨y.val - 141, by omega⟩
            have hv : y.val - 141 + 141 = y.val := by omega
            rwa [hv] at hc
          · by_cases h5 : y.val < 235
            · have hc := zmod281_cop_c4 ⟨y.val - 188, by omega⟩
              have hv : y.val - 188 + 188 = y.val := by omega
              rwa [hv] at hc
            · have hc := zmod281_cop_c5 ⟨y.val - 235, by have := y.val_lt; omega⟩
              have hv : y.val - 235 + 235 = y.val := by omega
              rwa [hv] at hc
  refine ⟨(Nat.gcdA y.val 281 : ZMod 281), ?_⟩
  have hgcd : (Nat.gcd y.val 281 : ℤ) = (y.val : ℤ) * Nat.gcdA y.val 281 + (281 : ℤ) * Nat.gcdB y.val 281 :=
    Nat.gcd_eq_gcd_ab y.val 281
  rw [hcop.gcd_eq_one] at hgcd
  have hcast := congrArg (Int.cast (R := ZMod 281)) hgcd
  have h281 : (281 : ZMod 281) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
             ZMod.natCast_zmod_val, h281, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod281_norm_ne_zero (x y : ZMod 281) (h : ¬ (x = 0 ∧ y = 0)) :
    x ^ 2 - x * y + y ^ 2 ≠ 0 := by
  intro h0
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := fun hx0 => h ⟨hx0, rfl⟩
    obtain ⟨u, hu⟩ := zmod281_inv_exists x hx
    have h1 : (1 : ZMod 281) = 0 := by
      calc (1 : ZMod 281) = (u * x) * (u * x) := by rw [hu, one_mul]
        _ = u ^ 2 * (x ^ 2 - x * 0 + 0 ^ 2) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact (by decide : (1 : ZMod 281) ≠ 0) h1
  · obtain ⟨u, hu⟩ := zmod281_inv_exists y hy
    have hq : (-(u * x)) ^ 2 + (-(u * x)) + 1 = 0 := by
      calc (-(u * x)) ^ 2 + (-(u * x)) + 1
          = (u * x) ^ 2 - (u * x) * (u * y) + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 - x * y + y ^ 2) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact zmod281_char_ne_zero (-(u * x)) hq

private theorem int_inv_mod281 (n : ℤ) (hn : (n : ZMod 281) ≠ 0) :
    ∃ u v : ℤ, u * n + v * 281 = 1 := by
  obtain ⟨uz, huz⟩ := zmod281_inv_exists (n : ZMod 281) hn
  have hdiv : (281 : ℤ) ∣ ((uz.val : ℤ) * n - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 281).mp (by push_cast; rw [ZMod.natCast_zmod_val, huz, sub_self])
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨uz.val, -k, ?_⟩
  omega

/-- `j = 0` Inert-Prime `l = 281` (`281 ≡ 2 mod 3`) `E[281]` `ℤ[ω]`-Irreducibility & Free `G_6`-Orbits Theorem. -/
theorem j0_inert_prime_281_e281_irreducibility {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ (k : ℤ) (P : G), (281 : ℤ) • P = 0 → φ P = k • P → P = 0) ∧
    (∀ (a b : ℤ) (P : G), (281 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((281 : ℤ) ∣ a ∧ (281 : ℤ) ∣ b) → P = 0) ∧
    (∀ P : G, (281 : ℤ) • P = 0 → P ≠ 0 →
      P ≠ φ P ∧ P ≠ φ (φ P) ∧ P ≠ -P ∧ P ≠ -φ P ∧ P ≠ -φ (φ P) ∧
      φ P ≠ φ (φ P) ∧ φ P ≠ -P ∧ φ P ≠ -φ P ∧ φ P ≠ -φ (φ P) ∧
      φ (φ P) ≠ -P ∧ φ (φ P) ≠ -φ P ∧ φ (φ P) ≠ -φ (φ P) ∧
      -P ≠ -φ P ∧ -P ≠ -φ (φ P) ∧ -φ P ≠ -φ (φ P)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hirred : ∀ (a b : ℤ) (P : G), (281 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((281 : ℤ) ∣ a ∧ (281 : ℤ) ∣ b) → P = 0 := by
    intro a b P h281 hab hndiv
    have hkill : (a ^ 2 - a * b + b ^ 2) • P = 0 := by
      have h1 : (a - b) • (a • P + b • φ P) - b • φ (a • P + b • φ P) = 0 := by
        rw [hab, zsmul_zero, map_zero, zsmul_zero, sub_self]
      rw [map_add, map_zsmul, map_zsmul, hφ2 P] at h1
      simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul] at h1
      have hmid : (a ^ 2 - a * b + b ^ 2) • P =
          ((a - b) * a) • P + ((a - b) * b) • φ P -
          ((b * a) • φ P + (-((b * b) • φ P) - (b * b) • P)) := by
        have hP0 : ((a - b) * a) • P + (b * b) • P = (a ^ 2 - a * b + b ^ 2) • P := by
          rw [← add_zsmul]; congr 1; ring
        have hφ0 : ((a - b) * b) • φ P - (b * a) • φ P + (b * b) • φ P = 0 := by
          have : ((a - b) * b) • φ P + (-(b * a)) • φ P + (b * b) • φ P = 0 := by
            rw [← add_zsmul, ← add_zsmul]; have hc : (a - b) * b + -(b * a) + b * b = 0 := by ring
            rw [hc, zero_zsmul]
          calc ((a - b) * b) • φ P - (b * a) • φ P + (b * b) • φ P
              = ((a - b) * b) • φ P + (-(b * a)) • φ P + (b * b) • φ P := by rw [neg_zsmul]; abel
            _ = 0 := this
        calc (a ^ 2 - a * b + b ^ 2) • P
            = (((a - b) * a) • P + (b * b) • P) +
              (((a - b) * b) • φ P - (b * a) • φ P + (b * b) • φ P) := by rw [hP0, hφ0, add_zero]
          _ = ((a - b) * a) • P + ((a - b) * b) • φ P -
              ((b * a) • φ P + (-((b * b) • φ P) - (b * b) • P)) := by abel
      rw [hmid]; exact h1
    have hnz : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 281) ≠ 0 := by
      push_cast
      refine zmod281_norm_ne_zero (a : ZMod 281) (b : ZMod 281) ?_
      intro ⟨ha0, hb0⟩
      exact hndiv ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 281).mp ha0,
                   (ZMod.intCast_zmod_eq_zero_iff_dvd b 281).mp hb0⟩
    obtain ⟨u, v, huv⟩ := int_inv_mod281 (a ^ 2 - a * b + b ^ 2) hnz
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (u * (a ^ 2 - a * b + b ^ 2) + v * 281) • P := by rw [huv]
      _ = u • ((a ^ 2 - a * b + b ^ 2) • P) + v • ((281 : ℤ) • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [hkill, h281, zsmul_zero, zsmul_zero, add_zero]
  have heig : ∀ (k : ℤ) (P : G), (281 : ℤ) • P = 0 → φ P = k • P → P = 0 := by
    intro k P h281 hφ
    refine hirred (-k) 1 P h281 ?_ (by intro ⟨_, h1⟩; norm_num at h1)
    rw [hφ, one_zsmul, neg_zsmul, neg_add_cancel]
  refine ⟨heig, hirred, ?_⟩
  intro P h281 hP
  have hne : ∀ a b : ℤ, ¬ ((281 : ℤ) ∣ a ∧ (281 : ℤ) ∣ b) → a • P + b • φ P = 0 → False :=
    fun a b hnd h0 => hP (hirred a b P h281 h0 hnd)
  have h2 : φ (φ P) = -φ P - P := hφ2 P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hne 1 (-1) (by omega) (by rw [one_zsmul, neg_one_zsmul]; calc P + -φ P = P - φ P := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; rw [h2] at h; exact hne 2 1 (by omega) (by
      rw [two_zsmul, one_zsmul]; calc P + P + φ P = P - (-φ P - P) := by abel
        _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 2 0 (by omega) (by rw [zero_zsmul, add_zero]; calc (2 : ℤ) • P = P - -P := by rw [two_zsmul]; abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 1 1 (by omega) (by rw [one_zsmul, one_zsmul]; calc P + φ P = P - -φ P := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; rw [h2] at h; exact hne 0 (-1) (by omega) (by
      rw [zero_zsmul, zero_add, neg_one_zsmul]; calc -φ P = P - -(-φ P - P) := by abel
        _ = 0 := sub_eq_zero.mpr h)
  · intro h; rw [h2] at h; exact hne 1 2 (by omega) (by
      rw [one_zsmul, two_zsmul]; calc P + (φ P + φ P) = φ P - (-φ P - P) := by abel
        _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 1 1 (by omega) (by rw [one_zsmul, one_zsmul]; calc P + φ P = φ P - -P := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 0 2 (by omega) (by rw [zero_zsmul, zero_add]; calc (2 : ℤ) • φ P = φ P - -φ P := by rw [two_zsmul]; abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; rw [h2] at h; exact hne (-1) 0 (by omega) (by
      rw [neg_one_zsmul, zero_zsmul, add_zero]; calc -P = φ P - -(-φ P - P) := by abel
        _ = 0 := sub_eq_zero.mpr h)
  · intro h; rw [h2] at h; exact hne 0 (-1) (by omega) (by
      rw [zero_zsmul, zero_add, neg_one_zsmul]; calc -φ P = (-φ P - P) - -P := by abel
        _ = 0 := sub_eq_zero.mpr h)
  · intro h; rw [h2] at h; exact hne (-1) 0 (by omega) (by
      rw [neg_one_zsmul, zero_zsmul, add_zero]; calc -P = (-φ P - P) - -φ P := by abel
        _ = 0 := sub_eq_zero.mpr h)
  · intro h; rw [h2] at h; exact hne (-2) (-2) (by omega) (by
      have hm2 : ∀ x : G, (-2 : ℤ) • x = -x - x := fun x => by rw [neg_zsmul, two_zsmul]; abel
      rw [hm2 P, hm2 (φ P)]; calc -P - P + (-φ P - φ P) = (-φ P - P) - -(-φ P - P) := by abel
        _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne (-1) 1 (by omega) (by rw [neg_one_zsmul, one_zsmul]; calc -P + φ P = -P - -φ P := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; rw [h2] at h; exact hne (-2) (-1) (by omega) (by
      have hm2 : (-2 : ℤ) • P = -P - P := by rw [neg_zsmul, two_zsmul]; abel
      rw [hm2, neg_one_zsmul]; calc -P - P + -φ P = -P - -(-φ P - P) := by abel
        _ = 0 := sub_eq_zero.mpr h)
  · intro h; rw [h2] at h; exact hne (-1) (-2) (by omega) (by
      have hm2 : (-2 : ℤ) • φ P = -φ P - φ P := by rw [neg_zsmul, two_zsmul]; abel
      rw [neg_one_zsmul, hm2]; calc -P + (-φ P - φ P) = -φ P - -(-φ P - P) := by abel
        _ = 0 := sub_eq_zero.mpr h)

end B69F_1

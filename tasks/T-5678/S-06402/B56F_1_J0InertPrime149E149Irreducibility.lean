import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B56F_1

private theorem zmod149_char_p1 :
    ∀ x : Fin 50, (x.val : ZMod 149) ^ 2 + (x.val : ZMod 149) + 1 ≠ 0 := by decide

private theorem zmod149_char_p2 :
    ∀ x : Fin 50, ((x.val + 50 : ℕ) : ZMod 149) ^ 2 + ((x.val + 50 : ℕ) : ZMod 149) + 1 ≠ 0 := by decide

private theorem zmod149_char_p3 :
    ∀ x : Fin 49, ((x.val + 100 : ℕ) : ZMod 149) ^ 2 + ((x.val + 100 : ℕ) : ZMod 149) + 1 ≠ 0 := by decide

private theorem zmod149_char_ne_zero (t : ZMod 149) : t ^ 2 + t + 1 ≠ 0 := by
  by_cases h1 : t.val < 50
  · simpa [ZMod.natCast_zmod_val] using zmod149_char_p1 ⟨t.val, h1⟩
  · by_cases h2 : t.val < 100
    · have h := zmod149_char_p2 ⟨t.val - 50, by omega⟩
      have hv : t.val - 50 + 50 = t.val := by omega
      rw [hv, ZMod.natCast_zmod_val] at h; exact h
    · have h := zmod149_char_p3 ⟨t.val - 100, by have := t.val_lt; omega⟩
      have hv : t.val - 100 + 100 = t.val := by omega
      rw [hv, ZMod.natCast_zmod_val] at h; exact h

private theorem zmod149_coprime_p1 :
    ∀ x : Fin 50, x.val ≠ 0 → Nat.Coprime x.val 149 := by decide

private theorem zmod149_coprime_p2 :
    ∀ x : Fin 50, Nat.Coprime (x.val + 50) 149 := by decide

private theorem zmod149_coprime_p3 :
    ∀ x : Fin 49, Nat.Coprime (x.val + 100) 149 := by decide

private theorem zmod149_inv_exists (y : ZMod 149) (hy : y ≠ 0) : ∃ u : ZMod 149, u * y = 1 := by
  have hval : y.val ≠ 0 := by
    intro h0; exact hy (by rw [← ZMod.natCast_zmod_val y, h0]; simp)
  have hcop : Nat.Coprime y.val 149 := by
    by_cases h1 : y.val < 50
    · exact zmod149_coprime_p1 ⟨y.val, h1⟩ hval
    · by_cases h2 : y.val < 100
      · have h := zmod149_coprime_p2 ⟨y.val - 50, by omega⟩
        have hv : y.val - 50 + 50 = y.val := by omega
        rwa [hv] at h
      · have h := zmod149_coprime_p3 ⟨y.val - 100, by have := y.val_lt; omega⟩
        have hv : y.val - 100 + 100 = y.val := by omega
        rwa [hv] at h
  refine ⟨(Nat.gcdA y.val 149 : ZMod 149), ?_⟩
  have hgcd : (Nat.gcd y.val 149 : ℤ) = (y.val : ℤ) * Nat.gcdA y.val 149 + (149 : ℤ) * Nat.gcdB y.val 149 :=
    Nat.gcd_eq_gcd_ab y.val 149
  rw [hcop.gcd_eq_one] at hgcd
  have hcast := congrArg (Int.cast (R := ZMod 149)) hgcd
  have h149 : (149 : ZMod 149) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
             ZMod.natCast_zmod_val, h149, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod149_norm_ne_zero (x y : ZMod 149) (hxy : ¬ (x = 0 ∧ y = 0)) :
    x ^ 2 - x * y + y ^ 2 ≠ 0 := by
  intro h0
  by_cases hy : y = 0
  · subst hy
    by_cases hx : x = 0
    · exact hxy ⟨hx, rfl⟩
    · obtain ⟨u, hu⟩ := zmod149_inv_exists x hx
      have h1 : (1 : ZMod 149) = 0 := by
        calc (1 : ZMod 149) = (u * x) * (u * x) := by rw [hu, one_mul]
          _ = u ^ 2 * (x ^ 2 - x * 0 + 0 ^ 2) := by ring
          _ = 0 := by rw [h0, mul_zero]
      exact (by decide : (1 : ZMod 149) ≠ 0) h1
  · obtain ⟨u, hu⟩ := zmod149_inv_exists y hy
    have hq : (-(u * x)) ^ 2 + (-(u * x)) + 1 = 0 := by
      calc (-(u * x)) ^ 2 + (-(u * x)) + 1
          = (u * x) ^ 2 - (u * x) * (u * y) + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 - x * y + y ^ 2) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact zmod149_char_ne_zero (-(u * x)) hq

private theorem int_inv_mod149 (n : ℤ) (hn : (n : ZMod 149) ≠ 0) :
    ∃ u v : ℤ, u * n + v * 149 = 1 := by
  obtain ⟨uz, huz⟩ := zmod149_inv_exists (n : ZMod 149) hn
  have hdiv : (149 : ℤ) ∣ ((uz.val : ℤ) * n - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 149).mp (by push_cast; rw [ZMod.natCast_zmod_val, huz, sub_self])
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨uz.val, -k, ?_⟩
  omega

/-- `j = 0` Inert-Prime `l = 149` (`149 ≡ 2 mod 3`) `E[149]` `ℤ[ω]`-Irreducibility & Free `G_6`-Orbits Theorem. -/
theorem j0_inert_prime_149_e149_irreducibility {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ (k : ℤ) (P : G), (149 : ℤ) • P = 0 → φ P = k • P → P = 0) ∧
    (∀ (a b : ℤ) (P : G), (149 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((149 : ℤ) ∣ a ∧ (149 : ℤ) ∣ b) → P = 0) ∧
    (∀ P : G, (149 : ℤ) • P = 0 → P ≠ 0 →
      P ≠ φ P ∧ P ≠ -P - φ P ∧ P ≠ -P ∧ P ≠ -φ P ∧ P ≠ P + φ P ∧
      φ P ≠ -P - φ P ∧ φ P ≠ -P ∧ φ P ≠ -φ P ∧ φ P ≠ P + φ P ∧
      -P - φ P ≠ -P ∧ -P - φ P ≠ -φ P ∧ -P - φ P ≠ P + φ P ∧
      -P ≠ -φ P ∧ -P ≠ P + φ P ∧ -φ P ≠ P + φ P) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hirred : ∀ (a b : ℤ) (P : G), (149 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((149 : ℤ) ∣ a ∧ (149 : ℤ) ∣ b) → P = 0 := by
    intro a b P h149 hab hndiv
    have hkill : (a ^ 2 - a * b + b ^ 2) • P = 0 := by
      have h1 : (a - b) • (a • P + b • φ P) - b • φ (a • P + b • φ P) = 0 := by
        rw [hab, zsmul_zero, map_zero, zsmul_zero, sub_self]
      rw [map_add, map_zsmul, map_zsmul, hφ2 P] at h1
      simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul] at h1
      have hmid : (a ^ 2 - a * b + b ^ 2) • P =
          ((a - b) * a) • P + ((a - b) * b) • φ P -
          ((b * a) • φ P + (-((b * b) • φ P) - (b * b) • P)) := by
        have hφ0 : ((a - b) * b) • φ P - (b * a) • φ P + (b * b) • φ P = 0 := by
          have hadd : ((a - b) * b - b * a + b * b) • φ P =
              ((a - b) * b) • φ P - (b * a) • φ P + (b * b) • φ P := by
            rw [add_zsmul, sub_zsmul]; abel
          rw [← hadd]; have : (a - b) * b - b * a + b * b = 0 := by ring
          rw [this, zero_zsmul]
        have hP0 : ((a - b) * a) • P + (b * b) • P = (a ^ 2 - a * b + b ^ 2) • P := by
          rw [← add_zsmul]; congr 1; ring
        calc (a ^ 2 - a * b + b ^ 2) • P
            = (((a - b) * a) • P + (b * b) • P) + (((a - b) * b) • φ P - (b * a) • φ P + (b * b) • φ P) := by
                rw [hP0, hφ0, add_zero]
          _ = ((a - b) * a) • P + ((a - b) * b) • φ P - ((b * a) • φ P + (-((b * b) • φ P) - (b * b) • P)) := by abel
      rw [hmid]; exact h1
    have hnz : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 149) ≠ 0 := by
      push_cast
      refine zmod149_norm_ne_zero (a : ZMod 149) (b : ZMod 149) ?_
      intro ⟨ha0, hb0⟩
      exact hndiv ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 149).mp ha0,
                   (ZMod.intCast_zmod_eq_zero_iff_dvd b 149).mp hb0⟩
    obtain ⟨u, v, huv⟩ := int_inv_mod149 (a ^ 2 - a * b + b ^ 2) hnz
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (u * (a ^ 2 - a * b + b ^ 2) + v * 149) • P := by rw [huv]
      _ = u • ((a ^ 2 - a * b + b ^ 2) • P) + v • ((149 : ℤ) • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [hkill, h149, zsmul_zero, zsmul_zero, add_zero]
  have heig : ∀ (k : ℤ) (P : G), (149 : ℤ) • P = 0 → φ P = k • P → P = 0 := by
    intro k P h149 hφ
    refine hirred (-k) 1 P h149 ?_ (by intro ⟨_, h1⟩; norm_num at h1)
    rw [hφ, one_zsmul, neg_zsmul, neg_add_cancel]
  refine ⟨heig, hirred, ?_⟩
  intro P h149 hP
  have hlin : ∀ a b : ℤ, ¬ ((149 : ℤ) ∣ a ∧ (149 : ℤ) ∣ b) → a • P + b • φ P ≠ 0 :=
    fun a b hnd h0 => hP (hirred a b P h149 h0 hnd)
  have hne : ∀ a b : ℤ, ¬ ((149 : ℤ) ∣ a ∧ (149 : ℤ) ∣ b) → a • P + b • φ P = 0 → False :=
    fun a b hnd h0 => hlin a b hnd h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hne 1 (-1) (by omega) (by rw [one_zsmul, neg_one_zsmul]; calc P + -φ P = P - φ P := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 2 1 (by omega) (by
      rw [one_zsmul]
      have h2 : (2 : ℤ) • P = P + P := by rw [two_zsmul]
      calc (2 : ℤ) • P + φ P = P - (-P - φ P) := by rw [h2]; abel
        _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 2 0 (by omega) (by rw [zero_zsmul, add_zero]; calc (2 : ℤ) • P = P - (-P) := by rw [two_zsmul]; abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 1 1 (by omega) (by rw [one_zsmul, one_zsmul]; calc P + φ P = P - (-φ P) := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 0 (-1) (by omega) (by rw [zero_zsmul, zero_add, neg_one_zsmul]; calc -φ P = P - (P + φ P) := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 1 2 (by omega) (by rw [one_zsmul]; calc P + (2 : ℤ) • φ P = φ P - (-P - φ P) := by rw [two_zsmul]; abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 1 1 (by omega) (by rw [one_zsmul, one_zsmul]; calc P + φ P = φ P - (-P) := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 0 2 (by omega) (by rw [zero_zsmul, zero_add]; calc (2 : ℤ) • φ P = φ P - (-φ P) := by rw [two_zsmul]; abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne (-1) 0 (by omega) (by rw [zero_zsmul, add_zero, neg_one_zsmul]; calc -P = φ P - (P + φ P) := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne 0 (-1) (by omega) (by rw [zero_zsmul, zero_add, neg_one_zsmul]; calc -φ P = (-P - φ P) - (-P) := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne (-1) 0 (by omega) (by rw [zero_zsmul, add_zero, neg_one_zsmul]; calc -P = (-P - φ P) - (-φ P) := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne (-2) (-2) (by omega) (by
      have h2a : (-2 : ℤ) • P = -P - P := by rw [neg_zsmul, two_zsmul]; abel
      have h2b : (-2 : ℤ) • φ P = -φ P - φ P := by rw [neg_zsmul, two_zsmul]; abel
      rw [h2a, h2b]; calc (-P - P) + (-φ P - φ P) = (-P - φ P) - (P + φ P) := by abel
        _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne (-1) 1 (by omega) (by rw [neg_one_zsmul, one_zsmul]; calc -P + φ P = (-P) - (-φ P) := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne (-2) (-1) (by omega) (by
      have h2a : (-2 : ℤ) • P = -P - P := by rw [neg_zsmul, two_zsmul]; abel
      rw [h2a, neg_one_zsmul]; calc (-P - P) + -φ P = (-P) - (P + φ P) := by abel
        _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hne (-1) (-2) (by omega) (by
      have h2b : (-2 : ℤ) • φ P = -φ P - φ P := by rw [neg_zsmul, two_zsmul]; abel
      rw [neg_one_zsmul, h2b]; calc -P + (-φ P - φ P) = (-φ P) - (P + φ P) := by abel
        _ = 0 := sub_eq_zero.mpr h)

end B56F_1

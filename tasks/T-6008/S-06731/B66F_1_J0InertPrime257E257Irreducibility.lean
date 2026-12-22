import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B66F_1

private theorem zmod257_char_c0 :
    ∀ x : Fin 43, (x.val : ZMod 257) ^ 2 + (x.val : ZMod 257) + 1 ≠ 0 := by decide
private theorem zmod257_char_c1 :
    ∀ x : Fin 43, ((x.val + 43 : ℕ) : ZMod 257) ^ 2 + ((x.val + 43 : ℕ) : ZMod 257) + 1 ≠ 0 := by decide
private theorem zmod257_char_c2 :
    ∀ x : Fin 43, ((x.val + 86 : ℕ) : ZMod 257) ^ 2 + ((x.val + 86 : ℕ) : ZMod 257) + 1 ≠ 0 := by decide
private theorem zmod257_char_c3 :
    ∀ x : Fin 43, ((x.val + 129 : ℕ) : ZMod 257) ^ 2 + ((x.val + 129 : ℕ) : ZMod 257) + 1 ≠ 0 := by decide
private theorem zmod257_char_c4 :
    ∀ x : Fin 43, ((x.val + 172 : ℕ) : ZMod 257) ^ 2 + ((x.val + 172 : ℕ) : ZMod 257) + 1 ≠ 0 := by decide
private theorem zmod257_char_c5 :
    ∀ x : Fin 42, ((x.val + 215 : ℕ) : ZMod 257) ^ 2 + ((x.val + 215 : ℕ) : ZMod 257) + 1 ≠ 0 := by decide

private theorem zmod257_char_ne_zero (t : ZMod 257) : t ^ 2 + t + 1 ≠ 0 := by
  by_cases h1 : t.val < 43
  · simpa [ZMod.natCast_zmod_val] using zmod257_char_c0 ⟨t.val, h1⟩
  · by_cases h2 : t.val < 86
    · have hc := zmod257_char_c1 ⟨t.val - 43, by omega⟩
      have hv : t.val - 43 + 43 = t.val := by omega
      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
    · by_cases h3 : t.val < 129
      · have hc := zmod257_char_c2 ⟨t.val - 86, by omega⟩
        have hv : t.val - 86 + 86 = t.val := by omega
        rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
      · by_cases h4 : t.val < 172
        · have hc := zmod257_char_c3 ⟨t.val - 129, by omega⟩
          have hv : t.val - 129 + 129 = t.val := by omega
          rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
        · by_cases h5 : t.val < 215
          · have hc := zmod257_char_c4 ⟨t.val - 172, by omega⟩
            have hv : t.val - 172 + 172 = t.val := by omega
            rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
          · have hc := zmod257_char_c5 ⟨t.val - 215, by have := t.val_lt; omega⟩
            have hv : t.val - 215 + 215 = t.val := by omega
            rw [hv, ZMod.natCast_zmod_val] at hc; exact hc

private theorem zmod257_cop_c0 : ∀ x : Fin 43, x.val ≠ 0 → Nat.Coprime x.val 257 := by decide
private theorem zmod257_cop_c1 : ∀ x : Fin 43, Nat.Coprime (x.val + 43) 257 := by decide
private theorem zmod257_cop_c2 : ∀ x : Fin 43, Nat.Coprime (x.val + 86) 257 := by decide
private theorem zmod257_cop_c3 : ∀ x : Fin 43, Nat.Coprime (x.val + 129) 257 := by decide
private theorem zmod257_cop_c4 : ∀ x : Fin 43, Nat.Coprime (x.val + 172) 257 := by decide
private theorem zmod257_cop_c5 : ∀ x : Fin 42, Nat.Coprime (x.val + 215) 257 := by decide

private theorem zmod257_inv_exists (y : ZMod 257) (hy : y ≠ 0) : ∃ u : ZMod 257, u * y = 1 := by
  have hval : y.val ≠ 0 := by
    intro h0; exact hy (by rw [← ZMod.natCast_zmod_val y, h0]; simp)
  have hcop : Nat.Coprime y.val 257 := by
    by_cases h1 : y.val < 43
    · exact zmod257_cop_c0 ⟨y.val, h1⟩ hval
    · by_cases h2 : y.val < 86
      · have hc := zmod257_cop_c1 ⟨y.val - 43, by omega⟩
        have hv : y.val - 43 + 43 = y.val := by omega
        rwa [hv] at hc
      · by_cases h3 : y.val < 129
        · have hc := zmod257_cop_c2 ⟨y.val - 86, by omega⟩
          have hv : y.val - 86 + 86 = y.val := by omega
          rwa [hv] at hc
        · by_cases h4 : y.val < 172
          · have hc := zmod257_cop_c3 ⟨y.val - 129, by omega⟩
            have hv : y.val - 129 + 129 = y.val := by omega
            rwa [hv] at hc
          · by_cases h5 : y.val < 215
            · have hc := zmod257_cop_c4 ⟨y.val - 172, by omega⟩
              have hv : y.val - 172 + 172 = y.val := by omega
              rwa [hv] at hc
            · have hc := zmod257_cop_c5 ⟨y.val - 215, by have := y.val_lt; omega⟩
              have hv : y.val - 215 + 215 = y.val := by omega
              rwa [hv] at hc
  refine ⟨(Nat.gcdA y.val 257 : ZMod 257), ?_⟩
  have hgcd : (Nat.gcd y.val 257 : ℤ) = (y.val : ℤ) * Nat.gcdA y.val 257 + (257 : ℤ) * Nat.gcdB y.val 257 :=
    Nat.gcd_eq_gcd_ab y.val 257
  rw [hcop.gcd_eq_one] at hgcd
  have hcast := congrArg (Int.cast (R := ZMod 257)) hgcd
  have h257 : (257 : ZMod 257) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
             ZMod.natCast_zmod_val, h257, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod257_norm_ne_zero (x y : ZMod 257) (h : ¬ (x = 0 ∧ y = 0)) :
    x ^ 2 - x * y + y ^ 2 ≠ 0 := by
  intro h0
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := fun hx0 => h ⟨hx0, rfl⟩
    obtain ⟨u, hu⟩ := zmod257_inv_exists x hx
    have h1 : (1 : ZMod 257) = 0 := by
      calc (1 : ZMod 257) = (u * x) * (u * x) := by rw [hu, one_mul]
        _ = u ^ 2 * (x ^ 2 - x * 0 + 0 ^ 2) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact (by decide : (1 : ZMod 257) ≠ 0) h1
  · obtain ⟨u, hu⟩ := zmod257_inv_exists y hy
    have hq : (-(u * x)) ^ 2 + (-(u * x)) + 1 = 0 := by
      calc (-(u * x)) ^ 2 + (-(u * x)) + 1
          = (u * x) ^ 2 - (u * x) * (u * y) + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 - x * y + y ^ 2) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact zmod257_char_ne_zero (-(u * x)) hq

private theorem int_inv_mod257 (n : ℤ) (hn : (n : ZMod 257) ≠ 0) :
    ∃ u v : ℤ, u * n + v * 257 = 1 := by
  obtain ⟨uz, huz⟩ := zmod257_inv_exists (n : ZMod 257) hn
  have hdiv : (257 : ℤ) ∣ ((uz.val : ℤ) * n - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 257).mp (by push_cast; rw [ZMod.natCast_zmod_val, huz, sub_self])
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨uz.val, -k, ?_⟩
  omega

/-- `j = 0` Fermat Inert-Prime `l = 257` (`2^8 + 1 ≡ 2 mod 3`) `E[257]` `ℤ[ω]`-Irreducibility & Free `G_6`-Orbits Theorem. -/
theorem j0_inert_prime_257_e257_irreducibility {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ (k : ℤ) (P : G), (257 : ℤ) • P = 0 → φ P = k • P → P = 0) ∧
    (∀ (a b : ℤ) (P : G), (257 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((257 : ℤ) ∣ a ∧ (257 : ℤ) ∣ b) → P = 0) ∧
    (∀ P : G, (257 : ℤ) • P = 0 → P ≠ 0 →
      P ≠ φ P ∧ P ≠ -P - φ P ∧ P ≠ -P ∧ P ≠ -φ P ∧ P ≠ P + φ P ∧
      φ P ≠ -P - φ P ∧ φ P ≠ -P ∧ φ P ≠ -φ P ∧ φ P ≠ P + φ P ∧
      -P - φ P ≠ -P ∧ -P - φ P ≠ -φ P ∧ -P - φ P ≠ P + φ P ∧
      -P ≠ -φ P ∧ -P ≠ P + φ P ∧ -φ P ≠ P + φ P) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hirred : ∀ (a b : ℤ) (P : G), (257 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((257 : ℤ) ∣ a ∧ (257 : ℤ) ∣ b) → P = 0 := by
    intro a b P h257 hab hndiv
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
    have hnz : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 257) ≠ 0 := by
      push_cast
      refine zmod257_norm_ne_zero (a : ZMod 257) (b : ZMod 257) ?_
      intro ⟨ha0, hb0⟩
      exact hndiv ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 257).mp ha0,
                   (ZMod.intCast_zmod_eq_zero_iff_dvd b 257).mp hb0⟩
    obtain ⟨u, v, huv⟩ := int_inv_mod257 (a ^ 2 - a * b + b ^ 2) hnz
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (u * (a ^ 2 - a * b + b ^ 2) + v * 257) • P := by rw [huv]
      _ = u • ((a ^ 2 - a * b + b ^ 2) • P) + v • ((257 : ℤ) • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [hkill, h257, zsmul_zero, zsmul_zero, add_zero]
  have heig : ∀ (k : ℤ) (P : G), (257 : ℤ) • P = 0 → φ P = k • P → P = 0 := by
    intro k P h257 hφ
    refine hirred (-k) 1 P h257 ?_ (by intro ⟨_, h1⟩; norm_num at h1)
    rw [hφ, one_zsmul, neg_zsmul, neg_add_cancel]
  refine ⟨heig, hirred, ?_⟩
  intro P h257 hP
  have hne : ∀ a b : ℤ, ¬ ((257 : ℤ) ∣ a ∧ (257 : ℤ) ∣ b) → a • P + b • φ P = 0 → False :=
    fun a b hnd h0 => hP (hirred a b P h257 h0 hnd)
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

end B66F_1

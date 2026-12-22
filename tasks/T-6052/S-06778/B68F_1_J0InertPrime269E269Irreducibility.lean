import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B68F_1

private theorem zmod269_char_c0 :
    ∀ x : Fin 45, (x.val : ZMod 269) ^ 2 + (x.val : ZMod 269) + 1 ≠ 0 := by decide
private theorem zmod269_char_c1 :
    ∀ x : Fin 45, ((x.val + 45 : ℕ) : ZMod 269) ^ 2 + ((x.val + 45 : ℕ) : ZMod 269) + 1 ≠ 0 := by decide
private theorem zmod269_char_c2 :
    ∀ x : Fin 45, ((x.val + 90 : ℕ) : ZMod 269) ^ 2 + ((x.val + 90 : ℕ) : ZMod 269) + 1 ≠ 0 := by decide
private theorem zmod269_char_c3 :
    ∀ x : Fin 45, ((x.val + 135 : ℕ) : ZMod 269) ^ 2 + ((x.val + 135 : ℕ) : ZMod 269) + 1 ≠ 0 := by decide
private theorem zmod269_char_c4 :
    ∀ x : Fin 45, ((x.val + 180 : ℕ) : ZMod 269) ^ 2 + ((x.val + 180 : ℕ) : ZMod 269) + 1 ≠ 0 := by decide
private theorem zmod269_char_c5 :
    ∀ x : Fin 44, ((x.val + 225 : ℕ) : ZMod 269) ^ 2 + ((x.val + 225 : ℕ) : ZMod 269) + 1 ≠ 0 := by decide

private theorem zmod269_char_ne_zero (t : ZMod 269) : t ^ 2 + t + 1 ≠ 0 := by
  by_cases h1 : t.val < 45
  · simpa [ZMod.natCast_zmod_val] using zmod269_char_c0 ⟨t.val, h1⟩
  · by_cases h2 : t.val < 90
    · have hc := zmod269_char_c1 ⟨t.val - 45, by omega⟩
      have hv : t.val - 45 + 45 = t.val := by omega
      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
    · by_cases h3 : t.val < 135
      · have hc := zmod269_char_c2 ⟨t.val - 90, by omega⟩
        have hv : t.val - 90 + 90 = t.val := by omega
        rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
      · by_cases h4 : t.val < 180
        · have hc := zmod269_char_c3 ⟨t.val - 135, by omega⟩
          have hv : t.val - 135 + 135 = t.val := by omega
          rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
        · by_cases h5 : t.val < 225
          · have hc := zmod269_char_c4 ⟨t.val - 180, by omega⟩
            have hv : t.val - 180 + 180 = t.val := by omega
            rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
          · have hc := zmod269_char_c5 ⟨t.val - 225, by have := t.val_lt; omega⟩
            have hv : t.val - 225 + 225 = t.val := by omega
            rw [hv, ZMod.natCast_zmod_val] at hc; exact hc

private theorem zmod269_cop_c0 : ∀ x : Fin 45, x.val ≠ 0 → Nat.Coprime x.val 269 := by decide
private theorem zmod269_cop_c1 : ∀ x : Fin 45, Nat.Coprime (x.val + 45) 269 := by decide
private theorem zmod269_cop_c2 : ∀ x : Fin 45, Nat.Coprime (x.val + 90) 269 := by decide
private theorem zmod269_cop_c3 : ∀ x : Fin 45, Nat.Coprime (x.val + 135) 269 := by decide
private theorem zmod269_cop_c4 : ∀ x : Fin 45, Nat.Coprime (x.val + 180) 269 := by decide
private theorem zmod269_cop_c5 : ∀ x : Fin 44, Nat.Coprime (x.val + 225) 269 := by decide

private theorem zmod269_inv_exists (y : ZMod 269) (hy : y ≠ 0) : ∃ u : ZMod 269, u * y = 1 := by
  have hval : y.val ≠ 0 := by
    intro h0; exact hy (by rw [← ZMod.natCast_zmod_val y, h0]; simp)
  have hcop : Nat.Coprime y.val 269 := by
    by_cases h1 : y.val < 45
    · exact zmod269_cop_c0 ⟨y.val, h1⟩ hval
    · by_cases h2 : y.val < 90
      · have hc := zmod269_cop_c1 ⟨y.val - 45, by omega⟩
        have hv : y.val - 45 + 45 = y.val := by omega
        rwa [hv] at hc
      · by_cases h3 : y.val < 135
        · have hc := zmod269_cop_c2 ⟨y.val - 90, by omega⟩
          have hv : y.val - 90 + 90 = y.val := by omega
          rwa [hv] at hc
        · by_cases h4 : y.val < 180
          · have hc := zmod269_cop_c3 ⟨y.val - 135, by omega⟩
            have hv : y.val - 135 + 135 = y.val := by omega
            rwa [hv] at hc
          · by_cases h5 : y.val < 225
            · have hc := zmod269_cop_c4 ⟨y.val - 180, by omega⟩
              have hv : y.val - 180 + 180 = y.val := by omega
              rwa [hv] at hc
            · have hc := zmod269_cop_c5 ⟨y.val - 225, by have := y.val_lt; omega⟩
              have hv : y.val - 225 + 225 = y.val := by omega
              rwa [hv] at hc
  refine ⟨(Nat.gcdA y.val 269 : ZMod 269), ?_⟩
  have hgcd : (Nat.gcd y.val 269 : ℤ) = (y.val : ℤ) * Nat.gcdA y.val 269 + (269 : ℤ) * Nat.gcdB y.val 269 :=
    Nat.gcd_eq_gcd_ab y.val 269
  rw [hcop.gcd_eq_one] at hgcd
  have hcast := congrArg (Int.cast (R := ZMod 269)) hgcd
  have h269 : (269 : ZMod 269) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
             ZMod.natCast_zmod_val, h269, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod269_norm_ne_zero (x y : ZMod 269) (h : ¬ (x = 0 ∧ y = 0)) :
    x ^ 2 - x * y + y ^ 2 ≠ 0 := by
  intro h0
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := fun hx0 => h ⟨hx0, rfl⟩
    obtain ⟨u, hu⟩ := zmod269_inv_exists x hx
    have h1 : (1 : ZMod 269) = 0 := by
      calc (1 : ZMod 269) = (u * x) * (u * x) := by rw [hu, one_mul]
        _ = u ^ 2 * (x ^ 2 - x * 0 + 0 ^ 2) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact (by decide : (1 : ZMod 269) ≠ 0) h1
  · obtain ⟨u, hu⟩ := zmod269_inv_exists y hy
    have hq : (-(u * x)) ^ 2 + (-(u * x)) + 1 = 0 := by
      calc (-(u * x)) ^ 2 + (-(u * x)) + 1
          = (u * x) ^ 2 - (u * x) * (u * y) + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 - x * y + y ^ 2) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact zmod269_char_ne_zero (-(u * x)) hq

private theorem int_inv_mod269 (n : ℤ) (hn : (n : ZMod 269) ≠ 0) :
    ∃ u v : ℤ, u * n + v * 269 = 1 := by
  obtain ⟨uz, huz⟩ := zmod269_inv_exists (n : ZMod 269) hn
  have hdiv : (269 : ℤ) ∣ ((uz.val : ℤ) * n - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 269).mp (by push_cast; rw [ZMod.natCast_zmod_val, huz, sub_self])
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨uz.val, -k, ?_⟩
  omega

/-- `j = 0` Inert-Prime `l = 269` (`269 ≡ 2 mod 3`) `E[269]` `ℤ[ω]`-Irreducibility & Free `G_6`-Orbits Theorem. -/
theorem j0_inert_prime_269_e269_irreducibility {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ (k : ℤ) (P : G), (269 : ℤ) • P = 0 → φ P = k • P → P = 0) ∧
    (∀ (a b : ℤ) (P : G), (269 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((269 : ℤ) ∣ a ∧ (269 : ℤ) ∣ b) → P = 0) ∧
    (∀ P : G, (269 : ℤ) • P = 0 → P ≠ 0 →
      P ≠ φ P ∧ P ≠ φ (φ P) ∧ P ≠ -P ∧ P ≠ -φ P ∧ P ≠ -φ (φ P) ∧
      φ P ≠ φ (φ P) ∧ φ P ≠ -P ∧ φ P ≠ -φ P ∧ φ P ≠ -φ (φ P) ∧
      φ (φ P) ≠ -P ∧ φ (φ P) ≠ -φ P ∧ φ (φ P) ≠ -φ (φ P) ∧
      -P ≠ -φ P ∧ -P ≠ -φ (φ P) ∧ -φ P ≠ -φ (φ P)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hirred : ∀ (a b : ℤ) (P : G), (269 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((269 : ℤ) ∣ a ∧ (269 : ℤ) ∣ b) → P = 0 := by
    intro a b P h269 hab hndiv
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
    have hnz : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 269) ≠ 0 := by
      push_cast
      refine zmod269_norm_ne_zero (a : ZMod 269) (b : ZMod 269) ?_
      intro ⟨ha0, hb0⟩
      exact hndiv ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 269).mp ha0,
                   (ZMod.intCast_zmod_eq_zero_iff_dvd b 269).mp hb0⟩
    obtain ⟨u, v, huv⟩ := int_inv_mod269 (a ^ 2 - a * b + b ^ 2) hnz
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (u * (a ^ 2 - a * b + b ^ 2) + v * 269) • P := by rw [huv]
      _ = u • ((a ^ 2 - a * b + b ^ 2) • P) + v • ((269 : ℤ) • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [hkill, h269, zsmul_zero, zsmul_zero, add_zero]
  have heig : ∀ (k : ℤ) (P : G), (269 : ℤ) • P = 0 → φ P = k • P → P = 0 := by
    intro k P h269 hφ
    refine hirred (-k) 1 P h269 ?_ (by intro ⟨_, h1⟩; norm_num at h1)
    rw [hφ, one_zsmul, neg_zsmul, neg_add_cancel]
  refine ⟨heig, hirred, ?_⟩
  intro P h269 hP
  have hne : ∀ a b : ℤ, ¬ ((269 : ℤ) ∣ a ∧ (269 : ℤ) ∣ b) → a • P + b • φ P = 0 → False :=
    fun a b hnd h0 => hP (hirred a b P h269 h0 hnd)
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

end B68F_1

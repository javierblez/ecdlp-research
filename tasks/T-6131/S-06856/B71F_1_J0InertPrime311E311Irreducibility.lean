import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B71F_1

private theorem zmod311_char_c0 : ∀ x : Fin 52, (x.val : ZMod 311) ^ 2 + (x.val : ZMod 311) + 1 ≠ 0 := by decide
private theorem zmod311_char_c1 : ∀ x : Fin 52, ((x.val + 52 : ℕ) : ZMod 311) ^ 2 + ((x.val + 52 : ℕ) : ZMod 311) + 1 ≠ 0 := by decide
private theorem zmod311_char_c2 : ∀ x : Fin 52, ((x.val + 104 : ℕ) : ZMod 311) ^ 2 + ((x.val + 104 : ℕ) : ZMod 311) + 1 ≠ 0 := by decide
private theorem zmod311_char_c3 : ∀ x : Fin 52, ((x.val + 156 : ℕ) : ZMod 311) ^ 2 + ((x.val + 156 : ℕ) : ZMod 311) + 1 ≠ 0 := by decide
private theorem zmod311_char_c4 : ∀ x : Fin 52, ((x.val + 208 : ℕ) : ZMod 311) ^ 2 + ((x.val + 208 : ℕ) : ZMod 311) + 1 ≠ 0 := by decide
private theorem zmod311_char_c5 : ∀ x : Fin 51, ((x.val + 260 : ℕ) : ZMod 311) ^ 2 + ((x.val + 260 : ℕ) : ZMod 311) + 1 ≠ 0 := by decide

private theorem zmod311_char_ne_zero (t : ZMod 311) : t ^ 2 + t + 1 ≠ 0 := by
  by_cases h0 : t.val < 52
  · simpa [ZMod.natCast_zmod_val] using zmod311_char_c0 ⟨t.val, h0⟩
  ·
    by_cases h1 : t.val < 104
    · have hc := zmod311_char_c1 ⟨t.val - 52, by omega⟩
      have hv : t.val - 52 + 52 = t.val := by omega
      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
    ·
      by_cases h2 : t.val < 156
      · have hc := zmod311_char_c2 ⟨t.val - 104, by omega⟩
        have hv : t.val - 104 + 104 = t.val := by omega
        rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
      ·
        by_cases h3 : t.val < 208
        · have hc := zmod311_char_c3 ⟨t.val - 156, by omega⟩
          have hv : t.val - 156 + 156 = t.val := by omega
          rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
        ·
          by_cases h4 : t.val < 260
          · have hc := zmod311_char_c4 ⟨t.val - 208, by omega⟩
            have hv : t.val - 208 + 208 = t.val := by omega
            rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
          ·
            have hc := zmod311_char_c5 ⟨t.val - 260, by have := t.val_lt; omega⟩
            have hv : t.val - 260 + 260 = t.val := by omega
            rw [hv, ZMod.natCast_zmod_val] at hc; exact hc

private theorem zmod311_cop_c0 : ∀ x : Fin 52, x.val ≠ 0 → Nat.Coprime x.val 311 := by decide
private theorem zmod311_cop_c1 : ∀ x : Fin 52, Nat.Coprime (x.val + 52) 311 := by decide
private theorem zmod311_cop_c2 : ∀ x : Fin 52, Nat.Coprime (x.val + 104) 311 := by decide
private theorem zmod311_cop_c3 : ∀ x : Fin 52, Nat.Coprime (x.val + 156) 311 := by decide
private theorem zmod311_cop_c4 : ∀ x : Fin 52, Nat.Coprime (x.val + 208) 311 := by decide
private theorem zmod311_cop_c5 : ∀ x : Fin 51, Nat.Coprime (x.val + 260) 311 := by decide

private theorem zmod311_coprime (x : ZMod 311) (hx : x ≠ 0) : Nat.Coprime x.val 311 := by
  have hxv : x.val ≠ 0 := by intro h0; exact hx (by rw [← ZMod.natCast_zmod_val x, h0]; rfl)
  by_cases h0 : x.val < 52
  · exact zmod311_cop_c0 ⟨x.val, h0⟩ hxv
  ·
    by_cases h1 : x.val < 104
    · have hc := zmod311_cop_c1 ⟨x.val - 52, by omega⟩
      have hv : x.val - 52 + 52 = x.val := by omega
      rwa [hv] at hc
    ·
      by_cases h2 : x.val < 156
      · have hc := zmod311_cop_c2 ⟨x.val - 104, by omega⟩
        have hv : x.val - 104 + 104 = x.val := by omega
        rwa [hv] at hc
      ·
        by_cases h3 : x.val < 208
        · have hc := zmod311_cop_c3 ⟨x.val - 156, by omega⟩
          have hv : x.val - 156 + 156 = x.val := by omega
          rwa [hv] at hc
        ·
          by_cases h4 : x.val < 260
          · have hc := zmod311_cop_c4 ⟨x.val - 208, by omega⟩
            have hv : x.val - 208 + 208 = x.val := by omega
            rwa [hv] at hc
          ·
            have hc := zmod311_cop_c5 ⟨x.val - 260, by have := x.val_lt; omega⟩
            have hv : x.val - 260 + 260 = x.val := by omega
            rwa [hv] at hc

private theorem zmod311_inv_exists (x : ZMod 311) (hx : x ≠ 0) : ∃ u : ZMod 311, u * x = 1 := by
  have hcop : Nat.Coprime x.val 311 := zmod311_coprime x hx
  have hgcd : (Nat.gcd x.val 311 : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
  refine ⟨(Nat.gcdA x.val 311 : ZMod 311), ?_⟩
  have hbez : (Nat.gcd x.val 311 : ℤ) = (x.val : ℤ) * Nat.gcdA x.val 311 + (311 : ℕ) * Nat.gcdB x.val 311 :=
    Nat.gcd_eq_gcd_ab x.val 311
  rw [hgcd] at hbez
  have hcast := congrArg (Int.cast : ℤ → ZMod 311) hbez
  have hL : ((311 : ℕ) : ZMod 311) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
             ZMod.natCast_zmod_val, hL, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod311_norm_ne_zero (x y : ZMod 311) (hxy : ¬ (x = 0 ∧ y = 0)) :
    x ^ 2 - x * y + y ^ 2 ≠ 0 := by
  intro h
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := fun hx0 => hxy ⟨hx0, rfl⟩
    obtain ⟨u, hu⟩ := zmod311_inv_exists x hx
    have h1 : (1 : ZMod 311) = 0 := by
      calc (1 : ZMod 311) = (u * x) * (u * x) := by rw [hu, one_mul]
        _ = u ^ 2 * (x ^ 2 - x * 0 + 0 ^ 2) := by ring
        _ = 0 := by rw [h, mul_zero]
    exact (by decide : (1 : ZMod 311) ≠ 0) h1
  · obtain ⟨u, hu⟩ := zmod311_inv_exists y hy
    have hq : (-(u * x)) ^ 2 + (-(u * x)) + 1 = 0 := by
      calc (-(u * x)) ^ 2 + (-(u * x)) + 1
          = (u * x) ^ 2 - (u * x) * (u * y) + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 - x * y + y ^ 2) := by ring
        _ = 0 := by rw [h, mul_zero]
    exact zmod311_char_ne_zero (-(u * x)) hq

private theorem int_inv_mod311 (n : ℤ) (hn : (n : ZMod 311) ≠ 0) :
    ∃ u v : ℤ, u * n + v * 311 = 1 := by
  obtain ⟨uz, huz⟩ := zmod311_inv_exists (n : ZMod 311) hn
  have hdiv : (311 : ℤ) ∣ ((uz.val : ℤ) * n - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 311).mp (by push_cast; rw [ZMod.natCast_zmod_val, huz, sub_self])
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨uz.val, -k, ?_⟩
  omega

/-- `j = 0`  Inert-Prime `l = 311` (`311 ≡ 2 mod 3`) `E[311]` `ℤ[ω]`-Irreducibility & Free `G_6`-Orbits Theorem. -/
theorem j0_inert_prime_311_e311_irreducibility {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ (k : ℤ) (P : G), (311 : ℤ) • P = 0 → φ P = k • P → P = 0) ∧
    (∀ (a b : ℤ) (P : G), (311 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((311 : ℤ) ∣ a ∧ (311 : ℤ) ∣ b) → P = 0) ∧
    (∀ P : G, (311 : ℤ) • P = 0 → P ≠ 0 →
      P ≠ φ P ∧ P ≠ φ (φ P) ∧ P ≠ -P ∧ P ≠ -φ P ∧ P ≠ -φ (φ P) ∧
      φ P ≠ φ (φ P) ∧ φ P ≠ -P ∧ φ P ≠ -φ P ∧ φ P ≠ -φ (φ P) ∧
      φ (φ P) ≠ -P ∧ φ (φ P) ≠ -φ P ∧ φ (φ P) ≠ -φ (φ P) ∧
      -P ≠ -φ P ∧ -P ≠ -φ (φ P) ∧ -φ P ≠ -φ (φ P)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hirred : ∀ (a b : ℤ) (P : G), (311 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((311 : ℤ) ∣ a ∧ (311 : ℤ) ∣ b) → P = 0 := by
    intro a b P hl hab hndiv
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
    have hnz : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 311) ≠ 0 := by
      push_cast
      refine zmod311_norm_ne_zero (a : ZMod 311) (b : ZMod 311) ?_
      intro ⟨ha0, hb0⟩
      exact hndiv ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 311).mp ha0,
                   (ZMod.intCast_zmod_eq_zero_iff_dvd b 311).mp hb0⟩
    obtain ⟨u, v, huv⟩ := int_inv_mod311 (a ^ 2 - a * b + b ^ 2) hnz
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (u * (a ^ 2 - a * b + b ^ 2) + v * 311) • P := by rw [huv]
      _ = u • ((a ^ 2 - a * b + b ^ 2) • P) + v • ((311 : ℤ) • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [hkill, hl, zsmul_zero, zsmul_zero, add_zero]
  have heig : ∀ (k : ℤ) (P : G), (311 : ℤ) • P = 0 → φ P = k • P → P = 0 := by
    intro k P hl hφ
    refine hirred (-k) 1 P hl ?_ (by intro ⟨_, h1⟩; norm_num at h1)
    rw [hφ, one_zsmul, neg_zsmul, neg_add_cancel]
  refine ⟨heig, hirred, ?_⟩
  intro P hl hP
  have hne : ∀ a b : ℤ, ¬ ((311 : ℤ) ∣ a ∧ (311 : ℤ) ∣ b) → a • P + b • φ P = 0 → False :=
    fun a b hnd h0 => hP (hirred a b P hl h0 hnd)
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

end B71F_1

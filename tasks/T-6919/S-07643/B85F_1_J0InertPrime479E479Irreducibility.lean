import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B85F_1

private theorem zmod479_char_c0 : ∀ x : Fin 67, (x.val : ZMod 479) ^ 2 + (x.val : ZMod 479) + 1 ≠ 0 := by decide
private theorem zmod479_char_c1 : ∀ x : Fin 67, ((x.val + 67 : ℕ) : ZMod 479) ^ 2 + ((x.val + 67 : ℕ) : ZMod 479) + 1 ≠ 0 := by decide
private theorem zmod479_char_c2 : ∀ x : Fin 67, ((x.val + 134 : ℕ) : ZMod 479) ^ 2 + ((x.val + 134 : ℕ) : ZMod 479) + 1 ≠ 0 := by decide
private theorem zmod479_char_c3 : ∀ x : Fin 67, ((x.val + 201 : ℕ) : ZMod 479) ^ 2 + ((x.val + 201 : ℕ) : ZMod 479) + 1 ≠ 0 := by decide
private theorem zmod479_char_c4 : ∀ x : Fin 67, ((x.val + 268 : ℕ) : ZMod 479) ^ 2 + ((x.val + 268 : ℕ) : ZMod 479) + 1 ≠ 0 := by decide
private theorem zmod479_char_c5 : ∀ x : Fin 67, ((x.val + 335 : ℕ) : ZMod 479) ^ 2 + ((x.val + 335 : ℕ) : ZMod 479) + 1 ≠ 0 := by decide
private theorem zmod479_char_c6 : ∀ x : Fin 67, ((x.val + 402 : ℕ) : ZMod 479) ^ 2 + ((x.val + 402 : ℕ) : ZMod 479) + 1 ≠ 0 := by decide
private theorem zmod479_char_c7 : ∀ x : Fin 10, ((x.val + 469 : ℕ) : ZMod 479) ^ 2 + ((x.val + 469 : ℕ) : ZMod 479) + 1 ≠ 0 := by decide

private theorem zmod479_char_ne_zero (t : ZMod 479) : t ^ 2 + t + 1 ≠ 0 := by
  by_cases h0 : t.val < 67
  · simpa [ZMod.natCast_zmod_val] using zmod479_char_c0 ⟨t.val, h0⟩
  ·
    by_cases h1 : t.val < 134
    · have hc := zmod479_char_c1 ⟨t.val - 67, by omega⟩
      have hv : t.val - 67 + 67 = t.val := by omega
      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
    ·
      by_cases h2 : t.val < 201
      · have hc := zmod479_char_c2 ⟨t.val - 134, by omega⟩
        have hv : t.val - 134 + 134 = t.val := by omega
        rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
      ·
        by_cases h3 : t.val < 268
        · have hc := zmod479_char_c3 ⟨t.val - 201, by omega⟩
          have hv : t.val - 201 + 201 = t.val := by omega
          rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
        ·
          by_cases h4 : t.val < 335
          · have hc := zmod479_char_c4 ⟨t.val - 268, by omega⟩
            have hv : t.val - 268 + 268 = t.val := by omega
            rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
          ·
            by_cases h5 : t.val < 402
            · have hc := zmod479_char_c5 ⟨t.val - 335, by omega⟩
              have hv : t.val - 335 + 335 = t.val := by omega
              rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
            ·
              by_cases h6 : t.val < 469
              · have hc := zmod479_char_c6 ⟨t.val - 402, by omega⟩
                have hv : t.val - 402 + 402 = t.val := by omega
                rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
              ·
                have hc := zmod479_char_c7 ⟨t.val - 469, by have := t.val_lt; omega⟩
                have hv : t.val - 469 + 469 = t.val := by omega
                rw [hv, ZMod.natCast_zmod_val] at hc; exact hc

private theorem zmod479_cop_c0 : ∀ x : Fin 67, x.val ≠ 0 → Nat.Coprime x.val 479 := by decide
private theorem zmod479_cop_c1 : ∀ x : Fin 67, Nat.Coprime (x.val + 67) 479 := by decide
private theorem zmod479_cop_c2 : ∀ x : Fin 67, Nat.Coprime (x.val + 134) 479 := by decide
private theorem zmod479_cop_c3 : ∀ x : Fin 67, Nat.Coprime (x.val + 201) 479 := by decide
private theorem zmod479_cop_c4 : ∀ x : Fin 67, Nat.Coprime (x.val + 268) 479 := by decide
private theorem zmod479_cop_c5 : ∀ x : Fin 67, Nat.Coprime (x.val + 335) 479 := by decide
private theorem zmod479_cop_c6 : ∀ x : Fin 67, Nat.Coprime (x.val + 402) 479 := by decide
private theorem zmod479_cop_c7 : ∀ x : Fin 10, Nat.Coprime (x.val + 469) 479 := by decide

private theorem zmod479_coprime (x : ZMod 479) (hx : x ≠ 0) : Nat.Coprime x.val 479 := by
  have hxv : x.val ≠ 0 := by intro h0; exact hx (by rw [← ZMod.natCast_zmod_val x, h0]; rfl)
  by_cases h0 : x.val < 67
  · exact zmod479_cop_c0 ⟨x.val, h0⟩ hxv
  ·
    by_cases h1 : x.val < 134
    · have hc := zmod479_cop_c1 ⟨x.val - 67, by omega⟩
      have hv : x.val - 67 + 67 = x.val := by omega
      rwa [hv] at hc
    ·
      by_cases h2 : x.val < 201
      · have hc := zmod479_cop_c2 ⟨x.val - 134, by omega⟩
        have hv : x.val - 134 + 134 = x.val := by omega
        rwa [hv] at hc
      ·
        by_cases h3 : x.val < 268
        · have hc := zmod479_cop_c3 ⟨x.val - 201, by omega⟩
          have hv : x.val - 201 + 201 = x.val := by omega
          rwa [hv] at hc
        ·
          by_cases h4 : x.val < 335
          · have hc := zmod479_cop_c4 ⟨x.val - 268, by omega⟩
            have hv : x.val - 268 + 268 = x.val := by omega
            rwa [hv] at hc
          ·
            by_cases h5 : x.val < 402
            · have hc := zmod479_cop_c5 ⟨x.val - 335, by omega⟩
              have hv : x.val - 335 + 335 = x.val := by omega
              rwa [hv] at hc
            ·
              by_cases h6 : x.val < 469
              · have hc := zmod479_cop_c6 ⟨x.val - 402, by omega⟩
                have hv : x.val - 402 + 402 = x.val := by omega
                rwa [hv] at hc
              ·
                have hc := zmod479_cop_c7 ⟨x.val - 469, by have := x.val_lt; omega⟩
                have hv : x.val - 469 + 469 = x.val := by omega
                rwa [hv] at hc

private theorem zmod479_inv_exists (x : ZMod 479) (hx : x ≠ 0) : ∃ u : ZMod 479, u * x = 1 := by
  have hcop : Nat.Coprime x.val 479 := zmod479_coprime x hx
  have hgcd : (Nat.gcd x.val 479 : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
  refine ⟨(Nat.gcdA x.val 479 : ZMod 479), ?_⟩
  have hbez : (Nat.gcd x.val 479 : ℤ) = (x.val : ℤ) * Nat.gcdA x.val 479 + (479 : ℕ) * Nat.gcdB x.val 479 :=
    Nat.gcd_eq_gcd_ab x.val 479
  rw [hgcd] at hbez
  have hcast := congrArg (Int.cast : ℤ → ZMod 479) hbez
  have hL : ((479 : ℕ) : ZMod 479) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
             ZMod.natCast_zmod_val, hL, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod479_norm_ne_zero (a b : ZMod 479) (h : ¬ (a = 0 ∧ b = 0)) :
    a ^ 2 - a * b + b ^ 2 ≠ 0 := by
  intro hz
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := fun ha0 => h ⟨ha0, rfl⟩
    obtain ⟨u, hu⟩ := zmod479_inv_exists a ha
    have h1 : (1 : ZMod 479) = 0 := by
      calc (1 : ZMod 479) = (u * a) * (u * a) := by rw [hu, one_mul]
        _ = u ^ 2 * (a ^ 2 - a * 0 + 0 ^ 2) := by ring
        _ = 0 := by rw [hz, mul_zero]
    exact (by decide : (1 : ZMod 479) ≠ 0) h1
  · obtain ⟨u, hu⟩ := zmod479_inv_exists b hb
    have hq : (-(u * a)) ^ 2 + (-(u * a)) + 1 = 0 := by
      calc (-(u * a)) ^ 2 + (-(u * a)) + 1
          = (u * a) ^ 2 - (u * a) * (u * b) + (u * b) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (a ^ 2 - a * b + b ^ 2) := by ring
        _ = 0 := by rw [hz, mul_zero]
    exact zmod479_char_ne_zero (-(u * a)) hq

/-- `j = 0` Safe  Inert-Prime `l = 479` (`479 ≡ 2 mod 3`) `E[479]` `ℤ[ω]`-Irreducibility & Free `G_6`-Orbits Theorem. -/
theorem j0_inert_prime_479_e479_irreducibility
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ (k : ℤ) (P : G), (479 : ℤ) • P = 0 → φ P = k • P → P = 0) ∧
    (∀ (a b : ℤ) (P : G), (479 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((479 : ℤ) ∣ a ∧ (479 : ℤ) ∣ b) → P = 0) ∧
    (∀ P : G, (479 : ℤ) • P = 0 → P ≠ 0 →
      P ≠ φ P ∧ P ≠ φ (φ P) ∧ P ≠ -P ∧ P ≠ -φ P ∧ P ≠ -φ (φ P) ∧
      φ P ≠ φ (φ P) ∧ φ P ≠ -P ∧ φ P ≠ -φ P ∧ φ P ≠ -φ (φ P) ∧
      φ (φ P) ≠ -P ∧ φ (φ P) ≠ -φ P ∧ φ (φ P) ≠ -φ (φ P) ∧
      -P ≠ -φ P ∧ -P ≠ -φ (φ P) ∧ -φ P ≠ -φ (φ P)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hirred : ∀ (a b : ℤ) (P : G), (479 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((479 : ℤ) ∣ a ∧ (479 : ℤ) ∣ b) → P = 0 := by
    intro a b P h479P hrel hndiv
    have hnab : ¬ ((a : ZMod 479) = 0 ∧ (b : ZMod 479) = 0) := by
      rintro ⟨ha0, hb0⟩
      exact hndiv ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 479).mp ha0,
                   (ZMod.intCast_zmod_eq_zero_iff_dvd b 479).mp hb0⟩
    have hnorm_ne : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 479) ≠ 0 := by
      push_cast; exact zmod479_norm_ne_zero (a : ZMod 479) (b : ZMod 479) hnab
    obtain ⟨u, hu⟩ := zmod479_inv_exists ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 479) hnorm_ne
    set ui : ℤ := (u.val : ℤ)
    have hbez_zmod : ((ui * (a ^ 2 - a * b + b ^ 2) - 1 : ℤ) : ZMod 479) = 0 := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_one]
      have huval : (ui : ZMod 479) = u := by exact_mod_cast ZMod.natCast_zmod_val u
      rw [huval, hu, sub_self]
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 479).mp hbez_zmod
    have hbez : ui * (a ^ 2 - a * b + b ^ 2) = 1 + 479 * m := by omega
    have hnormP : (a ^ 2 - a * b + b ^ 2) • P = 0 := by
      have h1 : (a - b) • (a • P + b • φ P) - b • φ (a • P + b • φ P) = 0 := by
        rw [hrel, zsmul_zero, map_zero, zsmul_zero, sub_zero]
      rw [map_add, map_zsmul, map_zsmul, hφ2 P] at h1
      simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul] at h1
      have h2 : (a ^ 2 - a * b + b ^ 2) • P =
          ((a - b) * a) • P + ((a - b) * b) • φ P - ((b * a) • φ P + (-((b * b) • φ P) - (b * b) • P)) := by
        have hP0 : ((a - b) * a) • P + (b * b) • P = (a ^ 2 - a * b + b ^ 2) • P := by
          rw [← add_zsmul]; congr 1; ring
        have hφ0 : ((a - b) * b) • φ P + (b * b) • φ P - (b * a) • φ P = 0 := by
          rw [← add_zsmul]
          have : (a - b) * b + b * b = b * a := by ring
          rw [this, sub_self]
        calc (a ^ 2 - a * b + b ^ 2) • P
            = (((a - b) * a) • P + (b * b) • P) + (((a - b) * b) • φ P + (b * b) • φ P - (b * a) • φ P) := by
                rw [hP0, hφ0, add_zero]
          _ = ((a - b) * a) • P + ((a - b) * b) • φ P - ((b * a) • φ P + (-((b * b) • φ P) - (b * b) • P)) := by abel
      rw [h2]; exact h1
    calc P = (1 : ℤ) • P := by rw [one_zsmul]
      _ = (1 + 479 * m) • P := by rw [add_zsmul, one_zsmul, mul_comm (479 : ℤ) m, mul_zsmul, h479P, zsmul_zero, add_zero]
      _ = (ui * (a ^ 2 - a * b + b ^ 2)) • P := by rw [hbez]
      _ = ui • ((a ^ 2 - a * b + b ^ 2) • P) := by rw [mul_zsmul]
      _ = 0 := by rw [hnormP, zsmul_zero]
  have heig : ∀ (k : ℤ) (P : G), (479 : ℤ) • P = 0 → φ P = k • P → P = 0 := by
    intro k P h479P hφ
    apply hirred k (-1) P h479P
    · rw [hφ, neg_one_zsmul]; abel
    · rintro ⟨_, hdiv⟩
      have hcast : ((-1 : ℤ) : ZMod 479) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-1) 479).mpr hdiv
      exact (by decide : ((-1 : ℤ) : ZMod 479) ≠ 0) hcast
  refine ⟨heig, hirred, ?_⟩
  intro P h479P hne
  have hc1 : ∀ a b : ℤ, ¬ ((479 : ℤ) ∣ a ∧ (479 : ℤ) ∣ b) → a • P + b • φ P ≠ 0 :=
    fun a b hnd h0 => hne (hirred a b P h479P h0 hnd)
  have hnd1 : ¬ ((479 : ℤ) ∣ 1 ∧ (479 : ℤ) ∣ (-1)) := fun ⟨h, _⟩ =>
    (by decide : ((1 : ℤ) : ZMod 479) ≠ 0) ((ZMod.intCast_zmod_eq_zero_iff_dvd 1 479).mpr h)
  have hnd2 : ¬ ((479 : ℤ) ∣ 2 ∧ (479 : ℤ) ∣ 1) := fun ⟨_, h⟩ =>
    (by decide : ((1 : ℤ) : ZMod 479) ≠ 0) ((ZMod.intCast_zmod_eq_zero_iff_dvd 1 479).mpr h)
  have hnd3 : ¬ ((479 : ℤ) ∣ 2 ∧ (479 : ℤ) ∣ 0) := fun ⟨h, _⟩ =>
    (by decide : ((2 : ℤ) : ZMod 479) ≠ 0) ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 479).mpr h)
  have hnd4 : ¬ ((479 : ℤ) ∣ 1 ∧ (479 : ℤ) ∣ 1) := fun ⟨h, _⟩ =>
    (by decide : ((1 : ℤ) : ZMod 479) ≠ 0) ((ZMod.intCast_zmod_eq_zero_iff_dvd 1 479).mpr h)
  have hnd5 : ¬ ((479 : ℤ) ∣ 0 ∧ (479 : ℤ) ∣ 1) := fun ⟨_, h⟩ =>
    (by decide : ((1 : ℤ) : ZMod 479) ≠ 0) ((ZMod.intCast_zmod_eq_zero_iff_dvd 1 479).mpr h)
  have hnd6 : ¬ ((479 : ℤ) ∣ 1 ∧ (479 : ℤ) ∣ 2) := fun ⟨h, _⟩ =>
    (by decide : ((1 : ℤ) : ZMod 479) ≠ 0) ((ZMod.intCast_zmod_eq_zero_iff_dvd 1 479).mpr h)
  have hnd7 : ¬ ((479 : ℤ) ∣ 0 ∧ (479 : ℤ) ∣ 2) := fun ⟨_, h⟩ =>
    (by decide : ((2 : ℤ) : ZMod 479) ≠ 0) ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 479).mpr h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hc1 1 (-1) hnd1 (by rw [one_zsmul, neg_one_zsmul]; calc P + -φ P = P - φ P := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hc1 2 1 hnd2 (by rw [hφ2 P] at h; rw [two_zsmul, one_zsmul]; calc P + P + φ P = P - (-φ P - P) := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hc1 2 0 hnd3 (by rw [two_zsmul, zero_zsmul, add_zero]; calc P + P = P - -P := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hc1 1 1 hnd4 (by rw [one_zsmul, one_zsmul]; calc P + φ P = P - -φ P := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hc1 0 1 hnd5 (by rw [hφ2 P] at h; rw [zero_zsmul, zero_add, one_zsmul]; calc φ P = -((P) - -(-φ P - P)) := by abel
      _ = -0 := by rw [sub_eq_zero.mpr h]
      _ = 0 := neg_zero)
  · intro h; exact hc1 1 2 hnd6 (by rw [hφ2 P] at h; rw [one_zsmul, two_zsmul]; calc P + (φ P + φ P) = φ P - (-φ P - P) := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hc1 1 1 hnd4 (by rw [one_zsmul, one_zsmul]; calc P + φ P = φ P - -P := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hc1 0 2 hnd7 (by rw [zero_zsmul, zero_add, two_zsmul]; calc φ P + φ P = φ P - -φ P := by abel
      _ = 0 := sub_eq_zero.mpr h)
  · intro h; exact hc1 1 0 (fun ⟨h0, _⟩ => hnd4 ⟨h0, h0⟩) (by rw [hφ2 P] at h; rw [one_zsmul, zero_zsmul, add_zero]; calc P = -((φ P) - -(-φ P - P)) := by abel
      _ = -0 := by rw [sub_eq_zero.mpr h]
      _ = 0 := neg_zero)
  · intro h; exact hc1 0 1 hnd5 (by rw [hφ2 P] at h; rw [zero_zsmul, zero_add, one_zsmul]; calc φ P = -((-φ P - P) - -P) := by abel
      _ = -0 := by rw [sub_eq_zero.mpr h]
      _ = 0 := neg_zero)
  · intro h; exact hc1 1 0 (fun ⟨h0, _⟩ => hnd4 ⟨h0, h0⟩) (by rw [hφ2 P] at h; rw [one_zsmul, zero_zsmul, add_zero]; calc P = -((-φ P - P) - -φ P) := by abel
      _ = -0 := by rw [sub_eq_zero.mpr h]
      _ = 0 := neg_zero)
  · intro h; exact hc1 2 2 (fun ⟨h0, _⟩ => hnd3 ⟨h0, dvd_zero _⟩) (by
      rw [hφ2 P] at h; rw [two_zsmul, two_zsmul]
      calc (P + P) + (φ P + φ P) = -((-φ P - P) - -(-φ P - P)) := by abel
        _ = -0 := by rw [sub_eq_zero.mpr h]
        _ = 0 := neg_zero)
  · intro h; exact hc1 1 (-1) hnd1 (by rw [one_zsmul, neg_one_zsmul]; calc P + -φ P = P - φ P := by abel
      _ = 0 := sub_eq_zero.mpr (neg_inj.mp h))
  · intro h; exact hc1 2 1 hnd2 (by have h' := neg_inj.mp h; rw [hφ2 P] at h'; rw [two_zsmul, one_zsmul]; calc P + P + φ P = P - (-φ P - P) := by abel
      _ = 0 := sub_eq_zero.mpr h')
  · intro h; exact hc1 1 2 hnd6 (by have h' := neg_inj.mp h; rw [hφ2 P] at h'; rw [one_zsmul, two_zsmul]; calc P + (φ P + φ P) = φ P - (-φ P - P) := by abel
      _ = 0 := sub_eq_zero.mpr h')

end B85F_1

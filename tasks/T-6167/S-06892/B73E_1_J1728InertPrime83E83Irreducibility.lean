import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B73E_1

private theorem zmod83_char_c0 : ∀ x : Fin 42, (x.val : ZMod 83) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod83_char_c1 : ∀ x : Fin 41, ((x.val + 42 : ℕ) : ZMod 83) ^ 2 + 1 ≠ 0 := by decide

private theorem zmod83_char_ne_zero (t : ZMod 83) : t ^ 2 + 1 ≠ 0 := by
  by_cases h0 : t.val < 42
  · simpa [ZMod.natCast_zmod_val] using zmod83_char_c0 ⟨t.val, h0⟩
  ·
    have hc := zmod83_char_c1 ⟨t.val - 42, by have := t.val_lt; omega⟩
    have hv : t.val - 42 + 42 = t.val := by omega
    rw [hv, ZMod.natCast_zmod_val] at hc; exact hc

private theorem zmod83_cop_c0 : ∀ x : Fin 42, x.val ≠ 0 → Nat.Coprime x.val 83 := by decide
private theorem zmod83_cop_c1 : ∀ x : Fin 41, Nat.Coprime (x.val + 42) 83 := by decide

private theorem zmod83_coprime (x : ZMod 83) (hx : x ≠ 0) : Nat.Coprime x.val 83 := by
  have hxv : x.val ≠ 0 := by intro h0; exact hx (by rw [← ZMod.natCast_zmod_val x, h0]; rfl)
  by_cases h0 : x.val < 42
  · exact zmod83_cop_c0 ⟨x.val, h0⟩ hxv
  ·
    have hc := zmod83_cop_c1 ⟨x.val - 42, by have := x.val_lt; omega⟩
    have hv : x.val - 42 + 42 = x.val := by omega
    rwa [hv] at hc

private theorem zmod83_inv_exists (x : ZMod 83) (hx : x ≠ 0) : ∃ u : ZMod 83, u * x = 1 := by
  have hcop : Nat.Coprime x.val 83 := zmod83_coprime x hx
  have hgcd : (Nat.gcd x.val 83 : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
  refine ⟨(Nat.gcdA x.val 83 : ZMod 83), ?_⟩
  have hbez : (Nat.gcd x.val 83 : ℤ) = (x.val : ℤ) * Nat.gcdA x.val 83 + (83 : ℕ) * Nat.gcdB x.val 83 :=
    Nat.gcd_eq_gcd_ab x.val 83
  rw [hgcd] at hbez
  have hcast := congrArg (Int.cast : ℤ → ZMod 83) hbez
  have hL : ((83 : ℕ) : ZMod 83) = 0 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
             ZMod.natCast_zmod_val, hL, zero_mul, add_zero] at hcast
  rw [mul_comm]; simpa using hcast.symm

private theorem zmod83_norm_ne_zero (x y : ZMod 83) (hxy : ¬ (x = 0 ∧ y = 0)) :
    x ^ 2 + y ^ 2 ≠ 0 := by
  intro h
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := fun hx0 => hxy ⟨hx0, rfl⟩
    obtain ⟨u, hu⟩ := zmod83_inv_exists x hx
    have h1 : (1 : ZMod 83) = 0 := by
      calc (1 : ZMod 83) = (u * x) * (u * x) := by rw [hu, one_mul]
        _ = u ^ 2 * (x ^ 2 + 0 ^ 2) := by ring
        _ = 0 := by rw [h, mul_zero]
    exact (by decide : (1 : ZMod 83) ≠ 0) h1
  · obtain ⟨u, hu⟩ := zmod83_inv_exists y hy
    have hq : (u * x) ^ 2 + 1 = 0 := by
      calc (u * x) ^ 2 + 1 = (u * x) ^ 2 + (u * y) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (x ^ 2 + y ^ 2) := by ring
        _ = 0 := by rw [h, mul_zero]
    exact zmod83_char_ne_zero (u * x) hq

private theorem int_inv_mod83 (n : ℤ) (hn : (n : ZMod 83) ≠ 0) :
    ∃ u v : ℤ, u * n + v * 83 = 1 := by
  obtain ⟨uz, huz⟩ := zmod83_inv_exists (n : ZMod 83) hn
  have hdiv : (83 : ℤ) ∣ ((uz.val : ℤ) * n - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 83).mp (by push_cast; rw [ZMod.natCast_zmod_val, huz, sub_self])
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨uz.val, -k, ?_⟩
  omega

/-- `j = 1728` Safe Inert-Prime `l = 83` (`83 ≡ 3 mod 4`) `E[83]` `ℤ[i]`-Irreducibility & Free `G_4`-Orbits Theorem. -/
theorem j1728_inert_prime_83_e83_irreducibility {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ (k : ℤ) (P : G), (83 : ℤ) • P = 0 → φ P = k • P → P = 0) ∧
    (∀ (a b : ℤ) (P : G), (83 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((83 : ℤ) ∣ a ∧ (83 : ℤ) ∣ b) → P = 0) ∧
    (∀ P : G, (83 : ℤ) • P = 0 → P ≠ 0 →
      P ≠ φ P ∧ P ≠ -P ∧ P ≠ -φ P ∧ φ P ≠ -P ∧ φ P ≠ -φ P ∧ -P ≠ -φ P) := by
  have hirred : ∀ (a b : ℤ) (P : G), (83 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((83 : ℤ) ∣ a ∧ (83 : ℤ) ∣ b) → P = 0 := by
    intro a b P hl hab hndiv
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
    have hnz : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 83) ≠ 0 := by
      push_cast
      refine zmod83_norm_ne_zero (a : ZMod 83) (b : ZMod 83) ?_
      intro ⟨ha0, hb0⟩
      exact hndiv ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 83).mp ha0,
                   (ZMod.intCast_zmod_eq_zero_iff_dvd b 83).mp hb0⟩
    obtain ⟨u, v, huv⟩ := int_inv_mod83 (a ^ 2 + b ^ 2) hnz
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (u * (a ^ 2 + b ^ 2) + v * 83) • P := by rw [huv]
      _ = u • ((a ^ 2 + b ^ 2) • P) + v • ((83 : ℤ) • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [hkill, hl, zsmul_zero, zsmul_zero, add_zero]
  have heig : ∀ (k : ℤ) (P : G), (83 : ℤ) • P = 0 → φ P = k • P → P = 0 := by
    intro k P hl hφ
    refine hirred (-k) 1 P hl ?_ (by intro ⟨_, h1⟩; norm_num at h1)
    rw [hφ, one_zsmul, neg_zsmul, neg_add_cancel]
  refine ⟨heig, hirred, ?_⟩
  intro P hl hP
  have hne : ∀ a b : ℤ, ¬ ((83 : ℤ) ∣ a ∧ (83 : ℤ) ∣ b) → a • P + b • φ P = 0 → False :=
    fun a b hnd h0 => hP (hirred a b P hl h0 hnd)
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

end B73E_1

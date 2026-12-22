import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B107E_1

private theorem zmod479_char_c0 : ∀ x : Fin 47, (x.val : ZMod 479) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod479_char_c1 : ∀ x : Fin 47, ((x.val + 47 : ℕ) : ZMod 479) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod479_char_c2 : ∀ x : Fin 47, ((x.val + 94 : ℕ) : ZMod 479) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod479_char_c3 : ∀ x : Fin 47, ((x.val + 141 : ℕ) : ZMod 479) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod479_char_c4 : ∀ x : Fin 47, ((x.val + 188 : ℕ) : ZMod 479) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod479_char_c5 : ∀ x : Fin 47, ((x.val + 235 : ℕ) : ZMod 479) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod479_char_c6 : ∀ x : Fin 47, ((x.val + 282 : ℕ) : ZMod 479) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod479_char_c7 : ∀ x : Fin 47, ((x.val + 329 : ℕ) : ZMod 479) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod479_char_c8 : ∀ x : Fin 47, ((x.val + 376 : ℕ) : ZMod 479) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod479_char_c9 : ∀ x : Fin 47, ((x.val + 423 : ℕ) : ZMod 479) ^ 2 + 1 ≠ 0 := by decide
private theorem zmod479_char_c10 : ∀ x : Fin 9, ((x.val + 470 : ℕ) : ZMod 479) ^ 2 + 1 ≠ 0 := by decide

private theorem zmod479_char_ne_zero (t : ZMod 479) : t ^ 2 + 1 ≠ 0 := by
  by_cases h0 : t.val < 47
  · simpa [ZMod.natCast_zmod_val] using zmod479_char_c0 ⟨t.val, h0⟩
  ·
    by_cases h1 : t.val < 94
    · have hc := zmod479_char_c1 ⟨t.val - 47, by omega⟩
      have hv : t.val - 47 + 47 = t.val := by omega
      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
    ·
      by_cases h2 : t.val < 141
      · have hc := zmod479_char_c2 ⟨t.val - 94, by omega⟩
        have hv : t.val - 94 + 94 = t.val := by omega
        rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
      ·
        by_cases h3 : t.val < 188
        · have hc := zmod479_char_c3 ⟨t.val - 141, by omega⟩
          have hv : t.val - 141 + 141 = t.val := by omega
          rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
        ·
          by_cases h4 : t.val < 235
          · have hc := zmod479_char_c4 ⟨t.val - 188, by omega⟩
            have hv : t.val - 188 + 188 = t.val := by omega
            rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
          ·
            by_cases h5 : t.val < 282
            · have hc := zmod479_char_c5 ⟨t.val - 235, by omega⟩
              have hv : t.val - 235 + 235 = t.val := by omega
              rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
            ·
              by_cases h6 : t.val < 329
              · have hc := zmod479_char_c6 ⟨t.val - 282, by omega⟩
                have hv : t.val - 282 + 282 = t.val := by omega
                rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
              ·
                by_cases h7 : t.val < 376
                · have hc := zmod479_char_c7 ⟨t.val - 329, by omega⟩
                  have hv : t.val - 329 + 329 = t.val := by omega
                  rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
                ·
                  by_cases h8 : t.val < 423
                  · have hc := zmod479_char_c8 ⟨t.val - 376, by omega⟩
                    have hv : t.val - 376 + 376 = t.val := by omega
                    rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
                  ·
                    by_cases h9 : t.val < 470
                    · have hc := zmod479_char_c9 ⟨t.val - 423, by omega⟩
                      have hv : t.val - 423 + 423 = t.val := by omega
                      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc
                    ·
                      have hc := zmod479_char_c10 ⟨t.val - 470, by have := t.val_lt; omega⟩
                      have hv : t.val - 470 + 470 = t.val := by omega
                      rw [hv, ZMod.natCast_zmod_val] at hc; exact hc

private theorem zmod479_cop_c0 : ∀ x : Fin 47, x.val ≠ 0 → Nat.Coprime x.val 479 := by decide
private theorem zmod479_cop_c1 : ∀ x : Fin 47, Nat.Coprime (x.val + 47) 479 := by decide
private theorem zmod479_cop_c2 : ∀ x : Fin 47, Nat.Coprime (x.val + 94) 479 := by decide
private theorem zmod479_cop_c3 : ∀ x : Fin 47, Nat.Coprime (x.val + 141) 479 := by decide
private theorem zmod479_cop_c4 : ∀ x : Fin 47, Nat.Coprime (x.val + 188) 479 := by decide
private theorem zmod479_cop_c5 : ∀ x : Fin 47, Nat.Coprime (x.val + 235) 479 := by decide
private theorem zmod479_cop_c6 : ∀ x : Fin 47, Nat.Coprime (x.val + 282) 479 := by decide
private theorem zmod479_cop_c7 : ∀ x : Fin 47, Nat.Coprime (x.val + 329) 479 := by decide
private theorem zmod479_cop_c8 : ∀ x : Fin 47, Nat.Coprime (x.val + 376) 479 := by decide
private theorem zmod479_cop_c9 : ∀ x : Fin 47, Nat.Coprime (x.val + 423) 479 := by decide
private theorem zmod479_cop_c10 : ∀ x : Fin 9, Nat.Coprime (x.val + 470) 479 := by decide

private theorem zmod479_coprime (x : ZMod 479) (hx : x ≠ 0) : Nat.Coprime x.val 479 := by
  have hxv : x.val ≠ 0 := by intro h0; exact hx (by rw [← ZMod.natCast_zmod_val x, h0]; rfl)
  by_cases h0 : x.val < 47
  · exact zmod479_cop_c0 ⟨x.val, h0⟩ hxv
  ·
    by_cases h1 : x.val < 94
    · have hc := zmod479_cop_c1 ⟨x.val - 47, by omega⟩
      have hv : x.val - 47 + 47 = x.val := by omega
      rwa [hv] at hc
    ·
      by_cases h2 : x.val < 141
      · have hc := zmod479_cop_c2 ⟨x.val - 94, by omega⟩
        have hv : x.val - 94 + 94 = x.val := by omega
        rwa [hv] at hc
      ·
        by_cases h3 : x.val < 188
        · have hc := zmod479_cop_c3 ⟨x.val - 141, by omega⟩
          have hv : x.val - 141 + 141 = x.val := by omega
          rwa [hv] at hc
        ·
          by_cases h4 : x.val < 235
          · have hc := zmod479_cop_c4 ⟨x.val - 188, by omega⟩
            have hv : x.val - 188 + 188 = x.val := by omega
            rwa [hv] at hc
          ·
            by_cases h5 : x.val < 282
            · have hc := zmod479_cop_c5 ⟨x.val - 235, by omega⟩
              have hv : x.val - 235 + 235 = x.val := by omega
              rwa [hv] at hc
            ·
              by_cases h6 : x.val < 329
              · have hc := zmod479_cop_c6 ⟨x.val - 282, by omega⟩
                have hv : x.val - 282 + 282 = x.val := by omega
                rwa [hv] at hc
              ·
                by_cases h7 : x.val < 376
                · have hc := zmod479_cop_c7 ⟨x.val - 329, by omega⟩
                  have hv : x.val - 329 + 329 = x.val := by omega
                  rwa [hv] at hc
                ·
                  by_cases h8 : x.val < 423
                  · have hc := zmod479_cop_c8 ⟨x.val - 376, by omega⟩
                    have hv : x.val - 376 + 376 = x.val := by omega
                    rwa [hv] at hc
                  ·
                    by_cases h9 : x.val < 470
                    · have hc := zmod479_cop_c9 ⟨x.val - 423, by omega⟩
                      have hv : x.val - 423 + 423 = x.val := by omega
                      rwa [hv] at hc
                    ·
                      have hc := zmod479_cop_c10 ⟨x.val - 470, by have := x.val_lt; omega⟩
                      have hv : x.val - 470 + 470 = x.val := by omega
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
    a ^ 2 + b ^ 2 ≠ 0 := by
  intro hz
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := fun ha0 => h ⟨ha0, rfl⟩
    obtain ⟨u, hu⟩ := zmod479_inv_exists a ha
    have h1 : (1 : ZMod 479) = 0 := by
      calc (1 : ZMod 479) = (u * a) * (u * a) := by rw [hu, one_mul]
        _ = u ^ 2 * (a ^ 2 + 0 ^ 2) := by ring
        _ = 0 := by rw [hz, mul_zero]
    exact (by decide : (1 : ZMod 479) ≠ 0) h1
  · obtain ⟨u, hu⟩ := zmod479_inv_exists b hb
    have hq : (u * a) ^ 2 + 1 = 0 := by
      calc (u * a) ^ 2 + 1 = (u * a) ^ 2 + (u * b) ^ 2 := by rw [hu]; ring
        _ = u ^ 2 * (a ^ 2 + b ^ 2) := by ring
        _ = 0 := by rw [hz, mul_zero]
    exact zmod479_char_ne_zero (u * a) hq

/-- `j = 1728` Safe  Inert-Prime `l = 479` (`479 ≡ 3 mod 4`) `E[479]` `ℤ[i]`-Irreducibility & Free `G_4`-Orbits Theorem. -/
theorem j1728_inert_prime_479_e479_irreducibility
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ (k : ℤ) (P : G), (479 : ℤ) • P = 0 → φ P = k • P → P = 0) ∧
    (∀ (a b : ℤ) (P : G), (479 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((479 : ℤ) ∣ a ∧ (479 : ℤ) ∣ b) → P = 0) ∧
    (∀ P : G, (479 : ℤ) • P = 0 → P ≠ 0 →
      P ≠ φ P ∧ P ≠ -P ∧ P ≠ -φ P ∧
      φ P ≠ -P ∧ φ P ≠ -φ P ∧ -P ≠ -φ P) := by
  have hirred : ∀ (a b : ℤ) (P : G), (479 : ℤ) • P = 0 → a • P + b • φ P = 0 →
      ¬ ((479 : ℤ) ∣ a ∧ (479 : ℤ) ∣ b) → P = 0 := by
    intro a b P h479P hrel hndiv
    have hnab : ¬ ((a : ZMod 479) = 0 ∧ (b : ZMod 479) = 0) := by
      rintro ⟨ha0, hb0⟩
      exact hndiv ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 479).mp ha0,
                   (ZMod.intCast_zmod_eq_zero_iff_dvd b 479).mp hb0⟩
    have hnorm_ne : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 479) ≠ 0 := by
      push_cast; exact zmod479_norm_ne_zero (a : ZMod 479) (b : ZMod 479) hnab
    obtain ⟨u, hu⟩ := zmod479_inv_exists ((a ^ 2 + b ^ 2 : ℤ) : ZMod 479) hnorm_ne
    set ui : ℤ := (u.val : ℤ)
    have hbez_zmod : ((ui * (a ^ 2 + b ^ 2) - 1 : ℤ) : ZMod 479) = 0 := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_one]
      have huval : (ui : ZMod 479) = u := by exact_mod_cast ZMod.natCast_zmod_val u
      rw [huval, hu, sub_self]
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 479).mp hbez_zmod
    have hbez : ui * (a ^ 2 + b ^ 2) = 1 + 479 * m := by omega
    have hnormP : (a ^ 2 + b ^ 2) • P = 0 := by
      have h1 : a • (a • P + b • φ P) - b • φ (a • P + b • φ P) = 0 := by
        rw [hrel, zsmul_zero, map_zero, zsmul_zero, sub_zero]
      rw [map_add, map_zsmul, map_zsmul, hcm P] at h1
      simp only [zsmul_add, zsmul_neg, ← mul_zsmul] at h1
      have h2 : (a ^ 2 + b ^ 2) • P = (a * a) • P + (a * b) • φ P - ((b * a) • φ P + -((b * b) • P)) := by
        have hP0 : (a * a) • P + (b * b) • P = (a ^ 2 + b ^ 2) • P := by
          rw [← add_zsmul]; congr 1; ring
        have hφ0 : (a * b) • φ P - (b * a) • φ P = 0 := by rw [mul_comm a b, sub_self]
        calc (a ^ 2 + b ^ 2) • P
            = ((a * a) • P + (b * b) • P) + ((a * b) • φ P - (b * a) • φ P) := by rw [hP0, hφ0, add_zero]
          _ = (a * a) • P + (a * b) • φ P - ((b * a) • φ P + -((b * b) • P)) := by abel
      rw [h2]; exact h1
    calc P = (1 : ℤ) • P := by rw [one_zsmul]
      _ = (1 + 479 * m) • P := by rw [add_zsmul, one_zsmul, mul_comm (479 : ℤ) m, mul_zsmul, h479P, zsmul_zero, add_zero]
      _ = (ui * (a ^ 2 + b ^ 2)) • P := by rw [hbez]
      _ = ui • ((a ^ 2 + b ^ 2) • P) := by rw [mul_zsmul]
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
  have h1 : P ≠ φ P := fun h => hne (heig 1 P h479P (by rw [one_zsmul]; exact h.symm))
  have h2 : P ≠ -P := fun h => hne (hirred 2 0 P h479P
    (by rw [zero_zsmul, add_zero]; calc (2 : ℤ) • P = P - -P := by rw [two_zsmul]; abel
      _ = 0 := sub_eq_zero.mpr h)
    (by rintro ⟨hdiv, _⟩
        have hc : ((2 : ℤ) : ZMod 479) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 479).mpr hdiv
        exact (by decide : ((2 : ℤ) : ZMod 479) ≠ 0) hc))
  have h3 : P ≠ -φ P := fun h => hne (heig (-1) P h479P
    (by rw [neg_one_zsmul]; calc φ P = -(-φ P) := by abel
      _ = -P := by rw [← h]))
  have h4 : φ P ≠ -P := fun h => hne (heig (-1) P h479P (by rw [neg_one_zsmul]; exact h))
  have h5 : φ P ≠ -φ P := fun h => hne (by
    have h2phi : (2 : ℤ) • φ P = 0 := by
      calc (2 : ℤ) • φ P = φ P - -φ P := by rw [two_zsmul]; abel
        _ = 0 := sub_eq_zero.mpr h
    exact hirred 0 2 P h479P (by rw [zero_zsmul, zero_add]; exact h2phi)
      (by rintro ⟨_, hdiv⟩
          have hc : ((2 : ℤ) : ZMod 479) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 479).mpr hdiv
          exact (by decide : ((2 : ℤ) : ZMod 479) ≠ 0) hc))
  have h6 : -P ≠ -φ P := fun h => h1 (neg_inj.mp h)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end B107E_1

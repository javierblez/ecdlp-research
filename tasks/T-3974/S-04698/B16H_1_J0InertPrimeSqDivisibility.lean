import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

namespace B16H_1

/-- Eisenstein integer norm `N(a + b*ω) = a^2 - a*b + b^2`, representing `#E(F_p) = N(π - 1)`
    for every ordinary `j = 0` elliptic curve over `F_p` (`p ≡ 1 mod 3`). -/
def eNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

/-- Universal Inert-Prime Square-Divisibility Theorem in `ℤ[ω]`:
    for ANY prime `q` where `-3` is not a square in `ZMod q` (every odd inert prime `q ≡ 2 mod 3`),
    if `q ∣ eNorm a b`, then `q ∣ a`, `q ∣ b`, and therefore `q^2 ∣ eNorm a b`.
    Applied to `π - 1 ∈ ℤ[ω]`, this proves `q ∣ #E(F_p) → q^2 ∣ #E(F_p)` for EVERY ordinary
    `j = 0` elliptic curve over `F_p` and EVERY inert prime `q ≡ 2 (mod 3)`. -/
theorem inert_prime_dvd_eNorm_sq (q : ℕ) [Fact q.Prime]
    (hn3 : ∀ x : ZMod q, x ^ 2 + 3 ≠ 0) (a b : ℤ)
    (hdvd : (q : ℤ) ∣ eNorm a b) :
    (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b ∧ ((q : ℤ) ^ 2) ∣ eNorm a b := by
  have hmod : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (eNorm a b) q).mpr hdvd
  have hq0 : (a : ZMod q) ^ 2 - (a : ZMod q) * (b : ZMod q) + (b : ZMod q) ^ 2 = 0 := by
    simpa [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow] using hmod
  have h4 : (2 * (a : ZMod q) - (b : ZMod q)) ^ 2 + 3 * (b : ZMod q) ^ 2 = 0 := by
    calc (2 * (a : ZMod q) - (b : ZMod q)) ^ 2 + 3 * (b : ZMod q) ^ 2
        = 4 * ((a : ZMod q) ^ 2 - (a : ZMod q) * (b : ZMod q) + (b : ZMod q) ^ 2) := by ring
      _ = 4 * 0 := by rw [hq0]
      _ = 0 := by ring
  have hb0 : (b : ZMod q) = 0 := by
    by_contra hbne
    have hinv : ((2 * (a : ZMod q) - (b : ZMod q)) * (b : ZMod q)⁻¹) ^ 2 + 3 = 0 := by
      have hmul : ((2 * (a : ZMod q) - (b : ZMod q)) ^ 2 + 3 * (b : ZMod q) ^ 2) *
          ((b : ZMod q)⁻¹) ^ 2 = 0 := by
        rw [h4]; ring
      have hbb : (b : ZMod q) * (b : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ hbne
      calc ((2 * (a : ZMod q) - (b : ZMod q)) * (b : ZMod q)⁻¹) ^ 2 + 3
          = (2 * (a : ZMod q) - (b : ZMod q)) ^ 2 * ((b : ZMod q)⁻¹) ^ 2 +
            3 * ((b : ZMod q) * (b : ZMod q)⁻¹) ^ 2 := by rw [hbb]; ring
        _ = ((2 * (a : ZMod q) - (b : ZMod q)) ^ 2 + 3 * (b : ZMod q) ^ 2) *
            ((b : ZMod q)⁻¹) ^ 2 := by ring
        _ = 0 := hmul
    exact hn3 ((2 * (a : ZMod q) - (b : ZMod q)) * (b : ZMod q)⁻¹) hinv
  have ha0 : (a : ZMod q) = 0 := by
    rw [hb0] at hq0
    have ha2 : (a : ZMod q) ^ 2 = 0 := by
      calc (a : ZMod q) ^ 2 = (a : ZMod q) ^ 2 - (a : ZMod q) * 0 + 0 ^ 2 := by ring
        _ = 0 := hq0
    exact sq_eq_zero_iff.mp ha2
  have hda : (q : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp ha0
  have hdb : (q : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp hb0
  rcases hda with ⟨ka, rfl⟩
  rcases hdb with ⟨kb, rfl⟩
  refine ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩, ⟨ka ^ 2 - ka * kb + kb ^ 2, ?_⟩⟩
  unfold eNorm; ring

private lemma no_root_5 : ∀ x : ZMod 5, x ^ 2 + 3 ≠ 0 := by decide
private lemma no_root_11 : ∀ x : ZMod 11, x ^ 2 + 3 ≠ 0 := by decide
private lemma no_root_17 : ∀ x : ZMod 17, x ^ 2 + 3 ≠ 0 := by decide
private lemma no_root_23 : ∀ x : ZMod 23, x ^ 2 + 3 ≠ 0 := by decide

/-- Concrete instantiation for the first five inert primes `q ∈ {2, 5, 11, 17, 23}`:
    no ordinary `j = 0` curve over `F_p` can have exact valuation `v_q(#E(F_p)) = 1` for
    any `q ∈ {2, 5, 11, 17, 23}`! -/
theorem inert_primes_small_sq_dvd (a b : ℤ) :
    ((2 : ℤ) ∣ eNorm a b → (4 : ℤ) ∣ eNorm a b) ∧
    ((5 : ℤ) ∣ eNorm a b → (25 : ℤ) ∣ eNorm a b) ∧
    ((11 : ℤ) ∣ eNorm a b → (121 : ℤ) ∣ eNorm a b) ∧
    ((17 : ℤ) ∣ eNorm a b → (289 : ℤ) ∣ eNorm a b) ∧
    ((23 : ℤ) ∣ eNorm a b → (529 : ℤ) ∣ eNorm a b) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h2 : (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b := by
      have hm : (a ^ 2 - a * b + b ^ 2) % 2 = 0 := Int.emod_eq_zero_of_dvd h
      have hsq : (a % 2) * (a % 2) - (a % 2) * (b % 2) + (b % 2) * (b % 2) ≡
          a ^ 2 - a * b + b ^ 2 [ZMOD 2] := by
        change ((a % 2) * (a % 2) - (a % 2) * (b % 2) + (b % 2) * (b % 2)) % 2 =
            (a ^ 2 - a * b + b ^ 2) % 2
        simp [sq, Int.sub_emod, Int.add_emod, Int.mul_emod]
      have hm2 : ((a % 2) * (a % 2) - (a % 2) * (b % 2) + (b % 2) * (b % 2)) % 2 = 0 := by
        rw [hsq, hm]
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := Int.emod_two_eq_zero_or_one a
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := Int.emod_two_eq_zero_or_one b
      rcases ha2 with ha | ha <;> rcases hb2 with hb | hb
      · exact ⟨Int.dvd_of_emod_eq_zero ha, Int.dvd_of_emod_eq_zero hb⟩
      · rw [ha, hb] at hm2; omega
      · rw [ha, hb] at hm2; omega
      · rw [ha, hb] at hm2; omega
    rcases h2 with ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩⟩
    exact ⟨ka ^ 2 - ka * kb + kb ^ 2, by unfold eNorm; ring⟩
  · intro h
    have := (inert_prime_dvd_eNorm_sq 5 no_root_5 a b h).2.2
    simpa using this
  · intro h
    have := (inert_prime_dvd_eNorm_sq 11 no_root_11 a b h).2.2
    simpa using this
  · intro h
    have := (inert_prime_dvd_eNorm_sq 17 no_root_17 a b h).2.2
    simpa using this
  · intro h
    have := (inert_prime_dvd_eNorm_sq 23 no_root_23 a b h).2.2
    simpa using this

end B16H_1

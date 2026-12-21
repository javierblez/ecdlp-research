import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

namespace B19H_1

/-- Eisenstein Prime Splitting & Explicit Cube-Root Pinning Theorem in `ZMod p`:
    for ANY prime `p` represented as an Eisenstein norm `a^2 - a*b + b^2 = p` and ANY primitive
    cube root `β : ZMod p` (`β^2 + β + 1 = 0`):
    1. `(a + b*β) * (a + b*(-1 - β)) = 0` in `ZMod p`.
    2. `(b : ZMod p) ≠ 0` (since `p ∣ b` would force `p^2 ∣ p`, impossible for prime `p`).
    3. `β` is pinned explicitly to `-(a : ZMod p) * (b : ZMod p)⁻¹` or `((a : ZMod p) - (b : ZMod p)) * (b : ZMod p)⁻¹`! -/
theorem eisenstein_prime_splitting_pins_beta (p : ℕ) [hp : Fact p.Prime] (a b : ℤ)
    (hnorm : a ^ 2 - a * b + b ^ 2 = (p : ℤ)) (β : ZMod p) (hβ : β ^ 2 + β + 1 = 0) :
    (((a : ZMod p) + (b : ZMod p) * β) * ((a : ZMod p) + (b : ZMod p) * (-1 - β)) = 0) ∧
    ((b : ZMod p) ≠ 0) ∧
    (β = -(a : ZMod p) * (b : ZMod p)⁻¹ ∨ β = ((a : ZMod p) - (b : ZMod p)) * (b : ZMod p)⁻¹) := by
  have hmod : (a : ZMod p) ^ 2 - (a : ZMod p) * (b : ZMod p) + (b : ZMod p) ^ 2 = 0 := by
    have h0 : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod p) = 0 := by
      rw [hnorm]; simp
    simpa [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow] using h0
  have hfac : ((a : ZMod p) + (b : ZMod p) * β) * ((a : ZMod p) + (b : ZMod p) * (-1 - β)) = 0 := by
    calc ((a : ZMod p) + (b : ZMod p) * β) * ((a : ZMod p) + (b : ZMod p) * (-1 - β))
        = ((a : ZMod p) ^ 2 - (a : ZMod p) * (b : ZMod p) + (b : ZMod p) ^ 2) -
          (b : ZMod p) ^ 2 * (β ^ 2 + β + 1) := by ring
      _ = 0 - (b : ZMod p) ^ 2 * 0 := by rw [hmod, hβ]
      _ = 0 := by ring
  have hbne : (b : ZMod p) ≠ 0 := by
    intro hb0
    have hdb : (p : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0
    have ha2 : (a : ZMod p) ^ 2 = 0 := by
      rw [hb0] at hmod
      calc (a : ZMod p) ^ 2 = (a : ZMod p) ^ 2 - (a : ZMod p) * 0 + 0 ^ 2 := by ring
        _ = 0 := hmod
    have hda : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp (sq_eq_zero_iff.mp ha2)
    rcases hda with ⟨ka, rfl⟩
    rcases hdb with ⟨kb, rfl⟩
    have hp2 : ((p : ℤ) ^ 2) ∣ (p : ℤ) :=
      ⟨ka ^ 2 - ka * kb + kb ^ 2, by
        calc (p : ℤ) = (p * ka) ^ 2 - (p * ka) * (p * kb) + (p * kb) ^ 2 := hnorm.symm
          _ = (p : ℤ) ^ 2 * (ka ^ 2 - ka * kb + kb ^ 2) := by ring⟩
    rcases hp2 with ⟨m, hm⟩
    have hppos : (1 : ℤ) < p := by exact_mod_cast hp.out.one_lt
    have hm1 : (p : ℤ) * m = 1 := by
      have : (p : ℤ) * ((p : ℤ) * m - 1) = 0 := by
        calc (p : ℤ) * ((p : ℤ) * m - 1) = (p : ℤ) ^ 2 * m - (p : ℤ) := by ring
          _ = (p : ℤ) - (p : ℤ) := by rw [← hm]
          _ = 0 := by ring
      have hp0 : (p : ℤ) ≠ 0 := by omega
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hp0)
    have hpdvd1 : (p : ℤ) ∣ 1 := ⟨m, hm1.symm⟩
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hpdvd1
    omega
  refine ⟨hfac, hbne, ?_⟩
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left
    have hmul : (b : ZMod p) * β = -(a : ZMod p) := eq_neg_of_add_eq_zero_right h1
    calc β = (b : ZMod p)⁻¹ * ((b : ZMod p) * β) := by
            rw [← mul_assoc, inv_mul_cancel₀ hbne, one_mul]
      _ = (b : ZMod p)⁻¹ * (-(a : ZMod p)) := by rw [hmul]
      _ = -(a : ZMod p) * (b : ZMod p)⁻¹ := by ring
  · right
    have hmul : (b : ZMod p) * β = (a : ZMod p) - (b : ZMod p) := by
      have := congrArg (· + (b : ZMod p) * β) h2
      calc (b : ZMod p) * β = 0 + (b : ZMod p) * β := by ring
        _ = ((a : ZMod p) + (b : ZMod p) * (-1 - β)) + (b : ZMod p) * β := by rw [h2]
        _ = (a : ZMod p) - (b : ZMod p) := by ring
    calc β = (b : ZMod p)⁻¹ * ((b : ZMod p) * β) := by
            rw [← mul_assoc, inv_mul_cancel₀ hbne, one_mul]
      _ = (b : ZMod p)⁻¹ * ((a : ZMod p) - (b : ZMod p)) := by rw [hmul]
      _ = ((a : ZMod p) - (b : ZMod p)) * (b : ZMod p)⁻¹ := by ring

end B19H_1

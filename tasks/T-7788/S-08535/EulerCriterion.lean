import Mathlib

namespace EulerCriterion

lemma zp_eq_half (p : ℕ) (hp2 : p ≠ 2) [Fact p.Prime] :
    p / 2 * 2 = p - 1 := by
  have hodd : Odd p := (Fact.out : Nat.Prime p).odd_of_ne_two hp2
  rcases hodd with ⟨k, hk⟩
  omega

theorem zmod_unit_isSquare_iff_pow_half {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (u : (ZMod p)ˣ) :
    IsSquare u ↔ u ^ (p / 2) = 1 := by
  have h2 : ringChar (ZMod p) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n]
  have h := FiniteField.unit_isSquare_iff (F := ZMod p) h2 u
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  simpa [hcard] using h

theorem zmod_pow_half_sq_eq_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {a : ZMod p} (ha : a ≠ 0) :
    (a ^ (p / 2)) ^ 2 = 1 := by
  rw [← pow_mul, zp_eq_half p hp2]
  exact ZMod.pow_card_sub_one_eq_one ha

theorem zmod_pow_half_eq_one_or_neg_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {a : ZMod p} (ha : a ≠ 0) :
    a ^ (p / 2) = 1 ∨ a ^ (p / 2) = -1 :=
  sq_eq_one_iff.mp (zmod_pow_half_sq_eq_one hp2 ha)

theorem zmod_isSquare_iff_pow_half {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {a : ZMod p} (ha : a ≠ 0) :
    IsSquare a ↔ a ^ (p / 2) = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x ≠ 0 := by
      intro hx0
      apply ha
      rw [hx0]
      ring
    rw [show x * x = x ^ 2 by ring, ← pow_mul,
      show 2 * (p / 2) = p - 1 by rw [mul_comm]; exact zp_eq_half p hp2]
    exact ZMod.pow_card_sub_one_eq_one hx
  · intro hpow
    let u : (ZMod p)ˣ := Units.mk0 a ha
    have hu : IsSquare u := by
      rw [zmod_unit_isSquare_iff_pow_half hp2]
      apply Units.ext
      simpa [u] using hpow
    rcases hu with ⟨v, hv⟩
    refine ⟨(v : ZMod p), ?_⟩
    have hval := congrArg (fun w : (ZMod p)ˣ => (w : ZMod p)) hv
    simpa [u] using hval

theorem zmod_isSquare_iff_pow_half_or_zero {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (a : ZMod p) :
    IsSquare a ↔ a = 0 ∨ a ^ (p / 2) = 1 := by
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [zmod_isSquare_iff_pow_half hp2 ha]
    simp [ha]

end EulerCriterion

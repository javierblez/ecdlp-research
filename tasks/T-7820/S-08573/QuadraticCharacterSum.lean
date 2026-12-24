import Mathlib
namespace QuadraticCharacterSum
lemma ringChar_zmod_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]
theorem char_one_iff_isSquare {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    quadraticChar (ZMod p) a = 1 ↔ IsSquare a :=
  _root_.quadraticChar_one_iff_isSquare ha
theorem char_dichotomy {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    quadraticChar (ZMod p) a = 1 ∨ quadraticChar (ZMod p) a = -1 :=
  _root_.quadraticChar_dichotomy ha
theorem char_card_sqrts {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) :
    ((Finset.univ.filter (fun x : ZMod p => x ^ 2 = a)).card : ℤ) =
      quadraticChar (ZMod p) a + 1 := by
  have h := _root_.quadraticChar_card_sqrts (ringChar_zmod_ne_two hp2) a
  simpa using h
theorem char_sum_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ a : ZMod p, quadraticChar (ZMod p) a) = 0 :=
  _root_.quadraticChar_sum_zero (ringChar_zmod_ne_two hp2)
end QuadraticCharacterSum

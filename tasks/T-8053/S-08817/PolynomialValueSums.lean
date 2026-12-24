import Mathlib

/-!
# T-8053 companion: polynomial value sums over prime fields `ZMod p`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) proving:

1. `zmod_sum_pow_card_sub_one`: `∑ x : ZMod p, x^(p-1) = -1`;
2. `zmod_sum_pow_lt_card_sub_one`: for `n < p - 1`,
   `∑ x : ZMod p, x^n = 0`;
3. `sum_eval_eq_zero_of_natDegree_lt`: if `P : (ZMod p)[X]` has
   `natDegree < p - 1`, then `∑ x, P.eval x = 0`;
4. `sum_eval_eq_neg_coeff`: if `natDegree ≤ p - 1`, then
   `∑ x, P.eval x = - P.coeff (p - 1)`;
5. `sum_eval_eq_zero_of_coeff_zero`: the zero-`(p-1)`-coefficient corollary;
6. `sum_eval_C`: constant polynomials have zero value sum.
-/

namespace PolynomialValueSums

section ZModSums

variable {p : ℕ} [Fact p.Prime]

/-- Sum of `x^(p-1)` over all elements of the prime field is `-1`. -/
theorem zmod_sum_pow_card_sub_one :
    (∑ x : ZMod p, x ^ (p - 1)) = -1 := by
  classical
  have hpos : p - 1 ≠ 0 := by
    have hp2 := (Fact.out : p.Prime).two_le
    omega
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x => x, Units.val_injective⟩
  have hmap : (Finset.univ.map φ) = Finset.univ \ ({0} : Finset (ZMod p)) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton, Function.Embedding.coeFn_mk, φ]
    constructor
    · rintro ⟨u, rfl⟩
      exact Units.ne_zero u
    · intro hx
      exact ⟨Units.mk0 x hx, rfl⟩
  calc
    (∑ x : ZMod p, x ^ (p - 1)) =
        ∑ x ∈ Finset.univ \ ({0} : Finset (ZMod p)), x ^ (p - 1) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ ({0} : Finset (ZMod p))),
        Finset.sum_singleton, zero_pow hpos, add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ (p - 1) := by
      rw [← hmap, Finset.sum_map]
      simp [φ]
    _ = -1 := by
      have hu := FiniteField.sum_pow_units (ZMod p) (p - 1)
      simpa [ZMod.card] using hu

/-- For `n < p - 1`, the power sum `∑ x : ZMod p, x^n` vanishes. -/
theorem zmod_sum_pow_lt_card_sub_one {n : ℕ} (hn : n < p - 1) :
    (∑ x : ZMod p, x ^ n) = 0 := by
  simpa [ZMod.card] using
    (FiniteField.sum_pow_lt_card_sub_one (ZMod p) n (by simpa [ZMod.card] using hn))

/-- **Polynomial value-sum vanishing**: for `P.natDegree < p - 1`,
`∑ x : ZMod p, P.eval x = 0`. -/
theorem sum_eval_eq_zero_of_natDegree_lt (P : Polynomial (ZMod p))
    (hP : P.natDegree < p - 1) :
    (∑ x : ZMod p, P.eval x) = 0 := by
  calc
    (∑ x : ZMod p, P.eval x) =
        ∑ x : ZMod p, ∑ i ∈ Finset.range (p - 1),
          P.coeff i * x ^ i := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Polynomial.eval_eq_sum_range' hP x]
    _ = ∑ i ∈ Finset.range (p - 1), ∑ x : ZMod p, P.coeff i * x ^ i := by
      rw [Finset.sum_comm]
    _ = ∑ i ∈ Finset.range (p - 1),
          P.coeff i * (∑ x : ZMod p, x ^ i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i < p - 1 := Finset.mem_range.mp hi
      rw [zmod_sum_pow_lt_card_sub_one hi', mul_zero]

/-- **Top-coefficient formula**: for `P.natDegree ≤ p - 1`,
`∑ x : ZMod p, P.eval x = - P.coeff (p - 1)`. -/
theorem sum_eval_eq_neg_coeff (P : Polynomial (ZMod p))
    (hP : P.natDegree ≤ p - 1) :
    (∑ x : ZMod p, P.eval x) = - P.coeff (p - 1) := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hdeg : P.natDegree < p := by omega
  have hswap :
      (∑ x : ZMod p, P.eval x) =
        ∑ i ∈ Finset.range p,
          P.coeff i * (∑ x : ZMod p, x ^ i) := by
    calc
      (∑ x : ZMod p, P.eval x) =
          ∑ x : ZMod p, ∑ i ∈ Finset.range p,
            P.coeff i * x ^ i := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Polynomial.eval_eq_sum_range' hdeg x]
      _ = ∑ i ∈ Finset.range p, ∑ x : ZMod p, P.coeff i * x ^ i := by
        rw [Finset.sum_comm]
      _ = ∑ i ∈ Finset.range p,
            P.coeff i * (∑ x : ZMod p, x ^ i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
  have hzero : (∑ i ∈ Finset.range (p - 1),
      P.coeff i * (∑ x : ZMod p, x ^ i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i < p - 1 := Finset.mem_range.mp hi
    rw [zmod_sum_pow_lt_card_sub_one hi', mul_zero]
  rw [hswap]
  have hrange : Finset.range p = Finset.range ((p - 1) + 1) := by
    rw [Nat.sub_add_cancel (by have := (Fact.out : p.Prime).two_le; omega)]
  rw [hrange, Finset.sum_range_succ, hzero, zero_add, zmod_sum_pow_card_sub_one]
  ring

/-- **Zero leading coefficient corollary**: if `natDegree ≤ p - 1` and
`P.coeff (p - 1) = 0`, then the value sum vanishes. -/
theorem sum_eval_eq_zero_of_coeff_zero (P : Polynomial (ZMod p))
    (hP : P.natDegree ≤ p - 1) (hc : P.coeff (p - 1) = 0) :
    (∑ x : ZMod p, P.eval x) = 0 := by
  rw [sum_eval_eq_neg_coeff P hP, hc, neg_zero]

/-- **Constant polynomial value sum vanishes**: for `P(X) = C c`,
`∑ x : ZMod p, P.eval x = 0`. -/
theorem sum_eval_C (c : ZMod p) :
    (∑ x : ZMod p, (Polynomial.C c).eval x) = 0 := by
  simp only [Polynomial.eval_C, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  simp

end ZModSums

end PolynomialValueSums

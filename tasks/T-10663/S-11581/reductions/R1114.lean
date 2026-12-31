import Mathlib

/-!
# ECDLP.R1114.H3 — Predicate Interpolation Collapse and Paterson-Stockmeyer Conservation

This file gives a self-contained, zero-`sorry` Lean 4 proof of the arithmetic
conservation inequalities underlying `ECDLP.R1114.H3` and `ECDLP.R1114.main`.

Let `M` be the number of distinct affine `x`-coordinates of the prime-order
subgroup `<P>` (so `2 M >= r - 1` for the negation pairing `x(nP) = x(-nP)`).
For a `k`-valued scalar predicate interpolated by a degree-`d` polynomial,
the fiber-root bound reads `k d >= M`.  Then

* `2 k d >= r - 1`, and
* for any sparse-power / Paterson-Stockmeyer evaluator with baby-step count
  `S`, giant-step count `g`, and total work `W >= S + g` satisfying `S g >= d`,
  integer AM-GM gives `W^2 >= 4 d`, hence `k W^2 >= 2 (r - 1)`.

The algebraic-geometry premises (fiber-root counting and affine coverage) are
hypotheses here; this file proves the exact arithmetic collapse they force.
-/

namespace ECDLP.R1114

/-- Integer AM-GM inequality: `4 * S * g <= (S + g)^2`. -/
theorem amgm_sq (S g : ℕ) : 4 * S * g ≤ (S + g) ^ 2 := by
  rcases le_total S g with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le k, sq_nonneg (k : ℤ)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le k, sq_nonneg (k : ℤ)]

/-- First collapse: `k d >= M` and `2 M >= r - 1` imply `2 k d >= r - 1`. -/
theorem H3_first (r k d M : ℕ)
    (hkd : k * d ≥ M) (hM : 2 * M ≥ r - 1) :
    2 * k * d ≥ r - 1 := by
  have h1 : 2 * M ≤ 2 * (k * d) := Nat.mul_le_mul_left 2 hkd
  calc
    r - 1 ≤ 2 * M := hM
    _ ≤ 2 * (k * d) := h1
    _ = 2 * k * d := by ring

/-- Paterson-Stockmeyer work lower bound: `S g >= d` and `W >= S + g`
force `W^2 >= 4 d` by integer AM-GM. -/
theorem H3_amgm (d S g W : ℕ)
    (hSg : S * g ≥ d) (hW : W ≥ S + g) :
    W ^ 2 ≥ 4 * d := by
  have hamgm : 4 * (S * g) ≤ (S + g) ^ 2 := by
    have h := amgm_sq S g
    calc
      4 * (S * g) = 4 * S * g := by ring
      _ ≤ (S + g) ^ 2 := h
  have h4d : 4 * d ≤ 4 * (S * g) := Nat.mul_le_mul_left 4 hSg
  have hsq : (S + g) ^ 2 ≤ W ^ 2 := by
    have h := Nat.mul_le_mul hW hW
    simpa [pow_two] using h
  exact le_trans (le_trans h4d hamgm) hsq

/-- Second collapse: `2 k d >= r - 1` and `W^2 >= 4 d` imply
`k W^2 >= 2 (r - 1)`. -/
theorem H3_second (r k d S g W : ℕ)
    (hfirst : 2 * k * d ≥ r - 1) (hamgm : W ^ 2 ≥ 4 * d) :
    k * W ^ 2 ≥ 2 * (r - 1) := by
  have hkW : k * W ^ 2 ≥ k * (4 * d) := Nat.mul_le_mul_left k hamgm
  have h2 : 2 * (2 * k * d) ≥ 2 * (r - 1) := Nat.mul_le_mul_left 2 hfirst
  calc
    2 * (r - 1) ≤ 2 * (2 * k * d) := h2
    _ = k * (4 * d) := by ring
    _ ≤ k * W ^ 2 := hkW

/-- `ECDLP.R1114.H3`: combined predicate-interpolation collapse and
Paterson-Stockmeyer conservation theorem. -/
theorem H3 (r k d M S g W : ℕ)
    (hkd : k * d ≥ M) (hM : 2 * M ≥ r - 1)
    (hSg : S * g ≥ d) (hW : W ≥ S + g) :
    (2 * k * d ≥ r - 1) ∧ (k * W ^ 2 ≥ 2 * (r - 1)) := by
  have hfirst := H3_first r k d M hkd hM
  have hamgm := H3_amgm d S g W hSg hW
  exact ⟨hfirst, H3_second r k d S g W hfirst hamgm⟩

/-- Main theorem alias of `ECDLP.R1114.H3`. -/
theorem main (r k d M S g W : ℕ)
    (hkd : k * d ≥ M) (hM : 2 * M ≥ r - 1)
    (hSg : S * g ≥ d) (hW : W ≥ S + g) :
    (2 * k * d ≥ r - 1) ∧ (k * W ^ 2 ≥ 2 * (r - 1)) :=
  H3 r k d M S g W hkd hM hSg hW

/-- Unary-work corollary: if the evaluator uses a single generic work count
`W` satisfying `W^2 >= 4 d`, the same collapse holds. -/
theorem H3_of_work (r k d M W : ℕ)
    (hkd : k * d ≥ M) (hM : 2 * M ≥ r - 1)
    (hW : W ^ 2 ≥ 4 * d) :
    (2 * k * d ≥ r - 1) ∧ (k * W ^ 2 ≥ 2 * (r - 1)) := by
  have hfirst := H3_first r k d M hkd hM
  exact ⟨hfirst, H3_second r k d 0 0 W hfirst hW⟩

end ECDLP.R1114

/-- Root-level alias for external indexing. -/
theorem ECDLP_R1114_H3 (r k d M S g W : ℕ)
    (hkd : k * d ≥ M) (hM : 2 * M ≥ r - 1)
    (hSg : S * g ≥ d) (hW : W ≥ S + g) :
    (2 * k * d ≥ r - 1) ∧ (k * W ^ 2 ≥ 2 * (r - 1)) :=
  ECDLP.R1114.H3 r k d M S g W hkd hM hSg hW

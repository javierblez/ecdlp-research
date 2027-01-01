import Mathlib

/-!
# `ECDLP.R1120.H3`: Tate-Invariant Hybrid Collapse

This file proves, with zero `sorry` and zero custom axioms, the arithmetic
collapse statement `ECDLP.R1120.H3`.

## Mathematical setting

For a general prime-field elliptic curve
`E / F_p : y^2 = x^3 + a x + b` (`p > 3`, `4 a^3 + 27 b^2 != 0 mod p`)
with a prime-order subgroup `<P>` of order `r`, isogeny transfer moves an
ECDLP instance along `ell`-isogenies to curves `E'` in the same isogeny class.
Tate's theorem makes the trace `#E(F_p)` invariant along an `F_p`-isogeny, so
the group orders and the prime-order target `r` persist.

The formal content proved here is the following hybrid collapse over `ℕ`.
With `W_find` the isogeny-class search work, `W_tgt` the direct target-search
work, and `W_tot` the total work satisfying `W_find + W_tgt <= W_tot`:

* if the direct target search already obeys `r <= W_tgt^2`, then
  `r <= W_tot^2`;
* otherwise, if the weak-target density bound
  `N_iso <= c * M_weak * W_find` and the counting floor
  `(c * M_weak)^2 * r <= N_iso^2` hold, then squaring the density bound and
  cancelling the positive factor `(c * M_weak)^2` gives `r <= W_find^2`, and
  hence `r <= W_tot^2`.

The number-theoretic heuristic `N_iso = Theta(sqrt(p))` is not assumed or
proved here: `N_iso` and `M_weak` are abstract natural numbers in the formal
statement.  The file imports only `Mathlib`, contains no `sorry`, no custom
axioms, and no `#` commands.
-/

namespace ECDLP
namespace R1120

/-- Tate-invariant hybrid collapse (H3): either the target branch
`r <= W_tgt^2` already certifies `r <= W_tot^2`, or the weak-target
isogeny-search branch `N_iso <= c * M_weak * W_find` together with
`(c * M_weak)^2 * r <= N_iso^2` collapses to `r <= W_find^2 <= W_tot^2`. -/
theorem H3
    (r N_iso M_weak c W_find W_tgt W_tot : ℕ)
    (hc : 1 ≤ c)
    (hM : 1 ≤ M_weak)
    (hW : W_find + W_tgt ≤ W_tot)
    (h : r ≤ W_tgt ^ 2 ∨
      (N_iso ≤ c * M_weak * W_find ∧
        (c * M_weak) ^ 2 * r ≤ N_iso ^ 2)) :
    r ≤ W_tot ^ 2 := by
  have hfind_le : W_find ≤ W_tot :=
    Nat.le_trans (Nat.le_add_right W_find W_tgt) hW
  have htgt_le : W_tgt ≤ W_tot :=
    Nat.le_trans (Nat.le_add_left W_tgt W_find) hW
  rcases h with h1 | ⟨h2, h3⟩
  · exact Nat.le_trans h1 (Nat.pow_le_pow_left htgt_le 2)
  · have hc_pos : 0 < c := Nat.lt_of_lt_of_le zero_lt_one hc
    have hM_pos : 0 < M_weak := Nat.lt_of_lt_of_le zero_lt_one hM
    have hcm_pos : 0 < (c * M_weak) ^ 2 :=
      Nat.pow_pos (Nat.mul_pos hc_pos hM_pos)
    have hNsq : N_iso ^ 2 ≤ (c * M_weak * W_find) ^ 2 :=
      Nat.pow_le_pow_left h2 2
    have hchain : (c * M_weak) ^ 2 * r ≤ (c * M_weak * W_find) ^ 2 :=
      Nat.le_trans h3 hNsq
    have hrewrite :
        (c * M_weak * W_find) ^ 2 = (c * M_weak) ^ 2 * W_find ^ 2 := by
      ring
    have hmul :
        (c * M_weak) ^ 2 * r ≤ (c * M_weak) ^ 2 * W_find ^ 2 := by
      simpa [hrewrite] using hchain
    have hfind_floor : r ≤ W_find ^ 2 :=
      Nat.le_of_mul_le_mul_left hmul hcm_pos
    exact Nat.le_trans hfind_floor (Nat.pow_le_pow_left hfind_le 2)

/-- Wrapper with the same statement as `H3`. -/
theorem prove_H3
    (r N_iso M_weak c W_find W_tgt W_tot : ℕ)
    (hc : 1 ≤ c)
    (hM : 1 ≤ M_weak)
    (hW : W_find + W_tgt ≤ W_tot)
    (h : r ≤ W_tgt ^ 2 ∨
      (N_iso ≤ c * M_weak * W_find ∧
        (c * M_weak) ^ 2 * r ≤ N_iso ^ 2)) :
    r ≤ W_tot ^ 2 :=
  H3 r N_iso M_weak c W_find W_tgt W_tot hc hM hW h

/-- Main entry point, identical to `H3`. -/
theorem main
    (r N_iso M_weak c W_find W_tgt W_tot : ℕ)
    (hc : 1 ≤ c)
    (hM : 1 ≤ M_weak)
    (hW : W_find + W_tgt ≤ W_tot)
    (h : r ≤ W_tgt ^ 2 ∨
      (N_iso ≤ c * M_weak * W_find ∧
        (c * M_weak) ^ 2 * r ≤ N_iso ^ 2)) :
    r ≤ W_tot ^ 2 :=
  H3 r N_iso M_weak c W_find W_tgt W_tot hc hM hW h

end R1120
end ECDLP

/-- Top-level compatibility alias matching the surrounding R1120 reduction. -/
theorem ECDLP_R1120_H3
    (r N_iso M_weak c W_find W_tgt W_tot : ℕ)
    (hc : 1 ≤ c)
    (hM : 1 ≤ M_weak)
    (hW : W_find + W_tgt ≤ W_tot)
    (h : r ≤ W_tgt ^ 2 ∨
      (N_iso ≤ c * M_weak * W_find ∧
        (c * M_weak) ^ 2 * r ≤ N_iso ^ 2)) :
    r ≤ W_tot ^ 2 :=
  ECDLP.R1120.H3 r N_iso M_weak c W_find W_tgt W_tot hc hM hW h

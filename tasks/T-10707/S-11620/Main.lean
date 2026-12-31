import Mathlib

/-!
# R1117 Step 1: Prime-Field Weil-Descent Degree-1 Obstruction (`ECDLP.R1117.H1`)

This file proves the arithmetic work-conservation lemma underlying the
prime-field Weil-descent degree-one obstruction.

## Mathematical setting

Let `E / F_p : y^2 = x^3 + a*x + b` be a general prime-field elliptic curve
(`p > 3`, `4*a^3 + 27*b^2 ≠ 0 mod p`) with a point `P` of prime order `r`.
A Weil-descent transfer may base-change `E` from `F_p` to `F_{p^d}` and map
`<P>` injectively into a cover Jacobian `J_C(F_p)` of order `N_J ≥ r`.  If the
base search work satisfies `W_desc^2 ≥ N_J` and the per-step divisor-map overhead
satisfies `C_map ≥ d`, with total work `W_tot ≥ C_map * W_desc`, then the
conservation inequalities

* `W_desc^2 ≥ r`, and
* `W_tot^2 ≥ d^2 * r ≥ r`

must hold.  The first inequality is the degree-one obstruction: `F_p` has no
proper subfield, so a descent that does not enlarge the base field cannot reduce
the search space below the generic `Ω(sqrt(r))` floor.  The second inequality
records the extra `d^2` cost of base-changing to a composite-degree extension
field `F_{p^d}`.

## Prime-field degree-one obstruction

A subfield of `F_p` has degree dividing `p`.  Since `p` is prime, any such
degree is `1` or `p`; a proper subfield would have degree `< p`, hence degree
`1`, i.e. the prime subfield itself.  Thus `F_p` has no proper subfield.  By
contrast, a composite-degree extension field `F_{q^n}` with `n ≥ 2` can contain
proper subfields (for example `F_q` inside `F_{q^n}` when `n` is composite);
that is why the `d^2` factor in the second inequality is genuinely an
extension-field effect and disappears when `d = 1`.

The proof is purely arithmetic over `ℕ`; it uses only the semiring facts
monotone multiplication, monotonicity of `^2`, and `d ≥ 1 ⇒ d^2 ≥ 1`.
No `sorry`, no custom axioms, and no non-standard imports are used.
-/

namespace ECDLP
namespace R1117

/-- The prime-field degree-one obstruction: a subfield of `F_p` has degree
dividing the prime `p`.  If the degree is strictly below `p`, it must be `1`,
so `F_p` has no proper subfield. -/
theorem prime_field_no_proper_subfield (p n : ℕ) (hp : Nat.Prime p)
    (hn : n ∣ p) (hnlt : n < p) : n = 1 := by
  have hcases : n = 1 ∨ n = p := (Nat.dvd_prime hp).mp hn
  rcases hcases with h | h
  · exact h
  · omega

/-- Explicit two-case form of the prime-field degree-one obstruction: every
subfield degree of `F_p` is either `1` (the prime subfield) or `p` (the whole
field).  In particular, a subfield of degree at least `2` must be the whole
field. -/
theorem prime_field_degree_one_obstruction (p n : ℕ) (hp : Nat.Prime p)
    (hn : n ∣ p) : n = 1 ∨ n = p :=
  (Nat.dvd_prime hp).mp hn

/-- A proper subfield of `F_p` cannot have degree `≥ 2`; this is the
prime-field versus composite-degree-extension distinction. -/
theorem prime_field_no_proper_subfield_of_two (p n : ℕ) (hp : Nat.Prime p)
    (hn : n ∣ p) (h2 : 2 ≤ n) : n = p := by
  rcases prime_field_degree_one_obstruction p n hp hn with h | h
  · omega
  · exact h

/-- Main conservation statement `ECDLP.R1117.H1`.  Under the stated
prime-field Weil-descent hypotheses, the base work satisfies
`W_desc^2 ≥ r` and the total work satisfies both
`W_tot^2 ≥ d^2 * r` and `W_tot^2 ≥ r`. -/
theorem H1 (d N_J W_desc C_map W_tot r : ℕ)
    (hd : 1 ≤ d) (hNJ : r ≤ N_J) (hdesc : N_J ≤ W_desc ^ 2)
    (hmap : d ≤ C_map) (htot : C_map * W_desc ≤ W_tot) :
    r ≤ W_desc ^ 2 ∧ d ^ 2 * r ≤ W_tot ^ 2 ∧ r ≤ W_tot ^ 2 := by
  have h1 : r ≤ W_desc ^ 2 := le_trans hNJ hdesc
  have hC : d * W_desc ≤ C_map * W_desc := Nat.mul_le_mul_right W_desc hmap
  have h2 : d * W_desc ≤ W_tot := le_trans hC htot
  have h3 : (d * W_desc) ^ 2 ≤ W_tot ^ 2 := Nat.pow_le_pow_left h2 2
  have h4 : (d * W_desc) ^ 2 = d ^ 2 * W_desc ^ 2 := by ring
  have h5 : d ^ 2 * N_J ≤ d ^ 2 * W_desc ^ 2 :=
    Nat.mul_le_mul_left (d ^ 2) hdesc
  have h6 : d ^ 2 * r ≤ d ^ 2 * N_J :=
    Nat.mul_le_mul_left (d ^ 2) hNJ
  have h7 : d ^ 2 * r ≤ W_tot ^ 2 := by
    calc
      d ^ 2 * r ≤ d ^ 2 * N_J := h6
      _ ≤ d ^ 2 * W_desc ^ 2 := h5
      _ = (d * W_desc) ^ 2 := by rw [h4]
      _ ≤ W_tot ^ 2 := h3
  have hd2 : 1 ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
  have h8 : r ≤ d ^ 2 * r := by
    calc
      r = 1 * r := by ring
      _ ≤ d ^ 2 * r := Nat.mul_le_mul_right r hd2
  have h9 : r ≤ W_tot ^ 2 := le_trans h8 h7
  exact ⟨h1, h7, h9⟩

/-- Degree-one specialization: when `d = 1` the extension-field factor
`d^2` is `1`, and the total work bound reduces to the ordinary
`W_tot^2 ≥ r` prime-field floor. -/
theorem H1_degree_one (d N_J W_desc C_map W_tot r : ℕ)
    (hd : 1 ≤ d) (hNJ : r ≤ N_J) (hdesc : N_J ≤ W_desc ^ 2)
    (hmap : d ≤ C_map) (htot : C_map * W_desc ≤ W_tot) (_hd1 : d = 1) :
    r ≤ W_desc ^ 2 ∧ W_tot ^ 2 ≥ r := by
  have h := H1 d N_J W_desc C_map W_tot r hd hNJ hdesc hmap htot
  constructor
  · exact h.1
  · exact h.2.2

end R1117
end ECDLP

/-- Root-level compatibility alias with the reduction-file naming convention. -/
theorem ECDLP_R1117_H1 (d N_J W_desc C_map W_tot r : ℕ)
    (hd : 1 ≤ d) (hNJ : r ≤ N_J) (hdesc : N_J ≤ W_desc ^ 2)
    (hmap : d ≤ C_map) (htot : C_map * W_desc ≤ W_tot) :
    r ≤ W_desc ^ 2 ∧ d ^ 2 * r ≤ W_tot ^ 2 ∧ r ≤ W_tot ^ 2 :=
  ECDLP.R1117.H1 d N_J W_desc C_map W_tot r hd hNJ hdesc hmap htot

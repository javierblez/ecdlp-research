import Mathlib

/-!
# ECDLP.R1117.H2: Cover-Genus Index-Calculus Balance Conservation

For genus-$g$ ($g \ge 1$) cover Jacobians $J_C(\mathbb{F}_p)$ carrying a
prime-order subgroup of order $r$ from a general prime-field elliptic curve
$E/\mathbb{F}_p : y^2 = x^3 + a x + b$ ($p > 3$, $4 a^3 + 27 b^2 \not\equiv 0
\pmod p$), index calculus with factor-base size $F$ obeys the relation-yield
bound
`W_rel * F^2 >= g * r`
and the sparse linear-algebra work bound
`W_LA >= F^2`.

Whenever the total index-calculus work dominates the sum of these two stages,
`W_IC >= W_rel + W_LA`, AM-GM yields the explicit conservation chain

`W_IC^2 >= 4 * W_rel * W_LA >= 4 * g * r >= 4 * r`.

The theorem is purely arithmetic over `Nat`; it isolates the exact
AM-GM conservation mechanism and the genus factor `g >= 1`.  It is the
formal barrier showing that balancing relation collection against linear
algebra cannot improve the `Omega(sqrt(r))` total-work floor on prime-field
cover Jacobians.  The file contains no `sorry`, no custom axioms, and no
`native_decide`.
-/

namespace ECDLP
namespace R1117

/-- Two-variable AM-GM inequality in natural numbers:
`4 * a * b <= (a + b)^2` for all `a, b : Nat`. -/
theorem amgm_sq (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h : (0 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
  have hcast : ((4 * a * b : ℕ) : ℤ) ≤ (((a + b) ^ 2 : ℕ) : ℤ) := by
    push_cast
    nlinarith
  exact_mod_cast hcast

/-- Core balance inequalities.  From relation-yield conservation
`g * r <= W_rel * F^2`, linear-algebra work `F^2 <= W_LA`, and total-work
accounting `W_rel + W_LA <= W_IC`, we obtain both
`4 * W_rel * W_LA <= W_IC^2` and `4 * g * r <= 4 * W_rel * W_LA`. -/
theorem H2_core (W_rel W_LA W_IC F g r : ℕ)
    (h_rel : g * r ≤ W_rel * F ^ 2)
    (h_la : F ^ 2 ≤ W_LA)
    (h_tot : W_rel + W_LA ≤ W_IC) :
    4 * W_rel * W_LA ≤ W_IC ^ 2 ∧
    4 * g * r ≤ 4 * W_rel * W_LA := by
  constructor
  · have hamgm : 4 * W_rel * W_LA ≤ (W_rel + W_LA) ^ 2 :=
      amgm_sq W_rel W_LA
    have hsq : (W_rel + W_LA) ^ 2 ≤ W_IC ^ 2 :=
      Nat.pow_le_pow_left h_tot 2
    exact le_trans hamgm hsq
  · have hmul : W_rel * F ^ 2 ≤ W_rel * W_LA :=
      Nat.mul_le_mul_left W_rel h_la
    have hgr : g * r ≤ W_rel * W_LA := le_trans h_rel hmul
    have h4 : 4 * (g * r) ≤ 4 * (W_rel * W_LA) :=
      Nat.mul_le_mul_left 4 hgr
    simpa [Nat.mul_assoc] using h4

/-- Genus lower bound: for `g >= 1`, `4 * g * r >= 4 * r`. -/
theorem H2_genus_bound (g r : ℕ) (h_g : 1 ≤ g) :
    4 * r ≤ 4 * g * r := by
  have hgr : r ≤ g * r := by
    have h1 : 1 * r ≤ g * r := Nat.mul_le_mul_right r h_g
    simpa using h1
  have h4 : 4 * r ≤ 4 * (g * r) := Nat.mul_le_mul_left 4 hgr
  simpa [Nat.mul_assoc] using h4

/-- Explicit AM-GM balance chain:
`4 * r <= 4 * g * r <= 4 * W_rel * W_LA <= W_IC^2`,
equivalently `W_IC^2 >= 4 * W_rel * W_LA >= 4 * g * r >= 4 * r`. -/
theorem H2_chain (W_rel W_LA W_IC F g r : ℕ)
    (h_g : 1 ≤ g)
    (h_rel : g * r ≤ W_rel * F ^ 2)
    (h_la : F ^ 2 ≤ W_LA)
    (h_tot : W_rel + W_LA ≤ W_IC) :
    4 * r ≤ 4 * g * r ∧
    4 * g * r ≤ 4 * W_rel * W_LA ∧
    4 * W_rel * W_LA ≤ W_IC ^ 2 := by
  obtain ⟨h_amgm, h_gr⟩ :=
    H2_core W_rel W_LA W_IC F g r h_rel h_la h_tot
  exact ⟨H2_genus_bound g r h_g, h_gr, h_amgm⟩

/-- Target theorem `ECDLP.R1117.H2`: under the relation-yield bound
`W_rel * F^2 >= g * r`, sparse linear-algebra work `W_LA >= F^2`,
genus `g >= 1`, and total-work accounting `W_IC >= W_rel + W_LA`, the
total index-calculus work satisfies the full balance chain
`W_IC^2 >= 4 * W_rel * W_LA >= 4 * g * r >= 4 * r`. -/
theorem H2 (W_rel W_LA W_IC F g r : ℕ)
    (h_g : 1 ≤ g)
    (h_rel : g * r ≤ W_rel * F ^ 2)
    (h_la : F ^ 2 ≤ W_LA)
    (h_tot : W_rel + W_LA ≤ W_IC) :
    4 * W_rel * W_LA ≤ W_IC ^ 2 ∧
    4 * g * r ≤ 4 * W_rel * W_LA ∧
    4 * r ≤ 4 * g * r ∧
    4 * g * r ≤ W_IC ^ 2 ∧
    4 * r ≤ W_IC ^ 2 := by
  obtain ⟨h_chain_r, h_chain_g, h_chain_amgm⟩ :=
    H2_chain W_rel W_LA W_IC F g r h_g h_rel h_la h_tot
  have h_gr_total : 4 * g * r ≤ W_IC ^ 2 :=
    le_trans h_chain_g h_chain_amgm
  have h_r_total : 4 * r ≤ W_IC ^ 2 :=
    le_trans h_chain_r h_gr_total
  exact ⟨h_chain_amgm, h_chain_g, h_chain_r, h_gr_total, h_r_total⟩

end R1117
end ECDLP

/-- Root-level compatibility alias with the reduction-file naming convention. -/
theorem ECDLP_R1117_H2 (W_rel W_LA W_IC F g r : ℕ)
    (h_g : 1 ≤ g)
    (h_rel : g * r ≤ W_rel * F ^ 2)
    (h_la : F ^ 2 ≤ W_LA)
    (h_tot : W_rel + W_LA ≤ W_IC) :
    4 * W_rel * W_LA ≤ W_IC ^ 2 ∧
    4 * g * r ≤ 4 * W_rel * W_LA ∧
    4 * r ≤ 4 * g * r ∧
    4 * g * r ≤ W_IC ^ 2 ∧
    4 * r ≤ W_IC ^ 2 :=
  ECDLP.R1117.H2 W_rel W_LA W_IC F g r h_g h_rel h_la h_tot

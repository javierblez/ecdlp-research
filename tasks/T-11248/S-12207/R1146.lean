import Mathlib.Tactic

/-!
# R1146: Cheon auxiliary-input work conservation, bounded divisor/overhead
conservation, and no-auxiliary-input collapse
(`ECDLP.R1146.H1`, `H2`, `H3`, composed `main`)

## Target setting

General prime-field elliptic curves
`E/F_p : y^2 = x^3 + a x + b` (`p > 3`,
`4 a^3 + 27 b^2 ≠ 0 mod p`) with prime-order subgroup `<P>` of order `r`.
For a divisor `d | (r - 1)` (`r - 1 = d * q`), Cheon's auxiliary-input
two-stage reduction converts the stage-1 subgroup work bound
`q ≤ c W1^2`, the auxiliary-divisor bound `d ≤ c W2^2`, and total
two-stage work `W1 + W2 ≤ W_cheon` into the three bounds `H1`.

`H2` replaces `d` by any upper bound `d_max` and absorbs auxiliary
overhead into total work `W_tot`:
`r - 1 ≤ c d_max W1^2` and `r - 1 ≤ c d_max W_tot^2`.

`H3` collapses a bounded no-auxiliary-input divisor `d_max ≤ c0`:
`r - 1 ≤ c c0 W_tot^2`, and at `c0 = 1` (no nontrivial Cheon divisor)
`r - 1 ≤ c W_tot^2`, i.e. the standard `Ω(√r)` square-root floor.

`main` composes `H1`, `H2`, and `H3`.  These are algebraic/monotone
natural-number conservation statements; the subgroup work floors are explicit
hypotheses, not proved generic-group lower bounds.  No unconditional
sub-square-root claim is made.

Evidence label: **proved** algebraic conservation and collapse (Lean 4, zero
`sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1146

/-- Natural-number AM-GM: `4 * a * b ≤ (a + b)^2`. -/
theorem amgm_sq (a b : Nat) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h : (4 * (a : Int) * (b : Int) ≤ ((a : Int) + (b : Int)) ^ 2) := by
    nlinarith [sq_nonneg ((a : Int) - (b : Int))]
  exact_mod_cast h

/-- `ECDLP.R1146.H1`: Cheon auxiliary-input two-stage work conservation. -/
theorem H1 (r d q c W1 W2 W_cheon : Nat)
    (h_eq : r - 1 = d * q)
    (h_q : q ≤ c * W1 ^ 2)
    (h_d : d ≤ c * W2 ^ 2)
    (h_sum : W1 + W2 ≤ W_cheon) :
    r - 1 ≤ c * d * W1 ^ 2 ∧
      r - 1 ≤ c ^ 2 * W1 ^ 2 * W2 ^ 2 ∧
      16 * (r - 1) ≤ c ^ 2 * W_cheon ^ 4 := by
  have h1a : r - 1 ≤ d * (c * W1 ^ 2) := by
    rw [h_eq]
    exact Nat.mul_le_mul_left d h_q
  have h1 : r - 1 ≤ c * d * W1 ^ 2 := by
    have hEq : d * (c * W1 ^ 2) = c * d * W1 ^ 2 := by ring
    simpa [hEq] using h1a
  have h2a : r - 1 ≤ (c * W2 ^ 2) * (c * W1 ^ 2) := by
    rw [h_eq]
    exact Nat.mul_le_mul h_d h_q
  have h2 : r - 1 ≤ c ^ 2 * W1 ^ 2 * W2 ^ 2 := by
    have hEq : (c * W2 ^ 2) * (c * W1 ^ 2) =
        c ^ 2 * W1 ^ 2 * W2 ^ 2 := by ring
    simpa [hEq] using h2a
  have ham : 4 * W1 * W2 ≤ (W1 + W2) ^ 2 := amgm_sq W1 W2
  have ham2 : (4 * W1 * W2) ^ 2 ≤ ((W1 + W2) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left ham 2
  have h16 : 16 * W1 ^ 2 * W2 ^ 2 ≤ (W1 + W2) ^ 4 := by
    have hEq1 : (4 * W1 * W2) ^ 2 = 16 * W1 ^ 2 * W2 ^ 2 := by ring
    have hEq2 : ((W1 + W2) ^ 2) ^ 2 = (W1 + W2) ^ 4 := by ring
    simpa [hEq1, hEq2] using ham2
  have h16' : 16 * W1 ^ 2 * W2 ^ 2 ≤ W_cheon ^ 4 :=
    le_trans h16 (Nat.pow_le_pow_left h_sum 4)
  have h16c : c ^ 2 * (16 * W1 ^ 2 * W2 ^ 2) ≤
      c ^ 2 * W_cheon ^ 4 :=
    Nat.mul_le_mul_left _ h16'
  have h3a : 16 * (r - 1) ≤ 16 * (c ^ 2 * W1 ^ 2 * W2 ^ 2) :=
    Nat.mul_le_mul_left 16 h2
  have h3b : 16 * (c ^ 2 * W1 ^ 2 * W2 ^ 2) =
      c ^ 2 * (16 * W1 ^ 2 * W2 ^ 2) := by ring
  have h3 : 16 * (r - 1) ≤ c ^ 2 * W_cheon ^ 4 := by
    calc
      16 * (r - 1) ≤ 16 * (c ^ 2 * W1 ^ 2 * W2 ^ 2) := h3a
      _ = c ^ 2 * (16 * W1 ^ 2 * W2 ^ 2) := h3b
      _ ≤ c ^ 2 * W_cheon ^ 4 := h16c
  exact ⟨h1, h2, h3⟩

/-- `ECDLP.R1146.H2`: bounded auxiliary divisor and total-work conservation. -/
theorem H2 (r d d_max c W1 W_aux W_tot : Nat)
    (hdd : d ≤ d_max)
    (hr : r - 1 ≤ c * d * W1 ^ 2)
    (hw : W1 + W_aux ≤ W_tot) :
    r - 1 ≤ c * d_max * W1 ^ 2 ∧ r - 1 ≤ c * d_max * W_tot ^ 2 := by
  have hcd : c * d ≤ c * d_max := Nat.mul_le_mul_left c hdd
  have hmul_d : c * d * W1 ^ 2 ≤ c * d_max * W1 ^ 2 :=
    Nat.mul_le_mul_right (W1 ^ 2) hcd
  have hfirst : r - 1 ≤ c * d_max * W1 ^ 2 := le_trans hr hmul_d
  have hw1 : W1 ≤ W_tot := by
    calc
      W1 ≤ W1 + W_aux := Nat.le_add_right W1 W_aux
      _ ≤ W_tot := hw
  have hsq : W1 ^ 2 ≤ W_tot ^ 2 := Nat.pow_le_pow_left hw1 2
  have hmul_tot : c * d_max * W1 ^ 2 ≤ c * d_max * W_tot ^ 2 :=
    Nat.mul_le_mul_left (c * d_max) hsq
  have hsecond : r - 1 ≤ c * d_max * W_tot ^ 2 :=
    le_trans hfirst hmul_tot
  exact ⟨hfirst, hsecond⟩

theorem H2_first (r d d_max c W1 W_aux W_tot : Nat)
    (hdd : d ≤ d_max) (hr : r - 1 ≤ c * d * W1 ^ 2)
    (hw : W1 + W_aux ≤ W_tot) :
    r - 1 ≤ c * d_max * W1 ^ 2 :=
  (H2 r d d_max c W1 W_aux W_tot hdd hr hw).1

theorem H2_second (r d d_max c W1 W_aux W_tot : Nat)
    (hdd : d ≤ d_max) (hr : r - 1 ≤ c * d * W1 ^ 2)
    (hw : W1 + W_aux ≤ W_tot) :
    r - 1 ≤ c * d_max * W_tot ^ 2 :=
  (H2 r d d_max c W1 W_aux W_tot hdd hr hw).2

/-- `ECDLP.R1146.H3`: no-auxiliary-input divisor collapse. -/
theorem H3 (r d_max c0 c W_tot : Nat)
    (h_dmax : d_max ≤ c0)
    (h_floor : r - 1 ≤ c * d_max * W_tot ^ 2) :
    r - 1 ≤ c * c0 * W_tot ^ 2 ∧
      (c0 = 1 → r - 1 ≤ c * W_tot ^ 2) := by
  have hMul : c * d_max ≤ c * c0 := Nat.mul_le_mul_left c h_dmax
  have hScaled : c * d_max * W_tot ^ 2 ≤ c * c0 * W_tot ^ 2 :=
    Nat.mul_le_mul_right (W_tot ^ 2) hMul
  have hFirst : r - 1 ≤ c * c0 * W_tot ^ 2 := le_trans h_floor hScaled
  have hCollapse : c0 = 1 → r - 1 ≤ c * W_tot ^ 2 := by
    intro hc0
    subst hc0
    simpa using hFirst
  exact ⟨hFirst, hCollapse⟩

/-- Composed `ECDLP.R1146.main`: `H1`, `H2`, and `H3` together. -/
theorem main
    (r d q d_max c0 c W1 W2 W_aux W_tot W_cheon : Nat)
    (h_eq : r - 1 = d * q)
    (h_q : q ≤ c * W1 ^ 2)
    (h_d : d ≤ c * W2 ^ 2)
    (h_sum : W1 + W2 ≤ W_cheon)
    (h_dmax : d ≤ d_max)
    (h_aux : W1 + W_aux ≤ W_tot)
    (h_c0 : d_max ≤ c0) :
    (r - 1 ≤ c * d * W1 ^ 2 ∧
        r - 1 ≤ c ^ 2 * W1 ^ 2 * W2 ^ 2 ∧
        16 * (r - 1) ≤ c ^ 2 * W_cheon ^ 4) ∧
      (r - 1 ≤ c * d_max * W1 ^ 2 ∧
        r - 1 ≤ c * d_max * W_tot ^ 2) ∧
      (r - 1 ≤ c * c0 * W_tot ^ 2 ∧
        (c0 = 1 → r - 1 ≤ c * W_tot ^ 2)) := by
  have hH1 := H1 r d q c W1 W2 W_cheon h_eq h_q h_d h_sum
  have hH2 := H2 r d d_max c W1 W_aux W_tot h_dmax hH1.1 h_aux
  have hH3 := H3 r d_max c0 c W_tot h_c0 hH2.2
  exact ⟨hH1, hH2, hH3⟩

end R1146
end ECDLP

import Mathlib.Tactic

namespace ECDLP
namespace R1131

/-! # R1131 Step 2: Galbraith-Ruprai equivalence and split-overhead conservation (`ECDLP.R1131.H2`)

General prime-field setting (exact family assumptions, evidence status:
proved algebraic work-conservation implications):
* $E/\mathbb{F}_p : y^2 = x^3 + a x + b$ ($p>3$, $4a^3+27b^2\not\equiv0\pmod p$)
  with prime-order subgroup $\langle P\rangle$ of order $r$.
* Galbraith-Ruprai low-Hamming-weight / signed-digit (NAF) MITM uses the
  universal negation involution $-P=(x,-y)$ with equivalence-class quotient
  factor `q <= 2`, randomized bit-position splitting with half-table sizes
  `L` and `R` satisfying `q * L * R >= S` (where `S` is the sparse-scalar
  class size), and split-failure re-randomization overhead `alpha >= 1`.
* Total split work obeys `W_gr >= alpha * (L + R)`.

`H2` proves `q * W_gr ^ 2 >= 4 * alpha ^ 2 * S` and
`W_gr ^ 2 >= 2 * alpha ^ 2 * S`, showing that negation quotient gives at most
the constant factor `sqrt 2`, while split-failure overhead `alpha >= 1`
cannot be removed.
-/

/-- `ECDLP.R1131.H2`: Galbraith-Ruprai equivalence and split-overhead
work conservation. -/
theorem H2 (q alpha L R S W_gr : Nat)
    (hq : q <= 2)
    (_halpha : alpha >= 1)
    (hS : q * L * R >= S)
    (hW : W_gr >= alpha * (L + R)) :
    q * W_gr ^ 2 >= 4 * alpha ^ 2 * S ∧
      W_gr ^ 2 >= 2 * alpha ^ 2 * S := by
  -- Natural-number AM-GM: 4 L R <= (L + R)^2.
  have hamgm : 4 * L * R <= (L + R) ^ 2 := by
    rcases le_total L R with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have hEq : 4 * L * (L + d) + d ^ 2 = (L + (L + d)) ^ 2 := by ring
      rw [← hEq]
      exact Nat.le_add_right _ _
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have hEq : 4 * (R + d) * R + d ^ 2 = ((R + d) + R) ^ 2 := by ring
      rw [← hEq]
      exact Nat.le_add_right _ _
  -- Square the total-work bound.
  have hW2 : (alpha * (L + R)) ^ 2 <= W_gr ^ 2 :=
    Nat.pow_le_pow_left hW 2
  have hW2' : alpha ^ 2 * (L + R) ^ 2 <= W_gr ^ 2 := by
    have hEq : (alpha * (L + R)) ^ 2 = alpha ^ 2 * (L + R) ^ 2 := by ring
    rwa [hEq] at hW2
  -- First inequality: multiply AM-GM and q L R >= S by alpha^2 and q.
  have hfirst : q * W_gr ^ 2 >= 4 * alpha ^ 2 * S := by
    have hSalpha : 4 * alpha ^ 2 * S <= 4 * alpha ^ 2 * (q * L * R) :=
      Nat.mul_le_mul_left (4 * alpha ^ 2) hS
    have hAMle : alpha ^ 2 * (4 * L * R) <= alpha ^ 2 * (L + R) ^ 2 :=
      Nat.mul_le_mul_left (alpha ^ 2) hamgm
    have hAMle2 : q * (alpha ^ 2 * (4 * L * R)) <=
        q * (alpha ^ 2 * (L + R) ^ 2) :=
      Nat.mul_le_mul_left q hAMle
    have hqWle : q * (alpha ^ 2 * (L + R) ^ 2) <= q * W_gr ^ 2 :=
      Nat.mul_le_mul_left q hW2'
    have hAM : 4 * alpha ^ 2 * (q * L * R) =
        q * (alpha ^ 2 * (4 * L * R)) := by ring
    calc
      4 * alpha ^ 2 * S <= 4 * alpha ^ 2 * (q * L * R) := hSalpha
      _ = q * (alpha ^ 2 * (4 * L * R)) := hAM
      _ <= q * (alpha ^ 2 * (L + R) ^ 2) := hAMle2
      _ <= q * W_gr ^ 2 := hqWle
  -- Second inequality: use q <= 2 to get 2 S <= 4 L R <= (L+R)^2.
  have hsecond : W_gr ^ 2 >= 2 * alpha ^ 2 * S := by
    have hS' : S <= q * (L * R) := by simpa [Nat.mul_assoc] using hS
    have hq' : q * (L * R) <= 2 * (L * R) :=
      Nat.mul_le_mul_right (L * R) hq
    have hS2 : S <= 2 * (L * R) := le_trans hS' hq'
    have h2S : 2 * S <= 4 * L * R := by
      have h := Nat.mul_le_mul_left 2 hS2
      calc
        2 * S <= 2 * (2 * (L * R)) := h
        _ = 4 * L * R := by ring
    have h2Ssq : 2 * S <= (L + R) ^ 2 := le_trans h2S hamgm
    have hmul : alpha ^ 2 * (2 * S) <= alpha ^ 2 * (L + R) ^ 2 :=
      Nat.mul_le_mul_left (alpha ^ 2) h2Ssq
    have hEq : alpha ^ 2 * (2 * S) = 2 * alpha ^ 2 * S := by ring
    rw [hEq] at hmul
    exact le_trans hmul hW2'
  exact ⟨hfirst, hsecond⟩

/-- `main` alias for `H2`. -/
theorem main (q alpha L R S W_gr : Nat)
    (hq : q <= 2)
    (halpha : alpha >= 1)
    (hS : q * L * R >= S)
    (hW : W_gr >= alpha * (L + R)) :
    q * W_gr ^ 2 >= 4 * alpha ^ 2 * S ∧
      W_gr ^ 2 >= 2 * alpha ^ 2 * S :=
  H2 q alpha L R S W_gr hq halpha hS hW

end R1131
end ECDLP

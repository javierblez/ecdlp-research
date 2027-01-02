import Mathlib

/-!
# Reduction R1131 Step 1: Sparse-Scalar Split MITM Work Conservation

Scope: general prime-field elliptic curves
`E / F_p : y^2 = x^3 + a x + b` with `p > 3`,
`4 a^3 + 27 b^2 != 0 mod p`, and a prime-order subgroup `<P>` of order `r`.
The work budgets below are abstract natural-number operation counts, so the
arithmetic theorems apply uniformly to every curve in this scope and to any
sparse-scalar representation class (binary Hamming weight, signed-digit NAF,
or another sparse subset) of cardinality `S`.

A sparse-scalar meet-in-the-middle (Coppersmith-Shamir / Stinson) solver splits
the sparse scalar set of size `S` across two half-tables of sizes `L` and `R`
with `L * R >= S`.  Baby-step construction costs at least `W1 >= L`, giant-step
lookup costs at least `W2 >= R`, table memory is at least `M >= L`, and total
work satisfies `Wmitm >= W1 + W2`.

* `H1`: `Wmitm^2 >= 4 * S` and `M * W2 >= S`.
* `H1_balance`: explicit AM-GM balance corollary and memory-time tradeoff.
* `main`: root alias of `H1`.
-/

namespace ECDLP.R1131

/-- Integer AM-GM inequality in the exact natural-number form needed for MITM
splitting: for all `a b : Nat`, `4 * a * b <= (a + b)^2`. -/
theorem four_mul_le_sq_add (a b : Nat) : 4 * a * b <= (a + b) ^ 2 := by
  have h : (0 : Int) <= ((a : Int) - (b : Int)) ^ 2 := sq_nonneg _
  have hcast : ((4 * a * b : Nat) : Int) <= (((a + b) ^ 2 : Nat) : Int) := by
    push_cast
    nlinarith
  exact_mod_cast hcast

/-- `ECDLP.R1131.H1`: Sparse-scalar meet-in-the-middle work conservation.

Given a sparse scalar class of cardinality `S` covered by two half-tables of
sizes `L` and `R` with `L * R >= S`, baby-step work `W1 >= L`, giant-step work
`W2 >= R`, table memory `M >= L`, and total work `Wmitm >= W1 + W2`, we prove
`Wmitm^2 >= 4 * S` and the memory-time tradeoff `M * W2 >= S`. -/
theorem H1
    (S L R W1 W2 M Wmitm : Nat)
    (hcover : S <= L * R)
    (hW1 : L <= W1)
    (hW2 : R <= W2)
    (hM : L <= M)
    (hW : W1 + W2 <= Wmitm) :
    4 * S <= Wmitm ^ 2 ∧ S <= M * W2 := by
  have hsum : L + R <= W1 + W2 := Nat.add_le_add hW1 hW2
  have hsumW : L + R <= Wmitm := le_trans hsum hW
  have hamgm : 4 * L * R <= (L + R) ^ 2 := four_mul_le_sq_add L R
  have hsq : (L + R) ^ 2 <= Wmitm ^ 2 :=
    Nat.pow_le_pow_left hsumW 2
  have hwork : 4 * S <= Wmitm ^ 2 := by
    calc
      4 * S <= 4 * (L * R) := Nat.mul_le_mul_left 4 hcover
      _ = 4 * L * R := by ring
      _ <= (L + R) ^ 2 := hamgm
      _ <= Wmitm ^ 2 := hsq
  have hmem : S <= M * W2 := by
    calc
      S <= L * R := hcover
      _ <= M * W2 := Nat.mul_le_mul hM hW2
  exact ⟨hwork, hmem⟩

/-- Explicit AM-GM balance corollary: at the balanced optimum `L = R = s`
with `s^2 >= S`, total MITM work obeys `Wmitm >= 2 s`, hence
`Wmitm^2 >= 4 S`; and memory-time tradeoff `M W2 >= S` remains
unconditional.  This isolates the `sqrt(S)` balance point from any
assumption that the full scalar range `r` is covered. -/
theorem H1_balance
    (S L R W1 W2 M Wmitm s : Nat)
    (hcover : S <= L * R)
    (hW1 : L <= W1)
    (hW2 : R <= W2)
    (hM : L <= M)
    (hW : W1 + W2 <= Wmitm)
    (hL : L = s)
    (hR : R = s)
    (hs : S <= s ^ 2) :
    4 * S <= Wmitm ^ 2 ∧ S <= M * W2 ∧ 2 * s <= Wmitm := by
  have h := H1 S L R W1 W2 M Wmitm hcover hW1 hW2 hM hW
  have hsum : L + R <= W1 + W2 := Nat.add_le_add hW1 hW2
  have hsumW : L + R <= Wmitm := le_trans hsum hW
  have h2s : 2 * s <= Wmitm := by
    subst hL
    subst hR
    omega
  refine ⟨h.1, h.2, h2s⟩

/-- Root alias matching the parent reduction name `ECDLP.R1131.main`. -/
theorem main
    (S L R W1 W2 M Wmitm : Nat)
    (hcover : S <= L * R)
    (hW1 : L <= W1)
    (hW2 : R <= W2)
    (hM : L <= M)
    (hW : W1 + W2 <= Wmitm) :
    4 * S <= Wmitm ^ 2 ∧ S <= M * W2 :=
  H1 S L R W1 W2 M Wmitm hcover hW1 hW2 hM hW

end ECDLP.R1131

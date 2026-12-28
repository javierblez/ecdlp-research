import Mathlib

/-!
# Subfield rigidity of the prime field `F_p = ZMod p`

This file proves, with no `sorry`, no `native_decide`, no `#commands`, and no
axioms beyond the standard Lean/Mathlib axioms, that the only subfield of the
prime field `ZMod p` (for prime `p`) is the whole field.

The proof is the additive-generation argument: a subfield contains `1` and is
closed under addition, hence it contains every natural multiple `n • 1`; and
every element of `ZMod p` is exactly such a multiple of `1`.
-/

namespace ECDLP

variable {p : ℕ} [Fact p.Prime]

/-- A subfield of `ZMod p` contains every natural multiple of `1`. -/
theorem mem_of_nsmul (S : Subfield (ZMod p)) (n : ℕ) : n • (1 : ZMod p) ∈ S := by
  induction n with
  | zero => simpa using (Subfield.zero_mem S : (0 : ZMod p) ∈ S)
  | succ n ih =>
      rw [succ_nsmul]
      exact Subfield.add_mem S ih (Subfield.one_mem S)

/-- **Additive generation.** Every element of `ZMod p` is a natural multiple of `1`:
`x = x.val • 1`. -/
theorem eq_nsmul_one (x : ZMod p) : x = (x.val : ℕ) • (1 : ZMod p) := by
  calc
    x = (x.val : ZMod p) := (ZMod.natCast_zmod_val x).symm
    _ = (x.val : ℕ) • (1 : ZMod p) := by
      rw [nsmul_eq_mul, mul_one]

/-- **Subfield rigidity of `F_p`.** Every subfield of `ZMod p` (with `p` prime)
equals the whole field. -/
theorem only_subfield_zmod (S : Subfield (ZMod p)) : S = ⊤ := by
  refine le_antisymm le_top ?_
  intro x
  rw [eq_nsmul_one x]
  simpa using (mem_of_nsmul S x.val : (x.val : ℕ) • (1 : ZMod p) ∈ S)

/-- The prime subfield of `ZMod p` is all of `ZMod p`. -/
theorem prime_subfield_zmod : (⊥ : Subfield (ZMod p)) = ⊤ :=
  Subsingleton.elim (⊥ : Subfield (ZMod p)) (⊤ : Subfield (ZMod p))

/-- **No-descent-target corollary.** A subfield `k` of `ZMod p` that contains
`ZMod p` itself cannot be a proper descent target: `k = ⊤`. -/
theorem no_proper_descent_target (k : Subfield (ZMod p)) (h : ⊤ ≤ k) : k = ⊤ :=
  le_antisymm le_top h

/-- **Corollary (explicit assumptions).** If the prime subfield of a field `K`
is all of `K` (i.e. `K` is the prime field), then `K` has no proper subfield. -/
theorem no_proper_subfield_of_bot_eq_top {K : Type*} [Field K]
    (hK : (⊥ : Subfield K) = ⊤) (S : Subfield K) : S = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← hK]
  exact bot_le

/-- The same rigidity for `ZMod p`, derived from the prime-subfield fact. -/
theorem only_subfield_zmod' (S : Subfield (ZMod p)) : S = ⊤ :=
  no_proper_subfield_of_bot_eq_top prime_subfield_zmod S

end ECDLP
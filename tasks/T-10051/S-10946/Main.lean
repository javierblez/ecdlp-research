import Mathlib

namespace ECDLP.R1094

/-- Every natural number cast into `ZMod p` lies in any subfield `S`. -/
theorem zmod_natCast_mem (p : ℕ) [Fact p.Prime] (S : Subfield (ZMod p)) :
    ∀ n : ℕ, (n : ZMod p) ∈ S := by
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero] using S.zero_mem
  | succ n ih =>
      have h1 : (1 : ZMod p) ∈ S := S.one_mem
      simpa [Nat.cast_succ] using S.add_mem ih h1

/-- The only subfield of `ZMod p`, for prime `p`, is the whole field. -/
theorem zmod_prime_subfield_eq_top (p : ℕ) [Fact p.Prime]
    (S : Subfield (ZMod p)) : S = ⊤ := by
  ext x
  constructor
  · intro _
    exact Subfield.mem_top x
  · intro _
    have hx : x = (x.val : ZMod p) := (ZMod.natCast_zmod_val x).symm
    rw [hx]
    exact zmod_natCast_mem p S x.val

/-- The prime subfield of `ZMod p`, namely the smallest subfield containing `1`,
is the whole field when `p` is prime. -/
theorem prime_subfield_eq_top (p : ℕ) [Fact p.Prime] :
    Subfield.closure (({1} : Set (ZMod p))) = ⊤ :=
  zmod_prime_subfield_eq_top p (Subfield.closure (({1} : Set (ZMod p))))

/-- Corollary: there is no proper subfield of `ZMod p`; equivalently, no
intermediate field `F_p ⊆ k ⊆ F_p` other than `F_p` itself exists.  Since the
prime subfield is `F_p` and, for prime `p`, is all of `ZMod p`, every subfield
`k` containing the prime subfield is already the top field. -/
theorem no_descent_target (p : ℕ) [Fact p.Prime] (k : Subfield (ZMod p))
    (hF : Subfield.closure (({1} : Set (ZMod p))) ≤ k) : k = ⊤ := by
  rw [prime_subfield_eq_top p] at hF
  exact (le_antisymm hF le_top).symm

/-- Corollary: every subfield of `ZMod p` is the whole field; there is no proper
subfield descent target `k` with `F_p ⊆ k ⊆ F_p`. -/
theorem no_proper_subfield (p : ℕ) [Fact p.Prime]
    (k : Subfield (ZMod p)) : k = ⊤ :=
  zmod_prime_subfield_eq_top p k

end ECDLP.R1094

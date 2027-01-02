import Mathlib.Tactic

/-!
# R1148 Step 1: Algebraic `k`-Sum Relation Extraction Modulo `r`
(`ECDLP.R1148.H1`)

## Target setting

Let `E / F_p : y^2 = x^3 + a x + b` (`p > 3`,
`4 a^3 + 27 b^2 ≠ 0 mod p`) have a prime-order subgroup `<P>` of prime order
`r`, and let `Q = [n]P` be the target.

An aggregate `k`-sum collision is a relation

  `∑_{i=1}^k ([a_i]P + [b_i]Q) = O`.

Writing `A = ∑ a_i` and `B = ∑ b_i`, this gives
`[A + B n]P = O`.  Since `P` has prime order `r`, it yields the scalar
congruence `r ∣ (A + B n)`.  If `gcd(B, r) = 1`, there is an inverse
`B_inv` with `r ∣ (B * B_inv - 1)`.  `H1` extracts the secret scalar:

* `r ∣ (B n - (-A))` (the scalar relation itself), and
* `r ∣ ((-A) B_inv - n)` (the recovered discrete logarithm modulo `r`).

The theorem is pure integer divisibility and applies to every integer modulus
`r`; in particular it applies to every admissible prime-order subgroup of
every short-Weierstrass curve over a prime field.

Evidence status: **proved** algebraic extraction step (Lean 4, zero `sorry`,
standard axioms only).
-/

namespace ECDLP
namespace R1148

/-- `ECDLP.R1148.H1`: exact algebraic extraction from a `k`-sum relation
`r ∣ (A + B n)` with invertible coefficient `B` modulo `r`. -/
theorem H1 (r A B B_inv n : Int)
    (h1 : r ∣ A + B * n)
    (h2 : r ∣ B * B_inv - 1) :
    r ∣ B * n - (-A) ∧ r ∣ (-A) * B_inv - n := by
  refine ⟨?_, ?_⟩
  · have heq : B * n - (-A) = A + B * n := by ring
    rwa [heq]
  · have hid : (-A) * B_inv - n =
        -((A + B * n) * B_inv) + n * (B * B_inv - 1) := by ring
    rw [hid]
    exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_left h1 B_inv))
      (dvd_mul_of_dvd_right h2 n)

/-- Alias `main` for `ECDLP.R1148.H1`. -/
theorem main (r A B B_inv n : Int)
    (h1 : r ∣ A + B * n)
    (h2 : r ∣ B * B_inv - 1) :
    r ∣ B * n - (-A) ∧ r ∣ (-A) * B_inv - n :=
  H1 r A B B_inv n h1 h2

end R1148
end ECDLP

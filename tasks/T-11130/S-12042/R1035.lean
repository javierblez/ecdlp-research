import Mathlib.Tactic

namespace ECDLP
namespace R1035

/-!
# R1035 Step 2: `G_6`-quotient LSB-oracle work conservation (`ECDLP.R1035.H2`)

## Computational model

Target family: prime-order `j = 0` CM curves
`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes
`p = 2^k - c ≡ 1 (mod 3)` with prime order `r > 3`, cofactor `h = 1`,
and automorphism group `G_6 = <-1, phi>` (order 6).  The model is the generic
`G_6`-quotient group model augmented with a single-bit least-significant-bit
(LSB) oracle.  Full recovery of an `k_bit`-bit scalar uses `k_bit` oracle
queries/recording steps with per-bit LSB cost `C_lsb >= 1` and halving/group
step cost `C_step >= 1`, so full-run work satisfies
`W_full <= k_bit * (C_lsb + C_step)`.  The `G_6`-quotient worst-case floor is
`6 * c * W_full^2 >= r - 1` for `c >= 1`.

Claim status: **proved** (Lean 4, zero `sorry`, zero custom axioms)
conditional on the stated generic `G_6`-quotient LSB-oracle model and costs.
-/

/-- `ECDLP.R1035.H2`: `G_6`-quotient LSB-oracle work conservation. -/
theorem H2 (r c k_bit C_lsb C_step W_full : Nat)
    (hc : 1 <= c)
    (hk : 1 <= k_bit)
    (hfull : W_full <= k_bit * (C_lsb + C_step))
    (hfloor : 6 * c * W_full ^ 2 >= r - 1)
    (hstep : C_step <= C_lsb) :
    6 * c * k_bit ^ 2 * (C_lsb + C_step) ^ 2 >= r - 1 ∧
      24 * c * k_bit ^ 2 * C_lsb ^ 2 >= r - 1 := by
  have _ := hc
  have _ := hk
  have hsq : W_full ^ 2 <= (k_bit * (C_lsb + C_step)) ^ 2 :=
    Nat.pow_le_pow_left hfull 2
  have hmul : 6 * c * W_full ^ 2 <=
      6 * c * (k_bit * (C_lsb + C_step)) ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hsq
  have heq : 6 * c * (k_bit * (C_lsb + C_step)) ^ 2 =
      6 * c * k_bit ^ 2 * (C_lsb + C_step) ^ 2 := by ring
  have hfirst : 6 * c * k_bit ^ 2 * (C_lsb + C_step) ^ 2 >= r - 1 := by
    rw [← heq]
    exact le_trans hfloor hmul
  have hsum : C_lsb + C_step <= 2 * C_lsb := by omega
  have hsum_sq : (C_lsb + C_step) ^ 2 <= (2 * C_lsb) ^ 2 :=
    Nat.pow_le_pow_left hsum 2
  have hstep_mul : 6 * c * k_bit ^ 2 * (C_lsb + C_step) ^ 2 <=
      6 * c * k_bit ^ 2 * (2 * C_lsb) ^ 2 :=
    Nat.mul_le_mul_left (6 * c * k_bit ^ 2) hsum_sq
  have hfour : 6 * c * k_bit ^ 2 * (2 * C_lsb) ^ 2 =
      24 * c * k_bit ^ 2 * C_lsb ^ 2 := by ring
  have hsecond : 24 * c * k_bit ^ 2 * C_lsb ^ 2 >= r - 1 := by
    rw [← hfour]
    exact le_trans hfirst hstep_mul
  exact ⟨hfirst, hsecond⟩

/-- `main` alias for `ECDLP.R1035.H2`. -/
theorem main (r c k_bit C_lsb C_step W_full : Nat)
    (hc : 1 <= c)
    (hk : 1 <= k_bit)
    (hfull : W_full <= k_bit * (C_lsb + C_step))
    (hfloor : 6 * c * W_full ^ 2 >= r - 1)
    (hstep : C_step <= C_lsb) :
    6 * c * k_bit ^ 2 * (C_lsb + C_step) ^ 2 >= r - 1 ∧
      24 * c * k_bit ^ 2 * C_lsb ^ 2 >= r - 1 :=
  H2 r c k_bit C_lsb C_step W_full hc hk hfull hfloor hstep

end R1035
end ECDLP

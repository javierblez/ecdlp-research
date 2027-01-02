import Mathlib

/-!
# `ECDLP.R1134.H1`: Partial-Scalar Bit-Leakage Conservation

Scope: general prime-field elliptic curves
`E / F_p : y^2 = x^3 + a x + b` with `p > 3`,
`4 a^3 + 27 b^2 != 0 mod p`, and a prime-order subgroup `<P>` of order `r`.
The work and search-space quantities below are abstract natural-number counts,
so the arithmetic theorems apply uniformly to every curve in this scope.

Suppose `b_leak` bits of the scalar `n = log_P(Q)` are leaked, reducing the
residual search space to `R_rem` with `2^b_leak * R_rem >= r`.  Any generic
residual solver satisfying `W_rem^2 >= R_rem` obeys `2^b_leak * W_rem^2 >= r`.
Any meet-in-the-middle split of the residual space with `L * R >= R_rem`,
baby-step work `W1 >= L`, giant-step work `W2 >= R`, and total work
`W_tot >= W1 + W2` obeys `2^b_leak * W_tot^2 >= 4 * r`.

The key integer AM-GM chain is
`4 * R_rem <= 4 * L * R <= (L + R)^2 <= (W1 + W2)^2 <= W_tot^2`,
which is then scaled by `2^b_leak` using `2^b_leak * R_rem >= r`.
At `b_leak = 0` the same statements collapse to the general
`Omega(sqrt(r))` residual floors `W_rem^2 >= r` and `W_tot^2 >= 4 * r`.
-/

namespace ECDLP.R1134

/-- Integer AM-GM inequality in the exact natural-number form needed for
meet-in-the-middle splitting: for all `a b : Nat`, `4 * a * b <= (a + b)^2`. -/
theorem four_mul_le_sq_add (a b : Nat) : 4 * a * b <= (a + b) ^ 2 := by
  have h : (0 : Int) <= ((a : Int) - (b : Int)) ^ 2 := sq_nonneg _
  have hcast : ((4 * a * b : Nat) : Int) <= (((a + b) ^ 2 : Nat) : Int) := by
    push_cast
    nlinarith
  exact_mod_cast hcast

/-- Residual-solver conservation: leaking `b_leak` bits with
`2^b_leak * R_rem >= r` and a generic residual solver `W_rem^2 >= R_rem`
forces `2^b_leak * W_rem^2 >= r`. -/
theorem H1_rem (b_leak R_rem W_rem r : Nat)
    (hLeak : 2 ^ b_leak * R_rem >= r)
    (hWork : W_rem ^ 2 >= R_rem) :
    2 ^ b_leak * W_rem ^ 2 >= r := by
  have h1 : r <= 2 ^ b_leak * R_rem := hLeak
  have h2 : 2 ^ b_leak * R_rem <= 2 ^ b_leak * W_rem ^ 2 :=
    Nat.mul_le_mul_left (2 ^ b_leak) hWork
  exact Nat.le_trans h1 h2

/-- Explicit AM-GM derivation for a residual meet-in-the-middle split:
`4 * R_rem <= 4 * L * R <= (L + R)^2 <= (W1 + W2)^2 <= W_tot^2`. -/
theorem H1_mitm_amgm (R_rem L R W1 W2 W_tot : Nat)
    (hSplit : L * R >= R_rem)
    (hW1 : W1 >= L)
    (hW2 : W2 >= R)
    (hWtot : W_tot >= W1 + W2) :
    4 * R_rem <= W_tot ^ 2 := by
  have hsum : L + R <= W1 + W2 := Nat.add_le_add hW1 hW2
  have hsumW : L + R <= W_tot := le_trans hsum hWtot
  have hamgm : 4 * L * R <= (L + R) ^ 2 := four_mul_le_sq_add L R
  have hsq : (L + R) ^ 2 <= W_tot ^ 2 := Nat.pow_le_pow_left hsumW 2
  calc
    4 * R_rem <= 4 * (L * R) := Nat.mul_le_mul_left 4 hSplit
    _ = 4 * L * R := by ring
    _ <= (L + R) ^ 2 := hamgm
    _ <= W_tot ^ 2 := hsq

/-- Scaling the AM-GM meet-in-the-middle bound by `2^b_leak`:
from `2^b_leak * R_rem >= r` and `4 * R_rem <= W_tot^2` we get
`2^b_leak * W_tot^2 >= 4 * r`. -/
theorem H1_scale_four (b_leak R_rem W_tot r : Nat)
    (hLeak : 2 ^ b_leak * R_rem >= r)
    (hW : 4 * R_rem <= W_tot ^ 2) :
    2 ^ b_leak * W_tot ^ 2 >= 4 * r := by
  calc
    4 * r <= 4 * (2 ^ b_leak * R_rem) := Nat.mul_le_mul_left 4 hLeak
    _ = 2 ^ b_leak * (4 * R_rem) := by ring
    _ <= 2 ^ b_leak * W_tot ^ 2 := Nat.mul_le_mul_left (2 ^ b_leak) hW

/-- `ECDLP.R1134.H1`: Partial-scalar bit-leakage conservation for general
prime-field elliptic curves with prime-order subgroup `<P>` of order `r`.

Hypotheses:
* `2^b_leak * R_rem >= r` (leaked bits reduce the residual space to `R_rem`);
* `W_rem^2 >= R_rem` (generic residual solver);
* `L * R >= R_rem`, `W1 >= L`, `W2 >= R`, `W_tot >= W1 + W2`
  (residual meet-in-the-middle split and work accounting).

Conclusions:
* `2^b_leak * W_rem^2 >= r`;
* `2^b_leak * W_tot^2 >= 4 * r`. -/
theorem H1 (b_leak R_rem W_rem L R W1 W2 W_tot r : Nat)
    (hLeak : 2 ^ b_leak * R_rem >= r)
    (hWorkRem : W_rem ^ 2 >= R_rem)
    (hSplit : L * R >= R_rem)
    (hW1 : W1 >= L)
    (hW2 : W2 >= R)
    (hWtot : W_tot >= W1 + W2) :
    2 ^ b_leak * W_rem ^ 2 >= r ∧ 2 ^ b_leak * W_tot ^ 2 >= 4 * r := by
  have hRem : 2 ^ b_leak * W_rem ^ 2 >= r :=
    H1_rem b_leak R_rem W_rem r hLeak hWorkRem
  have hAmgm : 4 * R_rem <= W_tot ^ 2 :=
    H1_mitm_amgm R_rem L R W1 W2 W_tot hSplit hW1 hW2 hWtot
  have hTot : 2 ^ b_leak * W_tot ^ 2 >= 4 * r :=
    H1_scale_four b_leak R_rem W_tot r hLeak hAmgm
  exact ⟨hRem, hTot⟩

/-- Zero-leakage (`b_leak = 0`) collapse: with no leaked bits and residual
space `R_rem >= r`, the generic residual solver and residual split recover the
general `Omega(sqrt(r))` floors `W_rem^2 >= r` and `W_tot^2 >= 4 * r`. -/
theorem H1_zero (R_rem W_rem L R W1 W2 W_tot r : Nat)
    (hSpace : R_rem >= r)
    (hWorkRem : W_rem ^ 2 >= R_rem)
    (hSplit : L * R >= R_rem)
    (hW1 : W1 >= L)
    (hW2 : W2 >= R)
    (hWtot : W_tot >= W1 + W2) :
    W_rem ^ 2 >= r ∧ W_tot ^ 2 >= 4 * r := by
  have h := H1 0 R_rem W_rem L R W1 W2 W_tot r (by simpa using hSpace)
    hWorkRem hSplit hW1 hW2 hWtot
  simpa using h

/-- Alias matching the reduction branch main label. -/
theorem main (b_leak R_rem W_rem L R W1 W2 W_tot r : Nat)
    (hLeak : 2 ^ b_leak * R_rem >= r)
    (hWorkRem : W_rem ^ 2 >= R_rem)
    (hSplit : L * R >= R_rem)
    (hW1 : W1 >= L)
    (hW2 : W2 >= R)
    (hWtot : W_tot >= W1 + W2) :
    2 ^ b_leak * W_rem ^ 2 >= r ∧ 2 ^ b_leak * W_tot ^ 2 >= 4 * r :=
  H1 b_leak R_rem W_rem L R W1 W2 W_tot r hLeak hWorkRem hSplit hW1 hW2 hWtot

/-- Root-level compatibility alias for `ECDLP.R1134.H1`. -/
theorem ECDLP_R1134_H1 (b_leak R_rem W_rem L R W1 W2 W_tot r : Nat)
    (hLeak : 2 ^ b_leak * R_rem >= r)
    (hWorkRem : W_rem ^ 2 >= R_rem)
    (hSplit : L * R >= R_rem)
    (hW1 : W1 >= L)
    (hW2 : W2 >= R)
    (hWtot : W_tot >= W1 + W2) :
    2 ^ b_leak * W_rem ^ 2 >= r ∧ 2 ^ b_leak * W_tot ^ 2 >= 4 * r :=
  H1 b_leak R_rem W_rem L R W1 W2 W_tot r hLeak hWorkRem hSplit hW1 hW2 hWtot

end ECDLP.R1134

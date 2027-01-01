import Mathlib
import Mathlib.Tactic

/-!
# ECDLP.R1122.H1: Cheon Auxiliary-Input Balance Conservation

## Curve and subgroup scope

Let `p > 3` be prime, let `a, b : F_p` satisfy the nonsingularity condition
`4 a^3 + 27 b^2 != 0 (mod p)`, and let `E / F_p : y^2 = x^3 + a x + b`.
Let `P in E(F_p)` have prime order `r = addOrderOf P`, and let `Q = [n] P` for
an unknown `n in Z / r Z`.  In Cheon's auxiliary-input model one additionally
receives `[n^d] P` for a divisor `d | (r - 1)` (or, for the norm-one torus
variant, `d | (r + 1)`); this is the `PrimeFieldAuxScope` predicate below.

## Two-stage work accounting

Cheon's reduction splits the discrete-log search into:

* a quotient search of work `W1` satisfying `d * W1^2 >= r`, and
* a degree-`d` factor search of work `W2` satisfying either `W2^2 >= d`
  (two-stage BSGS / Pollard rho) or `W2 >= d` (linear-in-`d` extraction).

Total work obeys `W >= W1 + W2`.  This file proves the two exact integer
balance laws:

1. `H1_quarter`: under `r <= d * W1^2`, `d <= W2^2`, and `W1 + W2 <= W`,
   `16 * r <= W^4`, matching `W = Omega(r^(1/4))` at `d ~ sqrt(r)`.
2. `H1_cubic`: under `r <= d * W1^2`, `d <= W2`, and `W1 + W2 <= W`,
   `27 * r <= 4 * W^3`, matching `W = Omega(r^(1/3))` at `d ~ r^(1/3)`.

All inequalities are over natural numbers and use exact algebraic identities;
no analytic, probabilistic, or heuristic assumptions enter the Lean proofs.
-/

namespace ECDLP.R1122

/-- Explicit scope predicate for the general prime-field elliptic-curve
subgroup and Cheon auxiliary-input divisor conventions:
`p > 3` is prime, `E : y^2 = x^3 + a x + b` is nonsingular mod `p`, the
subgroup order `r` is prime, and `d` divides `r - 1` (or `r + 1`). -/
def PrimeFieldAuxScope (p a b r d : ℕ) : Prop :=
  3 < p ∧ Nat.Prime p ∧ (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0 ∧
    Nat.Prime r ∧ (d ∣ r - 1 ∨ d ∣ r + 1)

/-- Two-variable integer AM-GM inequality: `4 * a * b <= (a + b)^2`. -/
private lemma amgm_sq (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h : (0 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
  have hcast : ((4 * a * b : ℕ) : ℤ) ≤ (((a + b) ^ 2 : ℕ) : ℤ) := by
    push_cast
    nlinarith
  exact_mod_cast hcast

/-- Exact cubic balance identity in natural numbers:
`27 * t * w^2 <= 4 * (w + t)^3` for all `t, w : Nat`.

The underlying signed identity is
`4 * (w + t)^3 - 27 * t * w^2 = (w - 2 * t)^2 * (4 * w + t)`,
whose right-hand side is nonnegative. -/
private lemma cubic_balance (t w : ℕ) : 27 * t * w ^ 2 ≤ 4 * (w + t) ^ 3 := by
  have hsq : (0 : ℤ) ≤ ((w : ℤ) - 2 * (t : ℤ)) ^ 2 := sq_nonneg _
  have hlin : (0 : ℤ) ≤ 4 * (w : ℤ) + (t : ℤ) := by positivity
  have hprod : (0 : ℤ) ≤
      ((w : ℤ) - 2 * (t : ℤ)) ^ 2 * (4 * (w : ℤ) + (t : ℤ)) :=
    mul_nonneg hsq hlin
  have hid : 4 * ((w : ℤ) + (t : ℤ)) ^ 3 - 27 * (t : ℤ) * (w : ℤ) ^ 2
      = ((w : ℤ) - 2 * (t : ℤ)) ^ 2 * (4 * (w : ℤ) + (t : ℤ)) := by
    ring
  have hcast : ((27 * t * w ^ 2 : ℕ) : ℤ) ≤ ((4 * (w + t) ^ 3 : ℕ) : ℤ) := by
    push_cast
    nlinarith
  exact_mod_cast hcast

/-- `O(r^(1/4))` regime: the two-stage balance `r <= d * W1^2`,
`d <= W2^2`, and `W >= W1 + W2` forces `W^4 >= 16 r`. -/
theorem H1_quarter (r d W1 W2 W : ℕ)
    (hdW1 : r ≤ d * W1 ^ 2)
    (hW2sq : d ≤ W2 ^ 2)
    (hWtot : W1 + W2 ≤ W) :
    16 * r ≤ W ^ 4 := by
  -- Step 1: combine the two stage floors into r <= (W1 * W2)^2.
  have hstage : d * W1 ^ 2 ≤ W2 ^ 2 * W1 ^ 2 :=
    Nat.mul_le_mul_right (W1 ^ 2) hW2sq
  have hprod : r ≤ (W1 * W2) ^ 2 := by
    calc r ≤ d * W1 ^ 2 := hdW1
      _ ≤ W2 ^ 2 * W1 ^ 2 := hstage
      _ = (W1 * W2) ^ 2 := by ring
  -- Step 2: square integer AM-GM: (W1 + W2)^4 >= 16 * (W1 * W2)^2.
  have ham := amgm_sq W1 W2
  have hsq : (4 * W1 * W2) ^ 2 ≤ ((W1 + W2) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left ham 2
  have hbalance : 16 * (W1 * W2) ^ 2 ≤ (W1 + W2) ^ 4 := by
    have hl : (4 * W1 * W2) ^ 2 = 16 * (W1 * W2) ^ 2 := by ring
    have hr : ((W1 + W2) ^ 2) ^ 2 = (W1 + W2) ^ 4 := by ring
    calc 16 * (W1 * W2) ^ 2 = (4 * W1 * W2) ^ 2 := hl.symm
      _ ≤ ((W1 + W2) ^ 2) ^ 2 := hsq
      _ = (W1 + W2) ^ 4 := hr
  -- Step 3: monotonicity of fourth powers in total work.
  have hpow : (W1 + W2) ^ 4 ≤ W ^ 4 := Nat.pow_le_pow_left hWtot 4
  calc 16 * r ≤ 16 * (W1 * W2) ^ 2 := Nat.mul_le_mul_left 16 hprod
    _ ≤ (W1 + W2) ^ 4 := hbalance
    _ ≤ W ^ 4 := hpow

/-- `O(r^(1/3))` regime: the linear-extraction balance `r <= d * W1^2`,
`d <= W2`, and `W >= W1 + W2` forces `4 W^3 >= 27 r`. -/
theorem H1_cubic (r d W1 W2 W : ℕ)
    (hdW1 : r ≤ d * W1 ^ 2)
    (hW2lin : d ≤ W2)
    (hWtot : W1 + W2 ≤ W) :
    27 * r ≤ 4 * W ^ 3 := by
  -- Step 1: replace d by W2 to get r <= W2 * W1^2.
  have hstage : d * W1 ^ 2 ≤ W2 * W1 ^ 2 :=
    Nat.mul_le_mul_right (W1 ^ 2) hW2lin
  have hprod : r ≤ W2 * W1 ^ 2 := le_trans hdW1 hstage
  -- Step 2: cubic balance 27 * (W2 * W1^2) <= 4 * (W1 + W2)^3.
  have hcub : 27 * (W2 * W1 ^ 2) ≤ 4 * (W1 + W2) ^ 3 := by
    simpa [Nat.mul_assoc] using cubic_balance W2 W1
  -- Step 3: monotonicity of cubes in total work.
  have hpow : (W1 + W2) ^ 3 ≤ W ^ 3 := Nat.pow_le_pow_left hWtot 3
  have hfour : 4 * (W1 + W2) ^ 3 ≤ 4 * W ^ 3 :=
    Nat.mul_le_mul_left 4 hpow
  calc 27 * r ≤ 27 * (W2 * W1 ^ 2) := Nat.mul_le_mul_left 27 hprod
    _ ≤ 4 * (W1 + W2) ^ 3 := hcub
    _ ≤ 4 * W ^ 3 := hfour

/-- Main theorem `ECDLP.R1122.H1`: both Cheon auxiliary-input balance
regimes, explicitly distinguishing the two-stage `O(r^(1/4))` case
(`d <= W2^2`) from the linear-extraction `O(r^(1/3))` case (`d <= W2`). -/
theorem H1 (r d W1 W2 W : ℕ)
    (hdW1 : r ≤ d * W1 ^ 2)
    (hWtot : W1 + W2 ≤ W) :
    (d ≤ W2 ^ 2 → 16 * r ≤ W ^ 4) ∧
    (d ≤ W2 → 27 * r ≤ 4 * W ^ 3) := by
  constructor
  · intro hW2sq
    exact H1_quarter r d W1 W2 W hdW1 hW2sq hWtot
  · intro hW2lin
    exact H1_cubic r d W1 W2 W hdW1 hW2lin hWtot

/-- Combined statement assuming both factor-search floors simultaneously. -/
theorem H1_both (r d W1 W2 W : ℕ)
    (hdW1 : r ≤ d * W1 ^ 2)
    (hW2sq : d ≤ W2 ^ 2)
    (hW2lin : d ≤ W2)
    (hWtot : W1 + W2 ≤ W) :
    16 * r ≤ W ^ 4 ∧ 27 * r ≤ 4 * W ^ 3 :=
  ⟨H1_quarter r d W1 W2 W hdW1 hW2sq hWtot,
   H1_cubic r d W1 W2 W hdW1 hW2lin hWtot⟩

/-- Scoped corollary: the balance laws hold for any prime-field curve and
auxiliary-input divisor satisfying `PrimeFieldAuxScope`. -/
theorem H1_scoped (p a b r d W1 W2 W : ℕ)
    (_hscope : PrimeFieldAuxScope p a b r d)
    (hdW1 : r ≤ d * W1 ^ 2)
    (hW2sq : d ≤ W2 ^ 2)
    (hW2lin : d ≤ W2)
    (hWtot : W1 + W2 ≤ W) :
    16 * r ≤ W ^ 4 ∧ 27 * r ≤ 4 * W ^ 3 :=
  H1_both r d W1 W2 W hdW1 hW2sq hW2lin hWtot

/-- Alias `ECDLP.R1122.main` for pipeline compatibility. -/
theorem main (r d W1 W2 W : ℕ)
    (hdW1 : r ≤ d * W1 ^ 2)
    (hWtot : W1 + W2 ≤ W) :
    (d ≤ W2 ^ 2 → 16 * r ≤ W ^ 4) ∧
    (d ≤ W2 → 27 * r ≤ 4 * W ^ 3) :=
  H1 r d W1 W2 W hdW1 hWtot

end ECDLP.R1122

/-- Root-level compatibility alias for `ECDLP.R1122.H1`. -/
theorem ECDLP_R1122_H1 (r d W1 W2 W : ℕ)
    (hdW1 : r ≤ d * W1 ^ 2)
    (hWtot : W1 + W2 ≤ W) :
    (d ≤ W2 ^ 2 → 16 * r ≤ W ^ 4) ∧
    (d ≤ W2 → 27 * r ≤ 4 * W ^ 3) :=
  ECDLP.R1122.H1 r d W1 W2 W hdW1 hWtot

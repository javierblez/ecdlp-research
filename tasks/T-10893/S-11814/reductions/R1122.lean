import Mathlib
import Mathlib.Tactic

/-!
# ECDLP.R1122: Cheon Auxiliary-Input Speedup and Zero-Auxiliary-Input Collapse

## Curve and subgroup scope

Let `p > 3` be prime, let `a, b : F_p` satisfy the nonsingularity condition
`4 a^3 + 27 b^2 != 0 (mod p)`, and let `E / F_p : y^2 = x^3 + a x + b`.
Let `P in E(F_p)` have prime order `r = addOrderOf P`, and let `Q = [n] P` for
an unknown `n in Z / r Z`.  In Cheon's auxiliary-input model one additionally
receives `[n^d] P` for a divisor `d | (r - 1)` (or, for the norm-one torus
variant, `d | (r + 1)`); this is the predicate `PrimeFieldAuxScope` below.

## Summary of results

* `H1_quarter`, `H1_cubic`, `H1`: Cheon two-stage work balance laws
  `16 * r <= W^4` (`O(r^(1/4))` regime) and `27 * r <= 4 * W^3`
  (`O(r^(1/3))` regime).
* `H2_bounded_divisor`, `H2_safe_prime`, `H2`: bounded-divisor obstruction
  `r <= c * W^2` when `d <= c`; in particular `2 * W^2 >= r` for safe-prime
  orders `r = 2 q + 1` with `q` prime and `d = 2`.
* `H3_zero_aux`, `H3_syn`, `H3`: zero-auxiliary-input collapse (`d = 1`
  forces `r <= W^2`), auxiliary-power synthesis-cost collapse
  (`r <= W_syn^2` and `W_syn + W_cheon <= W_tot` force `r <= W_tot^2`), and
  their conjunction.

All proofs are exact integer arithmetic over `Nat`; no analytic,
probabilistic, or heuristic assumptions enter the Lean proofs.
-/

namespace ECDLP.R1122

/-- Explicit scope predicate for the general prime-field elliptic-curve
subgroup and Cheon auxiliary-input divisor conventions:
`p > 3` is prime, `E : y^2 = x^3 + a x + b` is nonsingular mod `p`, the
subgroup order `r` is prime, and `d` divides `r - 1` (or `r + 1`). -/
def PrimeFieldAuxScope (p a b r d : Nat) : Prop :=
  3 < p ∧ Nat.Prime p ∧ (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0 ∧
    Nat.Prime r ∧ (d ∣ r - 1 ∨ d ∣ r + 1)

/-- Two-variable integer AM-GM inequality: `4 * a * b <= (a + b)^2`. -/
private lemma amgm_sq (a b : Nat) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h : (0 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
  have hcast : ((4 * a * b : Nat) : ℤ) ≤ (((a + b) ^ 2 : Nat) : ℤ) := by
    push_cast
    nlinarith
  exact_mod_cast hcast

/-- Exact cubic balance identity in natural numbers:
`27 * t * w^2 <= 4 * (w + t)^3` for all `t, w : Nat`.

The underlying signed identity is
`4 * (w + t)^3 - 27 * t * w^2 = (w - 2 * t)^2 * (4 * w + t)`,
whose right-hand side is nonnegative. -/
private lemma cubic_balance (t w : Nat) : 27 * t * w ^ 2 ≤ 4 * (w + t) ^ 3 := by
  have hsq : (0 : ℤ) ≤ ((w : ℤ) - 2 * (t : ℤ)) ^ 2 := sq_nonneg _
  have hlin : (0 : ℤ) ≤ 4 * (w : ℤ) + (t : ℤ) := by positivity
  have hprod : (0 : ℤ) ≤
      ((w : ℤ) - 2 * (t : ℤ)) ^ 2 * (4 * (w : ℤ) + (t : ℤ)) :=
    mul_nonneg hsq hlin
  have hid : 4 * ((w : ℤ) + (t : ℤ)) ^ 3 - 27 * (t : ℤ) * (w : ℤ) ^ 2
      = ((w : ℤ) - 2 * (t : ℤ)) ^ 2 * (4 * (w : ℤ) + (t : ℤ)) := by
    ring
  have hcast : ((27 * t * w ^ 2 : Nat) : ℤ) ≤ ((4 * (w + t) ^ 3 : Nat) : ℤ) := by
    push_cast
    nlinarith
  exact_mod_cast hcast

/-- `O(r^(1/4))` regime: the two-stage balance `r <= d * W1^2`,
`d <= W2^2`, and `W >= W1 + W2` forces `W^4 >= 16 r`. -/
theorem H1_quarter (r d W1 W2 W : Nat)
    (hdW1 : r ≤ d * W1 ^ 2)
    (hW2sq : d ≤ W2 ^ 2)
    (hWtot : W1 + W2 ≤ W) :
    16 * r ≤ W ^ 4 := by
  have hstage : d * W1 ^ 2 ≤ W2 ^ 2 * W1 ^ 2 :=
    Nat.mul_le_mul_right (W1 ^ 2) hW2sq
  have hprod : r ≤ (W1 * W2) ^ 2 := by
    calc r ≤ d * W1 ^ 2 := hdW1
      _ ≤ W2 ^ 2 * W1 ^ 2 := hstage
      _ = (W1 * W2) ^ 2 := by ring
  have ham := amgm_sq W1 W2
  have hsq : (4 * W1 * W2) ^ 2 ≤ ((W1 + W2) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left ham 2
  have hbalance : 16 * (W1 * W2) ^ 2 ≤ (W1 + W2) ^ 4 := by
    have hl : (4 * W1 * W2) ^ 2 = 16 * (W1 * W2) ^ 2 := by ring
    have hr : ((W1 + W2) ^ 2) ^ 2 = (W1 + W2) ^ 4 := by ring
    calc 16 * (W1 * W2) ^ 2 = (4 * W1 * W2) ^ 2 := hl.symm
      _ ≤ ((W1 + W2) ^ 2) ^ 2 := hsq
      _ = (W1 + W2) ^ 4 := hr
  have hpow : (W1 + W2) ^ 4 ≤ W ^ 4 := Nat.pow_le_pow_left hWtot 4
  calc 16 * r ≤ 16 * (W1 * W2) ^ 2 := Nat.mul_le_mul_left 16 hprod
    _ ≤ (W1 + W2) ^ 4 := hbalance
    _ ≤ W ^ 4 := hpow

/-- `O(r^(1/3))` regime: the linear-extraction balance `r <= d * W1^2`,
`d <= W2`, and `W >= W1 + W2` forces `4 W^3 >= 27 r`. -/
theorem H1_cubic (r d W1 W2 W : Nat)
    (hdW1 : r ≤ d * W1 ^ 2)
    (hW2lin : d ≤ W2)
    (hWtot : W1 + W2 ≤ W) :
    27 * r ≤ 4 * W ^ 3 := by
  have hstage : d * W1 ^ 2 ≤ W2 * W1 ^ 2 :=
    Nat.mul_le_mul_right (W1 ^ 2) hW2lin
  have hprod : r ≤ W2 * W1 ^ 2 := le_trans hdW1 hstage
  have hcub : 27 * (W2 * W1 ^ 2) ≤ 4 * (W1 + W2) ^ 3 := by
    simpa [Nat.mul_assoc] using cubic_balance W2 W1
  have hpow : (W1 + W2) ^ 3 ≤ W ^ 3 := Nat.pow_le_pow_left hWtot 3
  have hfour : 4 * (W1 + W2) ^ 3 ≤ 4 * W ^ 3 :=
    Nat.mul_le_mul_left 4 hpow
  calc 27 * r ≤ 27 * (W2 * W1 ^ 2) := Nat.mul_le_mul_left 27 hprod
    _ ≤ 4 * (W1 + W2) ^ 3 := hcub
    _ ≤ 4 * W ^ 3 := hfour

/-- Main theorem `ECDLP.R1122.H1`: both Cheon auxiliary-input balance
regimes, explicitly distinguishing the two-stage `O(r^(1/4))` case
(`d <= W2^2`) from the linear-extraction `O(r^(1/3))` case (`d <= W2`). -/
theorem H1 (r d W1 W2 W : Nat)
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
theorem H1_both (r d W1 W2 W : Nat)
    (hdW1 : r ≤ d * W1 ^ 2)
    (hW2sq : d ≤ W2 ^ 2)
    (hW2lin : d ≤ W2)
    (hWtot : W1 + W2 ≤ W) :
    16 * r ≤ W ^ 4 ∧ 27 * r ≤ 4 * W ^ 3 :=
  ⟨H1_quarter r d W1 W2 W hdW1 hW2sq hWtot,
   H1_cubic r d W1 W2 W hdW1 hW2lin hWtot⟩

/-- Scoped H1 corollary for prime-field curves and auxiliary-input divisors. -/
theorem H1_scoped (p a b r d W1 W2 W : Nat)
    (_hscope : PrimeFieldAuxScope p a b r d)
    (hdW1 : r ≤ d * W1 ^ 2)
    (hW2sq : d ≤ W2 ^ 2)
    (hW2lin : d ≤ W2)
    (hWtot : W1 + W2 ≤ W) :
    16 * r ≤ W ^ 4 ∧ 27 * r ≤ 4 * W ^ 3 :=
  H1_both r d W1 W2 W hdW1 hW2sq hW2lin hWtot

/-- Bounded-divisor obstruction (ECDLP.R1122.H2): if the available divisor
`d` is bounded by `c` (`d <= c`), Stage 1 floor `r <= d * W1^2` and total
work `W >= W1 + W2` force `r <= c * W^2`. -/
theorem H2_bounded_divisor (r d c W1 W2 W : Nat)
    (hd_le_c : d ≤ c)
    (hW1 : r ≤ d * W1 ^ 2)
    (hWtot : W1 + W2 ≤ W) :
    r ≤ c * W ^ 2 := by
  have hWle : W1 ≤ W := by omega
  have hsq : W1 ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hWle 2
  have hc : c * W1 ^ 2 ≤ c * W ^ 2 := Nat.mul_le_mul_left c hsq
  have hdW : d * W1 ^ 2 ≤ c * W1 ^ 2 := Nat.mul_le_mul_right (W1 ^ 2) hd_le_c
  calc r ≤ d * W1 ^ 2 := hW1
    _ ≤ c * W1 ^ 2 := hdW
    _ ≤ c * W ^ 2 := hc

/-- Safe-prime obstruction: for `r = 2 q + 1` with `q` prime, the proper
divisor `d = 2` gives `2 * W^2 >= r`. -/
theorem H2_safe_prime (r q W1 W2 W : Nat)
    (_hq : Nat.Prime q)
    (_hr : r = 2 * q + 1)
    (hW1 : r ≤ 2 * W1 ^ 2)
    (hWtot : W1 + W2 ≤ W) :
    r ≤ 2 * W ^ 2 := by
  exact H2_bounded_divisor r 2 2 W1 W2 W (le_refl 2) hW1 hWtot

/-- Main theorem `ECDLP.R1122.H2`: bounded-divisor obstruction. -/
theorem H2 (r d c W1 W2 W : Nat)
    (hd_le_c : d ≤ c)
    (hW1 : r ≤ d * W1 ^ 2)
    (hWtot : W1 + W2 ≤ W) :
    r ≤ c * W ^ 2 :=
  H2_bounded_divisor r d c W1 W2 W hd_le_c hW1 hWtot

/-- Zero-auxiliary-input collapse (ECDLP.R1122.H3, `d = 1`): Stage 1 floor
`r <= 1 * W1^2` and total work `W >= W1 + W2` force `r <= W^2`, recovering
the `Omega(sqrt(r))` classical floor. -/
theorem H3_zero_aux (r W1 W2 W : Nat)
    (hW1 : r ≤ 1 * W1 ^ 2)
    (hWtot : W1 + W2 ≤ W) :
    r ≤ W ^ 2 := by
  have hW1' : r ≤ W1 ^ 2 := by simpa using hW1
  have hWle : W1 ≤ W := by omega
  exact le_trans hW1' (Nat.pow_le_pow_left hWle 2)

/-- Auxiliary-power synthesis-cost collapse (ECDLP.R1122.H3): if synthesizing
`[n^d] P` from `(P, Q = [n] P)` without an oracle already costs
`r <= W_syn^2`, then any total work `W_tot >= W_syn + W_cheon` satisfies
`r <= W_tot^2`. -/
theorem H3_syn (r W_syn W_cheon W_tot : Nat)
    (hsyn : r ≤ W_syn ^ 2)
    (hWtot : W_syn + W_cheon ≤ W_tot) :
    r ≤ W_tot ^ 2 := by
  have hWle : W_syn ≤ W_tot := by omega
  exact le_trans hsyn (Nat.pow_le_pow_left hWle 2)

/-- Main theorem `ECDLP.R1122.H3`: zero-auxiliary-input (`d = 1`) collapse
and auxiliary-power synthesis-cost collapse, both yielding `r <= W^2`
(`W = Omega(sqrt(r))`). -/
theorem H3 (r d W1 W2 W W_syn W_cheon W_tot : Nat)
    (hWtot : W1 + W2 ≤ W)
    (hSynTot : W_syn + W_cheon ≤ W_tot) :
    (d = 1 → r ≤ d * W1 ^ 2 → r ≤ W ^ 2) ∧
    (r ≤ W_syn ^ 2 → r ≤ W_tot ^ 2) := by
  constructor
  · intro hd1 hdW1
    subst hd1
    exact H3_zero_aux r W1 W2 W hdW1 hWtot
  · intro hsyn
    exact H3_syn r W_syn W_cheon W_tot hsyn hSynTot

/-- Scoped H3 corollary for prime-field curves and auxiliary-input divisors. -/
theorem H3_scoped (p a b r d W1 W2 W W_syn W_cheon W_tot : Nat)
    (_hscope : PrimeFieldAuxScope p a b r d)
    (hWtot : W1 + W2 ≤ W)
    (hSynTot : W_syn + W_cheon ≤ W_tot) :
    (d = 1 → r ≤ d * W1 ^ 2 → r ≤ W ^ 2) ∧
    (r ≤ W_syn ^ 2 → r ≤ W_tot ^ 2) :=
  H3 r d W1 W2 W W_syn W_cheon W_tot hWtot hSynTot

/-- Complete R1122 package: H1 balance laws, H2 bounded-divisor obstruction,
and H3 zero-auxiliary-input / synthesis-cost collapse. -/
theorem main
    (r d c W1 W2 W V1 V2 V U1 U2 U W_syn W_cheon W_tot : Nat)
    (hd_le_c : d ≤ c)
    (hW : r ≤ d * W1 ^ 2) (hWtot : W1 + W2 ≤ W)
    (hV : r ≤ d * V1 ^ 2) (hVtot : V1 + V2 ≤ V)
    (hUtot : U1 + U2 ≤ U)
    (hSynTot : W_syn + W_cheon ≤ W_tot) :
    ((d ≤ W2 ^ 2 → 16 * r ≤ W ^ 4) ∧
      (d ≤ W2 → 27 * r ≤ 4 * W ^ 3)) ∧
    (r ≤ c * V ^ 2) ∧
    ((d = 1 → r ≤ d * U1 ^ 2 → r ≤ U ^ 2) ∧
      (r ≤ W_syn ^ 2 → r ≤ W_tot ^ 2)) := by
  exact ⟨H1 r d W1 W2 W hW hWtot,
    H2 r d c V1 V2 V hd_le_c hV hVtot,
    H3 r d U1 U2 U W_syn W_cheon W_tot hUtot hSynTot⟩

end ECDLP.R1122

/-- Root-level compatibility aliases for the reduction system. -/
theorem ECDLP_R1122_H1 (r d W1 W2 W : Nat)
    (hdW1 : r ≤ d * W1 ^ 2)
    (hWtot : W1 + W2 ≤ W) :
    (d ≤ W2 ^ 2 → 16 * r ≤ W ^ 4) ∧
    (d ≤ W2 → 27 * r ≤ 4 * W ^ 3) :=
  ECDLP.R1122.H1 r d W1 W2 W hdW1 hWtot

theorem ECDLP_R1122_H2 (r d c W1 W2 W : Nat)
    (hd_le_c : d ≤ c)
    (hW1 : r ≤ d * W1 ^ 2)
    (hWtot : W1 + W2 ≤ W) :
    r ≤ c * W ^ 2 :=
  ECDLP.R1122.H2 r d c W1 W2 W hd_le_c hW1 hWtot

theorem ECDLP_R1122_H3 (r d W1 W2 W W_syn W_cheon W_tot : Nat)
    (hWtot : W1 + W2 ≤ W)
    (hSynTot : W_syn + W_cheon ≤ W_tot) :
    (d = 1 → r ≤ d * W1 ^ 2 → r ≤ W ^ 2) ∧
    (r ≤ W_syn ^ 2 → r ≤ W_tot ^ 2) :=
  ECDLP.R1122.H3 r d W1 W2 W W_syn W_cheon W_tot hWtot hSynTot

theorem ECDLP_R1122_main
    (r d c W1 W2 W V1 V2 V U1 U2 U W_syn W_cheon W_tot : Nat)
    (hd_le_c : d ≤ c)
    (hW : r ≤ d * W1 ^ 2) (hWtot : W1 + W2 ≤ W)
    (hV : r ≤ d * V1 ^ 2) (hVtot : V1 + V2 ≤ V)
    (hUtot : U1 + U2 ≤ U)
    (hSynTot : W_syn + W_cheon ≤ W_tot) :
    ((d ≤ W2 ^ 2 → 16 * r ≤ W ^ 4) ∧
      (d ≤ W2 → 27 * r ≤ 4 * W ^ 3)) ∧
    (r ≤ c * V ^ 2) ∧
    ((d = 1 → r ≤ d * U1 ^ 2 → r ≤ U ^ 2) ∧
      (r ≤ W_syn ^ 2 → r ≤ W_tot ^ 2)) :=
  ECDLP.R1122.main r d c W1 W2 W V1 V2 V U1 U2 U W_syn W_cheon W_tot
    hd_le_c hW hWtot hV hVtot hUtot hSynTot

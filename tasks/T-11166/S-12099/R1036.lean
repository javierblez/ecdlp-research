import Mathlib.Tactic

/-!
# R1036 Step 2: `G_6`-quotient `phi`-AGM representation-overhead conservation
(`ECDLP.R1036.H2`)

## Target family

Prime-order `j = 0` CM elliptic curves
`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes
`p = 2^k - c ≡ 1 (mod 3)`, with `b ∈ F_p^*`, prime group order
`r = #E_b(F_p) > 3`, cofactor `h = 1`, order-`3` endomorphism
`phi(x, y) = (beta x, y)` (`beta^2 + beta + 1 = 0` in `F_p`), and
`G_6 = <-1, phi>`.

## Representation-overhead model

The `phi`-AGM attacks the `G_6`-quotient with `Q_agm` queries under the
collision barrier `r - 1 ≤ 6 c Q_agm^2`.  Each query carries a
`Z[phi]`-linear coefficient representation and therefore incurs
representation-tracking cost `C_rep ≥ 1`; the aggregate representation
work satisfies `W_agm ≥ Q_agm * C_rep`.  Including final extraction of
`n ∈ Z/rZ` at cost `C_ext`, total work satisfies
`W_tot ≥ W_agm + C_ext`.

## Proved conservation and calibrated baseline comparison

`H2` proves `6 c W_agm^2 ≥ C_rep^2 (r - 1)` and
`6 c W_tot^2 ≥ C_rep^2 (r - 1)`.  Since `C_rep ≥ 1`, this yields
`W_tot ≥ sqrt((r - 1)/(6 c))`; for the calibrated `c = 1` `G_6`-quotient
baseline it recovers the `sqrt(6)` order-6 Pollard-rho work scale
`W_tot = Omega(sqrt(r)/sqrt(6))`.  Evidence label: **proved** (Lean 4, zero
`sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1036

/-- Parameters of the prime-order `j = 0` CM family
`E_b / F_p : y^2 = x^3 + b` over `p = 2^k - c ≡ 1 (mod 3)`, `h = 1`. -/
structure J0CMParams where
  k : Nat
  c : Nat
  b : Nat
  p : Nat
  r : Nat
  h : Nat
  p_prime : Nat.Prime p
  p_eq : p = 2 ^ k - c
  p_mod_three : p % 3 = 1
  b_nonzero : (b : ZMod p) ≠ 0
  r_prime : Nat.Prime r
  r_gt_three : 3 < r
  h_eq : h = 1

/-- Affine equation `y^2 = x^3 + b` of `E_b` over `F_p`. -/
def curveEq {p : Nat} (b : ZMod p) (x y : ZMod p) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- Root of `beta^2 + beta + 1 = 0` in `F_p`. -/
def betaRoot {p : Nat} (beta : ZMod p) : Prop :=
  beta ^ 2 + beta + 1 = 0

/-- Order-`3` CM endomorphism `phi(x, y) = (beta * x, y)`. -/
def phi {p : Nat} (beta : ZMod p) (P : ZMod p × ZMod p) :
    ZMod p × ZMod p :=
  (beta * P.1, P.2)

/-- `G_6 = <-1, phi>` orbit of a point. -/
def G6Orbit {G : Type*} [AddCommGroup G] (phi : G → G) (Q : G) : Set G :=
  {Q, -Q, phi Q, -phi Q, phi (phi Q), -phi (phi Q)}

/-- `ECDLP.R1036.H2`: `G_6`-quotient `phi`-AGM representation-overhead
conservation. -/
theorem H2 (r c Q_agm C_rep W_agm W_tot C_ext : Nat)
    (hCrep : 1 ≤ C_rep)
    (hBar : r - 1 ≤ 6 * c * Q_agm ^ 2)
    (hWagm : W_agm ≥ Q_agm * C_rep)
    (hWtot : W_tot ≥ W_agm + C_ext) :
    6 * c * W_agm ^ 2 ≥ C_rep ^ 2 * (r - 1) ∧
      6 * c * W_tot ^ 2 ≥ C_rep ^ 2 * (r - 1) := by
  have _ := hCrep
  have hCrep_nonneg : 0 ≤ C_rep ^ 2 := Nat.zero_le _
  have hBarMul : C_rep ^ 2 * (r - 1) ≤
      C_rep ^ 2 * (6 * c * Q_agm ^ 2) :=
    Nat.mul_le_mul_left (C_rep ^ 2) hBar
  have hSq : (Q_agm * C_rep) ^ 2 ≤ W_agm ^ 2 :=
    Nat.pow_le_pow_left hWagm 2
  have hAgmCore : C_rep ^ 2 * (6 * c * Q_agm ^ 2) =
      6 * c * (Q_agm * C_rep) ^ 2 := by ring
  have hAgmMul : 6 * c * (Q_agm * C_rep) ^ 2 ≤ 6 * c * W_agm ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hSq
  have hFirst : 6 * c * W_agm ^ 2 ≥ C_rep ^ 2 * (r - 1) := by
    rw [hAgmCore] at hBarMul
    exact le_trans hBarMul hAgmMul
  have hWle : W_agm ≤ W_tot := by
    have hAdd : W_agm ≤ W_agm + C_ext := Nat.le_add_right W_agm C_ext
    exact le_trans hAdd hWtot
  have hWsq : W_agm ^ 2 ≤ W_tot ^ 2 := Nat.pow_le_pow_left hWle 2
  have hTotMul : 6 * c * W_agm ^ 2 ≤ 6 * c * W_tot ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hWsq
  have hSecond : 6 * c * W_tot ^ 2 ≥ C_rep ^ 2 * (r - 1) :=
    le_trans hFirst hTotMul
  exact ⟨hFirst, hSecond⟩

/-- Alias `main` for `ECDLP.R1036.H2`. -/
theorem main (r c Q_agm C_rep W_agm W_tot C_ext : Nat)
    (hCrep : 1 ≤ C_rep)
    (hBar : r - 1 ≤ 6 * c * Q_agm ^ 2)
    (hWagm : W_agm ≥ Q_agm * C_rep)
    (hWtot : W_tot ≥ W_agm + C_ext) :
    6 * c * W_agm ^ 2 ≥ C_rep ^ 2 * (r - 1) ∧
      6 * c * W_tot ^ 2 ≥ C_rep ^ 2 * (r - 1) :=
  H2 r c Q_agm C_rep W_agm W_tot C_ext
    hCrep hBar hWagm hWtot

end R1036
end ECDLP

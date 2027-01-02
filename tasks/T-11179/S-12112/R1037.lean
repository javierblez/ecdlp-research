import Mathlib.Tactic

/-!
# R1037 Step 2: `G_6`-quotient `q`-OMDL amortized per-target conservation
(`ECDLP.R1037.H2`)

## Target family

Prime-order `j = 0` CM curves
`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes
`p = 2^k - c ≡ 1 (mod 3)`, with `a = 0`, `b ∈ F_p^*`, prime order
`r = #E_b(F_p) > 3`, cofactor `h = 1`, order-`3` endomorphism
`phi(x, y) = (beta x, y)` (`phi(P) = [lambda]P`), and `G_6 = <-1, phi>`.

## Cost accounting

For the `q`-OMDL game with `q + 1` challenges and at most `q` DLOG oracle
queries (`q <= q_max`):

* oracle-query work is `q * C_ora`;
* residual `G_6`-quotient group work is `W_grp`;
* total work `W_tot` satisfies the Step-1 conservation
  `6 c W_tot^2 >= 6 c (q C_ora)^2 + (r - 1)`;
* amortized per-target work `W_avg` over all `q + 1` challenges satisfies
  `(q + 1) W_avg >= W_tot`.

## Proved amortized conservation

`H2` proves

* `6 c ((q + 1) W_avg)^2 >= 6 c (q C_ora)^2 + (r - 1)`, and
* `6 c ((q_max + 1) W_avg)^2 >= r - 1`.

The second bound explicitly exhibits the `(q_max + 1)^{-1}` amortization
factor: dividing by `(q_max + 1)^2` gives
`6 c W_avg^2 >= (r - 1)/(q_max + 1)^2`. This is batch amortization across
`q_max + 1` targets; at `q_max = 0` (single instance) it returns
`6 c W_avg^2 >= r - 1` (the calibrated `sqrt(6)` order-6 Pollard-rho
scale) and does not yield single-instance `o(sqrt(r))` complexity.

Evidence labels: inequalities are **proved** (Lean 4, zero `sorry`,
standard axioms only). The Step-1 relation carrying `6 c W_tot^2` and the
`G_6`-quotient barrier are **conditional** hypotheses, not unconditional
concrete-algorithm lower bounds.
-/

namespace ECDLP
namespace R1037

/-- Prime-order `j = 0` CM curve parameters
`E_b / F_p : y^2 = x^3 + b` with `p = 2^k - c ≡ 1 (mod 3)`, prime order
`r > 3`, and cofactor `h = 1`. -/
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

/-- Root of `lambda^2 + lambda + 1 = 0` in `F_r`, the `phi` eigenvalue. -/
def lambdaRoot {r : Nat} (lam : ZMod r) : Prop :=
  lam ^ 2 + lam + 1 = 0

/-- Order-`3` CM endomorphism `phi(x, y) = (beta * x, y)`. -/
def phi {p : Nat} (beta : ZMod p) (P : ZMod p × ZMod p) :
    ZMod p × ZMod p :=
  (beta * P.1, P.2)

/-- `G_6 = <-1, phi>` orbit of a point. -/
def G6Orbit {G : Type*} [AddCommGroup G] (phi : G → G) (Q : G) : Set G :=
  {Q, -Q, phi Q, -phi Q, phi (phi Q), -phi (phi Q)}

/-- `ECDLP.R1037.H2`: `G_6`-quotient `q`-OMDL amortized per-target
conservation. -/
theorem H2 (r c q q_max C_ora W_avg W_tot : Nat)
    (hq : q <= q_max)
    (hAvg : (q + 1) * W_avg >= W_tot)
    (hBound : 6 * c * W_tot ^ 2 >=
      6 * c * (q * C_ora) ^ 2 + (r - 1)) :
    6 * c * ((q + 1) * W_avg) ^ 2 >=
      6 * c * (q * C_ora) ^ 2 + (r - 1) ∧
      6 * c * ((q_max + 1) * W_avg) ^ 2 >= r - 1 := by
  have hAvgSq : W_tot ^ 2 <= ((q + 1) * W_avg) ^ 2 :=
    Nat.pow_le_pow_left hAvg 2
  have hAvgMul : 6 * c * W_tot ^ 2 <=
      6 * c * ((q + 1) * W_avg) ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hAvgSq
  have hFirst : 6 * c * ((q + 1) * W_avg) ^ 2 >=
      6 * c * (q * C_ora) ^ 2 + (r - 1) :=
    le_trans hBound hAvgMul
  have hFirstPruned : 6 * c * ((q + 1) * W_avg) ^ 2 >= r - 1 := by
    have hNonneg : 0 <= 6 * c * (q * C_ora) ^ 2 := Nat.zero_le _
    omega
  have hq1 : q + 1 <= q_max + 1 := Nat.succ_le_succ hq
  have hWavgNonneg : 0 <= W_avg := Nat.zero_le _
  have hAmortLe : (q + 1) * W_avg <= (q_max + 1) * W_avg :=
    Nat.mul_le_mul_right W_avg hq1
  have hAmortSq : ((q + 1) * W_avg) ^ 2 <=
      ((q_max + 1) * W_avg) ^ 2 :=
    Nat.pow_le_pow_left hAmortLe 2
  have hAmortMul : 6 * c * ((q + 1) * W_avg) ^ 2 <=
      6 * c * ((q_max + 1) * W_avg) ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hAmortSq
  have hSecond : 6 * c * ((q_max + 1) * W_avg) ^ 2 >= r - 1 :=
    le_trans hFirstPruned hAmortMul
  exact ⟨hFirst, hSecond⟩

/-- Alias `main` for `ECDLP.R1037.H2`. -/
theorem main (r c q q_max C_ora W_avg W_tot : Nat)
    (hq : q <= q_max)
    (hAvg : (q + 1) * W_avg >= W_tot)
    (hBound : 6 * c * W_tot ^ 2 >=
      6 * c * (q * C_ora) ^ 2 + (r - 1)) :
    6 * c * ((q + 1) * W_avg) ^ 2 >=
      6 * c * (q * C_ora) ^ 2 + (r - 1) ∧
      6 * c * ((q_max + 1) * W_avg) ^ 2 >= r - 1 :=
  H2 r c q q_max C_ora W_avg W_tot hq hAvg hBound

end R1037
end ECDLP

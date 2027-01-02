import Mathlib.Tactic

/-!
# R1037 Step 3: `q`-OMDL `Omega(sqrt(r/6))` collapse (`ECDLP.R1037.H3`)

## Target family

Prime-order `j = 0` CM curves
`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes
`p = 2^k - c ≡ 1 (mod 3)`, `a = 0`, `b ∈ F_p^*`, prime order
`r = #E_b(F_p) > 3`, cofactor `h = 1`, order-`3` endomorphism
`phi(x, y) = (beta x, y)`, `G_6 = <-1, phi>`.

## Collapse bounds

From the Step-1 total-work floor `6 c W_tot^2 >= r - 1` and the Step-2
amortized bound `6 c ((q_max + 1) W_avg)^2 >= r - 1`, we retain both floors
and obtain the single-instance specialization `q_max = 0`:

  `q_max = 0 -> 6 c W_avg^2 >= r - 1`.

The composed theorem `R1037_main` chains H1 (rank deficiency and total
work), H2 (amortization), and H3 (`q_max = 0` collapse).  At `c = 1` the
collapse gives `W >= sqrt((r - 1)/6)`, matching the calibrated `sqrt(6)`
order-6 Pollard-rho baseline; there is no single-instance `o(sqrt(r))`
speedup.

Evidence labels: the collapse and composed inequalities are **proved**
(Lean 4, zero `sorry`, standard axioms only).  The `G_6`-quotient
collision floor and Step-1/Step-2 relations are **conditional** hypotheses,
not unconditional concrete-algorithm lower bounds.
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

/-- Natural sum-of-squares bound `a^2 + b^2 <= (a + b)^2`. -/
lemma sq_add_sq_le_sq_add (a b : Nat) :
    a ^ 2 + b ^ 2 <= (a + b) ^ 2 := by
  nlinarith [Nat.zero_le (2 * a * b)]

/-- `ECDLP.R1037.H3`: `q`-OMDL collapse and `q_max = 0` single-instance
specialization. -/
theorem H3 (r c q_max W_tot W_avg : Nat)
    (hTot : 6 * c * W_tot ^ 2 >= r - 1)
    (hAvg : 6 * c * ((q_max + 1) * W_avg) ^ 2 >= r - 1) :
    6 * c * W_tot ^ 2 >= r - 1 ∧
      6 * c * ((q_max + 1) * W_avg) ^ 2 >= r - 1 ∧
      (q_max = 0 → 6 * c * W_avg ^ 2 >= r - 1) := by
  have hZero : q_max = 0 → 6 * c * W_avg ^ 2 >= r - 1 := by
    intro hq
    subst hq
    simpa using hAvg
  exact ⟨hTot, hAvg, hZero⟩

/-- Alias `main` for `ECDLP.R1037.H3`. -/
theorem main (r c q_max W_tot W_avg : Nat)
    (hTot : 6 * c * W_tot ^ 2 >= r - 1)
    (hAvg : 6 * c * ((q_max + 1) * W_avg) ^ 2 >= r - 1) :
    6 * c * W_tot ^ 2 >= r - 1 ∧
      6 * c * ((q_max + 1) * W_avg) ^ 2 >= r - 1 ∧
      (q_max = 0 → 6 * c * W_avg ^ 2 >= r - 1) :=
  H3 r c q_max W_tot W_avg hTot hAvg

/-- Composition of H1 rank/work conservation, H2 amortization, and H3
collapse (`ECDLP.R1037` end-to-end main chain). -/
theorem R1037_main (r c q q_max C_ora W_grp W_tot W_avg k_rank : Nat)
    (hk : k_rank <= q)
    (hq : q <= q_max)
    (hBound : 6 * c * W_grp ^ 2 >= r - 1)
    (hTot1 : W_tot >= q * C_ora + W_grp)
    (hAvg : (q + 1) * W_avg >= W_tot) :
    (q + 1) - k_rank >= 1 ∧
      6 * c * W_tot ^ 2 >= 6 * c * (q * C_ora) ^ 2 + (r - 1) ∧
      6 * c * ((q + 1) * W_avg) ^ 2 >=
        6 * c * (q * C_ora) ^ 2 + (r - 1) ∧
      6 * c * ((q_max + 1) * W_avg) ^ 2 >= r - 1 := by
  have hRank : (q + 1) - k_rank >= 1 := by omega
  have hGrpLe : W_grp <= W_tot := by
    have h1 : W_grp <= q * C_ora + W_grp :=
      Nat.le_add_left W_grp (q * C_ora)
    exact le_trans h1 hTot1
  have hWsq : W_grp ^ 2 <= W_tot ^ 2 := Nat.pow_le_pow_left hGrpLe 2
  have hTotSq : (q * C_ora + W_grp) ^ 2 <= W_tot ^ 2 :=
    Nat.pow_le_pow_left hTot1 2
  have hSqSplit : (q * C_ora) ^ 2 + W_grp ^ 2 <=
      (q * C_ora + W_grp) ^ 2 :=
    sq_add_sq_le_sq_add (q * C_ora) W_grp
  have hSumSq : (q * C_ora) ^ 2 + W_grp ^ 2 <= W_tot ^ 2 :=
    le_trans hSqSplit hTotSq
  have hMulSum : 6 * c * ((q * C_ora) ^ 2 + W_grp ^ 2) <=
      6 * c * W_tot ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hSumSq
  have hExpand : 6 * c * ((q * C_ora) ^ 2 + W_grp ^ 2) =
      6 * c * (q * C_ora) ^ 2 + 6 * c * W_grp ^ 2 := by ring
  have hAdd : 6 * c * (q * C_ora) ^ 2 + (r - 1) <=
      6 * c * (q * C_ora) ^ 2 + 6 * c * W_grp ^ 2 :=
    Nat.add_le_add_left hBound (6 * c * (q * C_ora) ^ 2)
  rw [hExpand] at hMulSum
  have hH1 : 6 * c * W_tot ^ 2 >=
      6 * c * (q * C_ora) ^ 2 + (r - 1) :=
    le_trans hAdd hMulSum
  have hAvgSq : W_tot ^ 2 <= ((q + 1) * W_avg) ^ 2 :=
    Nat.pow_le_pow_left hAvg 2
  have hAvgMul : 6 * c * W_tot ^ 2 <=
      6 * c * ((q + 1) * W_avg) ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hAvgSq
  have hH2 : 6 * c * ((q + 1) * W_avg) ^ 2 >=
      6 * c * (q * C_ora) ^ 2 + (r - 1) :=
    le_trans hH1 hAvgMul
  have hPruned : 6 * c * ((q + 1) * W_avg) ^ 2 >= r - 1 := by
    have hNonneg : 0 <= 6 * c * (q * C_ora) ^ 2 := Nat.zero_le _
    omega
  have hq1 : q + 1 <= q_max + 1 := Nat.succ_le_succ hq
  have hAmortLe : (q + 1) * W_avg <= (q_max + 1) * W_avg :=
    Nat.mul_le_mul_right W_avg hq1
  have hAmortSq : ((q + 1) * W_avg) ^ 2 <=
      ((q_max + 1) * W_avg) ^ 2 :=
    Nat.pow_le_pow_left hAmortLe 2
  have hAmortMul : 6 * c * ((q + 1) * W_avg) ^ 2 <=
      6 * c * ((q_max + 1) * W_avg) ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hAmortSq
  have hH3 : 6 * c * ((q_max + 1) * W_avg) ^ 2 >= r - 1 :=
    le_trans hPruned hAmortMul
  exact ⟨hRank, hH1, hH2, hH3⟩

end R1037
end ECDLP

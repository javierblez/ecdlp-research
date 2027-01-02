import Mathlib.Tactic

/-!
# R1037 Step 1: `G_6`-quotient `q`-OMDL rank-deficiency and work conservation
(`ECDLP.R1037.H1`)

## Target family

Prime-order `j = 0` CM elliptic curves
`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes
`p = 2^k - c ≡ 1 (mod 3)`, with `a = 0`, `b ∈ F_p^*`, prime group order
`r = #E_b(F_p) > 3`, cofactor `h = 1`, order-`3` endomorphism
`phi(x, y) = (beta x, y)` (`beta^2 + beta + 1 = 0` in `F_p`,
`phi(P) = [lambda]P`, `lambda^2 + lambda + 1 = 0` in `F_r`), and
`G_6 = <-1, phi>`.

## `q`-OMDL rank accounting

An adversary receives `q + 1` independent uniform challenges
`Q_0,...,Q_q ∈ E_b(F_p)` and may query a DLOG oracle at most `q` times.
Each `Z[phi]`-linear query collapses via `phi(Q_i) = [lambda]Q_i` to one
linear equation over `F_r`; hence at most `q` independent equations can be
imposed on the `q + 1` challenge logarithms, leaving rank deficiency
`k_rank <= q` and a nontrivial residual `(q + 1) - k_rank >= 1`.

Under the `G_6`-quotient collision floor `6 c W_grp^2 >= r - 1` and total
work `W_tot >= q C_ora + W_grp`, where `q C_ora` is oracle-query work and
`W_grp` is the remaining generic `G_6`-quotient ECDLP work:

* `6 c W_tot^2 >= r - 1`, and
* `6 c W_tot^2 >= 6 c (q C_ora)^2 + (r - 1)`.

Thus oracle queries cannot reduce the residual generic ECDLP below the
calibrated `sqrt(6)` order-6 Pollard-rho baseline
`W_grp >= sqrt((r - 1)/(6c))`; at `c = 1` this is
`W_grp = Omega(sqrt(r)/sqrt(6))`.

Evidence labels: rank-deficiency arithmetic and work inequalities are
**proved** (Lean 4, zero `sorry`, standard axioms only); the collision
floor `6 c W_grp^2 >= r - 1` is a **conditional** hypothesis matching the
`G_6`-quotient generic barrier, not an unconditional concrete-algorithm
lower bound.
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

/-- Root of `lambda^2 + lambda + 1 = 0` in `F_r`, the eigenvalue of
`phi` on the prime-order subgroup. -/
def lambdaRoot {r : Nat} (lam : ZMod r) : Prop :=
  lam ^ 2 + lam + 1 = 0

/-- Order-`3` CM endomorphism `phi(x, y) = (beta * x, y)`. -/
def phi {p : Nat} (beta : ZMod p) (P : ZMod p × ZMod p) :
    ZMod p × ZMod p :=
  (beta * P.1, P.2)

/-- `G_6 = <-1, phi>` orbit of a point. -/
def G6Orbit {G : Type*} [AddCommGroup G] (phi : G → G) (Q : G) : Set G :=
  {Q, -Q, phi Q, -phi Q, phi (phi Q), -phi (phi Q)}

/-- Natural-number sum-of-squares bound `a^2 + b^2 <= (a + b)^2`. -/
lemma sq_add_sq_le_sq_add (a b : Nat) :
    a ^ 2 + b ^ 2 <= (a + b) ^ 2 := by
  nlinarith [Nat.zero_le (2 * a * b)]

/-- `ECDLP.R1037.H1`: `G_6`-quotient `q`-OMDL rank-deficiency and work
conservation. -/
theorem H1 (r c q C_ora W_grp W_tot k_rank : Nat)
    (hk : k_rank <= q)
    (hBound : 6 * c * W_grp ^ 2 >= r - 1)
    (hTot : W_tot >= q * C_ora + W_grp) :
    (q + 1) - k_rank >= 1 ∧
      6 * c * W_tot ^ 2 >= r - 1 ∧
      6 * c * W_tot ^ 2 >= 6 * c * (q * C_ora) ^ 2 + (r - 1) := by
  have hRank : (q + 1) - k_rank >= 1 := by omega
  have hGrpLe : W_grp <= W_tot := by
    have h1 : W_grp <= q * C_ora + W_grp := Nat.le_add_left W_grp (q * C_ora)
    exact le_trans h1 hTot
  have hWsq : W_grp ^ 2 <= W_tot ^ 2 := Nat.pow_le_pow_left hGrpLe 2
  have hFirstMul : 6 * c * W_grp ^ 2 <= 6 * c * W_tot ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hWsq
  have hSecond : 6 * c * W_tot ^ 2 >= r - 1 :=
    le_trans hBound hFirstMul
  have hTotSq : (q * C_ora + W_grp) ^ 2 <= W_tot ^ 2 :=
    Nat.pow_le_pow_left hTot 2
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
  have hThird : 6 * c * W_tot ^ 2 >=
      6 * c * (q * C_ora) ^ 2 + (r - 1) :=
    le_trans hAdd hMulSum
  exact ⟨hRank, hSecond, hThird⟩

/-- Alias `main` for `ECDLP.R1037.H1`. -/
theorem main (r c q C_ora W_grp W_tot k_rank : Nat)
    (hk : k_rank <= q)
    (hBound : 6 * c * W_grp ^ 2 >= r - 1)
    (hTot : W_tot >= q * C_ora + W_grp) :
    (q + 1) - k_rank >= 1 ∧
      6 * c * W_tot ^ 2 >= r - 1 ∧
      6 * c * W_tot ^ 2 >= 6 * c * (q * C_ora) ^ 2 + (r - 1) :=
  H1 r c q C_ora W_grp W_tot k_rank hk hBound hTot

end R1037
end ECDLP

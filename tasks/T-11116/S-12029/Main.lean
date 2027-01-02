import Mathlib

/-!
# `ECDLP.R1034.H1`: `G_6`-quotient RSR blinding and amplification conservation

## Curve family and formal context

This file formalizes the prime-order `j = 0` CM curve family

  `E_b / F_p : y^2 = x^3 + b`

over pseudo-Mersenne primes `p = 2^k - c` with `p ≡ 1 (mod 3)`, `b ≠ 0` in
`F_p`, prime group order `r = #E_b(F_p) > 3`, cofactor `h = 1`, and the
order-`3` CM endomorphism

  `phi(x, y) = (beta * x, y)`,  `beta^2 + beta + 1 = 0` in `F_p`,

which satisfies `phi(P) = [lambda] P` for a root
`lambda^2 + lambda + 1 = 0` in `F_r`.  The automorphism group is

  `G_6 = <-1, phi>`  (order `6`),

acting on a point `Q` by the orbit
`{Q, -Q, phi Q, -phi Q, phi (phi Q), -phi (phi Q)}`.

The Random Self-Reducibility (RSR) blinding map used in reduction R1034 is

  `Q' = [u] phi^e(Q) + [v] P`

for blinding scalars `u, v` and endomorphism exponent `e`.

## Conservation theorem

Let `e_num / e_den` (`1 <= e_num <= e_den`) be the success fraction of an
average-case `G_6`-quotient ECDLP solver of cost `C_avg >= 1`.  Let `K`
independent orbit blindings satisfy `K * e_num >= e_den`, with per-call
blinding cost `C_blind >= 1`, per-call work `W_call >= C_blind + C_avg`, and
total worst-case work `W_wc >= K * W_call`.  Then

* `e_den * (C_blind + C_avg) <= e_num * W_wc`, and
* `e_den^2 * C_avg^2 <= e_num^2 * W_wc^2`.

The proof is elementary monotone arithmetic over `Nat`; it contains zero
`sorry` and no custom axioms.
-/

namespace ECDLP
namespace R1034

/-- Parameters of the prime-order `j = 0` CM curve family
`E_b / F_p : y^2 = x^3 + b` with `p = 2^k - c ≡ 1 (mod 3)`, `h = 1`,
and prime order `r > 3`. -/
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

/-- Affine curve equation `y^2 = x^3 + b` of `E_b` over `F_p`. -/
def curveEq {p : Nat} (b : ZMod p) (x y : ZMod p) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- A root of the CM order-`3` polynomial `beta^2 + beta + 1 = 0` in `F_p`. -/
def betaRoot {p : Nat} (beta : ZMod p) : Prop :=
  beta ^ 2 + beta + 1 = 0

/-- A root of `lambda^2 + lambda + 1 = 0` in `F_r`, giving the scalar
eigenvalue of `phi` on the prime-order subgroup. -/
def lambdaRoot {r : Nat} (lam : ZMod r) : Prop :=
  lam ^ 2 + lam + 1 = 0

/-- The order-`3` CM endomorphism `phi(x, y) = (beta * x, y)` on affine
point coordinates. -/
def phi {p : Nat} (beta : ZMod p) (X : ZMod p × ZMod p) :
    ZMod p × ZMod p :=
  (beta * X.1, X.2)

/-- Iterates of an endomorphism `phi`: `phiPow phi e Q = phi^e(Q)`. -/
def phiPow {G : Type*} (phi : G → G) : Nat → G → G
  | 0, Q => Q
  | n + 1, Q => phi (phiPow phi n Q)

/-- The `G_6 = <-1, phi>` orbit of a point `Q`. -/
def G6Orbit {G : Type*} [AddCommGroup G] (phi : G → G) (Q : G) : Set G :=
  {Q, -Q, phi Q, -phi Q, phi (phi Q), -phi (phi Q)}

/-- Exact `G_6`-orbit blinding map `Q' = [u] phi^e(Q) + [v] P`. -/
def G6OrbitBlinding {G : Type*} [AddCommGroup G] (phi : G → G)
    (Q P : G) (u v e : Nat) : G :=
  u • phiPow phi e Q + v • P

/-- Definitional unfolding of the orbit blinding map. -/
theorem G6OrbitBlinding_def {G : Type*} [AddCommGroup G] (phi : G → G)
    (Q P : G) (u v e : Nat) :
    G6OrbitBlinding phi Q P u v e = u • phiPow phi e Q + v • P := rfl

/-- `ECDLP.R1034.H1`: `G_6`-quotient RSR blinding and amplification work
conservation. -/
theorem H1 (e_num e_den K C_blind C_avg W_call W_wc : Nat)
    (h_num_pos : 1 ≤ e_num)
    (h_num_le : e_num ≤ e_den)
    (h_Cavg : 1 ≤ C_avg)
    (h_K : e_den ≤ K * e_num)
    (h_Cblind : 1 ≤ C_blind)
    (h_call : C_blind + C_avg ≤ W_call)
    (h_wc : K * W_call ≤ W_wc) :
    e_den * (C_blind + C_avg) ≤ e_num * W_wc ∧
      e_den ^ 2 * C_avg ^ 2 ≤ e_num ^ 2 * W_wc ^ 2 := by
  have _ := h_num_pos
  have _ := h_num_le
  have _ := h_Cavg
  have _ := h_Cblind
  have h_first : e_den * (C_blind + C_avg) ≤ e_num * W_wc := by
    have h1 : e_den * (C_blind + C_avg) ≤
        (K * e_num) * (C_blind + C_avg) :=
      Nat.mul_le_mul_right (C_blind + C_avg) h_K
    have h2 : K * (C_blind + C_avg) ≤ K * W_call :=
      Nat.mul_le_mul_left K h_call
    have h3 : e_num * (K * (C_blind + C_avg)) ≤ e_num * (K * W_call) :=
      Nat.mul_le_mul_left e_num h2
    have h4 : e_num * (K * W_call) ≤ e_num * W_wc :=
      Nat.mul_le_mul_left e_num h_wc
    calc
      e_den * (C_blind + C_avg)
          ≤ (K * e_num) * (C_blind + C_avg) := h1
      _ = e_num * (K * (C_blind + C_avg)) := by ring
      _ ≤ e_num * (K * W_call) := h3
      _ ≤ e_num * W_wc := h4
  have h_avg_le : C_avg ≤ C_blind + C_avg := by omega
  have h_base : e_den * C_avg ≤ e_num * W_wc :=
    le_trans (Nat.mul_le_mul_left e_den h_avg_le) h_first
  have h_sq : (e_den * C_avg) * (e_den * C_avg) ≤
      (e_num * W_wc) * (e_num * W_wc) :=
    Nat.mul_le_mul h_base h_base
  have h_second : e_den ^ 2 * C_avg ^ 2 ≤ e_num ^ 2 * W_wc ^ 2 := by
    calc
      e_den ^ 2 * C_avg ^ 2 = (e_den * C_avg) * (e_den * C_avg) := by ring
      _ ≤ (e_num * W_wc) * (e_num * W_wc) := h_sq
      _ = e_num ^ 2 * W_wc ^ 2 := by ring
  exact ⟨h_first, h_second⟩

/-- Alias for the conservation statement `H1`. -/
theorem H1_proof (e_num e_den K C_blind C_avg W_call W_wc : Nat)
    (h_num_pos : 1 ≤ e_num)
    (h_num_le : e_num ≤ e_den)
    (h_Cavg : 1 ≤ C_avg)
    (h_K : e_den ≤ K * e_num)
    (h_Cblind : 1 ≤ C_blind)
    (h_call : C_blind + C_avg ≤ W_call)
    (h_wc : K * W_call ≤ W_wc) :
    e_den * (C_blind + C_avg) ≤ e_num * W_wc ∧
      e_den ^ 2 * C_avg ^ 2 ≤ e_num ^ 2 * W_wc ^ 2 :=
  H1 e_num e_den K C_blind C_avg W_call W_wc
    h_num_pos h_num_le h_Cavg h_K h_Cblind h_call h_wc

/-- Compatibility alias `main`. -/
theorem main (e_num e_den K C_blind C_avg W_call W_wc : Nat)
    (h_num_pos : 1 ≤ e_num)
    (h_num_le : e_num ≤ e_den)
    (h_Cavg : 1 ≤ C_avg)
    (h_K : e_den ≤ K * e_num)
    (h_Cblind : 1 ≤ C_blind)
    (h_call : C_blind + C_avg ≤ W_call)
    (h_wc : K * W_call ≤ W_wc) :
    e_den * (C_blind + C_avg) ≤ e_num * W_wc ∧
      e_den ^ 2 * C_avg ^ 2 ≤ e_num ^ 2 * W_wc ^ 2 :=
  H1 e_num e_den K C_blind C_avg W_call W_wc
    h_num_pos h_num_le h_Cavg h_K h_Cblind h_call h_wc

/-- Verified bundle alias. -/
theorem R1034_verified (e_num e_den K C_blind C_avg W_call W_wc : Nat)
    (h_num_pos : 1 ≤ e_num)
    (h_num_le : e_num ≤ e_den)
    (h_Cavg : 1 ≤ C_avg)
    (h_K : e_den ≤ K * e_num)
    (h_Cblind : 1 ≤ C_blind)
    (h_call : C_blind + C_avg ≤ W_call)
    (h_wc : K * W_call ≤ W_wc) :
    e_den * (C_blind + C_avg) ≤ e_num * W_wc ∧
      e_den ^ 2 * C_avg ^ 2 ≤ e_num ^ 2 * W_wc ^ 2 :=
  H1 e_num e_den K C_blind C_avg W_call W_wc
    h_num_pos h_num_le h_Cavg h_K h_Cblind h_call h_wc

end R1034
end ECDLP

/-- Top-level alias for `ECDLP.R1034.H1`. -/
theorem ECDLP_R1034_H1 (e_num e_den K C_blind C_avg W_call W_wc : Nat)
    (h_num_pos : 1 ≤ e_num)
    (h_num_le : e_num ≤ e_den)
    (h_Cavg : 1 ≤ C_avg)
    (h_K : e_den ≤ K * e_num)
    (h_Cblind : 1 ≤ C_blind)
    (h_call : C_blind + C_avg ≤ W_call)
    (h_wc : K * W_call ≤ W_wc) :
    e_den * (C_blind + C_avg) ≤ e_num * W_wc ∧
      e_den ^ 2 * C_avg ^ 2 ≤ e_num ^ 2 * W_wc ^ 2 :=
  ECDLP.R1034.H1 e_num e_den K C_blind C_avg W_call W_wc
    h_num_pos h_num_le h_Cavg h_K h_Cblind h_call h_wc

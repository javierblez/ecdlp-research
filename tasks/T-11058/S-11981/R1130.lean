import Mathlib.Tactic

namespace ECDLP
namespace R1130

/-! # R1130 Step 1: Xedni Calculus Point-Lifting & Rank Dimension Conservation (`ECDLP.R1130.H1`)

General prime-field setting (exact family parameters, evidence status:
verified algebraic cost implications over the Xedni calculus model):
* $E/\mathbb{F}_p : y^2 = x^3 + a x + b$ ($p > 3$,
  $4a^3 + 27b^2 \not\equiv 0 \pmod p$) and prime-order subgroup
  $\langle P\rangle$ of order $r$.
* Lifting $k$ points from $E(\mathbb{F}_p)$ to $\tilde{E}(\mathbb{Q})$ of
  Mordell-Weil rank $\rho$ requires the rank dimension condition
  `k >= rho + 1` for a non-trivial integer linear relation (Silverman's Xedni
  rank-dimension barrier).
* Sieve/lift work obeys `W_lift >= N_sieve * C_lift`, relation-finding work
  obeys `W_rel >= k ^ 2`, and total work obeys
  `W_tot >= W_lift + W_rel`.

These are proved algebraic bounds conditional on those cost/rank hypotheses;
the heuristic rank-biasing assumption is not claimed as a theorem.
-/

/-- `ECDLP.R1130.H1`: point-lifting and Mordell-Weil rank dimension
conservation. -/
theorem H1 (k rho N_sieve C_lift W_lift W_rel W_tot : Nat)
    (h_k : k >= rho + 1)
    (h_lift : W_lift >= N_sieve * C_lift)
    (h_rel : W_rel >= k ^ 2)
    (h_tot : W_tot >= W_lift + W_rel) :
    W_tot >= N_sieve * C_lift + (rho + 1) ^ 2 ∧
      W_tot ^ 2 >= (N_sieve * C_lift) ^ 2 + (rho + 1) ^ 4 := by
  -- Rank condition transfers to the squared relation-finding floor.
  have hk2 : k ^ 2 >= (rho + 1) ^ 2 :=
    Nat.pow_le_pow_left h_k 2
  have hB_rel : W_rel >= (rho + 1) ^ 2 := le_trans hk2 h_rel
  have hsum : W_lift + W_rel >= N_sieve * C_lift + (rho + 1) ^ 2 :=
    Nat.add_le_add h_lift hB_rel
  have h1 : W_tot >= N_sieve * C_lift + (rho + 1) ^ 2 :=
    le_trans hsum h_tot
  -- Square the lower bound and drop the nonnegative cross term.
  have hsq : W_tot ^ 2 >=
      (N_sieve * C_lift + (rho + 1) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left h1 2
  have hcross : (N_sieve * C_lift + (rho + 1) ^ 2) ^ 2 >=
      (N_sieve * C_lift) ^ 2 + (rho + 1) ^ 4 := by
    have hEq : (N_sieve * C_lift + (rho + 1) ^ 2) ^ 2 =
        (N_sieve * C_lift) ^ 2 + (rho + 1) ^ 4 +
          2 * (N_sieve * C_lift) * ((rho + 1) ^ 2) := by ring
    rw [hEq]
    exact Nat.le_add_right _ _
  exact ⟨h1, le_trans hcross hsq⟩

/-- `main` alias for `H1`. -/
theorem main (k rho N_sieve C_lift W_lift W_rel W_tot : Nat)
    (h_k : k >= rho + 1)
    (h_lift : W_lift >= N_sieve * C_lift)
    (h_rel : W_rel >= k ^ 2)
    (h_tot : W_tot >= W_lift + W_rel) :
    W_tot >= N_sieve * C_lift + (rho + 1) ^ 2 ∧
      W_tot ^ 2 >= (N_sieve * C_lift) ^ 2 + (rho + 1) ^ 4 :=
  H1 k rho N_sieve C_lift W_lift W_rel W_tot h_k h_lift h_rel h_tot

end R1130
end ECDLP

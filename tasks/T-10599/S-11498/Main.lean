import Mathlib

/-!
# R1112 Step 1: Xedni lifting & rank-conditioning conservation (`ECDLP.R1112.H1`)

This file gives a zero-`sorry`, zero-custom-axiom Lean 4 proof of the arithmetic
core of the Xedni lifting rank-conditioning step for a general prime-field
elliptic curve

    E / F_p : y^2 = x^3 + a x + b,   p > 3,   4a^3 + 27b^2 != 0 mod p,

with a base point `P` of prime order `r` and target `Q ∈ <P>`, together with a
global reduction modulo `p` to a curve `E~ / Q` (Silverman's Xedni calculus).
Let `ρ = rank(E~(Q))` be the Mordell–Weil rank of the global lift.  If `u`
points `R_1, ..., R_u ∈ <P>` are lifted and we perform `K` independent lifting
trials with per-trial lift cost `T_lift`, then the total Xedni work is
`W_xedni = K * T_lift`.  The algebraic rank-conditioning condition for a
nontrivial `Z`-linear relation among the lifted points is `u ≥ ρ + 1`; the
generic group model only sees the resulting number of points and is not used to
derive the inequality below.  The theorem is pure arithmetic conservation:
from `u ≥ ρ + 1`, `T_lift ≥ u`, and `W_xedni = K * T_lift` it follows that
the total work dominates `K(ρ+1)`, its square dominates `K^2(ρ+1)^2`, and
hence it dominates `K^2` (the rank-conditioning floor itself).  No
complexity assumption about the hardness of the discrete logarithm is used.

All variables are natural numbers.  The proof uses only the standard library
(`propext`, `Classical.choice`, `Quot.sound`) and no custom axioms.
-/

namespace ECDLP.R1112

/-- Xedni lifting rank-conditioning conservation.

For natural numbers `u, ρ, K, T_lift, W_xedni` with
`u ≥ ρ + 1`, `T_lift ≥ u`, and `W_xedni = K * T_lift`, the total work
satisfies the three rank-conditioning conservation inequalities. -/
theorem H1 (u ρ K T_lift W_xedni : ℕ)
    (h_u : u ≥ ρ + 1)
    (h_T : T_lift ≥ u)
    (h_W : W_xedni = K * T_lift) :
    W_xedni ≥ K * (ρ + 1) ∧
    W_xedni ^ 2 ≥ (K * (ρ + 1)) ^ 2 ∧
    W_xedni ^ 2 ≥ K ^ 2 := by
  -- Lifting cost per trial dominates the rank-conditioning bound.
  have h_T_u : T_lift ≥ ρ + 1 := le_trans h_u h_T
  -- Total work is at least K(ρ+1).
  have h_lin : W_xedni ≥ K * (ρ + 1) := by
    rw [h_W]
    exact Nat.mul_le_mul_left K h_T_u
  -- Squaring the linear conservation gives the squared rank-conditioning bound.
  have h_sq : W_xedni ^ 2 ≥ (K * (ρ + 1)) ^ 2 := by
    have hmul : W_xedni * W_xedni ≥ (K * (ρ + 1)) * (K * (ρ + 1)) :=
      Nat.mul_le_mul h_lin h_lin
    simpa [pow_two] using hmul
  -- The rank-conditioning floor itself is dominated because ρ + 1 ≥ 1.
  have h_rho_one : (1 : ℕ) ≤ ρ + 1 := by omega
  have h_K_le : K ≤ K * (ρ + 1) := by
    calc
      K = K * 1 := by ring
      _ ≤ K * (ρ + 1) := Nat.mul_le_mul_left K h_rho_one
  have h_K_sq : (K * (ρ + 1)) ^ 2 ≥ K ^ 2 := by
    have hmul : K * K ≤ (K * (ρ + 1)) * (K * (ρ + 1)) :=
      Nat.mul_le_mul h_K_le h_K_le
    simpa [pow_two] using hmul
  have h_floor : W_xedni ^ 2 ≥ K ^ 2 := le_trans h_K_sq h_sq
  exact ⟨h_lin, h_sq, h_floor⟩

/-- Linear form of the Xedni rank-conditioning conservation. -/
theorem H1_linear (u ρ K T_lift W_xedni : ℕ)
    (h_u : u ≥ ρ + 1)
    (h_T : T_lift ≥ u)
    (h_W : W_xedni = K * T_lift) :
    W_xedni ≥ K * (ρ + 1) := by
  exact (H1 u ρ K T_lift W_xedni h_u h_T h_W).1

/-- Squared form with the explicit rank-conditioning value. -/
theorem H1_sq (u ρ K T_lift W_xedni : ℕ)
    (h_u : u ≥ ρ + 1)
    (h_T : T_lift ≥ u)
    (h_W : W_xedni = K * T_lift) :
    W_xedni ^ 2 ≥ (K * (ρ + 1)) ^ 2 := by
  exact (H1 u ρ K T_lift W_xedni h_u h_T h_W).2.1

/-- The rank-conditioning floor `W_xedni^2 ≥ K^2` is the third conservation
statement. -/
theorem H1_floor (u ρ K T_lift W_xedni : ℕ)
    (h_u : u ≥ ρ + 1)
    (h_T : T_lift ≥ u)
    (h_W : W_xedni = K * T_lift) :
    W_xedni ^ 2 ≥ K ^ 2 := by
  exact (H1 u ρ K T_lift W_xedni h_u h_T h_W).2.2

end ECDLP.R1112
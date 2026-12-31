-- T-10701: ECDLP.R1116.H2 — General-Curve Automorphism-Order & Fruitless-Cycle Barrier
--
-- For a prime-field curve E/F_p : y^2 = x^3 + a x + b (p > 3, 4a^3 + 27b^2 ≠ 0) with
-- j(E) ∉ {0, 1728}, the geometric automorphism group is Aut(E) = {±1} of order m = 2
-- (the negation map (x, y) ↦ (x, -y)). This file machine-checks ECDLP.R1116.H2,
-- the exact ℕ conservation inequalities underlying the general-curve barrier:
--
--   (1) m * W^2 ≥ r - 1   for any order-m equivalence-class quotient,
--          given m * N ≥ r - 1 (m classes cover at least r - 1 nonzero scalars) and
--          W^2 ≥ N (per-class work square lower bound).
--   (2) 2 * W^2 ≥ r - 1   for negation-map quotients (general curves, m = 2).
--   (3) 2 * W_tot^2 ≥ (r - 1) + 2 * c_fc^2   when W_tot ≥ W + c_fc
--          (fruitless-cycle escape overhead adds in quadrature).
--   (4) Special-family separation: j = 1728 (m = 4) gives 4 * W^2 ≥ r - 1,
--          j = 0 (m = 6, T-0104 CM family) gives 6 * W^2 ≥ r - 1.
--
-- All statements are proved as exact ℕ arithmetic (monotone multiplication and
-- square monotonicity): proved algebraic/combinatorial conservation, not the
-- heuristic Pollard-rho cycle-length model, which is outside the proved content.
-- Zero `sorry`, no custom axioms, standard Mathlib only.

import Mathlib
import Mathlib.Tactic

namespace ECDLP.R1116

/-- General quotient work conservation (proved algebraic/combinatorial barrier):
  if an order-m quotient has N classes with m * N ≥ r - 1 and per-class work
  satisfies W^2 ≥ N, then m * W^2 ≥ r - 1. -/
theorem h2_core {m N W r : ℕ} (hmN : m * N ≥ r - 1) (hW : W ^ 2 ≥ N) :
    m * W ^ 2 ≥ r - 1 := by
  have h₁ : m * N ≤ m * W ^ 2 := by nlinarith
  linarith

/-- Negation-map quotient (general curves j ∉ {0, 1728}, m = 2):
  2 * N ≥ r - 1 and W^2 ≥ N imply 2 * W^2 ≥ r - 1. -/
theorem h2_negation {N W r : ℕ} (h : 2 * N ≥ r - 1) (hW : W ^ 2 ≥ N) :
    2 * W ^ 2 ≥ r - 1 := by
  exact h2_core h hW

/-- Explicit general-curve case: j ∉ {0, 1728} ⇒ m = 2, so
  2 * N ≥ r - 1 and W^2 ≥ N imply 2 * W^2 ≥ r - 1. -/
theorem h2_general_curve {N W r : ℕ} (h : 2 * N ≥ r - 1) (hW : W ^ 2 ≥ N) :
    2 * W ^ 2 ≥ r - 1 := by
  exact h2_negation h hW

/-- Fruitless-cycle escape overhead: W_tot ≥ W + c_fc together with
  2 * W^2 ≥ r - 1 enforces 2 * W_tot^2 ≥ (r - 1) + 2 * c_fc^2. -/
theorem h2_fruitless_cycle {W cFc WTot r : ℕ}
  (hTot : WTot ≥ W + cFc) (hW : 2 * W ^ 2 ≥ r - 1) :
    2 * WTot ^ 2 ≥ (r - 1) + 2 * cFc ^ 2 := by
  have h₁ : (W + cFc) ^ 2 ≤ WTot ^ 2 := by nlinarith
  have h₂ : 2 * WTot ^ 2 ≥ 2 * (W + cFc) ^ 2 := by nlinarith
  have h₃ : 2 * (W + cFc) ^ 2 ≥ 2 * W ^ 2 + 2 * cFc ^ 2 := by nlinarith
  have h₄ : 2 * WTot ^ 2 ≥ 2 * W ^ 2 + 2 * cFc ^ 2 := by linarith
  linarith

/-- Special-family separation: j = 1728 curves (m = 4) give a stronger floor
  4 * W^2 ≥ r - 1 under 4 * N ≥ r - 1 and W^2 ≥ N. -/
theorem h2_j1728 {N W r : ℕ} (h : 4 * N ≥ r - 1) (hW : W ^ 2 ≥ N) :
    4 * W ^ 2 ≥ r - 1 := by
  exact h2_core h hW

/-- Special-family separation: j = 0 CM curves (m = 6, T-0104) give
  6 * W^2 ≥ r - 1 under 6 * N ≥ r - 1 and W^2 ≥ N. -/
theorem h2_j0 {N W r : ℕ} (h : 6 * N ≥ r - 1) (hW : W ^ 2 ≥ N) :
    6 * W ^ 2 ≥ r - 1 := by
  exact h2_core h hW

/-- ECDLP.R1116.H2 (main): for a negation-map quotient search on a general curve
  (m = 2) with 2 * N ≥ r - 1 and W^2 ≥ N, both conservation floors hold:
  2 * W^2 ≥ r - 1 and, under W_tot ≥ W + c_fc,
  2 * W_tot^2 ≥ (r - 1) + 2 * c_fc^2. -/
theorem main {N W WTot cFc r : ℕ}
  (hNeg : 2 * N ≥ r - 1) (hW : W ^ 2 ≥ N) (hTot : WTot ≥ W + cFc) :
    2 * W ^ 2 ≥ r - 1 ∧ 2 * WTot ^ 2 ≥ (r - 1) + 2 * cFc ^ 2 := by
  refine' ⟨h2_negation hNeg hW, _⟩
  exact h2_fruitless_cycle hTot (by linarith)

/-- Root alias for ECDLP.R1116.H2. -/
theorem ECDLP_R1116_H2 {N W WTot cFc r : ℕ}
  (hNeg : 2 * N ≥ r - 1) (hW : W ^ 2 ≥ N) (hTot : WTot ≥ W + cFc) :
    2 * W ^ 2 ≥ r - 1 ∧ 2 * WTot ^ 2 ≥ (r - 1) + 2 * cFc ^ 2 := by
  exact main hNeg hW hTot

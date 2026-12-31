import Mathlib

/-!
# R1019 Step 2: `G_6`-quotient non-uniform advice / preprocessing conservation
`ECDLP.R1019.H2`

This file formalizes the arithmetic core of the Corrigan-Gibbs--Kogan
non-uniform discrete-log lower bound on the `G_6`-quotient of a prime-order
`j = 0` CM curve `E_b / F_p : y^2 = x^3 + b`.  The hypotheses are the
non-uniform advice/online-budget bound

    6 * (S + 1) * T^2 ≥ r - 1

with advice size `S`, online budget `T`, and total work `W_tot ≥ S + T`.
The file proves:

* the exact cubic AM-GM bound `4 * (S + T)^3 ≥ 27 * S * T^2`;
* the total-work floors `16 * W_tot^3 ≥ 9 * (r - 1)` and
  `2 * W_tot^3 ≥ r - 1` for `S ≥ 1`;
* the bounded-advice floor `6 * (B_adv + 1) * T^2 ≥ r - 1`;
* the zero-advice recovery `6 * T^2 ≥ r - 1` at `S = 0`.

All statements are over `ℤ` so that the inequalities are exact integer
statements without truncated natural subtraction.  The work variables are
nonnegative in every application, and the hypotheses encode that explicitly.
The proof uses only `nlinarith`, `gcongr`, `ring`, `positivity`, and
`linarith`; it has no `sorry` and no custom axioms.
-/

namespace ECDLP
namespace R1019

/-- AM-GM for three nonnegative integers:
`27 * x * y * z ≤ (x + y + z)^3`. -/
theorem amgm3 (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * x * y * z ≤ (x + y + z)^3 := by
  nlinarith [sq_nonneg (x - y : ℤ), sq_nonneg (y - z : ℤ), sq_nonneg (z - x : ℤ)]

/-- Exact cubic AM-GM specialization:
`4 * (S + T)^3 ≥ 27 * S * T^2` for `S ≥ 1` and `T ≥ 0`. -/
theorem cubic_amgm (S T : ℤ) (hS : 1 ≤ S) (hT : 0 ≤ T) :
    27 * S * T^2 ≤ 4 * (S + T)^3 := by
  have h : 4 * (S + T)^3 - 27 * S * T^2 = (2 * S - T)^2 * (S + 4 * T) := by
    ring
  have h1 : 0 ≤ (2 * S - T)^2 := sq_nonneg _
  have h2 : 0 ≤ S + 4 * T := by linarith
  have h3 : 0 ≤ 4 * (S + T)^3 - 27 * S * T^2 := by
    rw [h]
    positivity
  linarith

/-- Intermediate step of the total-work bound:
`54 * (S + 1) * T^2 ≤ 16 * (S + T)^3` for `S ≥ 1` and `T ≥ 0`. -/
lemma step2 (S T : ℤ) (hS : 1 ≤ S) (hT : 0 ≤ T) :
    54 * (S + 1) * T^2 ≤ 16 * (S + T)^3 := by
  have h1 : 27 * (S + 1) * T * T ≤ (S + 1 + T + T)^3 := by
    apply amgm3
    · linarith
    · exact hT
    · exact hT
  have h2 : S + 1 + T + T ≤ 2 * (S + T) := by linarith
  have h3 : (S + 1 + T + T)^3 ≤ (2 * (S + T))^3 := by
    gcongr
  have hT2 : T * T = T^2 := by ring
  nlinarith

/-- Main H2 theorem.  Under the non-uniform advice/online bound and
`W_tot ≥ S + T`, the cubic AM-GM bound and both total-work floors follow. -/
theorem H2 (S T W r : ℤ)
    (hS : 1 ≤ S) (hT : 0 ≤ T) (hW : S + T ≤ W)
    (hbase : r - 1 ≤ 6 * (S + 1) * T^2) :
    27 * S * T^2 ≤ 4 * (S + T)^3 ∧
    9 * (r - 1) ≤ 16 * W^3 ∧
    r - 1 ≤ 2 * W^3 := by
  have h1 := cubic_amgm S T hS hT
  have h2 := step2 S T hS hT
  have hbase9 : 9 * (r - 1) ≤ 54 * (S + 1) * T^2 := by nlinarith
  have hcube : (S + T)^3 ≤ W^3 := by
    have hnonneg : 0 ≤ S + T := by linarith
    have hWnonneg : 0 ≤ W := by linarith
    gcongr
  have h16 : 9 * (r - 1) ≤ 16 * W^3 := by nlinarith
  have h2 : r - 1 ≤ 2 * W^3 := by nlinarith
  exact ⟨h1, h16, h2⟩

/-- The `16 * W_tot^3 ≥ 9 * (r - 1)` total-work floor. -/
theorem total_work_floor_16 (S T W r : ℤ)
    (hS : 1 ≤ S) (hT : 0 ≤ T) (hW : S + T ≤ W)
    (hbase : r - 1 ≤ 6 * (S + 1) * T^2) :
    9 * (r - 1) ≤ 16 * W^3 :=
  (H2 S T W r hS hT hW hbase).2.1

/-- The `2 * W_tot^3 ≥ r - 1` total-work floor. -/
theorem total_work_floor_2 (S T W r : ℤ)
    (hS : 1 ≤ S) (hT : 0 ≤ T) (hW : S + T ≤ W)
    (hbase : r - 1 ≤ 6 * (S + 1) * T^2) :
    r - 1 ≤ 2 * W^3 :=
  (H2 S T W r hS hT hW hbase).2.2

/-- Bounded-advice specialization:
`6 * (B_adv + 1) * T^2 ≥ r - 1`. -/
theorem bounded_advice_floor (B_adv T r : ℤ)
    (hbase : r - 1 ≤ 6 * (B_adv + 1) * T^2) :
    r - 1 ≤ 6 * (B_adv + 1) * T^2 :=
  hbase

/-- Zero-advice recovery at `S = 0`:
`6 * T^2 ≥ r - 1`. -/
theorem zero_advice_floor (T r : ℤ)
    (hbase : r - 1 ≤ 6 * (0 + 1) * T^2) :
    r - 1 ≤ 6 * T^2 := by
  simpa using hbase

/-- Bundled main result `ECDLP.R1019.h2_proved`. -/
theorem h2_proved (S T W r : ℤ)
    (hS : 1 ≤ S) (hT : 0 ≤ T) (hW : S + T ≤ W)
    (hbase : r - 1 ≤ 6 * (S + 1) * T^2) :
    (27 * S * T^2 ≤ 4 * (S + T)^3) ∧
    (9 * (r - 1) ≤ 16 * W^3) ∧
    (r - 1 ≤ 2 * W^3) :=
  H2 S T W r hS hT hW hbase

end R1019
end ECDLP

/-- Root-level compatibility alias for `ECDLP.R1019.H2`. -/
theorem ECDLP_R1019_H2 (S T W r : ℤ)
    (hS : 1 ≤ S) (hT : 0 ≤ T) (hW : S + T ≤ W)
    (hbase : r - 1 ≤ 6 * (S + 1) * T^2) :
    27 * S * T^2 ≤ 4 * (S + T)^3 ∧
    9 * (r - 1) ≤ 16 * W^3 ∧
    r - 1 ≤ 2 * W^3 :=
  ECDLP.R1019.H2 S T W r hS hT hW hbase

/-- Root-level compatibility alias for `ECDLP.R1019.h2_proved`. -/
theorem ECDLP_R1019_h2_proved (S T W r : ℤ)
    (hS : 1 ≤ S) (hT : 0 ≤ T) (hW : S + T ≤ W)
    (hbase : r - 1 ≤ 6 * (S + 1) * T^2) :
    (27 * S * T^2 ≤ 4 * (S + T)^3) ∧
    (9 * (r - 1) ≤ 16 * W^3) ∧
    (r - 1 ≤ 2 * W^3) :=
  ECDLP.R1019.h2_proved S T W r hS hT hW hbase

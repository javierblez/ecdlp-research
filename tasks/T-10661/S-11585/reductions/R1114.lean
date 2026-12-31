-- T-10661: Lange-Winterhof interpolation degree lower bound (ECDLP.R1114.H1)
--
-- Scope: general prime-field elliptic curves E/F_p : y^2 = x^3 + a*x + b
-- with p > 3 and 4*a^3 + 27*b^2 != 0 (mod p), and a prime-order subgroup
-- <P> of order r.
--
-- This file formalizes the *arithmetic conservation deduction* of H1:
-- if M distinct x-coordinates satisfy the degree-4 doubling-map root bound
--     M <= 4*d
-- and the 1/c-fraction subgroup coverage bound
--     r - 1 <= 2*c*M
-- then any interpolating polynomial of degree d satisfies
--     r - 1 <= 8*c*d
-- and any dense evaluator with work W_dense >= d satisfies
--     r - 1 <= 8*c*W_dense.
--
-- The two geometric hypotheses (the doubling-shift root-counting bound and
-- the subgroup coverage bound) are algebraic-geometry model assumptions and
-- are NOT proved here; only their arithmetic consequence is proved in Lean 4.

import Mathlib.Tactic

namespace ECDLP.R1114

/-- Core arithmetic deduction: from `M <= 4*d` and `r - 1 <= 2*c*M` we obtain
`r - 1 <= 8*c*d` by monotone multiplication in `Nat`. -/
theorem H1_core (c d M r : Nat)
    (hdeg : M <= 4 * d)
    (hcov : r - 1 <= 2 * c * M) :
    r - 1 <= 8 * c * d := by
  calc
    r - 1 <= 2 * c * M := hcov
    _ <= 2 * c * (4 * d) := Nat.mul_le_mul_left (2 * c) hdeg
    _ = 8 * c * d := by ring

/-- Dense polynomial evaluation / interpolation lower bound:
a degree-`d` interpolant together with dense evaluation work `W >= d`
satisfies `8*c*d >= r - 1` and `8*c*W >= r - 1`.

The hypothesis `hdeg` encodes the algebraic-geometry degree-4 doubling-map
root-counting bound; `hcov` encodes 1/c-fraction subgroup coverage. -/
theorem H1 (c d M r W : Nat)
    (hdeg : M <= 4 * d)
    (hcov : r - 1 <= 2 * c * M)
    (hW : d <= W) :
    (r - 1 <= 8 * c * d) ∧ (r - 1 <= 8 * c * W) := by
  have hd : r - 1 <= 8 * c * d := H1_core c d M r hdeg hcov
  have hle : 8 * c * d <= 8 * c * W := Nat.mul_le_mul_left (8 * c) hW
  exact ⟨hd, Nat.le_trans hd hle⟩

/-- Dense-work-only corollary: any dense evaluation algorithm with work
`W >= d` satisfies `8*c*W >= r - 1`. -/
theorem H1_dense (c d M r W : Nat)
    (hdeg : M <= 4 * d)
    (hcov : r - 1 <= 2 * c * M)
    (hW : d <= W) :
    r - 1 <= 8 * c * W :=
  (H1 c d M r W hdeg hcov hW).2

/-- Universal closure of the H1 arithmetic deduction over all parameters. -/
theorem prove_H1 :
    ∀ (c d M r W : Nat),
      M <= 4 * d → r - 1 <= 2 * c * M → d <= W →
      (r - 1 <= 8 * c * d) ∧ (r - 1 <= 8 * c * W) := by
  intro c d M r W hdeg hcov hW
  exact H1 c d M r W hdeg hcov hW

/-- Vacuity at `c = 0`: full subgroup coverage `2*0*M >= r - 1` forces
`r <= 1`, so the arithmetic bound holds trivially. -/
theorem H1_zero (d M r W : Nat)
    (hdeg : M <= 4 * d)
    (hcov : r - 1 <= 2 * 0 * M)
    (hW : d <= W) :
    (r - 1 <= 8 * 0 * d) ∧ (r - 1 <= 8 * 0 * W) := by
  have hz : r - 1 = 0 := by
    have h0 : r - 1 <= 0 := by simpa using hcov
    exact Nat.le_antisymm h0 (Nat.zero_le _)
  constructor <;> simp [hz]

/-- Main theorem package for H1 (degree lower bound and dense-work bound). -/
theorem main :
    ∀ (c d M r W : Nat),
      M <= 4 * d → r - 1 <= 2 * c * M → d <= W →
      (r - 1 <= 8 * c * d) ∧ (r - 1 <= 8 * c * W) :=
  prove_H1

end ECDLP.R1114

/-- Root-level alias mirroring the task's `ECDLP_R1114_H1` naming convention. -/
theorem ECDLP_R1114_H1 :
    ∀ (c d M r W : Nat),
      M <= 4 * d → r - 1 <= 2 * c * M → d <= W →
      (r - 1 <= 8 * c * d) ∧ (r - 1 <= 8 * c * W) :=
  ECDLP.R1114.H1

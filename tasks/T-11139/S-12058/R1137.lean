import Mathlib

/-!
# R1137 Step 3: AGM-to-GGM constant-success collapse

This file proves `ECDLP.R1137.H3` in the Algebraic Group Model (AGM).
At constant success probability (equivalently `c = 2`), if the
representation-extraction-inclusive algebraic work satisfies
`4 * W_alg^2 >= C_grp^2 * r` and the group-operation cost satisfies
`C_grp >= 1`, then the group-order floor `4 * W_alg^2 >= r` holds.

The file is standalone, uses only standard Lean 4 / Mathlib axioms, and
contains no `sorry`, custom axioms, macros, or commands.
-/

namespace ECDLP.R1137

/-- AGM-to-GGM constant-success collapse.

At constant success probability `c = 2`, if `C_grp >= 1` and the
algebraic work satisfies `2 * 2 * W_alg^2 >= C_grp^2 * r`, then the
group-order floor `4 * W_alg^2 >= r` holds. -/
theorem H3 (C_grp W_alg r : ℕ)
    (hC : 1 ≤ C_grp)
    (h : 2 * 2 * W_alg ^ 2 ≥ C_grp ^ 2 * r) :
    4 * W_alg ^ 2 ≥ r := by
  have h' : (2 * 2 * W_alg ^ 2 : ℤ) ≥ (C_grp ^ 2 * r : ℤ) := by
    exact_mod_cast h
  have hC2 : (1 : ℤ) ≤ (C_grp : ℤ) ^ 2 := by
    nlinarith [sq_nonneg (C_grp : ℤ)]
  have hCr : (r : ℤ) ≤ (C_grp : ℤ) ^ 2 * (r : ℤ) := by
    have hr : (0 : ℤ) ≤ (r : ℤ) := by positivity
    nlinarith
  have hstep : (2 * 2 * W_alg ^ 2 : ℤ) ≥ (r : ℤ) := le_trans hCr h'
  have hEq : (2 * 2 * W_alg ^ 2 : ℤ) = (4 * W_alg ^ 2 : ℤ) := by norm_num
  have hfinal : (4 * W_alg ^ 2 : ℤ) ≥ (r : ℤ) := by
    simpa [hEq] using hstep
  exact_mod_cast hfinal

/-- Stronger AGM representation-extraction bookkeeping at `c = 2`.

The two-term bound
`4 * W_alg^2 >= C_grp^2 * r + 4 * (m * C_rep)^2`
also collapses to the group-order floor.  This is the `c = 2`
specialization of `ECDLP.R1137.H2` with `m >= 1` represented outputs and
`C_rep >= 2`. -/
theorem H3_full (C_grp m C_rep W_alg r : ℕ)
    (hC : 1 ≤ C_grp) (hm : 1 ≤ m) (hCrep : 2 ≤ C_rep)
    (h : 2 * 2 * W_alg ^ 2 ≥ C_grp ^ 2 * r + 2 * (2 * (m * C_rep) ^ 2)) :
    4 * W_alg ^ 2 ≥ r := by
  have h' : (2 * 2 * W_alg ^ 2 : ℤ) ≥
      (C_grp ^ 2 * r + 2 * (2 * (m * C_rep) ^ 2) : ℤ) := by
    exact_mod_cast h
  have hC2 : (1 : ℤ) ≤ (C_grp : ℤ) ^ 2 := by
    nlinarith [sq_nonneg (C_grp : ℤ)]
  have hCr : (r : ℤ) ≤ (C_grp : ℤ) ^ 2 * (r : ℤ) := by
    have hr : (0 : ℤ) ≤ (r : ℤ) := by positivity
    nlinarith
  have hnonneg : (0 : ℤ) ≤ 2 * (2 * (m * C_rep) ^ 2 : ℤ) := by positivity
  have hstep : (2 * 2 * W_alg ^ 2 : ℤ) ≥ (r : ℤ) := by
    nlinarith
  have hEq : (2 * 2 * W_alg ^ 2 : ℤ) = (4 * W_alg ^ 2 : ℤ) := by norm_num
  have hfinal : (4 * W_alg ^ 2 : ℤ) ≥ (r : ℤ) := by
    simpa [hEq] using hstep
  exact_mod_cast hfinal

/-- Convenience wrapper for the constant-success collapse. -/
theorem main (C_grp W_alg r : ℕ)
    (hC : 1 ≤ C_grp)
    (h : 2 * 2 * W_alg ^ 2 ≥ C_grp ^ 2 * r) :
    4 * W_alg ^ 2 ≥ r :=
  H3 C_grp W_alg r hC h

/-- Root alias matching the wave naming convention. -/
theorem R1137_H3 (C_grp W_alg r : ℕ)
    (hC : 1 ≤ C_grp)
    (h : 2 * 2 * W_alg ^ 2 ≥ C_grp ^ 2 * r) :
    4 * W_alg ^ 2 ≥ r :=
  H3 C_grp W_alg r hC h

end ECDLP.R1137

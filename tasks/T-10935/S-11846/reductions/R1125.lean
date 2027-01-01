import Mathlib
import Mathlib.Tactic.Ring

/-!
# ECDLP.R1125.H2 — Semaev degree-doubling cost conservation

For a general prime-field elliptic curve
`E/F_p : y^2 = x^3 + a*x + b` (`p > 3`, `4*a^3 + 27*b^2 != 0 mod p`) with a
prime-order subgroup `<P>` of order `r`, Semaev's `(m+1)`-th summation
polynomial `f_{m+1}(x_1, ..., x_m, x(R))` has per-variable degree `2^(m-1)`
for `m >= 2`. Over a prime field (`n = 1`) no subfield Weil restriction is
available, so the algebraic system-solving cost is bounded below by this
per-variable degree.

This module formalizes the arithmetic conservation core of Step 2 of reduction
wave R1125:

* `2 <= m`, `1 <= F` (factor-base size),
* `2^(m-1) <= C_sol` (algebraic system-solving cost),
* `F <= W_rel` (relation-collection work),
* `C_sol * W_rel <= W_alg` (algebraic-stage work),
* `F^2 <= W_LA` (linear-algebra work),
* `W_alg + W_LA <= W_tot` (total work).

It proves the combined algebraic-plus-linear-algebra floor
`2^(m-1) * F + F^2 <= W_tot`, and the conditional high-degree collapse
`r <= (2^(m-1))^2 -> r <= W_tot^2`.

All proofs are pure natural-number arithmetic with no `sorry` and no custom
axioms.
-/

namespace ECDLP.R1125

/-- Algebraic stage: the degree-doubling lower bound `2^(m-1) <= C_sol`,
together with `F <= W_rel` and `C_sol * W_rel <= W_alg`, yields
`2^(m-1) * F <= W_alg`. -/
theorem H2_alg_floor
    (m F C_sol W_rel W_alg : ℕ)
    (hCsol : 2 ^ (m - 1) ≤ C_sol)
    (hWrel : F ≤ W_rel)
    (hAlg : C_sol * W_rel ≤ W_alg) :
    2 ^ (m - 1) * F ≤ W_alg := by
  have hprod : 2 ^ (m - 1) * F ≤ C_sol * W_rel :=
    Nat.mul_le_mul hCsol hWrel
  exact le_trans hprod hAlg

/-- Combined algebraic-plus-linear-algebra floor:
`2^(m-1) * F + F^2 <= W_tot`. -/
theorem H2_combined_floor
    (m F C_sol W_rel W_alg W_LA W_tot : ℕ)
    (hCsol : 2 ^ (m - 1) ≤ C_sol)
    (hWrel : F ≤ W_rel)
    (hAlg : C_sol * W_rel ≤ W_alg)
    (hLA : F ^ 2 ≤ W_LA)
    (hTot : W_alg + W_LA ≤ W_tot) :
    2 ^ (m - 1) * F + F ^ 2 ≤ W_tot := by
  have hstep1 : 2 ^ (m - 1) * F ≤ W_alg :=
    H2_alg_floor m F C_sol W_rel W_alg hCsol hWrel hAlg
  have hstep2 : 2 ^ (m - 1) * F + F ^ 2 ≤ W_alg + W_LA :=
    Nat.add_le_add hstep1 hLA
  exact le_trans hstep2 hTot

/-- Conditional high-degree collapse: from the combined floor and `1 <= F`,
the degree-doubling scale `2^(m-1)` is at most `W_tot`, so
`r <= (2^(m-1))^2` forces `r <= W_tot^2`. -/
theorem H2_collapse
    (r m F C_sol W_rel W_alg W_LA W_tot : ℕ)
    (hF : 1 ≤ F)
    (hCsol : 2 ^ (m - 1) ≤ C_sol)
    (hWrel : F ≤ W_rel)
    (hAlg : C_sol * W_rel ≤ W_alg)
    (hLA : F ^ 2 ≤ W_LA)
    (hTot : W_alg + W_LA ≤ W_tot)
    (hr : r ≤ (2 ^ (m - 1)) ^ 2) :
    r ≤ W_tot ^ 2 := by
  have hmain : 2 ^ (m - 1) * F + F ^ 2 ≤ W_tot :=
    H2_combined_floor m F C_sol W_rel W_alg W_LA W_tot
      hCsol hWrel hAlg hLA hTot
  have hprod_le : 2 ^ (m - 1) * F ≤ W_tot := by
    calc
      2 ^ (m - 1) * F ≤ 2 ^ (m - 1) * F + F ^ 2 :=
        Nat.le_add_right _ _
      _ ≤ W_tot := hmain
  have hdeg_le : 2 ^ (m - 1) ≤ W_tot := by
    have hpos : 0 < F := Nat.lt_of_lt_of_le Nat.zero_lt_one hF
    have hmul : 2 ^ (m - 1) * 1 ≤ 2 ^ (m - 1) * F :=
      Nat.mul_le_mul_left _ hF
    rw [Nat.mul_one] at hmul
    exact le_trans hmul hprod_le
  have hsq : (2 ^ (m - 1)) ^ 2 ≤ W_tot ^ 2 :=
    Nat.pow_le_pow_left hdeg_le 2
  exact le_trans hr hsq

/-- Theorem `ECDLP.R1125.H2`: combined floor and conditional collapse. -/
theorem H2
    (r m F C_sol W_rel W_alg W_LA W_tot : ℕ)
    (hm : 2 ≤ m)
    (hF : 1 ≤ F)
    (hCsol : 2 ^ (m - 1) ≤ C_sol)
    (hWrel : F ≤ W_rel)
    (hAlg : C_sol * W_rel ≤ W_alg)
    (hLA : F ^ 2 ≤ W_LA)
    (hTot : W_alg + W_LA ≤ W_tot) :
    2 ^ (m - 1) * F + F ^ 2 ≤ W_tot ∧
      (r ≤ (2 ^ (m - 1)) ^ 2 → r ≤ W_tot ^ 2) := by
  have hfloor : 2 ^ (m - 1) * F + F ^ 2 ≤ W_tot :=
    H2_combined_floor m F C_sol W_rel W_alg W_LA W_tot
      hCsol hWrel hAlg hLA hTot
  refine ⟨hfloor, ?_⟩
  intro hr
  exact H2_collapse r m F C_sol W_rel W_alg W_LA W_tot
    hF hCsol hWrel hAlg hLA hTot hr

/-- Main theorem of reduction wave R1125, Step 2. -/
theorem main
    (r m F C_sol W_rel W_alg W_LA W_tot : ℕ)
    (hm : 2 ≤ m)
    (hF : 1 ≤ F)
    (hCsol : 2 ^ (m - 1) ≤ C_sol)
    (hWrel : F ≤ W_rel)
    (hAlg : C_sol * W_rel ≤ W_alg)
    (hLA : F ^ 2 ≤ W_LA)
    (hTot : W_alg + W_LA ≤ W_tot) :
    2 ^ (m - 1) * F + F ^ 2 ≤ W_tot ∧
      (r ≤ (2 ^ (m - 1)) ^ 2 → r ≤ W_tot ^ 2) :=
  H2 r m F C_sol W_rel W_alg W_LA W_tot
    hm hF hCsol hWrel hAlg hLA hTot

end ECDLP.R1125

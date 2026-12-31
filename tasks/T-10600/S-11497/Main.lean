import Mathlib

/-!
# ECDLP.R1112.H2: Canonical-height and LLL relation-search conservation

This file proves `ECDLP.R1112.H2` with zero `sorry` and only standard axioms.

For every natural number of trials `K`, lifted-point dimension `u`, height
precision `Hmax`, lifting cost `Tlift`, relation-search cost `Trel`, and total
work `Wtot` satisfying `Tlift >= u`, `Trel >= u * Hmax`, and
`Wtot = K * (Tlift + Trel)`, we establish

* `Wtot >= K * u * (1 + Hmax)`, and
* `Wtot ^ 2 >= K ^ 2 * u ^ 2 * Hmax ^ 2`.

The additive decomposition `Tlift + Trel >= u + u * Hmax = u * (1 + Hmax)`
captures the per-trial lift-plus-relation floor; multiplying by the `K` trials
gives the linear bound, and squaring plus `Hmax <= 1 + Hmax` gives the
quadratic bound.  No elliptic-curve rank bound is assumed here: the constants
`Tlift >= u` and `Trel >= u * Hmax` are the abstract conserved costs of the
lifting and canonical-height/LLL relation-search steps.
-/

namespace ECDLP.R1112

/-- `ECDLP.R1112.H2`: canonical-height and LLL relation-search work
conservation across `K` lifting trials. -/
theorem H2 (K u Hmax Tlift Trel Wtot : ℕ)
    (hLift : Tlift ≥ u)
    (hRel : Trel ≥ u * Hmax)
    (hW : Wtot = K * (Tlift + Trel)) :
    Wtot ≥ K * u * (1 + Hmax) ∧
      Wtot ^ 2 ≥ K ^ 2 * u ^ 2 * Hmax ^ 2 := by
  -- Per-trial lift plus relation-search floor.
  have hsum : u + u * Hmax ≤ Tlift + Trel := Nat.add_le_add hLift hRel
  have hlin : K * u * (1 + Hmax) ≤ Wtot := by
    calc
      K * u * (1 + Hmax) = K * (u + u * Hmax) := by ring
      _ ≤ K * (Tlift + Trel) := Nat.mul_le_mul_left K hsum
      _ = Wtot := by rw [hW]
  constructor
  · exact hlin
  · -- Square the linear bound and compare `1 + Hmax` with `Hmax`.
    have hH : Hmax ≤ 1 + Hmax := Nat.le_add_left Hmax 1
    have hsq : (K * u * (1 + Hmax)) * (K * u * (1 + Hmax)) ≤ Wtot * Wtot :=
      Nat.mul_le_mul hlin hlin
    have hbase : K * u * Hmax ≤ K * u * (1 + Hmax) :=
      Nat.mul_le_mul_left (K * u) hH
    have hprod : (K * u * Hmax) * (K * u * Hmax) ≤
        (K * u * (1 + Hmax)) * (K * u * (1 + Hmax)) :=
      Nat.mul_le_mul hbase hbase
    have htarget : K ^ 2 * u ^ 2 * Hmax ^ 2 =
        (K * u * Hmax) * (K * u * Hmax) := by ring
    rw [htarget, pow_two Wtot]
    exact le_trans hprod hsq

/-- Alias matching the reduction branch main label. -/
theorem main (K u Hmax Tlift Trel Wtot : ℕ)
    (hLift : Tlift ≥ u)
    (hRel : Trel ≥ u * Hmax)
    (hW : Wtot = K * (Tlift + Trel)) :
    Wtot ≥ K * u * (1 + Hmax) ∧
      Wtot ^ 2 ≥ K ^ 2 * u ^ 2 * Hmax ^ 2 :=
  H2 K u Hmax Tlift Trel Wtot hLift hRel hW

end ECDLP.R1112

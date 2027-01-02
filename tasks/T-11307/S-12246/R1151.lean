import Mathlib.Tactic

/-!
# R1151 Step 3: Bounded-Query CDH Collapse (`ECDLP.R1151.H3`)

For the Maurer auxiliary-curve CDH-to-ECDLP model on prime-order subgroups
of general prime-field curves, `H3` collapses the auxiliary-overhead bound
when the number of CDH queries is bounded by `Q_cdh ≤ Q0`:

if `r ≤ 4 c (Q_cdh W_cdh)^2`, then

* `r ≤ 4 c Q0^2 W_cdh^2`;
* `Q0 = 1 → r ≤ 4 c W_cdh^2`;
* `c = 1 → r ≤ 4 Q0^2 W_cdh^2`;
* `Q0 = 1 ∧ c = 1 → r ≤ 4 W_cdh^2`.

This is pure algebraic/monotone accounting from the supplied bound; no
unconditional ECDLP lower-bound or security claim is made.

Evidence status: **proved** algebraic collapse (Lean 4, zero `sorry`,
standard axioms only).
-/

namespace ECDLP
namespace R1151

/-- `ECDLP.R1151.H3`: bounded-query CDH collapse for the Maurer model. -/
theorem H3 (r c Q_cdh Q0 W_cdh : Nat)
    (hQ : Q_cdh ≤ Q0)
    (hFloor : r ≤ 4 * c * (Q_cdh * W_cdh) ^ 2) :
    r ≤ 4 * c * Q0 ^ 2 * W_cdh ^ 2 ∧
      (Q0 = 1 → r ≤ 4 * c * W_cdh ^ 2) ∧
      (c = 1 → r ≤ 4 * Q0 ^ 2 * W_cdh ^ 2) ∧
      (Q0 = 1 ∧ c = 1 → r ≤ 4 * W_cdh ^ 2) := by
  have hProd : Q_cdh * W_cdh ≤ Q0 * W_cdh :=
    Nat.mul_le_mul_right W_cdh hQ
  have hSq : (Q_cdh * W_cdh) ^ 2 ≤ (Q0 * W_cdh) ^ 2 :=
    Nat.pow_le_pow_left hProd 2
  have hScaled : 4 * c * (Q_cdh * W_cdh) ^ 2 ≤
      4 * c * (Q0 * W_cdh) ^ 2 :=
    Nat.mul_le_mul_left (4 * c) hSq
  have hScaledR : 4 * c * (Q_cdh * W_cdh) ^ 2 ≤
      4 * c * Q0 ^ 2 * W_cdh ^ 2 := by
    have hEq : 4 * c * (Q0 * W_cdh) ^ 2 = 4 * c * Q0 ^ 2 * W_cdh ^ 2 := by
      ring
    rwa [hEq] at hScaled
  have hGeneral : r ≤ 4 * c * Q0 ^ 2 * W_cdh ^ 2 :=
    le_trans hFloor hScaledR
  have hOne : Q0 = 1 → r ≤ 4 * c * W_cdh ^ 2 := by
    intro hQ0
    rw [hQ0] at hGeneral
    simpa using hGeneral
  have hCone : c = 1 → r ≤ 4 * Q0 ^ 2 * W_cdh ^ 2 := by
    intro hc
    rw [hc] at hGeneral
    simpa using hGeneral
  have hBoth : Q0 = 1 ∧ c = 1 → r ≤ 4 * W_cdh ^ 2 := by
    intro h
    rcases h with ⟨hQ0, hc⟩
    rw [hQ0, hc] at hGeneral
    simpa using hGeneral
  exact ⟨hGeneral, hOne, hCone, hBoth⟩

/-- Alias `main` for `ECDLP.R1151.H3`. -/
theorem main (r c Q_cdh Q0 W_cdh : Nat)
    (hQ : Q_cdh ≤ Q0)
    (hFloor : r ≤ 4 * c * (Q_cdh * W_cdh) ^ 2) :
    r ≤ 4 * c * Q0 ^ 2 * W_cdh ^ 2 ∧
      (Q0 = 1 → r ≤ 4 * c * W_cdh ^ 2) ∧
      (c = 1 → r ≤ 4 * Q0 ^ 2 * W_cdh ^ 2) ∧
      (Q0 = 1 ∧ c = 1 → r ≤ 4 * W_cdh ^ 2) :=
  H3 r c Q_cdh Q0 W_cdh hQ hFloor

end R1151
end ECDLP

import Mathlib.Tactic

namespace ECDLP
namespace R1138

/-!
# R1138 Step 3: Super-square-root `Omega(r^(2/3))` collapse
(`ECDLP.R1138.H3`)

From `W_ic^3 >= 3 * w * r^2` with `w >= 1`, total index-calculus work
`W_ic` obeys both `W_ic^3 >= 3 * r^2` and, unconditionally, the
super-square-root floor `W_ic^2 >= r` for all natural `r, W_ic`.

Evidence label: **proved** algebraic implication (Lean 4, zero `sorry`,
standard axioms only).
-/

/-- `ECDLP.R1138.H3`: super-square-root `Omega(r^(2/3))` collapse. -/
theorem H3 (r w W_ic : Nat)
    (hw : 1 <= w)
    (hcube : W_ic ^ 3 >= 3 * w * r ^ 2) :
    W_ic ^ 3 >= 3 * r ^ 2 ∧ W_ic ^ 2 >= r := by
  have hfirst : W_ic ^ 3 >= 3 * r ^ 2 := by
    have h1 : 3 * r ^ 2 <= 3 * w * r ^ 2 := by
      have hw' : 3 * 1 * r ^ 2 <= 3 * w * r ^ 2 :=
        Nat.mul_le_mul_right (r ^ 2) (Nat.mul_le_mul_left 3 hw)
      simpa using hw'
    exact le_trans h1 hcube
  have hsecond : W_ic ^ 2 >= r := by
    by_contra hlt
    have hlt' : r > W_ic ^ 2 := Nat.lt_of_not_le hlt
    have h3I : (3 : Int) * (r : Int) ^ 2 <= (W_ic : Int) ^ 3 := by
      exact_mod_cast hfirst
    have hltI : (r : Int) > (W_ic : Int) ^ 2 := by
      exact_mod_cast hlt'
    have hrpos : (0 : Int) < (r : Int) := by
      have hW2 : (0 : Int) <= (W_ic : Int) ^ 2 := sq_nonneg _
      omega
    have hWpos : (0 : Int) < (W_ic : Int) := by
      by_contra hWle
      have hW0 : (W_ic : Int) <= 0 := by omega
      have hWc : (W_ic : Int) ^ 3 <= 0 := by nlinarith
      have hr2 : (r : Int) ^ 2 <= 0 := by nlinarith
      have hr0 : (r : Int) = 0 := by nlinarith
      omega
    nlinarith [h3I, hltI, hWpos, hrpos]
  exact ⟨hfirst, hsecond⟩

/-- `main` alias for `ECDLP.R1138.H3`. -/
theorem main (r w W_ic : Nat)
    (hw : 1 <= w)
    (hcube : W_ic ^ 3 >= 3 * w * r ^ 2) :
    W_ic ^ 3 >= 3 * r ^ 2 ∧ W_ic ^ 2 >= r :=
  H3 r w W_ic hw hcube

end R1138
end ECDLP

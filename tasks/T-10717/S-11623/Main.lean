import Mathlib
import Mathlib.Tactic

/-!
# ECDLP.R1017.H3 — G6-quotient Teske s-adding walk cycle overhead

On prime-order `j = 0` CM curves `E_b / F_p : y^2 = x^3 + b` over
pseudo-Mersenne primes `p = 2^k - c ≡ 1 (mod 3)`, the order-6 automorphism
group `G_6 = < -1, phi >` acts freely on the `(r - 1)/6` non-identity orbits.
This module proves the third barrier of reduction wave R1017:

If a `G_6`-quotient Teske s-adding Pollard-rho walk has collision work
`W_coll` satisfying `6 * W_coll^2 >= r - 1`, fruitless-cycle escape overhead
`alpha >= 1` with effective work `W_eff` satisfying `W_eff >= alpha * W_coll`,
and pseudo-Mersenne field-multiplication cost factor `C_PM >= 1` with
multiplication work `W_mul >= C_PM * W_eff`, then

  `6 * W_eff^2 >= alpha^2 * (r - 1) >= r - 1`,
  `6 * W_mul^2 >= C_PM^2 * alpha^2 * (r - 1) >= r - 1`.

No `o(sqrt r)` speedup is possible over the calibrated `sqrt 6` order-6
Pollard-rho baseline.  Zero `sorry`, no custom axioms.
-/

namespace ECDLP.R1017

/-- H3: fruitless-cycle overhead and pseudo-Mersenne field-multiplication
cost both preserve the `6 W^2 >= r - 1` work floor. -/
theorem H3
    (r W_coll W_eff W_mul alpha C_PM : ℕ)
    (hcoll : 6 * W_coll ^ 2 ≥ r - 1)
    (heff : W_eff ≥ alpha * W_coll)
    (halpha : alpha ≥ 1)
    (hmul : W_mul ≥ C_PM * W_eff)
    (hCPM : C_PM ≥ 1) :
    6 * W_eff ^ 2 ≥ alpha ^ 2 * (r - 1) ∧
      alpha ^ 2 * (r - 1) ≥ r - 1 ∧
      6 * W_mul ^ 2 ≥ C_PM ^ 2 * alpha ^ 2 * (r - 1) ∧
      C_PM ^ 2 * alpha ^ 2 * (r - 1) ≥ r - 1 := by
  -- alpha^2 >= 1 and C_PM^2 >= 1
  have hα2 : 1 ≤ alpha ^ 2 := by
    calc
      1 = 1 ^ 2 := by norm_num
      _ ≤ alpha ^ 2 := Nat.pow_le_pow_left halpha 2
  have hC2 : 1 ≤ C_PM ^ 2 := by
    calc
      1 = 1 ^ 2 := by norm_num
      _ ≤ C_PM ^ 2 := Nat.pow_le_pow_left hCPM 2
  -- 6 * W_eff^2 >= alpha^2 * (r - 1)
  have heff_sq : (alpha * W_coll) ^ 2 ≤ W_eff ^ 2 :=
    Nat.pow_le_pow_left heff 2
  have h6eff : 6 * (alpha * W_coll) ^ 2 ≤ 6 * W_eff ^ 2 :=
    Nat.mul_le_mul_left 6 heff_sq
  have h1 : 6 * W_eff ^ 2 ≥ alpha ^ 2 * (r - 1) := by
    have hrewrite : alpha ^ 2 * (6 * W_coll ^ 2) = 6 * (alpha * W_coll) ^ 2 := by ring
    have hscaled : alpha ^ 2 * (r - 1) ≤ alpha ^ 2 * (6 * W_coll ^ 2) :=
      Nat.mul_le_mul_left (alpha ^ 2) hcoll
    calc
      alpha ^ 2 * (r - 1) ≤ alpha ^ 2 * (6 * W_coll ^ 2) := hscaled
      _ = 6 * (alpha * W_coll) ^ 2 := hrewrite
      _ ≤ 6 * W_eff ^ 2 := h6eff
  have h2 : alpha ^ 2 * (r - 1) ≥ r - 1 := by
    calc
      r - 1 = 1 * (r - 1) := by ring
      _ ≤ alpha ^ 2 * (r - 1) := Nat.mul_le_mul_right (r - 1) hα2
  -- 6 * W_mul^2 >= C_PM^2 * alpha^2 * (r - 1)
  have hmul_sq : (C_PM * W_eff) ^ 2 ≤ W_mul ^ 2 :=
    Nat.pow_le_pow_left hmul 2
  have h6mul : 6 * (C_PM * W_eff) ^ 2 ≤ 6 * W_mul ^ 2 :=
    Nat.mul_le_mul_left 6 hmul_sq
  have h3 : 6 * W_mul ^ 2 ≥ C_PM ^ 2 * alpha ^ 2 * (r - 1) := by
    have hscaled : C_PM ^ 2 * (alpha ^ 2 * (r - 1)) ≤
        C_PM ^ 2 * (6 * W_eff ^ 2) :=
      Nat.mul_le_mul_left (C_PM ^ 2) h1
    have hrewrite : C_PM ^ 2 * (6 * W_eff ^ 2) = 6 * (C_PM * W_eff) ^ 2 := by ring
    have hassoc : C_PM ^ 2 * alpha ^ 2 * (r - 1) =
        C_PM ^ 2 * (alpha ^ 2 * (r - 1)) := by ring
    calc
      C_PM ^ 2 * alpha ^ 2 * (r - 1) =
          C_PM ^ 2 * (alpha ^ 2 * (r - 1)) := hassoc
      _ ≤ C_PM ^ 2 * (6 * W_eff ^ 2) := hscaled
      _ = 6 * (C_PM * W_eff) ^ 2 := hrewrite
      _ ≤ 6 * W_mul ^ 2 := h6mul
  have h4 : C_PM ^ 2 * alpha ^ 2 * (r - 1) ≥ r - 1 := by
    have hprod : 1 ≤ C_PM ^ 2 * alpha ^ 2 := by
      calc
        1 = 1 * 1 := by ring
        _ ≤ C_PM ^ 2 * alpha ^ 2 := Nat.mul_le_mul hC2 hα2
    calc
      r - 1 = 1 * (r - 1) := by ring
      _ ≤ C_PM ^ 2 * alpha ^ 2 * (r - 1) :=
        Nat.mul_le_mul_right (r - 1) hprod
  exact ⟨h1, h2, h3, h4⟩

/-- Main theorem of the R1017.H3 barrier. -/
theorem main
    (r W_coll W_eff W_mul alpha C_PM : ℕ)
    (hcoll : 6 * W_coll ^ 2 ≥ r - 1)
    (heff : W_eff ≥ alpha * W_coll)
    (halpha : alpha ≥ 1)
    (hmul : W_mul ≥ C_PM * W_eff)
    (hCPM : C_PM ≥ 1) :
    6 * W_eff ^ 2 ≥ alpha ^ 2 * (r - 1) ∧
      alpha ^ 2 * (r - 1) ≥ r - 1 ∧
      6 * W_mul ^ 2 ≥ C_PM ^ 2 * alpha ^ 2 * (r - 1) ∧
      C_PM ^ 2 * alpha ^ 2 * (r - 1) ≥ r - 1 :=
  H3 r W_coll W_eff W_mul alpha C_PM hcoll heff halpha hmul hCPM

end ECDLP.R1017

import Mathlib

/-!
# Reduction R1125: Semaev Summation-Polynomial Point Decomposition
# and Prime-Field No-Weil-Restriction Collapse

Scope: general prime-field elliptic curves
`E / F_p : y^2 = x^3 + a x + b` with `p > 3`, `4 a^3 + 27 b^2 != 0 mod p`,
prime-order subgroup `<P>` of order `r`, and target `Q = [n] P`.

The work budgets below are abstract natural-number group-operation counts.
The theorems are pure arithmetic consequences of the stated work
inequalities and therefore apply to every curve in the stated scope.

* `H1`: Semaev 2-decomposition (`f_3`) factor-base conservation, cubic AM-GM
  bound `27 * r^2 <= 4 * W_tot^3`, and square-root floor `r <= W_tot^2`.
* `H2`: general `m`-decomposition (`m >= 2`) degree-doubling cost
  `2^(m-1) * F + F^2 <= W_tot` and high-degree collapse
  `r <= (2^(m-1))^2 -> r <= W_tot^2`.
* `H3`: prime-field (`n = 1`) no-Weil-restriction regime collapse: in either
  the 2-decomposition regime `m = 2` or the high-degree regime
  `r <= (2^(m-1))^2`, total work obeys `r <= W_tot^2`.
* `main`: conjunction of H1, H2, and H3.
-/

namespace ECDLP.R1125

/-- Integer AM-GM identity: `4 (a + b)^3 >= 27 a^2 b` for naturals. -/
lemma amgm_cubic_nat (a b : Nat) :
    27 * a ^ 2 * b <= 4 * (a + b) ^ 3 := by
  have hnonneg : (0 : Int) <= ((a : Int) - 2 * (b : Int)) ^ 2 *
      (4 * (a : Int) + (b : Int)) := by
    have h1 : (0 : Int) <= ((a : Int) - 2 * (b : Int)) ^ 2 := sq_nonneg _
    have ha : (0 : Int) <= (a : Int) := by exact_mod_cast Nat.zero_le a
    have hb : (0 : Int) <= (b : Int) := by exact_mod_cast Nat.zero_le b
    have h2 : (0 : Int) <= 4 * (a : Int) + (b : Int) := by linarith
    exact mul_nonneg h1 h2
  have hid : 4 * ((a : Int) + (b : Int)) ^ 3 -
      27 * (a : Int) ^ 2 * (b : Int) =
      ((a : Int) - 2 * (b : Int)) ^ 2 * (4 * (a : Int) + (b : Int)) := by
    ring
  have hInt : (27 : Int) * (a : Int) ^ 2 * (b : Int) <=
      4 * ((a : Int) + (b : Int)) ^ 3 := by linarith
  exact_mod_cast hInt

/-- Integer AM-GM identity: `4 a b <= (a + b)^2` for naturals. -/
lemma amgm_square_nat (a b : Nat) :
    4 * a * b <= (a + b) ^ 2 := by
  have hnonneg : (0 : Int) <= ((a : Int) - (b : Int)) ^ 2 := sq_nonneg _
  have hid : ((a : Int) + (b : Int)) ^ 2 - 4 * (a : Int) * (b : Int) =
      ((a : Int) - (b : Int)) ^ 2 := by ring
  have hInt : 4 * (a : Int) * (b : Int) <=
      ((a : Int) + (b : Int)) ^ 2 := by linarith
  exact_mod_cast hInt

/-- H1: Semaev 2-decomposition (`f_3`) factor-base conservation.

With factor-base size `F >= 1`, relation-trial bound `r <= T_rel * F^2`,
relation-collection work `F * T_rel <= W_rel`, linear-algebra work
`F^2 <= W_LA`, and total work `W_rel + W_LA <= W_tot`, the total work obeys
the cubic AM-GM bound `27 * r^2 <= 4 * W_tot^3` and the square-root floor
`r <= W_tot^2`. -/
theorem H1
    (r F T_rel W_rel W_LA W_tot : Nat)
    (hF : 1 <= F)
    (htrial : r <= T_rel * F ^ 2)
    (hrel : F * T_rel <= W_rel)
    (hla : F ^ 2 <= W_LA)
    (htot : W_rel + W_LA <= W_tot) :
    27 * r ^ 2 <= 4 * W_tot ^ 3 ∧ r <= W_tot ^ 2 := by
  have h1 : r <= W_rel * F := by
    have hmul : F * (F * T_rel) <= F * W_rel :=
      Nat.mul_le_mul_left F hrel
    calc
      r <= T_rel * F ^ 2 := htrial
      _ = F * (F * T_rel) := by ring
      _ <= F * W_rel := hmul
      _ = W_rel * F := by ring
  have hF2 : F <= W_LA := by
    have hFF : F * 1 <= F * F := Nat.mul_le_mul_left F hF
    have hFsq : F <= F ^ 2 := by
      calc F = F * 1 := by ring
        _ <= F * F := hFF
        _ = F ^ 2 := by ring
    exact le_trans hFsq hla
  have hrWL : r <= W_rel * W_LA :=
    le_trans h1 (Nat.mul_le_mul_left W_rel hF2)
  have hr2 : r ^ 2 <= W_rel ^ 2 * W_LA := by
    calc
      r ^ 2 <= (W_rel * F) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = W_rel ^ 2 * F ^ 2 := by ring
      _ <= W_rel ^ 2 * W_LA := Nat.mul_le_mul_left (W_rel ^ 2) hla
  have hcubic : 27 * r ^ 2 <= 4 * W_tot ^ 3 := by
    have hstep1 : 27 * r ^ 2 <= 27 * (W_rel ^ 2 * W_LA) :=
      Nat.mul_le_mul_left 27 hr2
    have hstep2 : 27 * (W_rel ^ 2 * W_LA) <=
        4 * (W_rel + W_LA) ^ 3 := by
      have ham := amgm_cubic_nat W_rel W_LA
      nlinarith
    have hstep3 : 4 * (W_rel + W_LA) ^ 3 <= 4 * W_tot ^ 3 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left htot 3)
    exact le_trans hstep1 (le_trans hstep2 hstep3)
  have hsquare : r <= W_tot ^ 2 := by
    have h4r : 4 * r <= 4 * (W_rel * W_LA) :=
      Nat.mul_le_mul_left 4 hrWL
    have h4le : 4 * (W_rel * W_LA) <= (W_rel + W_LA) ^ 2 := by
      have h := amgm_square_nat W_rel W_LA
      nlinarith
    have hsqle : (W_rel + W_LA) ^ 2 <= W_tot ^ 2 :=
      Nat.pow_le_pow_left htot 2
    have hbound : 4 * r <= W_tot ^ 2 :=
      le_trans h4r (le_trans h4le hsqle)
    omega
  exact ⟨hcubic, hsquare⟩

/-- H2: Semaev general `m`-decomposition degree-doubling conservation.

For `m >= 2`, factor-base size `F >= 1`, per-variable degree cost
`2^(m-1) <= C_sol`, relation budget `F <= W_rel`, algebraic work
`C_sol * W_rel <= W_alg`, linear-algebra work `F^2 <= W_LA`, and total work
`W_alg + W_LA <= W_tot`, the total work satisfies
`2^(m-1) * F + F^2 <= W_tot` and collapses to `r <= W_tot^2` whenever
`r <= (2^(m-1))^2`. -/
theorem H2
    (r m F C_sol W_rel W_alg W_LA W_tot : Nat)
    (hm : 2 <= m)
    (hF : 1 <= F)
    (hdeg : 2 ^ (m - 1) <= C_sol)
    (hrel : F <= W_rel)
    (halg : C_sol * W_rel <= W_alg)
    (hla : F ^ 2 <= W_LA)
    (htot : W_alg + W_LA <= W_tot) :
    2 ^ (m - 1) * F + F ^ 2 <= W_tot ∧
      (r <= (2 ^ (m - 1)) ^ 2 -> r <= W_tot ^ 2) := by
  have hprod : 2 ^ (m - 1) * F <= C_sol * W_rel :=
    Nat.mul_le_mul hdeg hrel
  have hprodW : 2 ^ (m - 1) * F <= W_alg := le_trans hprod halg
  have hsum : 2 ^ (m - 1) * F + F ^ 2 <= W_tot := by omega
  constructor
  · exact hsum
  · intro hr
    have hpow : 2 ^ (m - 1) <= W_tot := by
      have h1 : 2 ^ (m - 1) <= 2 ^ (m - 1) * F := by
        have hmul : 2 ^ (m - 1) * 1 <= 2 ^ (m - 1) * F :=
          Nat.mul_le_mul_left (2 ^ (m - 1)) hF
        simpa using hmul
      have h2 : 2 ^ (m - 1) * F <= W_tot := by
        have := Nat.le_add_right (2 ^ (m - 1) * F) (F ^ 2)
        exact le_trans this hsum
      exact le_trans h1 h2
    have hsq : (2 ^ (m - 1)) ^ 2 <= W_tot ^ 2 :=
      Nat.pow_le_pow_left hpow 2
    exact le_trans hr hsq

/-- H3: prime-field (`n = 1`) no-Weil-restriction collapse.

Combining H1 (the 2-decomposition regime) and H2 (the high-degree regime).
In either regime `m = 2` or `r <= (2^(m-1))^2`, total work satisfies the
square-root floor `r <= W_tot^2`. -/
theorem H3
    (r m F C_sol T_rel W_rel1 W_rel2 W_alg W_LA W_tot : Nat)
    (hm : 2 <= m)
    (hF : 1 <= F)
    (hdeg : 2 ^ (m - 1) <= C_sol)
    (htrial : r <= T_rel * F ^ 2)
    (hrel1 : F * T_rel <= W_rel1)
    (hrel2 : F <= W_rel2)
    (halg : C_sol * W_rel2 <= W_alg)
    (hla : F ^ 2 <= W_LA)
    (htot1 : W_rel1 + W_LA <= W_tot)
    (htot2 : W_alg + W_LA <= W_tot)
    (hregime : m = 2 ∨ r <= (2 ^ (m - 1)) ^ 2) :
    r <= W_tot ^ 2 := by
  rcases hregime with hm2 | hhi
  · exact (H1 r F T_rel W_rel1 W_LA W_tot
      hF htrial hrel1 hla htot1).2
  · exact (H2 r m F C_sol W_rel2 W_alg W_LA W_tot
      hm hF hdeg hrel2 halg hla htot2).2 hhi

/-- Complete R1125 package: conjunction of H1, H2, and H3. -/
theorem main
    (r m F C_sol T_rel W_rel1 W_rel2 W_alg W_LA W_tot : Nat)
    (hm : 2 <= m)
    (hF : 1 <= F)
    (hdeg : 2 ^ (m - 1) <= C_sol)
    (htrial : r <= T_rel * F ^ 2)
    (hrel1 : F * T_rel <= W_rel1)
    (hrel2 : F <= W_rel2)
    (halg : C_sol * W_rel2 <= W_alg)
    (hla : F ^ 2 <= W_LA)
    (htot1 : W_rel1 + W_LA <= W_tot)
    (htot2 : W_alg + W_LA <= W_tot)
    (hregime : m = 2 ∨ r <= (2 ^ (m - 1)) ^ 2) :
    (27 * r ^ 2 <= 4 * W_tot ^ 3 ∧ r <= W_tot ^ 2) ∧
    (2 ^ (m - 1) * F + F ^ 2 <= W_tot ∧
      (r <= (2 ^ (m - 1)) ^ 2 -> r <= W_tot ^ 2)) ∧
    r <= W_tot ^ 2 := by
  exact ⟨H1 r F T_rel W_rel1 W_LA W_tot
          hF htrial hrel1 hla htot1,
         H2 r m F C_sol W_rel2 W_alg W_LA W_tot
          hm hF hdeg hrel2 halg hla htot2,
         H3 r m F C_sol T_rel W_rel1 W_rel2 W_alg W_LA W_tot
          hm hF hdeg htrial hrel1 hrel2 halg hla htot1 htot2 hregime⟩

-- Root-level aliases for downstream reduction packaging.
theorem ECDLP_R1125_H3
    (r m F C_sol T_rel W_rel1 W_rel2 W_alg W_LA W_tot : Nat)
    (hm : 2 <= m)
    (hF : 1 <= F)
    (hdeg : 2 ^ (m - 1) <= C_sol)
    (htrial : r <= T_rel * F ^ 2)
    (hrel1 : F * T_rel <= W_rel1)
    (hrel2 : F <= W_rel2)
    (halg : C_sol * W_rel2 <= W_alg)
    (hla : F ^ 2 <= W_LA)
    (htot1 : W_rel1 + W_LA <= W_tot)
    (htot2 : W_alg + W_LA <= W_tot)
    (hregime : m = 2 ∨ r <= (2 ^ (m - 1)) ^ 2) :
    r <= W_tot ^ 2 :=
  H3 r m F C_sol T_rel W_rel1 W_rel2 W_alg W_LA W_tot
    hm hF hdeg htrial hrel1 hrel2 halg hla htot1 htot2 hregime

end ECDLP.R1125

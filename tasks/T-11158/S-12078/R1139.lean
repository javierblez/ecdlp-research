import Mathlib.Tactic

namespace ECDLP
namespace R1139

/-!
# R1139 Step 2: Cover-curve splitting-density and linear-algebra balance
conservation (`ECDLP.R1139.H2`)

## Scope and assumptions

Prime-order subgroup `<P>` of order `r` on a general prime-field elliptic
curve `E / F_p : y^2 = x^3 + a*x + b`.  Weil-descent / GHS index calculus is
attempted on a genus-`g` (`g >= 1`) cover curve with factor-base size `B >= 1`,
symmetric splitting-density bound `s_num * r <= s_den * B^2` (`s_num >= 1`),
relation-collection bound `s_num * W_rel >= B * s_den * g`, Jacobian sparse
linear-algebra work `W_la >= g * B^2`, and total cover-attack work
`W_ghs >= W_rel + W_la`.

## Proved conservation and B-independent cubic tradeoff

From density and relation bounds, cancelling `s_num >= 1` yields
`B * W_rel >= g * r`.  Taking `x = W_rel`, `y = g * B^2`, the elementary
cubic inequality `(x + y)^3 >= 3 * x^2 * y` then gives
`W_ghs^3 >= 3 * g^3 * r^2`, independent of factor-base size `B`.  The balance
is optimized when `W_rel ~ g B^2`; eliminating `B` yields the genus-and-group
scaling `W_ghs = Omega(g * r^(2/3))`.

Evidence label: **proved** algebraic implication (Lean 4, zero `sorry`,
standard axioms only).
-/

/-- Elementary cubic inequality `3*x^2*y <= (x+y)^3` for naturals. -/
lemma three_mul_sq_mul_le_cube (x y : Nat) :
    3 * x ^ 2 * y <= (x + y) ^ 3 := by
  have hEq : (x + y) ^ 3 =
      x ^ 3 + 3 * x ^ 2 * y + 3 * x * y ^ 2 + y ^ 3 := by ring
  rw [hEq]
  have h1 : 3 * x ^ 2 * y <= x ^ 3 + 3 * x ^ 2 * y := by omega
  have h2 : x ^ 3 + 3 * x ^ 2 * y <=
      x ^ 3 + 3 * x ^ 2 * y + 3 * x * y ^ 2 := by omega
  have h3 : x ^ 3 + 3 * x ^ 2 * y + 3 * x * y ^ 2 <=
      x ^ 3 + 3 * x ^ 2 * y + 3 * x * y ^ 2 + y ^ 3 := by omega
  exact le_trans h1 (le_trans h2 h3)

/-- `ECDLP.R1139.H2`: cover-curve splitting-density and linear-algebra balance
conservation. -/
theorem H2 (r B g s_num s_den W_rel W_la W_ghs : Nat)
    (hB : 1 <= B)
    (hg : 1 <= g)
    (hs_num : 1 <= s_num)
    (hDens : s_num * r <= s_den * B ^ 2)
    (hRel : s_num * W_rel >= B * s_den * g)
    (hLa : W_la >= g * B ^ 2)
    (hTot : W_ghs >= W_rel + W_la) :
    B * W_rel >= g * r ∧ W_ghs ^ 3 >= 3 * g ^ 3 * r ^ 2 := by
  have _ := hB
  have _ := hg
  have hs_num_pos : 0 < s_num := by omega
  -- First conclusion: multiply density by g and relation bound by B.
  have hDensG : s_num * r * g <= s_den * B ^ 2 * g :=
    Nat.mul_le_mul_right g hDens
  have hRelB : s_den * B ^ 2 * g <= s_num * (B * W_rel) := by
    have h := Nat.mul_le_mul_left B hRel
    have heq : B * (s_num * W_rel) = s_num * (B * W_rel) := by ring
    have heq2 : B * (B * s_den * g) = s_den * B ^ 2 * g := by ring
    rwa [heq, heq2] at h
  have hDensG' : s_num * (r * g) <= s_num * (B * W_rel) := by
    have heq : s_num * r * g = s_num * (r * g) := by ring
    rw [heq] at hDensG
    exact le_trans hDensG hRelB
  have hfirst : B * W_rel >= g * r := by
    have h := hDensG'
    have hcomm : s_num * (r * g) = s_num * (g * r) := by ring
    rw [hcomm] at h
    exact Nat.le_of_mul_le_mul_left h hs_num_pos
  -- Cubic bound: 3*g*(B*W_rel)^2 >= 3*g^3*r^2, and
  -- (W_rel + g*B^2)^3 >= 3*W_rel^2*(g*B^2) = 3*g*(B*W_rel)^2.
  have hsq : (g * r) ^ 2 <= (B * W_rel) ^ 2 :=
    Nat.pow_le_pow_left hfirst 2
  have hscale : 3 * g ^ 3 * r ^ 2 <= 3 * g * (B * W_rel) ^ 2 := by
    have h := Nat.mul_le_mul_left (3 * g) hsq
    have heq : 3 * g * (g * r) ^ 2 = 3 * g ^ 3 * r ^ 2 := by ring
    rwa [heq] at h
  have hAM := three_mul_sq_mul_le_cube W_rel (g * B ^ 2)
  have hAC : W_rel + g * B ^ 2 <= W_ghs := by
    have hsum : W_rel + g * B ^ 2 <= W_rel + W_la :=
      Nat.add_le_add_left hLa W_rel
    exact le_trans hsum hTot
  have hcube : (W_rel + g * B ^ 2) ^ 3 <= W_ghs ^ 3 :=
    Nat.pow_le_pow_left hAC 3
  have hAMeq : 3 * W_rel ^ 2 * (g * B ^ 2) =
      3 * g * (B * W_rel) ^ 2 := by ring
  have hsecond : W_ghs ^ 3 >= 3 * g ^ 3 * r ^ 2 :=
    le_trans hscale (le_trans (le_of_eq hAMeq.symm) (le_trans hAM hcube))
  exact ⟨hfirst, hsecond⟩

/-- `main` alias for `ECDLP.R1139.H2`. -/
theorem main (r B g s_num s_den W_rel W_la W_ghs : Nat)
    (hB : 1 <= B)
    (hg : 1 <= g)
    (hs_num : 1 <= s_num)
    (hDens : s_num * r <= s_den * B ^ 2)
    (hRel : s_num * W_rel >= B * s_den * g)
    (hLa : W_la >= g * B ^ 2)
    (hTot : W_ghs >= W_rel + W_la) :
    B * W_rel >= g * r ∧ W_ghs ^ 3 >= 3 * g ^ 3 * r ^ 2 :=
  H2 r B g s_num s_den W_rel W_la W_ghs
    hB hg hs_num hDens hRel hLa hTot

end R1139
end ECDLP

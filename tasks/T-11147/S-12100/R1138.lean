import Mathlib.Tactic

namespace ECDLP
namespace R1138

/-!
# R1138 Step 2: 2-point decomposition density and sparse linear-algebra
balance conservation (`ECDLP.R1138.H2`)

## Scope and model

Prime-order subgroup `<P>` of order `r` on a general prime-field curve
`E / F_p : y^2 = x^3 + a*x + b` (`p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`).  A factor base has size `B >= 1`;
2-point decomposition density satisfies the smoothness bound
`s_num * r <= s_den * B^2` with `s_num >= 1` and `s_den >= 1`;
relation collection satisfies `s_num * W_rel >= B * s_den`.
Sparse linear algebra has row weight `w >= 1` and work model
`W_la >= w * B^2`; total index-calculus work satisfies
`W_ic >= W_rel + W_la`.

## Proved conservation

`B * W_rel >= r` and `W_ic^3 >= 3 * w * r^2`.  Thus balancing the
relation-collection term `r / B` against the sparse linear-algebra term
`w B^2` at `B = Theta((r/w)^(1/3))` yields
`W_ic = Omega(w^(1/3) r^(2/3))`, an `Omega(r^(2/3))` super-square-root
barrier for any fixed positive row weight `w`.

Evidence label: **proved** algebraic conservation (Lean 4, zero `sorry`,
standard axioms only).
-/

/-- Cubic AM-GM inequality `3*a^2*c <= (a+c)^3` in natural numbers. -/
lemma three_mul_sq_mul_le_cube (a c : Nat) :
    3 * a ^ 2 * c <= (a + c) ^ 3 := by
  have hEq : (a + c) ^ 3 =
      a ^ 3 + 3 * a ^ 2 * c + 3 * a * c ^ 2 + c ^ 3 := by ring
  rw [hEq]
  have h1 : 3 * a ^ 2 * c <= a ^ 3 + 3 * a ^ 2 * c := by omega
  have h2 : a ^ 3 + 3 * a ^ 2 * c <=
      a ^ 3 + 3 * a ^ 2 * c + 3 * a * c ^ 2 := by omega
  have h3 : a ^ 3 + 3 * a ^ 2 * c + 3 * a * c ^ 2 <=
      a ^ 3 + 3 * a ^ 2 * c + 3 * a * c ^ 2 + c ^ 3 := by omega
  exact le_trans h1 (le_trans h2 h3)

/-- `ECDLP.R1138.H2`: 2-point decomposition density and sparse
linear-algebra balance conservation. -/
theorem H2 (r B s_num s_den w W_rel W_la W_ic : Nat)
    (hB : 1 <= B)
    (hs_num : 1 <= s_num)
    (hs_den : 1 <= s_den)
    (hw : 1 <= w)
    (hDens : s_num * r <= s_den * B ^ 2)
    (hRel : s_num * W_rel >= B * s_den)
    (hLa : W_la >= w * B ^ 2)
    (hTot : W_ic >= W_rel + W_la) :
    B * W_rel >= r ∧ W_ic ^ 3 >= 3 * w * r ^ 2 := by
  have _ := hB
  have _ := hs_den
  have _ := hw
  have hs_num_pos : 0 < s_num := by omega
  -- First conclusion: B * W_rel >= r.
  have hRelB : s_num * (B * W_rel) >= B * (B * s_den) := by
    have h := Nat.mul_le_mul_left B hRel
    have heq : B * (s_num * W_rel) = s_num * (B * W_rel) := by ring
    rw [heq] at h
    exact h
  have hDensB : s_num * r <= s_num * (B * W_rel) := by
    have hEq : B * (B * s_den) = s_den * B ^ 2 := by ring
    have h := le_trans hDens (le_of_eq hEq.symm)
    exact le_trans h hRelB
  have hfirst : B * W_rel >= r :=
    Nat.le_of_mul_le_mul_left hDensB hs_num_pos
  -- Second conclusion: W_ic^3 >= 3 * w * r^2.
  have hr2 : r ^ 2 <= (B * W_rel) ^ 2 := Nat.pow_le_pow_left hfirst 2
  have hwr2 : (B * W_rel) ^ 2 = B ^ 2 * W_rel ^ 2 := by ring
  have hr2b : r ^ 2 <= B ^ 2 * W_rel ^ 2 := by
    rw [hwr2] at hr2
    exact hr2
  let A := W_rel
  let C := w * B ^ 2
  have hscale : 3 * w * r ^ 2 <= 3 * A ^ 2 * C := by
    have h := Nat.mul_le_mul_left (3 * w) hr2b
    have heq : 3 * w * (B ^ 2 * W_rel ^ 2) = 3 * A ^ 2 * C := by
      dsimp [A, C]
      ring
    rwa [heq] at h
  have hAM := three_mul_sq_mul_le_cube A C
  have hAC : A + C <= W_ic := by
    have hLaC : C <= W_la := hLa
    have hsum : A + C <= W_rel + W_la := by
      exact Nat.add_le_add_left hLaC W_rel
    exact le_trans hsum hTot
  have hcube : (A + C) ^ 3 <= W_ic ^ 3 :=
    Nat.pow_le_pow_left hAC 3
  have hsecond : W_ic ^ 3 >= 3 * w * r ^ 2 :=
    le_trans hscale (le_trans hAM hcube)
  exact ⟨hfirst, hsecond⟩

/-- `main` alias for `ECDLP.R1138.H2`. -/
theorem main (r B s_num s_den w W_rel W_la W_ic : Nat)
    (hB : 1 <= B)
    (hs_num : 1 <= s_num)
    (hs_den : 1 <= s_den)
    (hw : 1 <= w)
    (hDens : s_num * r <= s_den * B ^ 2)
    (hRel : s_num * W_rel >= B * s_den)
    (hLa : W_la >= w * B ^ 2)
    (hTot : W_ic >= W_rel + W_la) :
    B * W_rel >= r ∧ W_ic ^ 3 >= 3 * w * r ^ 2 :=
  H2 r B s_num s_den w W_rel W_la W_ic
    hB hs_num hs_den hw hDens hRel hLa hTot

end R1138
end ECDLP

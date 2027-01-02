import Mathlib.Tactic

namespace ECDLP
namespace R1139

/-!
# R1139: Weil-descent / GHS cover-curve obstruction and prime-field collapse

Target family: prime-order subgroup `<P>` of order `r` on a general
prime-field elliptic curve `E / F_p : y^2 = x^3 + a*x + b` with `p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`.  Weil-descent / GHS index calculus on a
genus-`g` (`g >= 1`) cover curve has factor-base size `B >= 1`, relation
target `R >= B + 1`, splitting probability `s_num / s_den`
(`s_num >= 1`, `s_den >= 1`), `N_rel` trials with
`R * s_den <= N_rel * s_num`, per-trial Cantor/Mumford divisor cost
`C_split >= g`, and relation work `W_rel >= N_rel * C_split`.

## Proved results

1. `H1`: `s_num * W_rel >= (B + 1) * s_den * g` and
   `s_num * W_rel >= B * s_den * g`.
2. `H2`: under splitting density `s_num * r <= s_den * B^2`,
   relation bound `s_num * W_rel >= B * s_den * g`, sparse Jacobian
   linear-algebra work `W_la >= g * B^2`, and total work
   `W_ghs >= W_rel + W_la`, we get `B * W_rel >= g * r` and
   `W_ghs^3 >= 3 * g^3 * r^2`.
3. `H3`: for any `g >= 1`, `W_ghs^3 >= 3 * g^3 * r^2` collapses to
   `W_ghs^3 >= 3 * r^2` and `W_ghs^2 >= r`.  In particular the trivial
   prime-field Weil restriction `Res_{F_p/F_p}(E) ~= E` has `g = 1`,
   where the bound is the prime-field `Omega(r^{2/3})` / `r^{2/3}`
   cover-cost floor and implies the `Omega(sqrt(r))` barrier after the
   cover-work lower bound.

Evidence label: **proved** algebraic implications (Lean 4, zero `sorry`,
standard axioms only).
-/

/-- `ECDLP.R1139.H1`: GHS cover-curve genus and factor-base relation
conservation. -/
theorem H1 (B R g s_num s_den N_rel C_split W_rel : Nat)
    (hB : 1 <= B)
    (hg : 1 <= g)
    (_hs_den : 1 <= s_den)
    (hR : B + 1 <= R)
    (hs_num : 1 <= s_num)
    (hN : R * s_den <= N_rel * s_num)
    (hC : g <= C_split)
    (hW : N_rel * C_split <= W_rel) :
    s_num * W_rel >= (B + 1) * s_den * g ∧
      s_num * W_rel >= B * s_den * g := by
  have _ := hB
  have _ := hg
  have _ := hs_num
  have hNg : N_rel * g <= N_rel * C_split :=
    Nat.mul_le_mul_left N_rel hC
  have hNgW : N_rel * g <= W_rel := le_trans hNg hW
  have h1 : (B + 1) * s_den <= R * s_den :=
    Nat.mul_le_mul_right s_den hR
  have h2 : (B + 1) * s_den <= N_rel * s_num := le_trans h1 hN
  have h3 : (B + 1) * s_den * g <= N_rel * s_num * g :=
    Nat.mul_le_mul_right g h2
  have h4 : N_rel * s_num * g = s_num * (N_rel * g) := by ring
  have h5 : s_num * (N_rel * g) <= s_num * W_rel :=
    Nat.mul_le_mul_left s_num hNgW
  have hfirst : s_num * W_rel >= (B + 1) * s_den * g := by
    rw [h4] at h3
    exact le_trans h3 h5
  have hBle : B * s_den <= (B + 1) * s_den :=
    Nat.mul_le_mul_right s_den (Nat.le_succ B)
  have hmult : B * s_den * g <= (B + 1) * s_den * g :=
    Nat.mul_le_mul_right g hBle
  have hsecond : s_num * W_rel >= B * s_den * g :=
    le_trans hmult hfirst
  exact ⟨hfirst, hsecond⟩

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

/-- `ECDLP.R1139.H2`: cover-curve splitting density and sparse
linear-algebra balance conservation. -/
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

/-- `ECDLP.R1139.H3`: prime-field Weil-descent collapse for every
cover genus `g >= 1`. -/
theorem H3 (r g W_ghs : Nat) (hg : 1 <= g)
    (hFloor : W_ghs ^ 3 >= 3 * g ^ 3 * r ^ 2) :
    W_ghs ^ 3 >= 3 * r ^ 2 ∧ W_ghs ^ 2 >= r := by
  have hgpos : 0 < g := by omega
  have hg3 : 1 <= g ^ 3 := by
    have h : 0 < g ^ 3 := pow_pos hgpos 3
    omega
  have hW3 : W_ghs ^ 3 >= 3 * r ^ 2 := by
    have hgr : 3 * r ^ 2 <= 3 * g ^ 3 * r ^ 2 := by
      have h := Nat.mul_le_mul_right (r ^ 2)
        (by omega : 3 * 1 <= 3 * g ^ 3)
      simpa [Nat.mul_assoc] using h
    exact le_trans hgr hFloor
  have hW2 : W_ghs ^ 2 >= r := by
    by_contra hcon
    have hlt : W_ghs ^ 2 < r := by omega
    have h1 : (3 : Int) * (r : Int) ^ 2 <= (W_ghs : Int) ^ 3 := by
      exact_mod_cast hW3
    have h2 : (W_ghs : Int) ^ 2 < (r : Int) := by
      exact_mod_cast hlt
    have hW0 : (0 : Int) <= W_ghs := by exact_mod_cast Nat.zero_le W_ghs
    have hr0 : (0 : Int) <= r := by exact_mod_cast Nat.zero_le r
    nlinarith [sq_nonneg ((W_ghs : Int) - 3 * (r : Int))]
  exact ⟨hW3, hW2⟩

/-- End-to-end composed `ECDLP.R1139.main`: H2 balance followed by H3
prime-field collapse. -/
theorem main (r B g s_num s_den W_rel W_la W_ghs : Nat)
    (hB : 1 <= B)
    (hg : 1 <= g)
    (hs_num : 1 <= s_num)
    (hDens : s_num * r <= s_den * B ^ 2)
    (hRel : s_num * W_rel >= B * s_den * g)
    (hLa : W_la >= g * B ^ 2)
    (hTot : W_ghs >= W_rel + W_la) :
    B * W_rel >= g * r ∧
      W_ghs ^ 3 >= 3 * g ^ 3 * r ^ 2 ∧
      W_ghs ^ 3 >= 3 * r ^ 2 ∧
      W_ghs ^ 2 >= r := by
  have h2 := H2 r B g s_num s_den W_rel W_la W_ghs
    hB hg hs_num hDens hRel hLa hTot
  have h3 := H3 r g W_ghs hg h2.2
  exact ⟨h2.1, h2.2, h3.1, h3.2⟩

end R1139
end ECDLP

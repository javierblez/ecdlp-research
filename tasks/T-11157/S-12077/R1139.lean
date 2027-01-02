import Mathlib.Tactic

namespace ECDLP
namespace R1139

/-!
# R1139 Step 1: GHS cover-curve genus and factor-base relation conservation
(`ECDLP.R1139.H1`)

## Scope and assumptions

Prime-order subgroup `<P>` of order `r` on a general prime-field elliptic
curve `E / F_p : y^2 = x^3 + a*x + b` with `p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`.  Weil-descent / GHS index calculus is attempted
on a genus-`g` (`g >= 1`) cover curve `C / F_p` with a factor base of size
`B >= 1` and target relation count `R >= B + 1` relations.  Splitting
probability is `s_num / s_den` (`s_num >= 1`, `s_den >= 1`) and
`N_rel` trials satisfy `N_rel * s_num >= R * s_den`.  Per-trial
Cantor/Mumford divisor-arithmetic cost is `C_split >= g` (genus-`g` divisor
reduction cost scales with `g`), and total relation-collection work satisfies
`W_rel >= N_rel * C_split`.

## Proved conservation

`s_num * W_rel >= (B + 1) * s_den * g` and
`s_num * W_rel >= B * s_den * g`.

Thus the `s_num`-scaled relation-collection work is bounded below by the
required relation count `B+1` times `s_den` and the cover genus `g`: larger
factor bases and higher-genus covers both increase the divisor-arithmetic
relation-collection burden.

Evidence label: **proved** algebraic implication (Lean 4, zero `sorry`,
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
  -- Replace C_split >= g in the trial count.
  have hNg : N_rel * g <= N_rel * C_split :=
    Nat.mul_le_mul_left N_rel hC
  have hNgW : N_rel * g <= W_rel := le_trans hNg hW
  -- Chain B+1 <= R and R*s_den <= N_rel*s_num.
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

/-- `main` alias for `ECDLP.R1139.H1`. -/
theorem main (B R g s_num s_den N_rel C_split W_rel : Nat)
    (hB : 1 <= B)
    (hg : 1 <= g)
    (hs_den : 1 <= s_den)
    (hR : B + 1 <= R)
    (hs_num : 1 <= s_num)
    (hN : R * s_den <= N_rel * s_num)
    (hC : g <= C_split)
    (hW : N_rel * C_split <= W_rel) :
    s_num * W_rel >= (B + 1) * s_den * g ∧
      s_num * W_rel >= B * s_den * g :=
  H1 B R g s_num s_den N_rel C_split W_rel
    hB hg hs_den hR hs_num hN hC hW

end R1139
end ECDLP

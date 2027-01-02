import Mathlib.Tactic

namespace ECDLP
namespace R1138

/-!
# R1138 Step 1: Factor-base relation-collection and smoothness-density
conservation (`ECDLP.R1138.H1`)

## Scope

Prime-order subgroup `<P>` of order `r` on a general prime-field elliptic
curve `E / F_p : y^2 = x^3 + a*x + b` with `p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`.

A factor base `F` of size `B >= 1` collects target relation count `R >= B + 1`
relations.  The smoothness probability is `s_num / s_den` with `s_num >= 1`;
`N_rel` decomposition trials satisfy `N_rel * s_num >= R * s_den`.  Each trial
has decomposition cost `C_dec >= 1`, and total relation-collection work
satisfies `W_rel >= N_rel * C_dec`.

## Proved conservation

`s_num * W_rel >= (B + 1) * s_den * C_dec` and
`s_num * W_rel >= B * s_den`.

Thus relation-collection work scales positively with factor-base size `B`
(a larger factor base needs at least `B+1` relations) and inversely with the
smoothness density `s_num / s_den` (smaller density requires more
`s_num W_rel` work per unit `s_den C_dec`).

Evidence label: **proved** algebraic implication (Lean 4, zero `sorry`,
standard axioms only).
-/

/-- `ECDLP.R1138.H1`: factor-base relation-collection and smoothness-density
conservation. -/
theorem H1 (B R s_num s_den N_rel C_dec W_rel : Nat)
    (hB : 1 <= B)
    (_hs_den : 1 <= s_den)
    (hR : B + 1 <= R)
    (hs_num : 1 <= s_num)
    (hN : R * s_den <= N_rel * s_num)
    (hC : 1 <= C_dec)
    (hW : N_rel * C_dec <= W_rel) :
    s_num * W_rel >= (B + 1) * s_den * C_dec ∧
      s_num * W_rel >= B * s_den := by
  have _ := hB
  have _ := hs_num
  have h1 : (B + 1) * s_den <= R * s_den :=
    Nat.mul_le_mul_right s_den hR
  have h2 : (B + 1) * s_den <= N_rel * s_num := le_trans h1 hN
  have h3 : (B + 1) * s_den * C_dec <= N_rel * s_num * C_dec :=
    Nat.mul_le_mul_right C_dec h2
  have h4 : N_rel * s_num * C_dec = s_num * (N_rel * C_dec) := by ring
  have h5 : s_num * (N_rel * C_dec) <= s_num * W_rel :=
    Nat.mul_le_mul_left s_num hW
  have hfirst : s_num * W_rel >= (B + 1) * s_den * C_dec := by
    rw [h4] at h3
    exact le_trans h3 h5
  have hBle : B * s_den <= (B + 1) * s_den :=
    Nat.mul_le_mul_right s_den (Nat.le_succ B)
  have hCmul : (B + 1) * s_den <= (B + 1) * s_den * C_dec := by
    have h := Nat.mul_le_mul_left ((B + 1) * s_den) hC
    simpa using h
  have hsecond : s_num * W_rel >= B * s_den :=
    le_trans hBle (le_trans hCmul hfirst)
  exact ⟨hfirst, hsecond⟩

/-- `main` alias for `ECDLP.R1138.H1`. -/
theorem main (B R s_num s_den N_rel C_dec W_rel : Nat)
    (hB : 1 <= B)
    (hs_den : 1 <= s_den)
    (hR : B + 1 <= R)
    (hs_num : 1 <= s_num)
    (hN : R * s_den <= N_rel * s_num)
    (hC : 1 <= C_dec)
    (hW : N_rel * C_dec <= W_rel) :
    s_num * W_rel >= (B + 1) * s_den * C_dec ∧
      s_num * W_rel >= B * s_den :=
  H1 B R s_num s_den N_rel C_dec W_rel
    hB hs_den hR hs_num hN hC hW

end R1138
end ECDLP

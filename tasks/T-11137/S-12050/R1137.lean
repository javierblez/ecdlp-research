import Mathlib.Tactic

namespace ECDLP
namespace R1137

/-!
# R1137 Step 1: AGM linear-representation collision conservation
(`ECDLP.R1137.H1`)

## Scope / model

General prime-field elliptic curve
`E / F_p : y^2 = x^3 + a x + b` with `p > 3`,
`4 a^3 + 27 b^2 != 0 (mod p)`, and prime-order subgroup `<P>` of order `r`.
In the Algebraic Group Model (AGM), every algebraic algorithm performing
`T >= 2` group operations starting from `(P, Q)` produces at most `T + 2`
represented points `Z_i = [alpha_i]P + [beta_i]Q`.  A collision among
`N = T + 2` represented points in the prime-order group occurs with
birthday count `2 e_num r <= e_den (T + 2)^2`, with success rate
`e_num / e_den >= 1 / c` (encoded by `e_den <= c e_num`, `c >= 1`).

## Claim

For all `r, e_num, e_den, c, T in Nat` with `c >= 1`, `e_num >= 1`, `T >= 2`,
`2 e_num r <= e_den (T + 2)^2`, and `e_den <= c e_num`, we have
`2 r <= c (T + 2)^2` and `r <= 2 c T^2`.

Evidence label: **proved** (zero `sorry`, only standard axioms).

This step is the AGM collision-counting component of
`ECDLP.R1137.main` in `reductions/R1137.lean`; Steps 2 and 3 add
representation-extraction overhead and the constant-alpha collapse.
-/

/-- `ECDLP.R1137.H1`: AGM linear-representation collision conservation. -/
theorem H1 (r e_num e_den c T : Nat)
    (hc : 1 <= c)
    (he : 1 <= e_num)
    (hT : 2 <= T)
    (hcoll : 2 * e_num * r <= e_den * (T + 2) ^ 2)
    (hrate : e_den <= c * e_num) :
    2 * r <= c * (T + 2) ^ 2 ∧ r <= 2 * c * T ^ 2 := by
  have _ := hc
  have hepos : 0 < e_num := by omega
  have hbound : 2 * e_num * r <= c * e_num * (T + 2) ^ 2 := by
    have h1 : e_den * (T + 2) ^ 2 <= c * e_num * (T + 2) ^ 2 :=
      Nat.mul_le_mul_right ((T + 2) ^ 2) hrate
    exact le_trans hcoll h1
  have hfirst : 2 * r <= c * (T + 2) ^ 2 := by
    have hcomm : 2 * e_num * r = e_num * (2 * r) := by ring
    have hcomm2 : c * e_num * (T + 2) ^ 2 =
        e_num * (c * (T + 2) ^ 2) := by ring
    rw [hcomm, hcomm2] at hbound
    exact Nat.le_of_mul_le_mul_left hbound hepos
  have hTle : T + 2 <= 2 * T := by omega
  have hsq : (T + 2) ^ 2 <= (2 * T) ^ 2 :=
    Nat.pow_le_pow_left hTle 2
  have h2r : 2 * r <= c * (2 * T) ^ 2 :=
    le_trans hfirst (Nat.mul_le_mul_left c hsq)
  have hfour : c * (2 * T) ^ 2 = 2 * (2 * c * T ^ 2) := by ring
  rw [hfour] at h2r
  have hsecond : r <= 2 * c * T ^ 2 := by omega
  exact ⟨hfirst, hsecond⟩

/-- `main` alias for `ECDLP.R1137.H1`. -/
theorem main (r e_num e_den c T : Nat)
    (hc : 1 <= c)
    (he : 1 <= e_num)
    (hT : 2 <= T)
    (hcoll : 2 * e_num * r <= e_den * (T + 2) ^ 2)
    (hrate : e_den <= c * e_num) :
    2 * r <= c * (T + 2) ^ 2 ∧ r <= 2 * c * T ^ 2 :=
  H1 r e_num e_den c T hc he hT hcoll hrate

end R1137
end ECDLP

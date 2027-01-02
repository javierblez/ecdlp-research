import Mathlib.Tactic

/-!
# R1142 Step 1: Coppersmith small-root interval and lattice-dimension
conservation (`ECDLP.R1142.H1`)

## Model and scope

General prime-field elliptic curve
`E / F_p : y^2 = x^3 + a*x + b` (`p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`) with prime-order subgroup `<P>` of order
`r`.  In the arithmetic/lattice-operation model, a target scalar range
`S` is covered by `K` shifted Coppersmith / Howgrave-Graham small-root
intervals of width `X` (`K X >= S`).  Each interval uses a lattice of
dimension `omega` in a degree-`d` construction (`omega >= d >= 1`) with
per-interval lattice-reduction cost `C_lat >= omega^2`, and total
lattice work satisfies `W_cop >= K C_lat`.

## Proved conservation

`H1` establishes `S * omega^2 <= X * W_cop` and `S * d^2 <= X * W_cop`.
These are algebraic tiling/work-accounting implications; they do not by
themselves assert an algorithmic lower bound beyond the stated cost model.

Evidence label: **proved** algebraic barrier component (Lean 4, zero
`sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1142

/-- Prime-field elliptic-curve parameters
`E / F_p : y^2 = x^3 + a*x + b` with `p > 3`, nonzero discriminant,
prime subgroup order `r`. -/
structure CurveParams where
  p : Nat
  a : Nat
  b : Nat
  r : Nat
  p_prime : Nat.Prime p
  p_gt_three : 3 < p
  disc_nonzero : (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0
  r_prime : Nat.Prime r

/-- `ECDLP.R1142.H1`: Coppersmith interval-tiling and lattice-dimension
conservation. -/
theorem H1 (S K X omega d C_lat W_cop : Nat)
    (hd : 1 <= d)
    (hωd : d <= omega)
    (hCover : S <= K * X)
    (hC : C_lat >= omega ^ 2)
    (hW : W_cop >= K * C_lat) :
    S * omega ^ 2 <= X * W_cop ∧
      S * d ^ 2 <= X * W_cop := by
  have _ := hd
  -- K * omega^2 <= K * C_lat <= W_cop.
  have hKC : K * omega ^ 2 <= W_cop := by
    have h := Nat.mul_le_mul_left K hC
    exact le_trans h hW
  have hCoverMul : S * omega ^ 2 <= K * X * omega ^ 2 :=
    Nat.mul_le_mul_right (omega ^ 2) hCover
  have hRearrange : K * X * omega ^ 2 = X * (K * omega ^ 2) := by ring
  have hFirst : S * omega ^ 2 <= X * W_cop := by
    rw [hRearrange] at hCoverMul
    exact le_trans hCoverMul (Nat.mul_le_mul_left X hKC)
  have hd2 : d ^ 2 <= omega ^ 2 :=
    Nat.pow_le_pow_left hωd 2
  have hSd : S * d ^ 2 <= S * omega ^ 2 :=
    Nat.mul_le_mul_left S hd2
  have hSecond : S * d ^ 2 <= X * W_cop := le_trans hSd hFirst
  exact ⟨hFirst, hSecond⟩

/-- Alias `main` for `ECDLP.R1142.H1`. -/
theorem main (S K X omega d C_lat W_cop : Nat)
    (hd : 1 <= d)
    (hωd : d <= omega)
    (hCover : S <= K * X)
    (hC : C_lat >= omega ^ 2)
    (hW : W_cop >= K * C_lat) :
    S * omega ^ 2 <= X * W_cop ∧
      S * d ^ 2 <= X * W_cop :=
  H1 S K X omega d C_lat W_cop hd hωd hCover hC hW

end R1142
end ECDLP

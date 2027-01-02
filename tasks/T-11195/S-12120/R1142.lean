import Mathlib.Tactic

/-!
# R1142 Step 2: Hybrid Coppersmith-residual search conservation
(`ECDLP.R1142.H2`)

## Model

Prime-order subgroup `<P>` of order `r` on a general prime-field curve
`E / F_p : y^2 = x^3 + a*x + b`.  A hybrid algorithm combines `K`
Coppersmith small-root interval checks of width `X`, per-interval lattice
cost `C_lat >= d^2`, with a residual generic search of work `W_res`
covering remaining factor `R_rem >= 1`:

* `r <= K * X * R_rem`;
* `R_rem <= W_res^2`;
* `W_tot >= K * C_lat + W_res`.

## Proved conservation

`H2` proves `r <= K * X * W_res^2` and the cubic work-conservation law
`4 * d^2 * r <= X * W_tot^3`, using the exact natural-number inequality
`(a + b)^3 >= 4 * a * b^2`.

Thus hybridizing Coppersmith small-root intervals with BSGS/Pollard-rho
residual search cannot evade the cubic `X W_tot^3` accounting floor.

Evidence label: **proved** barrier/reduction component conditional on the
hybrid cost model (Lean 4, zero `sorry`, standard axioms only).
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

/-- Exact natural-number cubic inequality `(a + b)^3 >= 4 a b^2`. -/
lemma cube_add_ge_four_mul_mul_sq (a b : Nat) :
    (a + b) ^ 3 >= 4 * a * b ^ 2 := by
  nlinarith [Nat.zero_le a, Nat.zero_le b,
    sq_nonneg (a : Int), sq_nonneg (b : Int),
    sq_nonneg ((a : Int) - 2 * (b : Int))]

/-- `ECDLP.R1142.H2`: hybrid Coppersmith-residual search conservation. -/
theorem H2 (r K X d C_lat R_rem W_res W_tot : Nat)
    (hC : C_lat >= d ^ 2)
    (hR : r <= K * X * R_rem)
    (hRem : R_rem <= W_res ^ 2)
    (hTot : W_tot >= K * C_lat + W_res) :
    r <= K * X * W_res ^ 2 ∧
      4 * d ^ 2 * r <= X * W_tot ^ 3 := by
  have hKX : K * X * R_rem <= K * X * W_res ^ 2 :=
    Nat.mul_le_mul_left (K * X) hRem
  have hFirst : r <= K * X * W_res ^ 2 := le_trans hR hKX
  set a := K * C_lat
  set b := W_res
  have hTot' : W_tot >= a + b := hTot
  have hcube : (a + b) ^ 3 <= W_tot ^ 3 := Nat.pow_le_pow_left hTot' 3
  have hAB : 4 * a * b ^ 2 <= (a + b) ^ 3 :=
    cube_add_ge_four_mul_mul_sq a b
  have hCmul : 4 * (K * d ^ 2) * b ^ 2 <= 4 * a * b ^ 2 := by
    have hKC : K * d ^ 2 <= K * C_lat := Nat.mul_le_mul_left K hC
    have h := Nat.mul_le_mul_left (4 * b ^ 2) hKC
    have heqL : 4 * (K * d ^ 2) * b ^ 2 =
        (K * d ^ 2) * (4 * b ^ 2) := by ring
    have heqR : 4 * a * b ^ 2 = (K * C_lat) * (4 * b ^ 2) := by
      dsimp [a]
      ring
    have h' : (K * d ^ 2) * (4 * b ^ 2) <=
        (K * C_lat) * (4 * b ^ 2) := by
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
    rw [heqL, heqR]
    exact h'
  have hWresMul : 4 * d ^ 2 * (K * X * W_res ^ 2) =
      X * (4 * (K * d ^ 2) * b ^ 2) := by
    dsimp [b]
    ring
  have hXMon : X * (4 * (K * d ^ 2) * b ^ 2) <= X * (a + b) ^ 3 :=
    Nat.mul_le_mul_left X (le_trans hCmul hAB)
  have hXW : X * (a + b) ^ 3 <= X * W_tot ^ 3 :=
    Nat.mul_le_mul_left X hcube
  have hRight : 4 * d ^ 2 * r <= X * W_tot ^ 3 := by
    have hScale : 4 * d ^ 2 * r <= 4 * d ^ 2 * (K * X * W_res ^ 2) :=
      Nat.mul_le_mul_left (4 * d ^ 2) hFirst
    rw [hWresMul] at hScale
    exact le_trans hScale (le_trans hXMon hXW)
  exact ⟨hFirst, hRight⟩

/-- Alias `main` for `ECDLP.R1142.H2`. -/
theorem main (r K X d C_lat R_rem W_res W_tot : Nat)
    (hC : C_lat >= d ^ 2)
    (hR : r <= K * X * R_rem)
    (hRem : R_rem <= W_res ^ 2)
    (hTot : W_tot >= K * C_lat + W_res) :
    r <= K * X * W_res ^ 2 ∧
      4 * d ^ 2 * r <= X * W_tot ^ 3 :=
  H2 r K X d C_lat R_rem W_res W_tot hC hR hRem hTot

end R1142
end ECDLP

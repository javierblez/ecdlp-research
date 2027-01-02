import Mathlib.Tactic

/-!
# R1040 Step 2: `G_6`-quotient ECDSA nonce-collision work conservation
(`ECDLP.R1040.H2`)

## Target family and quotient model

Prime-order `j = 0` CM curves
`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes
`p = 2^k - c ≡ 1 (mod 3)`, with `b ∈ F_p^*`, prime order
`r = #E_b(F_p) > 3`, cofactor `h = 1`, and automorphism group
`G_6 = ⟨-1, φ⟩` where `φ(x,y) = (βx,y)` (`β^2 + β + 1 ≡ 0 mod p`) has
`φ(P) = [λ]P` (`λ^2 + λ + 1 ≡ 0 mod r`).  Because `a = 0`, `-1` and `φ`
preserve the curve equation and commute, so `G_6` acts on the nonidentity
points with orbit size `6` outside the few `F_p`-rational fixed points; the
quotient ECDLP lower bound carries the order-6 calibration factor `6`:

  `r - 1 ≤ 6 * c * W_ecdlp^2`

for a constant `c` calibrated to the order-6 quotient computational model.
This is the `√6`-improved order-6 Pollard-rho baseline scale:
`W_ecdlp = Θ(√((r - 1)/(6c)))`, i.e. a `√6` factor over the naive
`Θ(√(r - 1))` generic baseline at equal calibration `c = 1`.

## Reduction work accounting

A `G_6`-orbit nonce-collision finder has per-trial work `W_col`, succeeds
within `K` trials, and pays extraction overhead `C_ext`, giving an ECDLP
solver with total work

  `W_ecdlp ≤ K * W_col + C_ext`.

`H2` proves the two resulting conservative bounds:

* `r - 1 ≤ 6 * c * (K * W_col + C_ext)^2`;
* if `C_ext ≤ K * W_col`, then `r - 1 ≤ 24 * c * K^2 * W_col^2`.

Thus the collision-finder work is bounded below at the calibrated
order-6 square-root scale up to the constant `2K` from extraction overhead.
The proof is purely natural-number algebraic/monotonicity accounting; the
quotient floor itself is an explicit hypothesis, not proved here.  No ECDLP
security or asymptotic lower-bound theorem beyond this conditional transfer
is claimed.

Evidence status: **proved** algebraic work conservation (Lean 4, zero
`sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1040

/-- Parameters for the prime-order `j = 0` CM curve family
`E_b / F_p : y^2 = x^3 + b` and its order-6 automorphism quotient. -/
structure CMCurveParams where
  p : Nat
  b : Nat
  r : Nat
  k : Nat
  c : Nat
  p_prime : Nat.Prime p
  b_ne_zero : b ≠ 0
  r_prime : Nat.Prime r
  r_gt_three : 3 < r
  p_eq : p + c = 2 ^ k
  p_mod3 : p % 3 = 1
  lambda : Nat
  lambda_root : (lambda ^ 2 + lambda + 1) % r = 0

/-- Calibration factor of the `G_6` quotient: `|G_6| = 6`. -/
def quotientOrder : Nat := 6

/-- `ECDLP.R1040.H2`: `G_6`-quotient ECDSA nonce-collision-finder to
ECDLP work conservation. -/
theorem H2 (r c K W_col C_ext W_ecdlp : Nat)
    (hFloor : r - 1 ≤ quotientOrder * c * W_ecdlp ^ 2)
    (hTot : W_ecdlp ≤ K * W_col + C_ext) :
    r - 1 ≤ quotientOrder * c * (K * W_col + C_ext) ^ 2 ∧
      (C_ext ≤ K * W_col →
        r - 1 ≤ 4 * quotientOrder * c * K ^ 2 * W_col ^ 2) := by
  have hSq : W_ecdlp ^ 2 ≤ (K * W_col + C_ext) ^ 2 :=
    Nat.pow_le_pow_left hTot 2
  have hMul : quotientOrder * c * W_ecdlp ^ 2 ≤
      quotientOrder * c * (K * W_col + C_ext) ^ 2 :=
    Nat.mul_le_mul_left (quotientOrder * c) hSq
  have hGeneral :
      r - 1 ≤ quotientOrder * c * (K * W_col + C_ext) ^ 2 :=
    le_trans hFloor hMul
  have hCollapse :
      C_ext ≤ K * W_col →
        r - 1 ≤ 4 * quotientOrder * c * K ^ 2 * W_col ^ 2 := by
    intro hCext
    have hSum :
        K * W_col + C_ext ≤ K * W_col + K * W_col :=
      Nat.add_le_add_left hCext (K * W_col)
    have hSumEq : K * W_col + K * W_col = 2 * K * W_col := by ring
    have hSumLe : K * W_col + C_ext ≤ 2 * K * W_col := by
      rwa [hSumEq] at hSum
    have hWork : W_ecdlp ≤ 2 * K * W_col := le_trans hTot hSumLe
    have hSq2 : W_ecdlp ^ 2 ≤ (2 * K * W_col) ^ 2 :=
      Nat.pow_le_pow_left hWork 2
    have hMul2 : quotientOrder * c * W_ecdlp ^ 2 ≤
        quotientOrder * c * (2 * K * W_col) ^ 2 :=
      Nat.mul_le_mul_left (quotientOrder * c) hSq2
    have hEq :
        quotientOrder * c * (2 * K * W_col) ^ 2 =
          4 * quotientOrder * c * K ^ 2 * W_col ^ 2 := by
      unfold quotientOrder
      ring
    have hFinal : r - 1 ≤ quotientOrder * c * (2 * K * W_col) ^ 2 :=
      le_trans hFloor hMul2
    rwa [hEq] at hFinal
  exact ⟨hGeneral, hCollapse⟩

/-- Explicit order-6 specialized form requested for the `G_6` quotient. -/
theorem H2_order6 (r c K W_col C_ext W_ecdlp : Nat)
    (hFloor : r - 1 ≤ 6 * c * W_ecdlp ^ 2)
    (hTot : W_ecdlp ≤ K * W_col + C_ext) :
    r - 1 ≤ 6 * c * (K * W_col + C_ext) ^ 2 ∧
      (C_ext ≤ K * W_col → r - 1 ≤ 24 * c * K ^ 2 * W_col ^ 2) := by
  have h := H2 r c K W_col C_ext W_ecdlp hFloor hTot
  constructor
  · simpa [quotientOrder] using h.1
  · intro hc
    have hc' := h.2 hc
    simpa [quotientOrder, mul_assoc] using hc'

/-- Alias `main` for `ECDLP.R1040.H2`. -/
theorem main (r c K W_col C_ext W_ecdlp : Nat)
    (hFloor : r - 1 ≤ quotientOrder * c * W_ecdlp ^ 2)
    (hTot : W_ecdlp ≤ K * W_col + C_ext) :
    r - 1 ≤ quotientOrder * c * (K * W_col + C_ext) ^ 2 ∧
      (C_ext ≤ K * W_col →
        r - 1 ≤ 4 * quotientOrder * c * K ^ 2 * W_col ^ 2) :=
  H2 r c K W_col C_ext W_ecdlp hFloor hTot

end R1040
end ECDLP

import Mathlib.Tactic

/-!
# R1145 Step 2: Pedersen representation-collision work conservation
(`ECDLP.R1145.H2`)

## Target family

General prime-field elliptic curves
`E/F_p : y^2 = x^3 + a x + b` (`p > 3`,
`4 a^3 + 27 b^2 != 0 (mod p)`) with prime-order subgroup `<P>` of order
`r`.

## Work model

A Pedersen binding-breaking adversary runs with per-attempt work
`W_bind`, is repeated with multiplier `K`, and incurs extraction overhead
`C_ext` (opening recovery, scalar linear combination, and modular
inversion of the nonzero blinding difference `rho_1 - rho_2`).  Thus total
solver work satisfies

  `W_tot <= K * W_bind + C_ext`.

Under the classical subgroup work floor `r <= c * W_tot^2`, `H2` proves

* `r <= c * (K * W_bind + C_ext)^2`, and
* `C_ext <= K * W_bind -> r <= 4 * c * K^2 * W_bind^2`.

This links any Pedersen binding-breaking adversary satisfying the generic
floor to the `Omega(sqrt(r))` ECDLP work floor.  The subgroup floor itself
is an explicit hypothesis; the proof is algebraic/monotone accounting.

Evidence label: **proved** algebraic work conservation (Lean 4, zero
`sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1145

/-- Parameters of an admissible prime-order subgroup `<P>` of order `r`
on `E/F_p : y^2 = x^3 + a x + b`. -/
structure CurveParams where
  p : Nat
  a : Nat
  b : Nat
  r : Nat
  p_prime : Nat.Prime p
  p_gt_three : 3 < p
  disc_nonzero : (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0
  r_prime : Nat.Prime r

/-- `ECDLP.R1145.H2`: Pedersen representation-collision work conservation. -/
theorem H2 (r c K W_bind C_ext W_tot : Nat)
    (hFloor : r <= c * W_tot ^ 2)
    (hTot : W_tot <= K * W_bind + C_ext) :
    r <= c * (K * W_bind + C_ext) ^ 2 ∧
      (C_ext <= K * W_bind → r <= 4 * c * K ^ 2 * W_bind ^ 2) := by
  have hSq : W_tot ^ 2 <= (K * W_bind + C_ext) ^ 2 :=
    Nat.pow_le_pow_left hTot 2
  have hMul : c * W_tot ^ 2 <= c * (K * W_bind + C_ext) ^ 2 :=
    Nat.mul_le_mul_left c hSq
  have hGeneral : r <= c * (K * W_bind + C_ext) ^ 2 :=
    le_trans hFloor hMul
  have hCollapse : C_ext <= K * W_bind →
      r <= 4 * c * K ^ 2 * W_bind ^ 2 := by
    intro hCext
    have hSum : K * W_bind + C_ext <= K * W_bind + K * W_bind :=
      Nat.add_le_add_left hCext (K * W_bind)
    have hSumEq : K * W_bind + K * W_bind = 2 * K * W_bind := by ring
    have hSumLe : K * W_bind + C_ext <= 2 * K * W_bind := by
      rwa [hSumEq] at hSum
    have hWork : W_tot <= 2 * K * W_bind := le_trans hTot hSumLe
    have hSq2 : W_tot ^ 2 <= (2 * K * W_bind) ^ 2 :=
      Nat.pow_le_pow_left hWork 2
    have hMul2 : c * W_tot ^ 2 <= c * (2 * K * W_bind) ^ 2 :=
      Nat.mul_le_mul_left c hSq2
    have hEq : c * (2 * K * W_bind) ^ 2 = 4 * c * K ^ 2 * W_bind ^ 2 := by
      ring
    have hFinal : r <= c * (2 * K * W_bind) ^ 2 := le_trans hFloor hMul2
    rwa [hEq] at hFinal
  exact ⟨hGeneral, hCollapse⟩

/-- Alias `main` for `ECDLP.R1145.H2`. -/
theorem main (r c K W_bind C_ext W_tot : Nat)
    (hFloor : r <= c * W_tot ^ 2)
    (hTot : W_tot <= K * W_bind + C_ext) :
    r <= c * (K * W_bind + C_ext) ^ 2 ∧
      (C_ext <= K * W_bind → r <= 4 * c * K ^ 2 * W_bind ^ 2) :=
  H2 r c K W_bind C_ext W_tot hFloor hTot

end R1145
end ECDLP

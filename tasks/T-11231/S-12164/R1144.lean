import Mathlib.Tactic

/-!
# R1144 Step 2: Forking-Lemma rewinding and work conservation
(`ECDLP.R1144.H2`)

## Computational model

A Pointcheval-Stern / Bellare-Neven forking-lemma reduction turns a
Schnorr prover/forger with per-run work `W_adv`, rewinding multiplier `K`,
and scalar-extraction overhead `C_ext` into an ECDLP solver of total work

  `W_tot <= K * W_adv + C_ext`.

The classical subgroup work floor supplies `r <= c * W_tot^2` for the
prime subgroup order `r`.

## Proved conservation

`H2` proves the general rewinding bound

  `r <= c * (K * W_adv + C_ext)^2`,

and, whenever extraction overhead is bounded by rewinding work
(`C_ext <= K * W_adv`), the collapse

  `r <= 4 * c * K^2 * W_adv^2`.

The proof is purely algebraic/monotone natural-number arithmetic; it
transfers a supplied subgroup floor to the forger's per-run work and does
not itself prove a generic-group lower bound.

Evidence label: **proved** algebraic rewinding conservation (Lean 4, zero
`sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1144

/-- `ECDLP.R1144.H2`: Forking-Lemma rewinding and work conservation. -/
theorem H2 (r c K W_adv C_ext W_tot : Nat)
    (hFloor : r <= c * W_tot ^ 2)
    (hTot : W_tot <= K * W_adv + C_ext) :
    r <= c * (K * W_adv + C_ext) ^ 2 ∧
      (C_ext <= K * W_adv → r <= 4 * c * K ^ 2 * W_adv ^ 2) := by
  have hSq : W_tot ^ 2 <= (K * W_adv + C_ext) ^ 2 :=
    Nat.pow_le_pow_left hTot 2
  have hMul : c * W_tot ^ 2 <= c * (K * W_adv + C_ext) ^ 2 :=
    Nat.mul_le_mul_left c hSq
  have hGeneral : r <= c * (K * W_adv + C_ext) ^ 2 :=
    le_trans hFloor hMul
  have hCollapse : C_ext <= K * W_adv →
      r <= 4 * c * K ^ 2 * W_adv ^ 2 := by
    intro hCext
    have hSum : K * W_adv + C_ext <= K * W_adv + K * W_adv :=
      Nat.add_le_add_left hCext (K * W_adv)
    have hSumEq : K * W_adv + K * W_adv = 2 * K * W_adv := by ring
    have hSumLe : K * W_adv + C_ext <= 2 * K * W_adv := by
      rwa [hSumEq] at hSum
    have hWork : W_tot <= 2 * K * W_adv := le_trans hTot hSumLe
    have hSq2 : W_tot ^ 2 <= (2 * K * W_adv) ^ 2 :=
      Nat.pow_le_pow_left hWork 2
    have hMul2 : c * W_tot ^ 2 <= c * (2 * K * W_adv) ^ 2 :=
      Nat.mul_le_mul_left c hSq2
    have hEq : c * (2 * K * W_adv) ^ 2 = 4 * c * K ^ 2 * W_adv ^ 2 := by
      ring
    have hFinal : r <= c * (2 * K * W_adv) ^ 2 := le_trans hFloor hMul2
    rwa [hEq] at hFinal
  exact ⟨hGeneral, hCollapse⟩

/-- Alias `main` for `ECDLP.R1144.H2`. -/
theorem main (r c K W_adv C_ext W_tot : Nat)
    (hFloor : r <= c * W_tot ^ 2)
    (hTot : W_tot <= K * W_adv + C_ext) :
    r <= c * (K * W_adv + C_ext) ^ 2 ∧
      (C_ext <= K * W_adv → r <= 4 * c * K ^ 2 * W_adv ^ 2) :=
  H2 r c K W_adv C_ext W_tot hFloor hTot

end R1144
end ECDLP

import Mathlib.Tactic

/-!
# R1151 Step 2: Maurer Auxiliary-Curve Query and CDH Work Conservation
(`ECDLP.R1151.H2`)

Computational model: generic group model for a prime-order subgroup of
order `r` on a general prime-field elliptic curve `E/F_p`, augmented with
an auxiliary smooth-order curve `E_aux/F_r` and a CDH oracle.  Let
`Q_cdh` be the number of CDH queries, `W_cdh` per-query work,
`W_aux` auxiliary-group Pohlig-Hellman / BSGS overhead, and `W_tot` total
work.  Under the supplied generic work bound `r ≤ c W_tot^2` and work
accounting `W_tot ≤ Q_cdh W_cdh + W_aux`, `H2` proves

* `r ≤ c (Q_cdh W_cdh + W_aux)^2`;
* whenever `W_aux ≤ Q_cdh W_cdh`, `r ≤ 4 c (Q_cdh W_cdh)^2`.

The floor is an explicit model hypothesis; the theorem is algebraic
work accounting and makes no unconditional ECDLP lower-bound or security
claim.

Evidence status: **proved** algebraic work conservation (Lean 4, zero
`sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1151

/-- `ECDLP.R1151.H2`: Maurer auxiliary-curve query and CDH work
conservation. -/
theorem H2 (r c Q_cdh W_cdh W_aux W_tot : Nat)
    (hFloor : r ≤ c * W_tot ^ 2)
    (hWork : W_tot ≤ Q_cdh * W_cdh + W_aux) :
    r ≤ c * (Q_cdh * W_cdh + W_aux) ^ 2 ∧
      (W_aux ≤ Q_cdh * W_cdh →
        r ≤ 4 * c * (Q_cdh * W_cdh) ^ 2) := by
  have hGeneral : r ≤ c * (Q_cdh * W_cdh + W_aux) ^ 2 := by
    have hSq : W_tot ^ 2 ≤ (Q_cdh * W_cdh + W_aux) ^ 2 :=
      Nat.pow_le_pow_left hWork 2
    exact le_trans hFloor (Nat.mul_le_mul_left c hSq)
  refine ⟨hGeneral, ?_⟩
  intro hAux
  have hSum : Q_cdh * W_cdh + W_aux ≤
      Q_cdh * W_cdh + Q_cdh * W_cdh :=
    Nat.add_le_add_left hAux (Q_cdh * W_cdh)
  have hSumEq : Q_cdh * W_cdh + Q_cdh * W_cdh =
      2 * (Q_cdh * W_cdh) := by ring
  have hSumLe : Q_cdh * W_cdh + W_aux ≤ 2 * (Q_cdh * W_cdh) := by
    rwa [hSumEq] at hSum
  have hWorkLe : W_tot ≤ 2 * (Q_cdh * W_cdh) := le_trans hWork hSumLe
  have hSq2 : W_tot ^ 2 ≤ (2 * (Q_cdh * W_cdh)) ^ 2 :=
    Nat.pow_le_pow_left hWorkLe 2
  have hFinal : r ≤ c * (2 * (Q_cdh * W_cdh)) ^ 2 :=
    le_trans hFloor (Nat.mul_le_mul_left c hSq2)
  have hEq : c * (2 * (Q_cdh * W_cdh)) ^ 2 =
      4 * c * (Q_cdh * W_cdh) ^ 2 := by ring
  rwa [hEq] at hFinal

/-- Alias `main` for `ECDLP.R1151.H2`. -/
theorem main (r c Q_cdh W_cdh W_aux W_tot : Nat)
    (hFloor : r ≤ c * W_tot ^ 2)
    (hWork : W_tot ≤ Q_cdh * W_cdh + W_aux) :
    r ≤ c * (Q_cdh * W_cdh + W_aux) ^ 2 ∧
      (W_aux ≤ Q_cdh * W_cdh →
        r ≤ 4 * c * (Q_cdh * W_cdh) ^ 2) :=
  H2 r c Q_cdh W_cdh W_aux W_tot hFloor hWork

end R1151
end ECDLP

import Mathlib.Tactic

/-!
# R1150 Step 2: `q`-OMDL Unqueried-Challenge Work and Oracle-Overhead
Conservation (`ECDLP.R1150.H2`)

Target setting: general prime-field elliptic curves
`E/F_p : y^2 = x^3 + a x + b` (`p > 3`, `4a^3 + 27b^2 ≠ 0 mod p`) with
prime-order subgroup `<P>` of order `r`.

In the `q`-OMDL game an adversary receives `q + 1` independent uniform
challenges and may issue at most `q` adaptive discrete-logarithm oracle
queries.  Under the Generic Group Model unqueried-challenge bound
`r ≤ c W_grp^2` (where `W_grp` is residual generic group work), with oracle
overhead `q C_q` and total work `W_tot ≥ W_grp + q C_q`, `H2` proves

* `r + c (q C_q)^2 ≤ c W_tot^2` (oracle overhead absorbed);
* `r ≤ c W_tot^2` (total-work floor).

The floor is an explicit Generic Group Model hypothesis; the theorem is
algebraic/monotone work accounting and makes no unconditional ECDLP
lower-bound or security claim.

Evidence status: **proved** algebraic work conservation (Lean 4, zero
`sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1150

/-- `ECDLP.R1150.H2`: `q`-OMDL unqueried-challenge work and oracle-overhead
conservation. -/
theorem H2 (r c q C_q W_grp W_tot : Nat)
    (hFloor : r ≤ c * W_grp ^ 2)
    (hWork : W_grp + q * C_q ≤ W_tot) :
    r + c * (q * C_q) ^ 2 ≤ c * W_tot ^ 2 ∧
      r ≤ c * W_tot ^ 2 := by
  set O : Nat := q * C_q with hO
  have hGrp_le : W_grp ≤ W_tot := by
    calc
      W_grp ≤ W_grp + O := Nat.le_add_right W_grp O
      _ ≤ W_tot := hWork
  have hSq : W_grp ^ 2 ≤ W_tot ^ 2 := Nat.pow_le_pow_left hGrp_le 2
  have hFloor_tot : r ≤ c * W_tot ^ 2 :=
    le_trans hFloor (Nat.mul_le_mul_left c hSq)
  have hSumSq : (W_grp + O) ^ 2 ≤ W_tot ^ 2 :=
    Nat.pow_le_pow_left hWork 2
  have hSquares : W_grp ^ 2 + O ^ 2 ≤ (W_grp + O) ^ 2 := by
    have hExp : (W_grp + O) ^ 2 =
        W_grp ^ 2 + O ^ 2 + 2 * W_grp * O := by ring
    rw [hExp]
    exact Nat.le_add_right _ _
  have hMulSquares : c * W_grp ^ 2 + c * O ^ 2 ≤
      c * (W_grp + O) ^ 2 := by
    calc
      c * W_grp ^ 2 + c * O ^ 2 = c * (W_grp ^ 2 + O ^ 2) := by ring
      _ ≤ c * (W_grp + O) ^ 2 := Nat.mul_le_mul_left c hSquares
  have hStep : r + c * O ^ 2 ≤ c * W_grp ^ 2 + c * O ^ 2 :=
    Nat.add_le_add_right hFloor (c * O ^ 2)
  have hAbsorb : r + c * O ^ 2 ≤ c * (W_grp + O) ^ 2 :=
    le_trans hStep hMulSquares
  have hFirst : r + c * O ^ 2 ≤ c * W_tot ^ 2 :=
    le_trans hAbsorb (Nat.mul_le_mul_left c hSumSq)
  exact ⟨hFirst, hFloor_tot⟩

/-- Alias `main` for `ECDLP.R1150.H2`. -/
theorem main (r c q C_q W_grp W_tot : Nat)
    (hFloor : r ≤ c * W_grp ^ 2)
    (hWork : W_grp + q * C_q ≤ W_tot) :
    r + c * (q * C_q) ^ 2 ≤ c * W_tot ^ 2 ∧
      r ≤ c * W_tot ^ 2 :=
  H2 r c q C_q W_grp W_tot hFloor hWork

end R1150
end ECDLP

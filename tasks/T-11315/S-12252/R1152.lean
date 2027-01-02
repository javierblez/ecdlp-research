import Mathlib.Tactic

/-!
# R1152 Step 2: `M`-Processor Parallel Elapsed-Time vs. Total-Work
Conservation (`ECDLP.R1152.H2`)

Target model: `M`-processor van Oorschot-Wiener parallel Pollard rho over
a prime-order subgroup `<P> ⊆ E(F_p)` of order `r`, where each processor
runs elapsed steps `T_wall` and pays distinguished-point halting tail
overhead `D`.  Total parallel work satisfies `M T_wall + M D ≤ W_tot`,
and the generic birthday collision bound is `r ≤ c (M T_wall)^2`.

`H2` proves the three frozen natural-number conservation bounds:

* `r + c (M D)^2 ≤ c W_tot^2` (tail overhead absorbed);
* `r ≤ c W_tot^2` (total-work floor);
* `r ≤ c M^2 T_wall^2` (elapsed-time floor, distinct from total work).

The birthday bound is an explicit hypothesis; no unconditional ECDLP
lower-bound or security claim is made.

Evidence status: **proved** algebraic work conservation (Lean 4, zero
`sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1152

/-- `ECDLP.R1152.H2`: parallel elapsed-time and total-work conservation
with distinguished-point tail overhead. -/
theorem H2 (r c M T_wall D W_tot : Nat)
    (hFloor : r ≤ c * (M * T_wall) ^ 2)
    (hWork : M * T_wall + M * D ≤ W_tot) :
    r + c * (M * D) ^ 2 ≤ c * W_tot ^ 2 ∧
      r ≤ c * W_tot ^ 2 ∧
      r ≤ c * M ^ 2 * T_wall ^ 2 := by
  set X : Nat := M * T_wall with hX
  set Y : Nat := M * D with hY
  have hElapsed : r ≤ c * M ^ 2 * T_wall ^ 2 := by
    have hEq : c * (M * T_wall) ^ 2 = c * M ^ 2 * T_wall ^ 2 := by ring
    rwa [hEq] at hFloor
  have hX_le_tot : X ≤ W_tot := by
    calc
      X ≤ X + Y := Nat.le_add_right X Y
      _ ≤ W_tot := hWork
  have hSq : X ^ 2 ≤ W_tot ^ 2 := Nat.pow_le_pow_left hX_le_tot 2
  have hTotFloor : r ≤ c * W_tot ^ 2 :=
    le_trans hFloor (Nat.mul_le_mul_left c hSq)
  have hSumSq : (X + Y) ^ 2 ≤ W_tot ^ 2 :=
    Nat.pow_le_pow_left hWork 2
  have hSquares : X ^ 2 + Y ^ 2 ≤ (X + Y) ^ 2 := by
    have hExp : (X + Y) ^ 2 = X ^ 2 + Y ^ 2 + 2 * X * Y := by ring
    rw [hExp]
    exact Nat.le_add_right _ _
  have hMulSquares : c * X ^ 2 + c * Y ^ 2 ≤ c * (X + Y) ^ 2 := by
    calc
      c * X ^ 2 + c * Y ^ 2 = c * (X ^ 2 + Y ^ 2) := by ring
      _ ≤ c * (X + Y) ^ 2 := Nat.mul_le_mul_left c hSquares
  have hStep : r + c * Y ^ 2 ≤ c * X ^ 2 + c * Y ^ 2 :=
    Nat.add_le_add_right hFloor (c * Y ^ 2)
  have hAbsorb : r + c * Y ^ 2 ≤ c * (X + Y) ^ 2 :=
    le_trans hStep hMulSquares
  have hTail : r + c * Y ^ 2 ≤ c * W_tot ^ 2 :=
    le_trans hAbsorb (Nat.mul_le_mul_left c hSumSq)
  have hTail' : r + c * (M * D) ^ 2 ≤ c * W_tot ^ 2 := by
    simpa [hY] using hTail
  exact ⟨hTail', hTotFloor, hElapsed⟩

/-- Alias `main` for `ECDLP.R1152.H2`. -/
theorem main (r c M T_wall D W_tot : Nat)
    (hFloor : r ≤ c * (M * T_wall) ^ 2)
    (hWork : M * T_wall + M * D ≤ W_tot) :
    r + c * (M * D) ^ 2 ≤ c * W_tot ^ 2 ∧
      r ≤ c * W_tot ^ 2 ∧
      r ≤ c * M ^ 2 * T_wall ^ 2 :=
  H2 r c M T_wall D W_tot hFloor hWork

end R1152
end ECDLP

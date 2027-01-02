import Mathlib.Tactic

/-!
# R1152: Distinguished-Point Collision Extraction, Parallel Elapsed-Time /
# Work Conservation, and Total-Work Collapse
# (`ECDLP.R1152.H1`, `H2`, `H3`, `main`)

Target model: general prime-field elliptic curves
`E/F_p : y^2 = x^3 + a x + b` (`p > 3`, `4a^3 + 27b^2 ≠ 0 mod p`) with
prime-order subgroup `<P>` of order `r` and target `Q = [n]P`.
`M`-processor van Oorschot-Wiener parallel distinguished-point Pollard rho
has per-processor elapsed time `T_wall`, distinguished-point tail overhead
`D` per processor, and total parallel work `W_tot`.

* `H1` proves distinguished-point collision extraction modulo `r`.
* `H2` proves parallel work conservation and overhead absorption.
* `H3` collapses constant-success-factor `c≤2` and bounded-processor
  `M≤M0` to total-work and elapsed-time square-root bounds.
* `main` composes `H1`, `H2`, and `H3`.

All proofs are algebraic/natural-number accounting from the explicitly
supplied birthday and collision hypotheses; no unconditional ECDLP
lower-bound or security claim is made.

Evidence status: **proved** algebraic extraction/conservation/collapse
(Lean 4, zero `sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1152

/-- `ECDLP.R1152.H1`: distinguished-point collision extraction modulo `r`. -/
theorem H1 (rm a1 b1 a2 b2 n Delta_inv : Int)
    (hcol : rm ∣ (a1 + b1 * n) - (a2 + b2 * n))
    (hinv : rm ∣ (b2 - b1) * Delta_inv - 1) :
    rm ∣ (a1 - a2) * Delta_inv - n := by
  have hrel : rm ∣ (a1 - a2) - (b2 - b1) * n := by
    have hid : (a1 - a2) - (b2 - b1) * n =
        (a1 + b1 * n) - (a2 + b2 * n) := by ring
    rwa [hid]
  have hrel_mul : rm ∣ ((a1 - a2) - (b2 - b1) * n) * Delta_inv :=
    dvd_mul_of_dvd_left hrel Delta_inv
  have hinv_mul : rm ∣ ((b2 - b1) * Delta_inv - 1) * n :=
    dvd_mul_of_dvd_left hinv n
  have hsum := dvd_add hrel_mul hinv_mul
  have hid : (a1 - a2) * Delta_inv - n =
      ((a1 - a2) - (b2 - b1) * n) * Delta_inv +
        ((b2 - b1) * Delta_inv - 1) * n := by ring
  rwa [hid]

/-- `ECDLP.R1152.H2`: `M`-processor parallel elapsed-time vs total-work
conservation. -/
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

/-- `ECDLP.R1152.H3`: constant-success-factor and bounded-processor
total-work / elapsed-time collapse. -/
theorem H3 (r c M M0 T_wall W_tot : Nat)
    (hc : c ≤ 2)
    (hM : M ≤ M0)
    (hTot : r ≤ c * W_tot ^ 2)
    (hElapsed : r ≤ c * M ^ 2 * T_wall ^ 2) :
    r ≤ 2 * W_tot ^ 2 ∧ r ≤ 2 * M0 ^ 2 * T_wall ^ 2 := by
  have hFirst : r ≤ 2 * W_tot ^ 2 := by
    have hcW : c * W_tot ^ 2 ≤ 2 * W_tot ^ 2 :=
      Nat.mul_le_mul_right (W_tot ^ 2) hc
    exact le_trans hTot hcW
  have hMSq : M ^ 2 ≤ M0 ^ 2 := Nat.pow_le_pow_left hM 2
  have hMul : c * M ^ 2 ≤ 2 * M0 ^ 2 := by
    calc
      c * M ^ 2 ≤ 2 * M ^ 2 := Nat.mul_le_mul_right (M ^ 2) hc
      _ = M ^ 2 * 2 := by ring
      _ ≤ M0 ^ 2 * 2 := Nat.mul_le_mul_right 2 hMSq
      _ = 2 * M0 ^ 2 := by ring
  have hScaled : c * M ^ 2 * T_wall ^ 2 ≤
      2 * M0 ^ 2 * T_wall ^ 2 := by
    calc
      c * M ^ 2 * T_wall ^ 2 = (c * M ^ 2) * T_wall ^ 2 := by ring
      _ ≤ (2 * M0 ^ 2) * T_wall ^ 2 :=
        Nat.mul_le_mul_right (T_wall ^ 2) hMul
      _ = 2 * M0 ^ 2 * T_wall ^ 2 := by ring
  have hSecond : r ≤ 2 * M0 ^ 2 * T_wall ^ 2 :=
    le_trans hElapsed hScaled
  exact ⟨hFirst, hSecond⟩

/-- Composed `ECDLP.R1152.main`: `H1`, `H2`, and `H3` together. -/
theorem main (r c M M0 T_wall D W_tot : Nat)
    (hc : c ≤ 2) (hM : M ≤ M0)
    (hFloor : r ≤ c * (M * T_wall) ^ 2)
    (hWork : M * T_wall + M * D ≤ W_tot)
    (rm a1 b1 a2 b2 n Delta_inv : Int)
    (hcol : rm ∣ (a1 + b1 * n) - (a2 + b2 * n))
    (hinv : rm ∣ (b2 - b1) * Delta_inv - 1) :
    rm ∣ (a1 - a2) * Delta_inv - n ∧
      (r + c * (M * D) ^ 2 ≤ c * W_tot ^ 2 ∧
        r ≤ c * W_tot ^ 2 ∧
        r ≤ c * M ^ 2 * T_wall ^ 2) ∧
      (r ≤ 2 * W_tot ^ 2 ∧ r ≤ 2 * M0 ^ 2 * T_wall ^ 2) := by
  have h1 := H1 rm a1 b1 a2 b2 n Delta_inv hcol hinv
  have h2 := H2 r c M T_wall D W_tot hFloor hWork
  have h3 := H3 r c M M0 T_wall W_tot hc hM h2.2.1 h2.2.2
  exact ⟨h1, h2, h3⟩

end R1152
end ECDLP

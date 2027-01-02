import Mathlib.Tactic

namespace ECDLP
namespace R1134

/-! # R1134 Step 3: Zero-leakage and bounded-leakage collapse (`ECDLP.R1134.H3`)

General prime-field setting (exact model assumptions, evidence status:
proved algebraic/work-conservation implication):
* $E/\mathbb{F}_p : y^2=x^3+ax+b$ ($p>3$, $4a^3+27b^2\not\equiv0\pmod p$)
  with prime-order subgroup of order $r$.
* Leaking `b_leak` bits of $n=\log_P(Q)$ reduces the residual search space
  to `R_rem` with `2^b_leak * R_rem >= r`.
* Residual work `W_rem^2 >= R_rem` and a meet-in-the-middle split
  `L * R >= R_rem`, `W1 >= L`, `W2 >= R`, `W_tot >= W1 + W2`.

`H3` proves:
* zero leakage `b_leak = 0` (`2^0 = 1`) collapses to `W_rem^2 >= r` and
  `W_tot^2 >= 4r`;
* bounded leakage `b_leak <= c` enforces `2^c * W_rem^2 >= r` and
  `2^c * W_tot^2 >= 4r`.
-/

lemma four_mul_le_sq_add (W1 W2 : Nat) : 4 * W1 * W2 <= (W1 + W2) ^ 2 := by
  rcases le_total W1 W2 with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hEq : 4 * W1 * (W1 + d) + d ^ 2 = (W1 + (W1 + d)) ^ 2 := by ring
    rw [← hEq]
    exact Nat.le_add_right _ _
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hEq : 4 * (W2 + d) * W2 + d ^ 2 = ((W2 + d) + W2) ^ 2 := by ring
    rw [← hEq]
    exact Nat.le_add_right _ _

/-- `ECDLP.R1134.H3`: zero-leakage collapse and bounded-leakage conservation. -/
theorem H3 (r b_leak c R_rem L R W1 W2 W_rem W_tot : Nat)
    (hleak : b_leak <= c)
    (hcover : 2 ^ b_leak * R_rem >= r)
    (hrem : W_rem ^ 2 >= R_rem)
    (hLR : L * R >= R_rem)
    (hW1 : W1 >= L)
    (hW2 : W2 >= R)
    (hW : W_tot >= W1 + W2) :
    (b_leak = 0 -> W_rem ^ 2 >= r ∧ W_tot ^ 2 >= 4 * r) ∧
      (2 ^ c * W_rem ^ 2 >= r ∧ 2 ^ c * W_tot ^ 2 >= 4 * r) := by
  -- Total work meets the MITM AM-GM floor 4*R_rem.
  have hprod : L * R <= W1 * W2 := Nat.mul_le_mul hW1 hW2
  have hRprod : R_rem <= W1 * W2 := le_trans hLR hprod
  have hamgm : 4 * W1 * W2 <= (W1 + W2) ^ 2 :=
    four_mul_le_sq_add W1 W2
  have hsq : (W1 + W2) ^ 2 <= W_tot ^ 2 :=
    Nat.pow_le_pow_left hW 2
  have h4R : 4 * R_rem <= W_tot ^ 2 := by
    have h4 : 4 * R_rem <= 4 * W1 * W2 := by
      have h := Nat.mul_le_mul_left 4 hRprod
      -- 4*(W1*W2) = 4*W1*W2
      simpa [Nat.mul_assoc] using h
    exact le_trans h4 (le_trans hamgm hsq)
  have h2pow_le' : 2 ^ b_leak <= 2 ^ c := by
    exact pow_le_pow_right₀ (by norm_num : (1 : Nat) <= 2) hleak
  -- Bounded leakage conclusions.
  have hbound_rem : 2 ^ c * W_rem ^ 2 >= r := by
    have h1 : r <= 2 ^ b_leak * R_rem := hcover
    have h2 : 2 ^ b_leak * R_rem <= 2 ^ b_leak * W_rem ^ 2 :=
      Nat.mul_le_mul_left (2 ^ b_leak) hrem
    have h3 : 2 ^ b_leak * W_rem ^ 2 <= 2 ^ c * W_rem ^ 2 :=
      Nat.mul_le_mul_right (W_rem ^ 2) h2pow_le'
    exact le_trans h1 (le_trans h2 h3)
  have hbound_tot : 2 ^ c * W_tot ^ 2 >= 4 * r := by
    have h1 : 4 * r <= 4 * (2 ^ b_leak * R_rem) :=
      Nat.mul_le_mul_left 4 hcover
    have h4eq : 4 * (2 ^ b_leak * R_rem) = 2 ^ b_leak * (4 * R_rem) := by ring
    have h2 : 2 ^ b_leak * (4 * R_rem) <= 2 ^ b_leak * W_tot ^ 2 :=
      Nat.mul_le_mul_left (2 ^ b_leak) h4R
    have h3 : 2 ^ b_leak * W_tot ^ 2 <= 2 ^ c * W_tot ^ 2 :=
      Nat.mul_le_mul_right (W_tot ^ 2) h2pow_le'
    exact le_trans h1 (le_trans (le_of_eq h4eq) (le_trans h2 h3))
  refine ⟨?_, hbound_rem, hbound_tot⟩
  -- Zero leakage b_leak = 0: 2^0 = 1.
  intro hb0
  subst b_leak
  have hcover0 : R_rem >= r := by simpa using hcover
  have hrem0 : W_rem ^ 2 >= r := le_trans hcover0 hrem
  have htot0 : W_tot ^ 2 >= 4 * r := by
    have h4 : 4 * r <= 4 * R_rem := Nat.mul_le_mul_left 4 hcover0
    exact le_trans h4 h4R
  exact ⟨hrem0, htot0⟩

/-- `main` alias for `H3`. -/
theorem main (r b_leak c R_rem L R W1 W2 W_rem W_tot : Nat)
    (hleak : b_leak <= c)
    (hcover : 2 ^ b_leak * R_rem >= r)
    (hrem : W_rem ^ 2 >= R_rem)
    (hLR : L * R >= R_rem)
    (hW1 : W1 >= L)
    (hW2 : W2 >= R)
    (hW : W_tot >= W1 + W2) :
    (b_leak = 0 -> W_rem ^ 2 >= r ∧ W_tot ^ 2 >= 4 * r) ∧
      (2 ^ c * W_rem ^ 2 >= r ∧ 2 ^ c * W_tot ^ 2 >= 4 * r) :=
  H3 r b_leak c R_rem L R W1 W2 W_rem W_tot
    hleak hcover hrem hLR hW1 hW2 hW

end R1134
end ECDLP

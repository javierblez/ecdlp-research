import Mathlib
import Mathlib.Tactic

/-! ECDLP.R1111: Low-Hamming-Weight / Signed-Digit Meet-in-the-Middle
    (Coppersmith-Stinson) Reduction Barrier.

    Step 1 (ECDLP.R1111.H1): AM-GM meet-in-the-middle space-time product
    conservation.

    Model: an unknown scalar splits as `n = n1 + n2` across two combinatorial
    half-spaces of sizes `S1, S2 >= 1`. A meet-in-the-middle algorithm builds a
    baby-step table of size `B` and takes `G` giant steps with
    `B * G >= S1 * S2` (the combinatorial half-space splitting assumption) and
    total work `W = B + G`. We prove the barrier `W^2 >= 4 * S1 * S2`, and in
    the balanced case `S1 = S2 = S`, both `W^2 >= 4 * S^2` and `W >= 2 * S`. -/

namespace ECDLP.R1111

/-- AM-GM space-time product conservation for meet-in-the-middle.

Any nonnegative `B, G` with `B * G >= S1 * S2` and total work `W = B + G`
satisfies `W^2 >= 4 * S1 * S2`. -/
theorem H1_amgm (B G S1 S2 : ℕ) (hBG : B * G ≥ S1 * S2) :
    (B + G) * (B + G) ≥ 4 * S1 * S2 := by
  have h4 : 4 * (B * G) ≤ (B + G) * (B + G) := by
    nlinarith [sq_nonneg (B - G : ℤ)]
  have hmul : 4 * (S1 * S2) ≤ 4 * (B * G) := by
    exact Nat.mul_le_mul_left 4 hBG
  have heq : 4 * S1 * S2 = 4 * (S1 * S2) := by ring
  rw [heq]
  exact le_trans hmul h4

/-- Balanced case squared floor: if `S1 = S2 = S`, then `W^2 >= 4 * S^2`. -/
theorem H1_balanced_sq (B G S : ℕ) (hBG : B * G ≥ S * S) :
    (B + G) * (B + G) ≥ 4 * S * S := by
  have h := H1_amgm B G S S hBG
  have heq : 4 * S * S = 4 * S * S := rfl
  exact h

/-- Balanced case square-root floor: if `S1 = S2 = S`, then `W >= 2 * S`. -/
theorem H1_balanced (B G S : ℕ) (hBG : B * G ≥ S * S) :
    B + G ≥ 2 * S := by
  have hsq : (B + G) * (B + G) ≥ 4 * S * S := H1_balanced_sq B G S hBG
  have h2 : 4 * S * S = (2 * S) * (2 * S) := by ring
  rw [h2] at hsq
  by_contra hlt
  have hlt' : B + G < 2 * S := Nat.lt_of_not_ge hlt
  have hmono : (B + G) * (B + G) < (2 * S) * (2 * S) := by
    nlinarith
  exact (Nat.not_le_of_lt hmono) hsq

/-- Full `ECDLP.R1111.H1` conjunction: general AM-GM product floor together
with the balanced squared and linear floors. -/
theorem H1 (B G S1 S2 S : ℕ)
    (hBG : B * G ≥ S1 * S2) :
    ((B + G) * (B + G) ≥ 4 * S1 * S2) ∧
    (S1 = S → S2 = S → (B + G) * (B + G) ≥ 4 * S * S) ∧
    (S1 = S → S2 = S → B + G ≥ 2 * S) := by
  refine ⟨H1_amgm B G S1 S2 hBG, ?_, ?_⟩
  · intro h1 h2
    have hBG' : B * G ≥ S * S := by simpa [h1, h2] using hBG
    exact H1_balanced_sq B G S hBG'
  · intro h1 h2
    have hBG' : B * G ≥ S * S := by simpa [h1, h2] using hBG
    exact H1_balanced B G S hBG'

end ECDLP.R1111

/-- Root-level compatibility alias for `ECDLP.R1111.H1`. -/
theorem ECDLP_R1111_H1 (B G S1 S2 S : ℕ)
    (hBG : B * G ≥ S1 * S2) :
    ((B + G) * (B + G) ≥ 4 * S1 * S2) ∧
    (S1 = S → S2 = S → (B + G) * (B + G) ≥ 4 * S * S) ∧
    (S1 = S → S2 = S → B + G ≥ 2 * S) :=
  ECDLP.R1111.H1 B G S1 S2 S hBG

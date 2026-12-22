import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B33G_1

/-- Pollard-Rho Negation-Map Fruitless `2`-Cycle Exact Characterization, Zero-Progress Exponent
    Cancellation & Doubling-Step Escape Theorem over ANY `AddCommGroup G`. -/
theorem pollard_rho_negation_fruitless_2cycle {G : Type*} [AddCommGroup G]
    (S : G → G) (P Q : G) :
    ((P + S P = -Q ∧ Q + S Q = -P) ↔ (S P = S Q ∧ P + Q + S P = 0)) ∧
    (∀ (aP bP c d : ℤ),
      let aQ := -(aP + c);
      let bQ := -(bP + d);
      -(aQ + c) = aP ∧ -(bQ + d) = bP) ∧
    (P + Q + S P = 0 → (2 : ℤ) • P = Q → (3 : ℤ) • P + S P = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨h1, h2⟩
      have hsum : P + Q + S P = 0 := by
        calc P + Q + S P = (P + S P) + Q := by abel
          _ = -Q + Q := by rw [h1]
          _ = 0 := by abel
      have hsum2 : P + Q + S Q = 0 := by
        calc P + Q + S Q = (Q + S Q) + P := by abel
          _ = -P + P := by rw [h2]
          _ = 0 := by abel
      refine ⟨?_, hsum⟩
      calc S P = (P + Q + S P) - (P + Q) := by abel
        _ = 0 - (P + Q) := by rw [hsum]
        _ = (P + Q + S Q) - (P + Q) := by rw [hsum2]
        _ = S Q := by abel
    · rintro ⟨hs, hsum⟩
      constructor
      · calc P + S P = (P + Q + S P) - Q := by abel
          _ = 0 - Q := by rw [hsum]
          _ = -Q := by abel
      · calc Q + S Q = (P + Q + S P) - P := by rw [← hs]; abel
          _ = 0 - P := by rw [hsum]
          _ = -P := by abel
  · intro aP bP c d; dsimp only; constructor <;> ring
  · intro hsum h2P
    have h3 : (3 : ℤ) • P = P + (2 : ℤ) • P := by
      calc (3 : ℤ) • P = ((1 : ℤ) + 2) • P := rfl
        _ = (1 : ℤ) • P + (2 : ℤ) • P := add_zsmul P 1 2
        _ = P + (2 : ℤ) • P := by rw [one_zsmul]
    rw [h3, h2P]; exact hsum

end B33G_1

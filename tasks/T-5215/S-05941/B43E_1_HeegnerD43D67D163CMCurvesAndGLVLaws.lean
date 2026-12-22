import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B43E_1

def jInv {F : Type*} [Field F] (A B : F) : F :=
  1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2)

/-- Heegner Class-Number-1 CM Curves `D = -43` (`j = -960^3`), `D = -67` (`j = -5280^3`), and
    `D = -163` (`j = -640320^3`) Exact Short-Weierstrass Models & Discriminant Certificates. -/
theorem heegner_d43_d67_d163_cm_curves {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h43 : (43 : F) ≠ 0) (h67 : (67 : F) ≠ 0) (h163 : (163 : F) ≠ 0) :
    (4 * (-3440 : F) ^ 3 + 27 * (77658 : F) ^ 2 = 4 * 43 ^ 3 ∧
     jInv (-3440 : F) 77658 = -(960 : F) ^ 3) ∧
    (4 * (-29480 : F) ^ 3 + 27 * (1948226 : F) ^ 2 = 4 * 67 ^ 3 ∧
     jInv (-29480 : F) 1948226 = -(5280 : F) ^ 3) ∧
    (4 * (-8697680 : F) ^ 3 + 27 * (9873093538 : F) ^ 2 = 4 * 163 ^ 3 ∧
     jInv (-8697680 : F) 9873093538 = -(640320 : F) ^ 3) := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
  have hΔ43 : 4 * (-3440 : F) ^ 3 + 27 * (77658 : F) ^ 2 ≠ 0 := by
    rw [show 4 * (-3440 : F) ^ 3 + 27 * (77658 : F) ^ 2 = 4 * 43 ^ 3 by ring]
    exact mul_ne_zero h4 (pow_ne_zero 3 h43)
  have hΔ67 : 4 * (-29480 : F) ^ 3 + 27 * (1948226 : F) ^ 2 ≠ 0 := by
    rw [show 4 * (-29480 : F) ^ 3 + 27 * (1948226 : F) ^ 2 = 4 * 67 ^ 3 by ring]
    exact mul_ne_zero h4 (pow_ne_zero 3 h67)
  have hΔ163 : 4 * (-8697680 : F) ^ 3 + 27 * (9873093538 : F) ^ 2 ≠ 0 := by
    rw [show 4 * (-8697680 : F) ^ 3 + 27 * (9873093538 : F) ^ 2 = 4 * 163 ^ 3 by ring]
    exact mul_ne_zero h4 (pow_ne_zero 3 h163)
  refine ⟨⟨by ring, ?_⟩, ⟨by ring, ?_⟩, ⟨by ring, ?_⟩⟩
  · unfold jInv; rw [div_eq_iff hΔ43]; ring
  · unfold jInv; rw [div_eq_iff hΔ67]; ring
  · unfold jInv; rw [div_eq_iff hΔ163]; ring

/-- Universal Heegner Odd-Discriminant GLV Ring Law (`φ^2 - φ + [k] = 0`, covering `k = 11, 17, 41`)
    in ANY `AddCommGroup G`. -/
theorem heegner_universal_glv_cubic_law {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (k : ℤ) (hchar : ∀ Q : G, φ (φ Q) - φ Q + k • Q = 0) :
    ∀ Q : G, φ (φ Q) - φ Q = (-k) • Q ∧
      φ (φ (φ Q)) = (1 - k) • φ Q - k • Q := by
  intro Q
  have h1 : φ (φ Q) - φ Q = (-k) • Q := by
    have h := congrArg (fun x => x - k • Q) (hchar Q)
    calc φ (φ Q) - φ Q = φ (φ Q) - φ Q + k • Q - k • Q := by abel
      _ = 0 - k • Q := h
      _ = (-k) • Q := by rw [neg_zsmul]; abel
  refine ⟨h1, ?_⟩
  have h2 := hchar (φ Q)
  have h3 := hchar Q
  calc φ (φ (φ Q)) = (φ (φ (φ Q)) - φ (φ Q) + k • φ Q) + (φ (φ Q) - φ Q + k • Q)
        + (1 - k) • φ Q - k • Q := by rw [sub_zsmul, one_zsmul]; abel
    _ = 0 + 0 + (1 - k) • φ Q - k • Q := by rw [h2, h3]
    _ = (1 - k) • φ Q - k • Q := by abel

end B43E_1

import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B28G_2

def cmEndo {G : Type*} [AddCommGroup G] (φ : G →+ G) (a b : ℤ) (P : G) : G :=
  a • P + b • φ P

def cmConj {G : Type*} [AddCommGroup G] (φ : G →+ G) (a b : ℤ) (P : G) : G :=
  (a - b) • P - b • φ P

/-- Complete `j = 0` CM Endomorphism Ring Composition, Trace-Norm Duality, General Cayley-Hamilton
    Characteristic Equation, and `√(-3)^2 = [-3]` Theorem over ANY `AddCommGroup G`. -/
theorem j0_cm_endo_cayley_hamilton {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcyc : ∀ Q : G, φ (φ Q) + φ Q + Q = 0)
    (a b c d : ℤ) (P : G) :
    (cmEndo φ a b (cmEndo φ c d P) = cmEndo φ (a * c - b * d) (a * d + b * c - b * d) P) ∧
    (cmEndo φ a b P + cmConj φ a b P = (2 * a - b) • P) ∧
    (cmEndo φ a b (cmConj φ a b P) = (a ^ 2 - a * b + b ^ 2) • P) ∧
    (cmEndo φ a b (cmEndo φ a b P) - (2 * a - b) • cmEndo φ a b P +
      (a ^ 2 - a * b + b ^ 2) • P = 0) ∧
    (cmEndo φ 1 2 (cmEndo φ 1 2 P) = (-3 : ℤ) • P) := by
  have hφ2 : φ (φ P) = -φ P - P := by
    have h := congrArg (fun x => x - φ P - P) (hcyc P)
    calc φ (φ P) = φ (φ P) + φ P + P - φ P - P := by abel
      _ = 0 - φ P - P := h
      _ = -φ P - P := by abel
  have hcomp : ∀ x y z w : ℤ,
      cmEndo φ x y (cmEndo φ z w P) = cmEndo φ (x * z - y * w) (x * w + y * z - y * w) P := by
    intro x y z w
    unfold cmEndo
    rw [zsmul_add, map_add, map_zsmul, map_zsmul, zsmul_add, hφ2]
    rw [← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [zsmul_sub, zsmul_neg, sub_zsmul, sub_zsmul, add_zsmul]
    abel
  refine ⟨hcomp a b c d, ?_, ?_, ?_, ?_⟩
  · unfold cmEndo cmConj
    have h2 : (2 * a - b) • P = a • P + (a - b) • P := by
      rw [← add_zsmul]; congr 1; ring
    rw [h2]; abel
  · have hcc : cmConj φ a b P = cmEndo φ (a - b) (-b) P := by
      unfold cmConj cmEndo; rw [neg_zsmul, sub_eq_add_neg]
    rw [hcc, hcomp]
    unfold cmEndo
    have h1 : a * (a - b) - b * -b = a ^ 2 - a * b + b ^ 2 := by ring
    have h2 : a * -b + b * (a - b) - b * -b = 0 := by ring
    rw [h1, h2, zero_zsmul, add_zero]
  · rw [hcomp a b a b]
    unfold cmEndo
    rw [zsmul_add, ← mul_zsmul, ← mul_zsmul]
    have hcoeff1 : (a * a - b * b) - (2 * a - b) * a + (a ^ 2 - a * b + b ^ 2) = 0 := by ring
    have hcoeff2 : (a * b + b * a - b * b) - (2 * a - b) * b = 0 := by ring
    have hp1 : (a * a - b * b) • P - ((2 * a - b) * a) • P + (a ^ 2 - a * b + b ^ 2) • P = 0 := by
      rw [sub_eq_add_neg, ← sub_zsmul, ← add_zsmul, hcoeff1, zero_zsmul]
    have hp2 : (a * b + b * a - b * b) • φ P - ((2 * a - b) * b) • φ P = 0 := by
      rw [sub_eq_add_neg, ← sub_zsmul, hcoeff2, zero_zsmul]
    calc ((a * a - b * b) • P + (a * b + b * a - b * b) • φ P) -
          (((2 * a - b) * a) • P + ((2 * a - b) * b) • φ P) + (a ^ 2 - a * b + b ^ 2) • P
        = ((a * a - b * b) • P - ((2 * a - b) * a) • P + (a ^ 2 - a * b + b ^ 2) • P) +
          ((a * b + b * a - b * b) • φ P - ((2 * a - b) * b) • φ P) := by abel
      _ = 0 + 0 := by rw [hp1, hp2]
      _ = 0 := add_zero 0
  · rw [hcomp 1 2 1 2]
    unfold cmEndo
    have h1 : (1 : ℤ) * 1 - 2 * 2 = -3 := by ring
    have h2 : (1 : ℤ) * 2 + 2 * 1 - 2 * 2 = 0 := by ring
    rw [h1, h2, zero_zsmul, add_zero]

end B28G_2

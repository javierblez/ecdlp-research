import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Ring

namespace B19G_1

/-- Asymmetric-pairing Decisional Bilinear Diffie-Hellman (DBDH) tuple predicate:
    `(A, B, C, T) = (a•P1, b•P2, c•P1, (a*b*c)•e(P1, P2))`. -/
def IsDBDH {F G1 G2 GT : Type*} [Field F]
    [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    [Module F G1] [Module F G2] [Module F GT]
    (e : G1 →+ G2 →+ GT) (P1 : G1) (P2 : G2) (A : G1) (B : G2) (C : G1) (T : GT) : Prop :=
  ∃ a b c : F, A = a • P1 ∧ B = b • P2 ∧ C = c • P1 ∧ T = (a * b * c) • e P1 P2

/-- Bidirectional Decisional Bilinear Diffie-Hellman (DBDH) Random Self-Reducibility over ANY
    scalar field `F` and bilinear pairing `e : G1 →+ G2 →+ GT`:
    for ANY nonzero `r1, r2, r3 : F`, rerandomizing `(A, B, C, T) ↦ (r1•A, r2•B, r3•C, (r1*r2*r3)•T)`
    preserves DBDH tuples if and only if the input is a DBDH tuple (worst-case = average-case!). -/
theorem dbdh_random_self_reducibility {F G1 G2 GT : Type*} [Field F]
    [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    [Module F G1] [Module F G2] [Module F GT]
    (e : G1 →+ G2 →+ GT) (P1 : G1) (P2 : G2) (A : G1) (B : G2) (C : G1) (T : GT)
    (r1 r2 r3 : F) (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) (h3 : r3 ≠ 0) :
    IsDBDH (F := F) e P1 P2 (r1 • A) (r2 • B) (r3 • C) ((r1 * r2 * r3) • T) ↔
      IsDBDH (F := F) e P1 P2 A B C T := by
  constructor
  · rintro ⟨a', b', c', hA', hB', hC', hT'⟩
    refine ⟨r1⁻¹ * a', r2⁻¹ * b', r3⁻¹ * c', ?_, ?_, ?_, ?_⟩
    · calc A = (r1⁻¹ * r1) • A := by rw [inv_mul_cancel₀ h1, one_smul]
        _ = r1⁻¹ • (r1 • A) := by rw [mul_smul]
        _ = r1⁻¹ • (a' • P1) := by rw [hA']
        _ = (r1⁻¹ * a') • P1 := by rw [smul_smul]
    · calc B = (r2⁻¹ * r2) • B := by rw [inv_mul_cancel₀ h2, one_smul]
        _ = r2⁻¹ • (r2 • B) := by rw [mul_smul]
        _ = r2⁻¹ • (b' • P2) := by rw [hB']
        _ = (r2⁻¹ * b') • P2 := by rw [smul_smul]
    · calc C = (r3⁻¹ * r3) • C := by rw [inv_mul_cancel₀ h3, one_smul]
        _ = r3⁻¹ • (r3 • C) := by rw [mul_smul]
        _ = r3⁻¹ • (c' • P1) := by rw [hC']
        _ = (r3⁻¹ * c') • P1 := by rw [smul_smul]
    · have h123 : r1 * r2 * r3 ≠ 0 := mul_ne_zero (mul_ne_zero h1 h2) h3
      calc T = ((r1 * r2 * r3)⁻¹ * (r1 * r2 * r3)) • T := by rw [inv_mul_cancel₀ h123, one_smul]
        _ = (r1 * r2 * r3)⁻¹ • ((r1 * r2 * r3) • T) := by rw [mul_smul]
        _ = (r1 * r2 * r3)⁻¹ • ((a' * b' * c') • e P1 P2) := by rw [hT']
        _ = ((r1 * r2 * r3)⁻¹ * (a' * b' * c')) • e P1 P2 := by rw [smul_smul]
        _ = (r1⁻¹ * a' * (r2⁻¹ * b') * (r3⁻¹ * c')) • e P1 P2 := by
            congr 1; rw [mul_inv, mul_inv]; ring
  · rintro ⟨a, b, c, hA, hB, hC, hT⟩
    refine ⟨r1 * a, r2 * b, r3 * c, ?_, ?_, ?_, ?_⟩
    · rw [hA, smul_smul]
    · rw [hB, smul_smul]
    · rw [hC, smul_smul]
    · rw [hT, smul_smul]; congr 1; ring

end B19G_1

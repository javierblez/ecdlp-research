import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Ring

namespace B23D_2

/-- `j = 0` Bilinear Pairing CM-Eigenvalue Transfer & Eisenstein-Product Theorem over ANY
    `CommRing R` and bilinear pairing `e : G1 →+ G2 →+ GT`:
    whenever `φ_1 P = λ • P`, `φ_2 Q = λ • Q`, and `λ^2 + λ + 1 = 0`:
    1. **Adjoint Transfer**: `e (φ_1 P) Q = e P (φ_2 Q)`.
    2. **Cyclotomic Pairing Law**: `e (φ_1 P) (φ_2 Q) + e (φ_1 P) Q + e P Q = 0`.
    3. **Order-3 Cancellation**: `e (φ_1^[2] P) (φ_2 Q) = e P Q`.
    4. **Eisenstein Multiplication in `GT`**:
       `e (k1•P + k2•φ_1 P) (l1•Q + l2•φ_2 Q) = (k1*l1 - k2*l2)•e P Q + (k1*l2 + k2*l1 - k2*l2)•e (φ_1 P) Q`! -/
theorem j0_pairing_cm_eigenvalue_transfer {R G1 G2 GT : Type*} [CommRing R]
    [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    [Module R G1] [Module R G2] [Module R GT]
    (e : G1 →+ G2 →+ GT)
    (heL : ∀ (c : R) (P : G1) (Q : G2), e (c • P) Q = c • e P Q)
    (heR : ∀ (c : R) (P : G1) (Q : G2), e P (c • Q) = c • e P Q)
    (φ1 : G1 →+ G1) (φ2 : G2 →+ G2)
    (hφ1_lin : ∀ (c : R) (X : G1), φ1 (c • X) = c • φ1 X)
    (P : G1) (Q : G2) (lam k1 k2 l1 l2 : R)
    (h1 : φ1 P = lam • P) (h2 : φ2 Q = lam • Q) (hlam : lam ^ 2 + lam + 1 = 0) :
    (e (φ1 P) Q = e P (φ2 Q)) ∧
    (e (φ1 P) (φ2 Q) + e (φ1 P) Q + e P Q = 0) ∧
    (e (φ1^[2] P) (φ2 Q) = e P Q) ∧
    (e (k1 • P + k2 • φ1 P) (l1 • Q + l2 • φ2 Q) =
      (k1 * l1 - k2 * l2) • e P Q + (k1 * l2 + k2 * l1 - k2 * l2) • e (φ1 P) Q) := by
  have hlam2 : lam ^ 2 = -lam - 1 := by
    calc lam ^ 2 = (lam ^ 2 + lam + 1) - lam - 1 := by ring
      _ = 0 - lam - 1 := by rw [hlam]
      _ = -lam - 1 := by ring
  have hlam3 : lam ^ 3 = 1 := by
    calc lam ^ 3 = (lam - 1) * (lam ^ 2 + lam + 1) + 1 := by ring
      _ = (lam - 1) * 0 + 1 := by rw [hlam]
      _ = 1 := by ring
  have hφ1_2 : φ1^[2] P = (lam ^ 2) • P := by
    change φ1 (φ1 P) = (lam ^ 2) • P
    rw [h1, hφ1_lin, h1, smul_smul, sq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, h2, heL, heR]
  · rw [h1, h2, heL, heR, heL, smul_smul, ← sq]
    calc (lam ^ 2) • e P Q + lam • e P Q + e P Q
        = (lam ^ 2) • e P Q + lam • e P Q + (1 : R) • e P Q := by rw [one_smul]
      _ = (lam ^ 2 + lam + 1) • e P Q := by rw [add_smul, add_smul]
      _ = (0 : R) • e P Q := by rw [hlam]
      _ = 0 := zero_smul _ _
  · rw [hφ1_2, h2, heL, heR, smul_smul]
    calc (lam ^ 2 * lam) • e P Q = (lam ^ 3) • e P Q := by congr 1; ring
      _ = (1 : R) • e P Q := by rw [hlam3]
      _ = e P Q := one_smul _ _
  · have hL : k1 • P + k2 • φ1 P = (k1 + k2 * lam) • P := by
      rw [h1, smul_smul, ← add_smul]
    have hR : l1 • Q + l2 • φ2 Q = (l1 + l2 * lam) • Q := by
      rw [h2, smul_smul, ← add_smul]
    rw [hL, hR, heL, heR, smul_smul, h1, heL, smul_smul, ← add_smul]
    congr 1
    calc (k1 + k2 * lam) * (l1 + l2 * lam)
        = k1 * l1 + (k1 * l2 + k2 * l1) * lam + k2 * l2 * lam ^ 2 := by ring
      _ = k1 * l1 + (k1 * l2 + k2 * l1) * lam + k2 * l2 * (-lam - 1) := by rw [hlam2]
      _ = (k1 * l1 - k2 * l2) + (k1 * l2 + k2 * l1 - k2 * l2) * lam := by ring

end B23D_2

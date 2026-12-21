import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel

namespace B25H_2

/-- `j = 0` `G_6` Unit-Action Positive-Cone GLV Scalar Rotation Theorem in ANY `AddCommGroup G`
    with `φ(φ(P)) + φ(P) + P = 0`:
    for EVERY signed GLV scalar pair `(k1, k2) : ℤ × ℤ`, there exists a free `G_6`-rotated base point
    `Q ∈ {P, -P, φ P, -(φ P)}` and NON-NEGATIVE integers `m1 ≥ 0, m2 ≥ 0` such that
    `k1 • P + k2 • φ P = m1 • Q + m2 • φ Q`! -/
theorem j0_glv_positive_cone_rotation {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (P : G) (hcyc : φ (φ P) + φ P + P = 0) (k1 k2 : ℤ) :
    ∃ (Q : G) (m1 m2 : ℤ),
      (Q = P ∨ Q = -P ∨ Q = φ P ∨ Q = -(φ P)) ∧
      0 ≤ m1 ∧ 0 ≤ m2 ∧
      k1 • P + k2 • φ P = m1 • Q + m2 • φ Q := by
  have hφ2 : φ (φ P) = -φ P - P := by
    have h := congrArg (fun x => x - φ P - P) hcyc
    calc φ (φ P) = φ (φ P) + φ P + P - φ P - P := by abel
      _ = 0 - φ P - P := h
      _ = -φ P - P := by abel
  by_cases h1 : 0 ≤ k1
  · by_cases h2 : 0 ≤ k2
    · exact ⟨P, k1, k2, Or.inl rfl, h1, h2, rfl⟩
    · refine ⟨-(φ P), k1 - k2, k1, Or.inr (Or.inr (Or.inr rfl)), by omega, h1, ?_⟩
      rw [map_neg, hφ2, zsmul_neg, zsmul_neg, zsmul_sub, zsmul_neg, sub_zsmul]
      abel
  · by_cases h2 : 0 ≤ k2
    · refine ⟨φ P, k2 - k1, -k1, Or.inr (Or.inr (Or.inl rfl)), by omega, by omega, ?_⟩
      rw [hφ2, zsmul_sub, zsmul_neg, sub_zsmul, neg_zsmul, neg_zsmul]
      abel
    · refine ⟨-P, -k1, -k2, Or.inr (Or.inl rfl), by omega, by omega, ?_⟩
      rw [map_neg, zsmul_neg, zsmul_neg, neg_zsmul, neg_zsmul, neg_neg, neg_neg]

end B25H_2

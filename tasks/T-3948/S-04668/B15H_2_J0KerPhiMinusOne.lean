import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B15H_2

/-- Group-level `j = 0` CM endomorphism eigenvalue & degree-3 endomorphism theorem over ANY
    `AddCommGroup G` with `φ : G →+ G` satisfying `φ^2 + φ + id = 0`:
    (1) `φ(P) = P → 3 • P = 0` (fixed locus `ker(φ - id) ⊆ E[3]`, e.g., `(0, ±√b)`),
    (2) `φ(P) = -P → P = 0` (trivial `(-1)`-eigenspace), and
    (3) `(φ - id)^2(P) = (-3) • φ(P)` (certifying `φ - id` has exact degree 3, `√(-3) * unit`). -/
theorem j0_phi_fixed_and_sqrt_neg3 {G : Type*} [AddCommGroup G] (phi : G →+ G)
    (hchar : ∀ P : G, phi (phi P) + phi P + P = 0) (P : G) :
    (phi P = P → (3 : ℤ) • P = 0) ∧
    (phi P = -P → P = 0) ∧
    (phi (phi P - P) - (phi P - P) = (-3 : ℤ) • phi P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hfix
    have h := hchar P
    rw [hfix, hfix] at h
    have h3 : (3 : ℤ) • P = P + P + P := by
      have : (3 : ℤ) = 1 + 1 + 1 := rfl
      rw [this, add_zsmul, add_zsmul, one_zsmul]
    rw [h3]
    exact h
  · intro hneg
    have h := hchar P
    have h2 : phi (phi P) = P := by
      rw [hneg, map_neg, hneg, neg_neg]
    rw [h2, hneg] at h
    have hsimp : P + -P + P = P := by abel
    rwa [hsimp] at h
  · have h := hchar P
    have hphi2 : phi (phi P) = -(phi P) - P := by
      have := congrArg (· - phi P - P) h
      calc phi (phi P) = (phi (phi P) + phi P + P) - phi P - P := by abel
        _ = 0 - phi P - P := this
        _ = -(phi P) - P := by abel
    have h3 : (-3 : ℤ) • phi P = -(phi P) - phi P - phi P := by
      have : (-3 : ℤ) = -(1 + 1 + 1) := rfl
      rw [this, neg_zsmul, add_zsmul, add_zsmul, one_zsmul]
      abel
    rw [map_sub, hphi2, h3]
    abel

end B15H_2

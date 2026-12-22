import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B35H_2

def psiIter {G : Type*} [AddCommGroup G] (ψ : G →+ G) : ℕ → G → G
  | 0, Q => Q
  | k + 1, Q => ψ (psiIter ψ k Q)

private lemma psiIter_eq {G : Type*} [AddCommGroup G] (ψ : G →+ G) (u : ℤ) (Q : G)
    (hψ : ψ Q = u • Q) : ∀ k : ℕ, psiIter ψ k Q = (u ^ k) • Q := by
  intro k
  induction k with
  | zero => simp [psiIter]
  | succ j ih =>
    unfold psiIter
    rw [ih, map_zsmul, hψ, ← mul_zsmul]
    congr 1; ring

/-- Universal `BLS12` 4D & `BLS24` 8D `G_2` GLS Frobenius Cyclotomic Annihilator & 8-Limb-to-4-Limb
    Scalar Folding Theorem directly in ANY `AddCommGroup G`. -/
theorem bls12_4d_and_bls24_8d_gls_frobenius_folding {G : Type*} [AddCommGroup G]
    (ψ : G →+ G) (u : ℤ) (Q : G) (hψ : ψ Q = u • Q) :
    (∀ k : ℕ, psiIter ψ k Q = (u ^ k) • Q) ∧
    ((u ^ 4 - u ^ 2 + 1) • Q = 0 →
      psiIter ψ 4 Q - psiIter ψ 2 Q + Q = 0 ∧
      psiIter ψ 6 Q = -Q ∧
      ∀ d0 d1 d2 d3 d4 d5 d6 d7 : ℤ,
        (d0 + d1 * u + d2 * u ^ 2 + d3 * u ^ 3 + d4 * u ^ 4 + d5 * u ^ 5 + d6 * u ^ 6 + d7 * u ^ 7) • Q =
        (d0 - d4 - d6) • Q + (d1 - d5 - d7) • psiIter ψ 1 Q +
        (d2 + d4) • psiIter ψ 2 Q + (d3 + d5) • psiIter ψ 3 Q) ∧
    ((u ^ 8 - u ^ 4 + 1) • Q = 0 →
      psiIter ψ 8 Q - psiIter ψ 4 Q + Q = 0 ∧
      psiIter ψ 12 Q = -Q) := by
  have hiter := psiIter_eq ψ u Q hψ
  refine ⟨hiter, ?_, ?_⟩
  · intro hr12
    have h4 : psiIter ψ 4 Q - psiIter ψ 2 Q + Q = 0 := by
      rw [hiter 4, hiter 2]
      calc (u ^ 4) • Q - (u ^ 2) • Q + Q
          = (u ^ 4) • Q + (-(u ^ 2)) • Q + (1 : ℤ) • Q := by rw [neg_zsmul, one_zsmul]; abel
        _ = (u ^ 4 - u ^ 2 + 1) • Q := by rw [← add_zsmul, ← add_zsmul]; rfl
        _ = 0 := hr12
    have h6 : psiIter ψ 6 Q = -Q := by
      rw [hiter 6]
      have hpoly : u ^ 6 + 1 = (u ^ 2 + 1) * (u ^ 4 - u ^ 2 + 1) := by ring
      have hz : (u ^ 6 + 1) • Q = 0 := by rw [hpoly, mul_zsmul, hr12, zsmul_zero]
      have hsum : (u ^ 6) • Q + Q = 0 := by
        calc (u ^ 6) • Q + Q = (u ^ 6) • Q + (1 : ℤ) • Q := by rw [one_zsmul]
          _ = (u ^ 6 + 1) • Q := (add_zsmul Q _ _).symm
          _ = 0 := hz
      exact eq_neg_of_add_eq_zero_left hsum
    refine ⟨h4, h6, ?_⟩
    intro d0 d1 d2 d3 d4 d5 d6 d7
    rw [hiter 1, hiter 2, hiter 3]
    have hrhs : (d0 - d4 - d6) • Q + (d1 - d5 - d7) • (u ^ 1) • Q +
        (d2 + d4) • (u ^ 2) • Q + (d3 + d5) • (u ^ 3) • Q =
        ((d0 - d4 - d6) + (d1 - d5 - d7) * u + (d2 + d4) * u ^ 2 + (d3 + d5) * u ^ 3) • Q := by
      rw [← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← add_zsmul, ← add_zsmul]
      congr 1; ring
    rw [hrhs]
    have hdiff : (d0 + d1 * u + d2 * u ^ 2 + d3 * u ^ 3 + d4 * u ^ 4 + d5 * u ^ 5 + d6 * u ^ 6 + d7 * u ^ 7) =
        ((d0 - d4 - d6) + (d1 - d5 - d7) * u + (d2 + d4) * u ^ 2 + (d3 + d5) * u ^ 3) +
        (d4 + d5 * u + d6 * (u ^ 2 + 1) + d7 * (u ^ 3 + u)) * (u ^ 4 - u ^ 2 + 1) := by ring
    rw [hdiff, add_zsmul, mul_zsmul, hr12, zsmul_zero, add_zero]
  · intro hr24
    refine ⟨?_, ?_⟩
    · rw [hiter 8, hiter 4]
      calc (u ^ 8) • Q - (u ^ 4) • Q + Q
          = (u ^ 8) • Q + (-(u ^ 4)) • Q + (1 : ℤ) • Q := by rw [neg_zsmul, one_zsmul]; abel
        _ = (u ^ 8 - u ^ 4 + 1) • Q := by rw [← add_zsmul, ← add_zsmul]; rfl
        _ = 0 := hr24
    · rw [hiter 12]
      have hpoly : u ^ 12 + 1 = (u ^ 4 + 1) * (u ^ 8 - u ^ 4 + 1) := by ring
      have hz : (u ^ 12 + 1) • Q = 0 := by rw [hpoly, mul_zsmul, hr24, zsmul_zero]
      have hsum : (u ^ 12) • Q + Q = 0 := by
        calc (u ^ 12) • Q + Q = (u ^ 12) • Q + (1 : ℤ) • Q := by rw [one_zsmul]
          _ = (u ^ 12 + 1) • Q := (add_zsmul Q _ _).symm
          _ = 0 := hz
      exact eq_neg_of_add_eq_zero_left hsum

end B35H_2

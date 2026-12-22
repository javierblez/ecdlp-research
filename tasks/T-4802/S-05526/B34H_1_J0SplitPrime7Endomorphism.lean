import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B34H_1

def psi7 {G : Type*} [AddCommGroup G] (φ : G →+ G) (Q : G) : G := (3 : ℤ) • Q + φ Q
def psi7d {G : Type*} [AddCommGroup G] (φ : G →+ G) (Q : G) : G := (2 : ℤ) • Q - φ Q

/-- `j = 0` Split-Prime `l = 7` CM Endomorphism `[3 + ω]` Norm Duality, Cayley-Hamilton Equation
    & `E[7] = ker(ψ7) ⊕ ker(ψ7d)` Splitting Theorem over ANY `AddCommGroup G`. -/
theorem j0_split_prime_7_endomorphism_and_e7_split {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcyc : ∀ Q : G, φ (φ Q) + φ Q + Q = 0) :
    (∀ Q, psi7d φ (psi7 φ Q) = (7 : ℤ) • Q ∧ psi7 φ (psi7d φ Q) = (7 : ℤ) • Q ∧
      psi7 φ Q + psi7d φ Q = (5 : ℤ) • Q) ∧
    (∀ Q, psi7 φ (psi7 φ Q) - (5 : ℤ) • psi7 φ Q + (7 : ℤ) • Q = 0) ∧
    (∀ P, (7 : ℤ) • P = 0 →
      let P1 := (3 : ℤ) • psi7d φ P
      let P2 := (3 : ℤ) • psi7 φ P
      P = P1 + P2 ∧ psi7 φ P1 = 0 ∧ psi7d φ P2 = 0) ∧
    (∀ Q, (7 : ℤ) • Q = 0 → psi7 φ Q = 0 → psi7d φ Q = 0 → Q = 0) := by
  have hφ2 : ∀ Q : G, φ (φ Q) = -φ Q - Q := fun Q => by
    have h := congrArg (fun x => x - φ Q - Q) (hcyc Q)
    calc φ (φ Q) = φ (φ Q) + φ Q + Q - φ Q - Q := by abel
      _ = 0 - φ Q - Q := h
      _ = -φ Q - Q := by abel
  have h7_1 : ∀ Q : G, psi7d φ (psi7 φ Q) = (7 : ℤ) • Q := fun Q => by
    unfold psi7d psi7
    rw [zsmul_add, map_add, map_zsmul, hφ2 Q, ← mul_zsmul]
    have h61 : (2 * 3 : ℤ) • Q + Q = (7 : ℤ) • Q := by
      have : Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      conv_lhs => rhs; rw [this]
      rw [← add_zsmul]; rfl
    have h23 : (2 : ℤ) • φ Q - (3 : ℤ) • φ Q + φ Q = 0 := by
      calc (2 : ℤ) • φ Q - (3 : ℤ) • φ Q + φ Q
          = (2 : ℤ) • φ Q + (-3 : ℤ) • φ Q + (1 : ℤ) • φ Q := by
              rw [neg_zsmul, one_zsmul]; abel
        _ = ((2 : ℤ) + (-3 : ℤ) + (1 : ℤ)) • φ Q := by rw [add_zsmul, add_zsmul]
        _ = 0 := by simp
    calc (2 * 3 : ℤ) • Q + (2 : ℤ) • φ Q - ((3 : ℤ) • φ Q + (-φ Q - Q))
        = ((2 * 3 : ℤ) • Q + Q) + ((2 : ℤ) • φ Q - (3 : ℤ) • φ Q + φ Q) := by abel
      _ = (7 : ℤ) • Q + 0 := by rw [h61, h23]
      _ = (7 : ℤ) • Q := add_zero _
  have h7_2 : ∀ Q : G, psi7 φ (psi7d φ Q) = (7 : ℤ) • Q := fun Q => by
    unfold psi7 psi7d
    rw [zsmul_sub, map_sub, map_zsmul, hφ2 Q, ← mul_zsmul]
    have h61 : (3 * 2 : ℤ) • Q + Q = (7 : ℤ) • Q := by
      have : Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      conv_lhs => rhs; rw [this]
      rw [← add_zsmul]; rfl
    have h32 : -((3 : ℤ) • φ Q) + (2 : ℤ) • φ Q + φ Q = 0 := by
      have : φ Q = (1 : ℤ) • φ Q := (one_zsmul _).symm
      conv_lhs => rhs; rw [this]
      rw [← neg_zsmul, ← add_zsmul, ← add_zsmul]; simp
    calc (3 * 2 : ℤ) • Q - (3 : ℤ) • φ Q + ((2 : ℤ) • φ Q - (-φ Q - Q))
        = ((3 * 2 : ℤ) • Q + Q) + (-((3 : ℤ) • φ Q) + (2 : ℤ) • φ Q + φ Q) := by abel
      _ = (7 : ℤ) • Q + 0 := by rw [h61, h32]
      _ = (7 : ℤ) • Q := add_zero _
  have hsum : ∀ Q : G, psi7 φ Q + psi7d φ Q = (5 : ℤ) • Q := fun Q => by
    unfold psi7 psi7d
    have h32 : (3 : ℤ) • Q + (2 : ℤ) • Q = (5 : ℤ) • Q := by rw [← add_zsmul]; rfl
    calc (3 : ℤ) • Q + φ Q + ((2 : ℤ) • Q - φ Q) = (3 : ℤ) • Q + (2 : ℤ) • Q := by abel
      _ = (5 : ℤ) • Q := h32
  have hlin1 : ∀ (k : ℤ) (Q : G), psi7 φ (k • Q) = k • psi7 φ Q := fun k Q => by
    unfold psi7; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, mul_comm (3 : ℤ) k]
  have hlin2 : ∀ (k : ℤ) (Q : G), psi7d φ (k • Q) = k • psi7d φ Q := fun k Q => by
    unfold psi7d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, mul_comm (2 : ℤ) k]
  refine ⟨fun Q => ⟨h7_1 Q, h7_2 Q, hsum Q⟩, ?_, ?_, ?_⟩
  · intro Q
    have h1 := hsum (psi7 φ Q)
    rw [h7_1 Q] at h1
    calc psi7 φ (psi7 φ Q) - (5 : ℤ) • psi7 φ Q + (7 : ℤ) • Q
        = (psi7 φ (psi7 φ Q) + (7 : ℤ) • Q) - (5 : ℤ) • psi7 φ Q := by abel
      _ = (5 : ℤ) • psi7 φ Q - (5 : ℤ) • psi7 φ Q := by rw [h1]
      _ = 0 := sub_self _
  · intro P hP
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · calc P = (1 : ℤ) • P := (one_zsmul P).symm
        _ = ((3 : ℤ) * 5 + (-2 : ℤ) * 7) • P := by norm_num
        _ = (3 : ℤ) • ((5 : ℤ) • P) + (-2 : ℤ) • ((7 : ℤ) • P) := by
              rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = (3 : ℤ) • (psi7 φ P + psi7d φ P) + (-2 : ℤ) • 0 := by rw [← hsum P, hP]
        _ = (3 : ℤ) • psi7d φ P + (3 : ℤ) • psi7 φ P := by rw [zsmul_zero, add_zero, zsmul_add, add_comm]
    · rw [hlin1, h7_2, hP, zsmul_zero]
    · rw [hlin2, h7_1, hP, zsmul_zero]
  · intro Q hQ h1 h2
    have h5 : (5 : ℤ) • Q = 0 := by rw [← hsum Q, h1, h2, add_zero]
    calc Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      _ = ((3 : ℤ) * 5 + (-2 : ℤ) * 7) • Q := by norm_num
      _ = (3 : ℤ) • ((5 : ℤ) • Q) + (-2 : ℤ) • ((7 : ℤ) • Q) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h5, hQ, zsmul_zero, zsmul_zero, add_zero]

end B34H_1

import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B36F_2

def psi19 {G : Type*} [AddCommGroup G] (φ : G →+ G) (Q : G) : G := (5 : ℤ) • Q + (2 : ℤ) • φ Q
def psi19d {G : Type*} [AddCommGroup G] (φ : G →+ G) (Q : G) : G := (3 : ℤ) • Q - (2 : ℤ) • φ Q

/-- `j = 0` Split-Prime `l = 19` CM Endomorphism `[5 + 2*ω]` Norm Duality, Cayley-Hamilton Equation
    & `E[19] = ker(ψ19) ⊕ ker(ψ19d)` Splitting Theorem over ANY `AddCommGroup G`. -/
theorem j0_split_prime_19_endomorphism_and_e19_split {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcyc : ∀ Q : G, φ (φ Q) + φ Q + Q = 0) :
    (∀ Q, psi19d φ (psi19 φ Q) = (19 : ℤ) • Q ∧ psi19 φ (psi19d φ Q) = (19 : ℤ) • Q ∧
      psi19 φ Q + psi19d φ Q = (8 : ℤ) • Q) ∧
    (∀ Q, psi19 φ (psi19 φ Q) - (8 : ℤ) • psi19 φ Q + (19 : ℤ) • Q = 0) ∧
    (∀ P, (19 : ℤ) • P = 0 →
      let P1 := (-7 : ℤ) • psi19d φ P
      let P2 := (-7 : ℤ) • psi19 φ P
      P = P1 + P2 ∧ psi19 φ P1 = 0 ∧ psi19d φ P2 = 0) ∧
    (∀ Q, (19 : ℤ) • Q = 0 → psi19 φ Q = 0 → psi19d φ Q = 0 → Q = 0) := by
  have hφ2 : ∀ Q : G, φ (φ Q) = -φ Q - Q := fun Q => by
    have h := congrArg (fun x => x - φ Q - Q) (hcyc Q)
    calc φ (φ Q) = φ (φ Q) + φ Q + Q - φ Q - Q := by abel
      _ = 0 - φ Q - Q := h
      _ = -φ Q - Q := by abel
  have h19_1 : ∀ Q : G, psi19d φ (psi19 φ Q) = (19 : ℤ) • Q := fun Q => by
    unfold psi19d psi19
    rw [zsmul_add, map_add, map_zsmul, map_zsmul, hφ2 Q, zsmul_add, zsmul_sub, zsmul_neg,
        zsmul_sub, zsmul_neg, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    have hQ : (3 * 5 : ℤ) • Q + (2 * 2 : ℤ) • Q = (19 : ℤ) • Q := by rw [← add_zsmul]; rfl
    have hF : (3 * 2 : ℤ) • φ Q - (2 * 5 : ℤ) • φ Q + (2 * 2 : ℤ) • φ Q = 0 := by
      calc (3 * 2 : ℤ) • φ Q - (2 * 5 : ℤ) • φ Q + (2 * 2 : ℤ) • φ Q
          = (6 : ℤ) • φ Q + (-10 : ℤ) • φ Q + (4 : ℤ) • φ Q := by rw [neg_zsmul]; abel
        _ = ((6 : ℤ) + (-10 : ℤ) + (4 : ℤ)) • φ Q := by rw [add_zsmul, add_zsmul]
        _ = 0 := by simp
    calc (3 * 5 : ℤ) • Q + (3 * 2 : ℤ) • φ Q - ((2 * 5 : ℤ) • φ Q + (-((2 * 2 : ℤ) • φ Q) - (2 * 2 : ℤ) • Q))
        = ((3 * 5 : ℤ) • Q + (2 * 2 : ℤ) • Q) +
          ((3 * 2 : ℤ) • φ Q - (2 * 5 : ℤ) • φ Q + (2 * 2 : ℤ) • φ Q) := by abel
      _ = (19 : ℤ) • Q + 0 := by rw [hQ, hF]
      _ = (19 : ℤ) • Q := add_zero _
  have h19_2 : ∀ Q : G, psi19 φ (psi19d φ Q) = (19 : ℤ) • Q := fun Q => by
    unfold psi19 psi19d
    rw [zsmul_sub, map_sub, map_zsmul, map_zsmul, hφ2 Q, zsmul_sub, zsmul_sub, zsmul_neg,
        zsmul_sub, zsmul_neg, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    have hQ : (5 * 3 : ℤ) • Q + (2 * 2 : ℤ) • Q = (19 : ℤ) • Q := by rw [← add_zsmul]; rfl
    have hF : -((5 * 2 : ℤ) • φ Q) + (2 * 3 : ℤ) • φ Q + (2 * 2 : ℤ) • φ Q = 0 := by
      calc -((5 * 2 : ℤ) • φ Q) + (2 * 3 : ℤ) • φ Q + (2 * 2 : ℤ) • φ Q
          = (-10 : ℤ) • φ Q + (6 : ℤ) • φ Q + (4 : ℤ) • φ Q := by rw [neg_zsmul]; abel
        _ = ((-10 : ℤ) + (6 : ℤ) + (4 : ℤ)) • φ Q := by rw [add_zsmul, add_zsmul]
        _ = 0 := by simp
    calc (5 * 3 : ℤ) • Q - (5 * 2 : ℤ) • φ Q + ((2 * 3 : ℤ) • φ Q - (-((2 * 2 : ℤ) • φ Q) - (2 * 2 : ℤ) • Q))
        = ((5 * 3 : ℤ) • Q + (2 * 2 : ℤ) • Q) +
          (-((5 * 2 : ℤ) • φ Q) + (2 * 3 : ℤ) • φ Q + (2 * 2 : ℤ) • φ Q) := by abel
      _ = (19 : ℤ) • Q + 0 := by rw [hQ, hF]
      _ = (19 : ℤ) • Q := add_zero _
  have hsum : ∀ Q : G, psi19 φ Q + psi19d φ Q = (8 : ℤ) • Q := fun Q => by
    unfold psi19 psi19d
    have h53 : (5 : ℤ) • Q + (3 : ℤ) • Q = (8 : ℤ) • Q := by rw [← add_zsmul]; rfl
    calc (5 : ℤ) • Q + (2 : ℤ) • φ Q + ((3 : ℤ) • Q - (2 : ℤ) • φ Q) = (5 : ℤ) • Q + (3 : ℤ) • Q := by abel
      _ = (8 : ℤ) • Q := h53
  have hlin1 : ∀ (k : ℤ) (Q : G), psi19 φ (k • Q) = k • psi19 φ Q := fun k Q => by
    unfold psi19
    rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
        mul_comm (5 : ℤ) k, mul_comm (2 : ℤ) k]
  have hlin2 : ∀ (k : ℤ) (Q : G), psi19d φ (k • Q) = k • psi19d φ Q := fun k Q => by
    unfold psi19d
    rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
        mul_comm (3 : ℤ) k, mul_comm (2 : ℤ) k]
  refine ⟨fun Q => ⟨h19_1 Q, h19_2 Q, hsum Q⟩, ?_, ?_, ?_⟩
  · intro Q
    have h1 := hsum (psi19 φ Q)
    rw [h19_1 Q] at h1
    calc psi19 φ (psi19 φ Q) - (8 : ℤ) • psi19 φ Q + (19 : ℤ) • Q
        = (psi19 φ (psi19 φ Q) + (19 : ℤ) • Q) - (8 : ℤ) • psi19 φ Q := by abel
      _ = (8 : ℤ) • psi19 φ Q - (8 : ℤ) • psi19 φ Q := by rw [h1]
      _ = 0 := sub_self _
  · intro P hP
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · calc P = (1 : ℤ) • P := (one_zsmul P).symm
        _ = ((-7 : ℤ) * 8 + (3 : ℤ) * 19) • P := by norm_num
        _ = (-7 : ℤ) • ((8 : ℤ) • P) + (3 : ℤ) • ((19 : ℤ) • P) := by
              rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = (-7 : ℤ) • (psi19 φ P + psi19d φ P) + (3 : ℤ) • 0 := by rw [← hsum P, hP]
        _ = (-7 : ℤ) • psi19d φ P + (-7 : ℤ) • psi19 φ P := by rw [zsmul_zero, add_zero, zsmul_add, add_comm]
    · rw [hlin1, h19_2, hP, zsmul_zero]
    · rw [hlin2, h19_1, hP, zsmul_zero]
  · intro Q hQ h1 h2
    have h8 : (8 : ℤ) • Q = 0 := by rw [← hsum Q, h1, h2, add_zero]
    calc Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      _ = ((-7 : ℤ) * 8 + (3 : ℤ) * 19) • Q := by norm_num
      _ = (-7 : ℤ) • ((8 : ℤ) • Q) + (3 : ℤ) • ((19 : ℤ) • Q) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h8, hQ, zsmul_zero, zsmul_zero, add_zero]

end B36F_2

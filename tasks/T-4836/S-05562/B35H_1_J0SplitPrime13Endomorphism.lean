import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B35H_1

def psi13 {G : Type*} [AddCommGroup G] (φ : G →+ G) (Q : G) : G := (4 : ℤ) • Q + φ Q
def psi13d {G : Type*} [AddCommGroup G] (φ : G →+ G) (Q : G) : G := (3 : ℤ) • Q - φ Q

/-- `j = 0` Split-Prime `l = 13` CM Endomorphism `[4 + ω]` Norm Duality, Cayley-Hamilton Equation
    & `E[13] = ker(ψ13) ⊕ ker(ψ13d)` Splitting Theorem over ANY `AddCommGroup G`. -/
theorem j0_split_prime_13_endomorphism_and_e13_split {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcyc : ∀ Q : G, φ (φ Q) + φ Q + Q = 0) :
    (∀ Q, psi13d φ (psi13 φ Q) = (13 : ℤ) • Q ∧ psi13 φ (psi13d φ Q) = (13 : ℤ) • Q ∧
      psi13 φ Q + psi13d φ Q = (7 : ℤ) • Q) ∧
    (∀ Q, psi13 φ (psi13 φ Q) - (7 : ℤ) • psi13 φ Q + (13 : ℤ) • Q = 0) ∧
    (∀ P, (13 : ℤ) • P = 0 →
      let P1 := (2 : ℤ) • psi13d φ P
      let P2 := (2 : ℤ) • psi13 φ P
      P = P1 + P2 ∧ psi13 φ P1 = 0 ∧ psi13d φ P2 = 0) ∧
    (∀ Q, (13 : ℤ) • Q = 0 → psi13 φ Q = 0 → psi13d φ Q = 0 → Q = 0) := by
  have hφ2 : ∀ Q : G, φ (φ Q) = -φ Q - Q := fun Q => by
    have h := congrArg (fun x => x - φ Q - Q) (hcyc Q)
    calc φ (φ Q) = φ (φ Q) + φ Q + Q - φ Q - Q := by abel
      _ = 0 - φ Q - Q := h
      _ = -φ Q - Q := by abel
  have h13_1 : ∀ Q : G, psi13d φ (psi13 φ Q) = (13 : ℤ) • Q := fun Q => by
    unfold psi13d psi13
    rw [zsmul_add, map_add, map_zsmul, hφ2 Q, ← mul_zsmul]
    have h121 : (3 * 4 : ℤ) • Q + Q = (13 : ℤ) • Q := by
      have : Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      conv_lhs => rhs; rw [this]
      rw [← add_zsmul]; rfl
    have h34 : (3 : ℤ) • φ Q - (4 : ℤ) • φ Q + φ Q = 0 := by
      calc (3 : ℤ) • φ Q - (4 : ℤ) • φ Q + φ Q
          = (3 : ℤ) • φ Q + (-4 : ℤ) • φ Q + (1 : ℤ) • φ Q := by rw [neg_zsmul, one_zsmul]; abel
        _ = ((3 : ℤ) + (-4 : ℤ) + (1 : ℤ)) • φ Q := by rw [add_zsmul, add_zsmul]
        _ = 0 := by simp
    calc (3 * 4 : ℤ) • Q + (3 : ℤ) • φ Q - ((4 : ℤ) • φ Q + (-φ Q - Q))
        = ((3 * 4 : ℤ) • Q + Q) + ((3 : ℤ) • φ Q - (4 : ℤ) • φ Q + φ Q) := by abel
      _ = (13 : ℤ) • Q + 0 := by rw [h121, h34]
      _ = (13 : ℤ) • Q := add_zero _
  have h13_2 : ∀ Q : G, psi13 φ (psi13d φ Q) = (13 : ℤ) • Q := fun Q => by
    unfold psi13 psi13d
    rw [zsmul_sub, map_sub, map_zsmul, hφ2 Q, ← mul_zsmul]
    have h121 : (4 * 3 : ℤ) • Q + Q = (13 : ℤ) • Q := by
      have : Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      conv_lhs => rhs; rw [this]
      rw [← add_zsmul]; rfl
    have h43 : -((4 : ℤ) • φ Q) + (3 : ℤ) • φ Q + φ Q = 0 := by
      calc -((4 : ℤ) • φ Q) + (3 : ℤ) • φ Q + φ Q
          = (-4 : ℤ) • φ Q + (3 : ℤ) • φ Q + (1 : ℤ) • φ Q := by rw [neg_zsmul, one_zsmul]
        _ = ((-4 : ℤ) + (3 : ℤ) + (1 : ℤ)) • φ Q := by rw [add_zsmul, add_zsmul]
        _ = 0 := by simp
    calc (4 * 3 : ℤ) • Q - (4 : ℤ) • φ Q + ((3 : ℤ) • φ Q - (-φ Q - Q))
        = ((4 * 3 : ℤ) • Q + Q) + (-((4 : ℤ) • φ Q) + (3 : ℤ) • φ Q + φ Q) := by abel
      _ = (13 : ℤ) • Q + 0 := by rw [h121, h43]
      _ = (13 : ℤ) • Q := add_zero _
  have hsum : ∀ Q : G, psi13 φ Q + psi13d φ Q = (7 : ℤ) • Q := fun Q => by
    unfold psi13 psi13d
    have h43 : (4 : ℤ) • Q + (3 : ℤ) • Q = (7 : ℤ) • Q := by rw [← add_zsmul]; rfl
    calc (4 : ℤ) • Q + φ Q + ((3 : ℤ) • Q - φ Q) = (4 : ℤ) • Q + (3 : ℤ) • Q := by abel
      _ = (7 : ℤ) • Q := h43
  have hlin1 : ∀ (k : ℤ) (Q : G), psi13 φ (k • Q) = k • psi13 φ Q := fun k Q => by
    unfold psi13; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, mul_comm (4 : ℤ) k]
  have hlin2 : ∀ (k : ℤ) (Q : G), psi13d φ (k • Q) = k • psi13d φ Q := fun k Q => by
    unfold psi13d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, mul_comm (3 : ℤ) k]
  refine ⟨fun Q => ⟨h13_1 Q, h13_2 Q, hsum Q⟩, ?_, ?_, ?_⟩
  · intro Q
    have h1 := hsum (psi13 φ Q)
    rw [h13_1 Q] at h1
    calc psi13 φ (psi13 φ Q) - (7 : ℤ) • psi13 φ Q + (13 : ℤ) • Q
        = (psi13 φ (psi13 φ Q) + (13 : ℤ) • Q) - (7 : ℤ) • psi13 φ Q := by abel
      _ = (7 : ℤ) • psi13 φ Q - (7 : ℤ) • psi13 φ Q := by rw [h1]
      _ = 0 := sub_self _
  · intro P hP
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · calc P = (1 : ℤ) • P := (one_zsmul P).symm
        _ = ((2 : ℤ) * 7 + (-1 : ℤ) * 13) • P := by norm_num
        _ = (2 : ℤ) • ((7 : ℤ) • P) + (-1 : ℤ) • ((13 : ℤ) • P) := by
              rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = (2 : ℤ) • (psi13 φ P + psi13d φ P) + (-1 : ℤ) • 0 := by rw [← hsum P, hP]
        _ = (2 : ℤ) • psi13d φ P + (2 : ℤ) • psi13 φ P := by rw [zsmul_zero, add_zero, zsmul_add, add_comm]
    · rw [hlin1, h13_2, hP, zsmul_zero]
    · rw [hlin2, h13_1, hP, zsmul_zero]
  · intro Q hQ h1 h2
    have h7 : (7 : ℤ) • Q = 0 := by rw [← hsum Q, h1, h2, add_zero]
    calc Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      _ = ((2 : ℤ) * 7 + (-1 : ℤ) * 13) • Q := by norm_num
      _ = (2 : ℤ) • ((7 : ℤ) • Q) + (-1 : ℤ) • ((13 : ℤ) • Q) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h7, hQ, zsmul_zero, zsmul_zero, add_zero]

end B35H_1

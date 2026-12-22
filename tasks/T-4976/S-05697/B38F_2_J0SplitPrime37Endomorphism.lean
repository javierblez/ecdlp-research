import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B38F_2

def psi37 {G : Type*} [AddCommGroup G] (φ : G →+ G) (Q : G) : G := (7 : ℤ) • Q + (3 : ℤ) • φ Q
def psi37d {G : Type*} [AddCommGroup G] (φ : G →+ G) (Q : G) : G := (4 : ℤ) • Q - (3 : ℤ) • φ Q

/-- `j = 0` Split-Prime `l = 37` CM Endomorphism `[7 + 3ω]` Norm Duality, Cayley-Hamilton Equation
    & `E[37] = ker(ψ37) ⊕ ker(ψ37d)` Splitting Theorem over ANY `AddCommGroup G`. -/
theorem j0_split_prime_37_endomorphism_and_e37_split {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcyc : ∀ Q : G, φ (φ Q) + φ Q + Q = 0) :
    (∀ Q, psi37d φ (psi37 φ Q) = (37 : ℤ) • Q ∧ psi37 φ (psi37d φ Q) = (37 : ℤ) • Q ∧
      psi37 φ Q + psi37d φ Q = (11 : ℤ) • Q) ∧
    (∀ Q, psi37 φ (psi37 φ Q) - (11 : ℤ) • psi37 φ Q + (37 : ℤ) • Q = 0) ∧
    (∀ P, (37 : ℤ) • P = 0 →
      let P1 := (-10 : ℤ) • psi37d φ P
      let P2 := (-10 : ℤ) • psi37 φ P
      P = P1 + P2 ∧ psi37 φ P1 = 0 ∧ psi37d φ P2 = 0) ∧
    (∀ Q, (37 : ℤ) • Q = 0 → psi37 φ Q = 0 → psi37d φ Q = 0 → Q = 0) := by
  have hφ2 : ∀ Q : G, φ (φ Q) = -φ Q - Q := fun Q => by
    have h := congrArg (fun x => x - φ Q - Q) (hcyc Q)
    calc φ (φ Q) = φ (φ Q) + φ Q + Q - φ Q - Q := by abel
      _ = 0 - φ Q - Q := h
      _ = -φ Q - Q := by abel
  have h37_1 : ∀ Q : G, psi37d φ (psi37 φ Q) = (37 : ℤ) • Q := fun Q => by
    unfold psi37d psi37
    rw [zsmul_add, map_add, map_zsmul, map_zsmul, hφ2 Q, zsmul_add, zsmul_sub, zsmul_neg,
        zsmul_sub, zsmul_neg, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    have hQ : (4 * 7 : ℤ) • Q + (3 * 3 : ℤ) • Q = (37 : ℤ) • Q := by rw [← add_zsmul]; rfl
    have hF : (4 * 3 : ℤ) • φ Q - (3 * 7 : ℤ) • φ Q + (3 * 3 : ℤ) • φ Q = 0 := by
      calc (4 * 3 : ℤ) • φ Q - (3 * 7 : ℤ) • φ Q + (3 * 3 : ℤ) • φ Q
          = (4 * 3 : ℤ) • φ Q + (-(3 * 7) : ℤ) • φ Q + (3 * 3 : ℤ) • φ Q := by rw [neg_zsmul]; abel
        _ = ((4 * 3 : ℤ) + (-(3 * 7) : ℤ) + (3 * 3 : ℤ)) • φ Q := by rw [add_zsmul, add_zsmul]
        _ = 0 := by simp
    calc (4 * 7 : ℤ) • Q + (4 * 3 : ℤ) • φ Q -
         ((3 * 7 : ℤ) • φ Q + (-((3 * 3 : ℤ) • φ Q) - (3 * 3 : ℤ) • Q))
        = ((4 * 7 : ℤ) • Q + (3 * 3 : ℤ) • Q) +
          ((4 * 3 : ℤ) • φ Q - (3 * 7 : ℤ) • φ Q + (3 * 3 : ℤ) • φ Q) := by abel
      _ = (37 : ℤ) • Q + 0 := by rw [hQ, hF]
      _ = (37 : ℤ) • Q := add_zero _
  have h37_2 : ∀ Q : G, psi37 φ (psi37d φ Q) = (37 : ℤ) • Q := fun Q => by
    unfold psi37 psi37d
    rw [zsmul_sub, map_sub, map_zsmul, map_zsmul, hφ2 Q, zsmul_sub, zsmul_sub, zsmul_neg,
        zsmul_sub, zsmul_neg, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    have hQ : (7 * 4 : ℤ) • Q + (3 * 3 : ℤ) • Q = (37 : ℤ) • Q := by rw [← add_zsmul]; rfl
    have hF : -((7 * 3 : ℤ) • φ Q) + (3 * 4 : ℤ) • φ Q + (3 * 3 : ℤ) • φ Q = 0 := by
      calc -((7 * 3 : ℤ) • φ Q) + (3 * 4 : ℤ) • φ Q + (3 * 3 : ℤ) • φ Q
          = (-(7 * 3) : ℤ) • φ Q + (3 * 4 : ℤ) • φ Q + (3 * 3 : ℤ) • φ Q := by rw [neg_zsmul]
        _ = ((-(7 * 3) : ℤ) + (3 * 4 : ℤ) + (3 * 3 : ℤ)) • φ Q := by rw [add_zsmul, add_zsmul]
        _ = 0 := by simp
    calc (7 * 4 : ℤ) • Q - (7 * 3 : ℤ) • φ Q +
         ((3 * 4 : ℤ) • φ Q - (-((3 * 3 : ℤ) • φ Q) - (3 * 3 : ℤ) • Q))
        = ((7 * 4 : ℤ) • Q + (3 * 3 : ℤ) • Q) +
          (-((7 * 3 : ℤ) • φ Q) + (3 * 4 : ℤ) • φ Q + (3 * 3 : ℤ) • φ Q) := by abel
      _ = (37 : ℤ) • Q + 0 := by rw [hQ, hF]
      _ = (37 : ℤ) • Q := add_zero _
  have hsum : ∀ Q : G, psi37 φ Q + psi37d φ Q = (11 : ℤ) • Q := fun Q => by
    unfold psi37 psi37d
    have h74 : (7 : ℤ) • Q + (4 : ℤ) • Q = (11 : ℤ) • Q := by rw [← add_zsmul]; rfl
    calc (7 : ℤ) • Q + (3 : ℤ) • φ Q + ((4 : ℤ) • Q - (3 : ℤ) • φ Q) = (7 : ℤ) • Q + (4 : ℤ) • Q := by abel
      _ = (11 : ℤ) • Q := h74
  have hlin1 : ∀ (k : ℤ) (Q : G), psi37 φ (k • Q) = k • psi37 φ Q := fun k Q => by
    unfold psi37; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
      mul_comm (7 : ℤ) k, mul_comm (3 : ℤ) k, mul_zsmul, mul_zsmul]
  have hlin2 : ∀ (k : ℤ) (Q : G), psi37d φ (k • Q) = k • psi37d φ Q := fun k Q => by
    unfold psi37d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
      mul_comm (4 : ℤ) k, mul_comm (3 : ℤ) k, mul_zsmul, mul_zsmul]
  refine ⟨fun Q => ⟨h37_1 Q, h37_2 Q, hsum Q⟩, ?_, ?_, ?_⟩
  · intro Q
    have h1 := hsum (psi37 φ Q)
    rw [h37_1 Q] at h1
    calc psi37 φ (psi37 φ Q) - (11 : ℤ) • psi37 φ Q + (37 : ℤ) • Q
        = (psi37 φ (psi37 φ Q) + (37 : ℤ) • Q) - (11 : ℤ) • psi37 φ Q := by abel
      _ = (11 : ℤ) • psi37 φ Q - (11 : ℤ) • psi37 φ Q := by rw [h1]
      _ = 0 := sub_self _
  · intro P hP
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · calc P = (1 : ℤ) • P := (one_zsmul P).symm
        _ = ((-10 : ℤ) * 11 + (3 : ℤ) * 37) • P := by norm_num
        _ = (-10 : ℤ) • ((11 : ℤ) • P) + (3 : ℤ) • ((37 : ℤ) • P) := by
              rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = (-10 : ℤ) • (psi37 φ P + psi37d φ P) + (3 : ℤ) • 0 := by rw [← hsum P, hP]
        _ = (-10 : ℤ) • psi37d φ P + (-10 : ℤ) • psi37 φ P := by rw [zsmul_zero, add_zero, zsmul_add, add_comm]
    · rw [hlin1, h37_2, hP, zsmul_zero]
    · rw [hlin2, h37_1, hP, zsmul_zero]
  · intro Q hQ h1 h2
    have h11 : (11 : ℤ) • Q = 0 := by rw [← hsum Q, h1, h2, add_zero]
    calc Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      _ = ((-10 : ℤ) * 11 + (3 : ℤ) * 37) • Q := by norm_num
      _ = (-10 : ℤ) • ((11 : ℤ) • Q) + (3 : ℤ) • ((37 : ℤ) • Q) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h11, hQ, zsmul_zero, zsmul_zero, add_zero]

end B38F_2

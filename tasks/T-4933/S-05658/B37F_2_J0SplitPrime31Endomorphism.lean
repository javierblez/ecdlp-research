import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B37F_2

def psi31 {G : Type*} [AddCommGroup G] (φ : G →+ G) (Q : G) : G := (6 : ℤ) • Q + φ Q
def psi31d {G : Type*} [AddCommGroup G] (φ : G →+ G) (Q : G) : G := (5 : ℤ) • Q - φ Q

/-- `j = 0` Split-Prime `l = 31` CM Endomorphism `[6 + ω]` Norm Duality, Cayley-Hamilton Equation
    & `E[31] = ker(ψ31) ⊕ ker(ψ31d)` Splitting Theorem over ANY `AddCommGroup G`. -/
theorem j0_split_prime_31_endomorphism_and_e31_split {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcyc : ∀ Q : G, φ (φ Q) + φ Q + Q = 0) :
    (∀ Q, psi31d φ (psi31 φ Q) = (31 : ℤ) • Q ∧ psi31 φ (psi31d φ Q) = (31 : ℤ) • Q ∧
      psi31 φ Q + psi31d φ Q = (11 : ℤ) • Q) ∧
    (∀ Q, psi31 φ (psi31 φ Q) - (11 : ℤ) • psi31 φ Q + (31 : ℤ) • Q = 0) ∧
    (∀ P, (31 : ℤ) • P = 0 →
      let P1 := (-14 : ℤ) • psi31d φ P
      let P2 := (-14 : ℤ) • psi31 φ P
      P = P1 + P2 ∧ psi31 φ P1 = 0 ∧ psi31d φ P2 = 0) ∧
    (∀ Q, (31 : ℤ) • Q = 0 → psi31 φ Q = 0 → psi31d φ Q = 0 → Q = 0) := by
  have hφ2 : ∀ Q : G, φ (φ Q) = -φ Q - Q := fun Q => by
    have h := congrArg (fun x => x - φ Q - Q) (hcyc Q)
    calc φ (φ Q) = φ (φ Q) + φ Q + Q - φ Q - Q := by abel
      _ = 0 - φ Q - Q := h
      _ = -φ Q - Q := by abel
  have h31_1 : ∀ Q : G, psi31d φ (psi31 φ Q) = (31 : ℤ) • Q := fun Q => by
    unfold psi31d psi31
    rw [zsmul_add, map_add, map_zsmul, hφ2 Q, ← mul_zsmul]
    have hQ : (5 * 6 : ℤ) • Q + Q = (31 : ℤ) • Q := by
      have : Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      conv_lhs => rhs; rw [this]
      rw [← add_zsmul]; rfl
    have hF : (5 : ℤ) • φ Q - (6 : ℤ) • φ Q + φ Q = 0 := by
      calc (5 : ℤ) • φ Q - (6 : ℤ) • φ Q + φ Q
          = (5 : ℤ) • φ Q + (-6 : ℤ) • φ Q + (1 : ℤ) • φ Q := by rw [neg_zsmul, one_zsmul]; abel
        _ = ((5 : ℤ) + (-6 : ℤ) + (1 : ℤ)) • φ Q := by rw [add_zsmul, add_zsmul]
        _ = 0 := by simp
    calc (5 * 6 : ℤ) • Q + (5 : ℤ) • φ Q - ((6 : ℤ) • φ Q + (-φ Q - Q))
        = ((5 * 6 : ℤ) • Q + Q) + ((5 : ℤ) • φ Q - (6 : ℤ) • φ Q + φ Q) := by abel
      _ = (31 : ℤ) • Q + 0 := by rw [hQ, hF]
      _ = (31 : ℤ) • Q := add_zero _
  have h31_2 : ∀ Q : G, psi31 φ (psi31d φ Q) = (31 : ℤ) • Q := fun Q => by
    unfold psi31 psi31d
    rw [zsmul_sub, map_sub, map_zsmul, hφ2 Q, ← mul_zsmul]
    have hQ : (6 * 5 : ℤ) • Q + Q = (31 : ℤ) • Q := by
      have : Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      conv_lhs => rhs; rw [this]
      rw [← add_zsmul]; rfl
    have hF : -((6 : ℤ) • φ Q) + (5 : ℤ) • φ Q + φ Q = 0 := by
      calc -((6 : ℤ) • φ Q) + (5 : ℤ) • φ Q + φ Q
          = (-6 : ℤ) • φ Q + (5 : ℤ) • φ Q + (1 : ℤ) • φ Q := by rw [neg_zsmul, one_zsmul]
        _ = ((-6 : ℤ) + (5 : ℤ) + (1 : ℤ)) • φ Q := by rw [add_zsmul, add_zsmul]
        _ = 0 := by simp
    calc (6 * 5 : ℤ) • Q - (6 : ℤ) • φ Q + ((5 : ℤ) • φ Q - (-φ Q - Q))
        = ((6 * 5 : ℤ) • Q + Q) + (-((6 : ℤ) • φ Q) + (5 : ℤ) • φ Q + φ Q) := by abel
      _ = (31 : ℤ) • Q + 0 := by rw [hQ, hF]
      _ = (31 : ℤ) • Q := add_zero _
  have hsum : ∀ Q : G, psi31 φ Q + psi31d φ Q = (11 : ℤ) • Q := fun Q => by
    unfold psi31 psi31d
    have h65 : (6 : ℤ) • Q + (5 : ℤ) • Q = (11 : ℤ) • Q := by rw [← add_zsmul]; rfl
    calc (6 : ℤ) • Q + φ Q + ((5 : ℤ) • Q - φ Q) = (6 : ℤ) • Q + (5 : ℤ) • Q := by abel
      _ = (11 : ℤ) • Q := h65
  have hlin1 : ∀ (k : ℤ) (Q : G), psi31 φ (k • Q) = k • psi31 φ Q := fun k Q => by
    unfold psi31; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, mul_comm (6 : ℤ) k]
  have hlin2 : ∀ (k : ℤ) (Q : G), psi31d φ (k • Q) = k • psi31d φ Q := fun k Q => by
    unfold psi31d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, mul_comm (5 : ℤ) k]
  refine ⟨fun Q => ⟨h31_1 Q, h31_2 Q, hsum Q⟩, ?_, ?_, ?_⟩
  · intro Q
    have h1 := hsum (psi31 φ Q)
    rw [h31_1 Q] at h1
    calc psi31 φ (psi31 φ Q) - (11 : ℤ) • psi31 φ Q + (31 : ℤ) • Q
        = (psi31 φ (psi31 φ Q) + (31 : ℤ) • Q) - (11 : ℤ) • psi31 φ Q := by abel
      _ = (11 : ℤ) • psi31 φ Q - (11 : ℤ) • psi31 φ Q := by rw [h1]
      _ = 0 := sub_self _
  · intro P hP
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · calc P = (1 : ℤ) • P := (one_zsmul P).symm
        _ = ((-14 : ℤ) * 11 + (5 : ℤ) * 31) • P := by norm_num
        _ = (-14 : ℤ) • ((11 : ℤ) • P) + (5 : ℤ) • ((31 : ℤ) • P) := by
              rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = (-14 : ℤ) • (psi31 φ P + psi31d φ P) + (5 : ℤ) • 0 := by rw [← hsum P, hP]
        _ = (-14 : ℤ) • psi31d φ P + (-14 : ℤ) • psi31 φ P := by rw [zsmul_zero, add_zero, zsmul_add, add_comm]
    · rw [hlin1, h31_2, hP, zsmul_zero]
    · rw [hlin2, h31_1, hP, zsmul_zero]
  · intro Q hQ h1 h2
    have h11 : (11 : ℤ) • Q = 0 := by rw [← hsum Q, h1, h2, add_zero]
    calc Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      _ = ((-14 : ℤ) * 11 + (5 : ℤ) * 31) • Q := by norm_num
      _ = (-14 : ℤ) • ((11 : ℤ) • Q) + (5 : ℤ) • ((31 : ℤ) • Q) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h11, hQ, zsmul_zero, zsmul_zero, add_zero]

end B37F_2

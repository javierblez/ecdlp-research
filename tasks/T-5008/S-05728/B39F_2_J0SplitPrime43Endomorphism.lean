import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B39F_2

def psi43 {G : Type*} [AddCommGroup G] (φ : G →+ G) (Q : G) : G := (7 : ℤ) • Q + φ Q
def psi43d {G : Type*} [AddCommGroup G] (φ : G →+ G) (Q : G) : G := (6 : ℤ) • Q - φ Q

/-- `j = 0` Split-Prime `l = 43` CM Endomorphism `[7 + ω]` Norm Duality, Cayley-Hamilton Equation
    & `E[43] = ker(ψ43) ⊕ ker(ψ43d)` Splitting Theorem over ANY `AddCommGroup G`. -/
theorem j0_split_prime_43_endomorphism_and_e43_split {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcyc : ∀ Q : G, φ (φ Q) + φ Q + Q = 0) :
    (∀ Q, psi43d φ (psi43 φ Q) = (43 : ℤ) • Q ∧ psi43 φ (psi43d φ Q) = (43 : ℤ) • Q ∧
      psi43 φ Q + psi43d φ Q = (13 : ℤ) • Q) ∧
    (∀ Q, psi43 φ (psi43 φ Q) - (13 : ℤ) • psi43 φ Q + (43 : ℤ) • Q = 0) ∧
    (∀ P, (43 : ℤ) • P = 0 →
      let P1 := (10 : ℤ) • psi43d φ P
      let P2 := (10 : ℤ) • psi43 φ P
      P = P1 + P2 ∧ psi43 φ P1 = 0 ∧ psi43d φ P2 = 0) ∧
    (∀ Q, (43 : ℤ) • Q = 0 → psi43 φ Q = 0 → psi43d φ Q = 0 → Q = 0) := by
  have hφ2 : ∀ Q : G, φ (φ Q) = -φ Q - Q := fun Q => by
    have h := congrArg (fun x => x - φ Q - Q) (hcyc Q)
    calc φ (φ Q) = φ (φ Q) + φ Q + Q - φ Q - Q := by abel
      _ = 0 - φ Q - Q := h
      _ = -φ Q - Q := by abel
  have h43_1 : ∀ Q : G, psi43d φ (psi43 φ Q) = (43 : ℤ) • Q := fun Q => by
    unfold psi43d psi43
    rw [zsmul_add, map_add, map_zsmul, hφ2 Q, ← mul_zsmul]
    have hQ : (6 * 7 : ℤ) • Q + Q = (43 : ℤ) • Q := by
      have : Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      conv_lhs => rhs; rw [this]
      rw [← add_zsmul]; rfl
    have hF : (6 : ℤ) • φ Q - (7 : ℤ) • φ Q + φ Q = 0 := by
      calc (6 : ℤ) • φ Q - (7 : ℤ) • φ Q + φ Q
          = (6 : ℤ) • φ Q + (-7 : ℤ) • φ Q + (1 : ℤ) • φ Q := by rw [neg_zsmul, one_zsmul]; abel
        _ = ((6 : ℤ) + (-7 : ℤ) + (1 : ℤ)) • φ Q := by rw [add_zsmul, add_zsmul]
        _ = 0 := by simp
    calc (6 * 7 : ℤ) • Q + (6 : ℤ) • φ Q - ((7 : ℤ) • φ Q + (-φ Q - Q))
        = ((6 * 7 : ℤ) • Q + Q) + ((6 : ℤ) • φ Q - (7 : ℤ) • φ Q + φ Q) := by abel
      _ = (43 : ℤ) • Q + 0 := by rw [hQ, hF]
      _ = (43 : ℤ) • Q := add_zero _
  have h43_2 : ∀ Q : G, psi43 φ (psi43d φ Q) = (43 : ℤ) • Q := fun Q => by
    unfold psi43 psi43d
    rw [zsmul_sub, map_sub, map_zsmul, hφ2 Q, ← mul_zsmul]
    have hQ : (7 * 6 : ℤ) • Q + Q = (43 : ℤ) • Q := by
      have : Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      conv_lhs => rhs; rw [this]
      rw [← add_zsmul]; rfl
    have hF : -((7 : ℤ) • φ Q) + (6 : ℤ) • φ Q + φ Q = 0 := by
      calc -((7 : ℤ) • φ Q) + (6 : ℤ) • φ Q + φ Q
          = (-7 : ℤ) • φ Q + (6 : ℤ) • φ Q + (1 : ℤ) • φ Q := by rw [neg_zsmul, one_zsmul]
        _ = ((-7 : ℤ) + (6 : ℤ) + (1 : ℤ)) • φ Q := by rw [add_zsmul, add_zsmul]
        _ = 0 := by simp
    calc (7 * 6 : ℤ) • Q - (7 : ℤ) • φ Q + ((6 : ℤ) • φ Q - (-φ Q - Q))
        = ((7 * 6 : ℤ) • Q + Q) + (-((7 : ℤ) • φ Q) + (6 : ℤ) • φ Q + φ Q) := by abel
      _ = (43 : ℤ) • Q + 0 := by rw [hQ, hF]
      _ = (43 : ℤ) • Q := add_zero _
  have hsum : ∀ Q : G, psi43 φ Q + psi43d φ Q = (13 : ℤ) • Q := fun Q => by
    unfold psi43 psi43d
    have h76 : (7 : ℤ) • Q + (6 : ℤ) • Q = (13 : ℤ) • Q := by rw [← add_zsmul]; rfl
    calc (7 : ℤ) • Q + φ Q + ((6 : ℤ) • Q - φ Q) = (7 : ℤ) • Q + (6 : ℤ) • Q := by abel
      _ = (13 : ℤ) • Q := h76
  have hlin1 : ∀ (k : ℤ) (Q : G), psi43 φ (k • Q) = k • psi43 φ Q := fun k Q => by
    unfold psi43; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, mul_comm (7 : ℤ) k]
  have hlin2 : ∀ (k : ℤ) (Q : G), psi43d φ (k • Q) = k • psi43d φ Q := fun k Q => by
    unfold psi43d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, mul_comm (6 : ℤ) k]
  refine ⟨fun Q => ⟨h43_1 Q, h43_2 Q, hsum Q⟩, ?_, ?_, ?_⟩
  · intro Q
    have h1 := hsum (psi43 φ Q)
    rw [h43_1 Q] at h1
    calc psi43 φ (psi43 φ Q) - (13 : ℤ) • psi43 φ Q + (43 : ℤ) • Q
        = (psi43 φ (psi43 φ Q) + (43 : ℤ) • Q) - (13 : ℤ) • psi43 φ Q := by abel
      _ = (13 : ℤ) • psi43 φ Q - (13 : ℤ) • psi43 φ Q := by rw [h1]
      _ = 0 := sub_self _
  · intro P hP
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · calc P = (1 : ℤ) • P := (one_zsmul P).symm
        _ = ((10 : ℤ) * 13 + (-3 : ℤ) * 43) • P := by norm_num
        _ = (10 : ℤ) • ((13 : ℤ) • P) + (-3 : ℤ) • ((43 : ℤ) • P) := by
              rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = (10 : ℤ) • (psi43 φ P + psi43d φ P) + (-3 : ℤ) • 0 := by rw [← hsum P, hP]
        _ = (10 : ℤ) • psi43d φ P + (10 : ℤ) • psi43 φ P := by rw [zsmul_zero, add_zero, zsmul_add, add_comm]
    · rw [hlin1, h43_2, hP, zsmul_zero]
    · rw [hlin2, h43_1, hP, zsmul_zero]
  · intro Q hQ h1 h2
    have h13 : (13 : ℤ) • Q = 0 := by rw [← hsum Q, h1, h2, add_zero]
    calc Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      _ = ((10 : ℤ) * 13 + (-3 : ℤ) * 43) • Q := by norm_num
      _ = (10 : ℤ) • ((13 : ℤ) • Q) + (-3 : ℤ) • ((43 : ℤ) • Q) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h13, hQ, zsmul_zero, zsmul_zero, add_zero]

end B39F_2

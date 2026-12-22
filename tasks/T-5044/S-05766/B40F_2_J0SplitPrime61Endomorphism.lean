import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B40F_2

def psi61 {G : Type*} [AddCommGroup G] (φ : G →+ G) (Q : G) : G := (9 : ℤ) • Q + (4 : ℤ) • φ Q
def psi61d {G : Type*} [AddCommGroup G] (φ : G →+ G) (Q : G) : G := (5 : ℤ) • Q - (4 : ℤ) • φ Q

/-- `j = 0` Split-Prime `l = 61` CM Endomorphism `[9 + 4ω]` Norm Duality, Cayley-Hamilton Equation
    & `E[61] = ker(ψ61) ⊕ ker(ψ61d)` Splitting Theorem over ANY `AddCommGroup G`. -/
theorem j0_split_prime_61_endomorphism_and_e61_split {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcyc : ∀ Q : G, φ (φ Q) + φ Q + Q = 0) :
    (∀ Q, psi61d φ (psi61 φ Q) = (61 : ℤ) • Q ∧ psi61 φ (psi61d φ Q) = (61 : ℤ) • Q ∧
      psi61 φ Q + psi61d φ Q = (14 : ℤ) • Q) ∧
    (∀ Q, psi61 φ (psi61 φ Q) - (14 : ℤ) • psi61 φ Q + (61 : ℤ) • Q = 0) ∧
    (∀ P, (61 : ℤ) • P = 0 →
      let P1 := (-13 : ℤ) • psi61d φ P
      let P2 := (-13 : ℤ) • psi61 φ P
      P = P1 + P2 ∧ psi61 φ P1 = 0 ∧ psi61d φ P2 = 0) ∧
    (∀ Q, (61 : ℤ) • Q = 0 → psi61 φ Q = 0 → psi61d φ Q = 0 → Q = 0) := by
  have hφ2 : ∀ Q : G, φ (φ Q) = -φ Q - Q := fun Q => by
    have h := congrArg (fun x => x - φ Q - Q) (hcyc Q)
    calc φ (φ Q) = φ (φ Q) + φ Q + Q - φ Q - Q := by abel
      _ = 0 - φ Q - Q := h
      _ = -φ Q - Q := by abel
  have h61_1 : ∀ Q : G, psi61d φ (psi61 φ Q) = (61 : ℤ) • Q := fun Q => by
    unfold psi61d psi61
    rw [zsmul_add, map_add, map_zsmul, map_zsmul, hφ2 Q, zsmul_add, zsmul_sub, zsmul_neg,
        zsmul_sub, zsmul_neg, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    have hQ : (5 * 9 : ℤ) • Q + (4 * 4 : ℤ) • Q = (61 : ℤ) • Q := by rw [← add_zsmul]; rfl
    have hF : (5 * 4 : ℤ) • φ Q - (4 * 9 : ℤ) • φ Q + (4 * 4 : ℤ) • φ Q = 0 := by
      calc (5 * 4 : ℤ) • φ Q - (4 * 9 : ℤ) • φ Q + (4 * 4 : ℤ) • φ Q
          = (5 * 4 : ℤ) • φ Q + (-(4 * 9) : ℤ) • φ Q + (4 * 4 : ℤ) • φ Q := by rw [neg_zsmul]; abel
        _ = ((5 * 4 : ℤ) + (-(4 * 9) : ℤ) + (4 * 4 : ℤ)) • φ Q := by rw [add_zsmul, add_zsmul]
        _ = 0 := by simp
    calc (5 * 9 : ℤ) • Q + (5 * 4 : ℤ) • φ Q -
         ((4 * 9 : ℤ) • φ Q + (-((4 * 4 : ℤ) • φ Q) - (4 * 4 : ℤ) • Q))
        = ((5 * 9 : ℤ) • Q + (4 * 4 : ℤ) • Q) +
          ((5 * 4 : ℤ) • φ Q - (4 * 9 : ℤ) • φ Q + (4 * 4 : ℤ) • φ Q) := by abel
      _ = (61 : ℤ) • Q + 0 := by rw [hQ, hF]
      _ = (61 : ℤ) • Q := add_zero _
  have h61_2 : ∀ Q : G, psi61 φ (psi61d φ Q) = (61 : ℤ) • Q := fun Q => by
    unfold psi61 psi61d
    rw [zsmul_sub, map_sub, map_zsmul, map_zsmul, hφ2 Q, zsmul_sub, zsmul_sub, zsmul_neg,
        zsmul_sub, zsmul_neg, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    have hQ : (9 * 5 : ℤ) • Q + (4 * 4 : ℤ) • Q = (61 : ℤ) • Q := by rw [← add_zsmul]; rfl
    have hF : -((9 * 4 : ℤ) • φ Q) + (4 * 5 : ℤ) • φ Q + (4 * 4 : ℤ) • φ Q = 0 := by
      calc -((9 * 4 : ℤ) • φ Q) + (4 * 5 : ℤ) • φ Q + (4 * 4 : ℤ) • φ Q
          = (-(9 * 4) : ℤ) • φ Q + (4 * 5 : ℤ) • φ Q + (4 * 4 : ℤ) • φ Q := by rw [neg_zsmul]
        _ = ((-(9 * 4) : ℤ) + (4 * 5 : ℤ) + (4 * 4 : ℤ)) • φ Q := by rw [add_zsmul, add_zsmul]
        _ = 0 := by simp
    calc (9 * 5 : ℤ) • Q - (9 * 4 : ℤ) • φ Q +
         ((4 * 5 : ℤ) • φ Q - (-((4 * 4 : ℤ) • φ Q) - (4 * 4 : ℤ) • Q))
        = ((9 * 5 : ℤ) • Q + (4 * 4 : ℤ) • Q) +
          (-((9 * 4 : ℤ) • φ Q) + (4 * 5 : ℤ) • φ Q + (4 * 4 : ℤ) • φ Q) := by abel
      _ = (61 : ℤ) • Q + 0 := by rw [hQ, hF]
      _ = (61 : ℤ) • Q := add_zero _
  have hsum : ∀ Q : G, psi61 φ Q + psi61d φ Q = (14 : ℤ) • Q := fun Q => by
    unfold psi61 psi61d
    have h95 : (9 : ℤ) • Q + (5 : ℤ) • Q = (14 : ℤ) • Q := by rw [← add_zsmul]; rfl
    calc (9 : ℤ) • Q + (4 : ℤ) • φ Q + ((5 : ℤ) • Q - (4 : ℤ) • φ Q) = (9 : ℤ) • Q + (5 : ℤ) • Q := by abel
      _ = (14 : ℤ) • Q := h95
  have hlin1 : ∀ (k : ℤ) (Q : G), psi61 φ (k • Q) = k • psi61 φ Q := fun k Q => by
    unfold psi61; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
      mul_comm (9 : ℤ) k, mul_comm (4 : ℤ) k, mul_zsmul, mul_zsmul]
  have hlin2 : ∀ (k : ℤ) (Q : G), psi61d φ (k • Q) = k • psi61d φ Q := fun k Q => by
    unfold psi61d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
      mul_comm (5 : ℤ) k, mul_comm (4 : ℤ) k, mul_zsmul, mul_zsmul]
  refine ⟨fun Q => ⟨h61_1 Q, h61_2 Q, hsum Q⟩, ?_, ?_, ?_⟩
  · intro Q
    have h1 := hsum (psi61 φ Q)
    rw [h61_1 Q] at h1
    calc psi61 φ (psi61 φ Q) - (14 : ℤ) • psi61 φ Q + (61 : ℤ) • Q
        = (psi61 φ (psi61 φ Q) + (61 : ℤ) • Q) - (14 : ℤ) • psi61 φ Q := by abel
      _ = (14 : ℤ) • psi61 φ Q - (14 : ℤ) • psi61 φ Q := by rw [h1]
      _ = 0 := sub_self _
  · intro P hP
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · calc P = (1 : ℤ) • P := (one_zsmul P).symm
        _ = ((-13 : ℤ) * 14 + (3 : ℤ) * 61) • P := by norm_num
        _ = (-13 : ℤ) • ((14 : ℤ) • P) + (3 : ℤ) • ((61 : ℤ) • P) := by
              rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = (-13 : ℤ) • (psi61 φ P + psi61d φ P) + (3 : ℤ) • 0 := by rw [← hsum P, hP]
        _ = (-13 : ℤ) • psi61d φ P + (-13 : ℤ) • psi61 φ P := by rw [zsmul_zero, add_zero, zsmul_add, add_comm]
    · rw [hlin1, h61_2, hP, zsmul_zero]
    · rw [hlin2, h61_1, hP, zsmul_zero]
  · intro Q hQ h1 h2
    have h14 : (14 : ℤ) • Q = 0 := by rw [← hsum Q, h1, h2, add_zero]
    calc Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      _ = ((-13 : ℤ) * 14 + (3 : ℤ) * 61) • Q := by norm_num
      _ = (-13 : ℤ) • ((14 : ℤ) • Q) + (3 : ℤ) • ((61 : ℤ) • Q) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h14, hQ, zsmul_zero, zsmul_zero, add_zero]

end B40F_2

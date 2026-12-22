import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B50F_2

def psi157 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P + φ P

def psi157d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (12 : ℤ) • P - φ P

/-- `j = 0` Split-Prime `l = 157` CM Endomorphism `[13 + ω]`, Dual `[12 - ω]` & Canonical
    `E[157] = ker(ψ157) ⊕ ker(ψ157d)` Direct-Sum Splitting Theorem. -/
theorem j0_split_prime_157_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi157d φ (psi157 φ P) = (157 : ℤ) • P ∧
              psi157 φ (psi157d φ P) = (157 : ℤ) • P ∧
              psi157 φ P + psi157d φ P = (25 : ℤ) • P) ∧
    (∀ P : G, psi157 φ (psi157 φ P) - (25 : ℤ) • psi157 φ P + (157 : ℤ) • P = 0) ∧
    (∀ P : G, (157 : ℤ) • P = 0 →
      let P1 := (44 : ℤ) • psi157d φ P
      let P2 := (44 : ℤ) • psi157 φ P
      P = P1 + P2 ∧ psi157 φ P1 = 0 ∧ psi157d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi157 φ Q1 = 0 → psi157d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi157 φ (P + Q) = psi157 φ P + psi157 φ Q := fun P Q => by
    unfold psi157; rw [map_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi157d φ (P + Q) = psi157d φ P + psi157d φ Q := fun P Q => by
    unfold psi157d; rw [map_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi157 φ (k • P) = k • psi157 φ P := fun k P => by
    unfold psi157; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, mul_comm (13 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi157d φ (k • P) = k • psi157d φ P := fun k P => by
    unfold psi157d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, mul_comm (12 : ℤ) k]
  have hnorm1 : ∀ P : G, psi157d φ (psi157 φ P) = (157 : ℤ) • P := fun P => by
    unfold psi157d psi157
    rw [map_add, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h157 : (157 : ℤ) • P = (156 : ℤ) • P + P := by
      calc (157 : ℤ) • P = (156 + 1 : ℤ) • P := by norm_num
        _ = (156 : ℤ) • P + (1 : ℤ) • P := add_zsmul _ _ _
        _ = (156 : ℤ) • P + P := by rw [one_zsmul]
    have h13 : (13 : ℤ) • φ P = (12 : ℤ) • φ P + φ P := by
      calc (13 : ℤ) • φ P = (12 + 1 : ℤ) • φ P := by norm_num
        _ = (12 : ℤ) • φ P + (1 : ℤ) • φ P := add_zsmul _ _ _
        _ = (12 : ℤ) • φ P + φ P := by rw [one_zsmul]
    norm_num; rw [h157, h13]; abel
  have hnorm2 : ∀ P : G, psi157 φ (psi157d φ P) = (157 : ℤ) • P := fun P => by
    unfold psi157 psi157d
    rw [map_sub, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h157 : (157 : ℤ) • P = (156 : ℤ) • P + P := by
      calc (157 : ℤ) • P = (156 + 1 : ℤ) • P := by norm_num
        _ = (156 : ℤ) • P + (1 : ℤ) • P := add_zsmul _ _ _
        _ = (156 : ℤ) • P + P := by rw [one_zsmul]
    have h13 : (13 : ℤ) • φ P = (12 : ℤ) • φ P + φ P := by
      calc (13 : ℤ) • φ P = (12 + 1 : ℤ) • φ P := by norm_num
        _ = (12 : ℤ) • φ P + (1 : ℤ) • φ P := add_zsmul _ _ _
        _ = (12 : ℤ) • φ P + φ P := by rw [one_zsmul]
    norm_num; rw [h157, h13]; abel
  have htr : ∀ P : G, psi157 φ P + psi157d φ P = (25 : ℤ) • P := fun P => by
    unfold psi157 psi157d
    have h25 : (25 : ℤ) • P = (13 : ℤ) • P + (12 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h25]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi157 φ P)
    rw [hnorm1 P] at h1
    calc psi157 φ (psi157 φ P) - (25 : ℤ) • psi157 φ P + (157 : ℤ) • P
        = (psi157 φ (psi157 φ P) + (157 : ℤ) • P) - (25 : ℤ) • psi157 φ P := by abel
      _ = (25 : ℤ) • psi157 φ P - (25 : ℤ) • psi157 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h157
    dsimp only
    have hsum : (44 : ℤ) • psi157d φ P + (44 : ℤ) • psi157 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (44 * 25 : ℤ) = 1 + 7 * 157 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h157, zsmul_zero, add_zero]
    have hk1 : psi157 φ ((44 : ℤ) • psi157d φ P) = 0 := by rw [hsmul1, hnorm2 P, h157, zsmul_zero]
    have hk2 : psi157d φ ((44 : ℤ) • psi157 φ P) = 0 := by rw [hsmul2, hnorm1 P, h157, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_157 : (157 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi157d; simp [zsmul_zero]
    have hQ2_157 : (157 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi157; simp [zsmul_zero]
    have hd1 : psi157d φ P = (25 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi157 φ P = (25 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (44 * 25 : ℤ) = 1 + 7 * 157 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_157, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (44 * 25 : ℤ) = 1 + 7 * 157 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_157, zsmul_zero, add_zero]

end B50F_2

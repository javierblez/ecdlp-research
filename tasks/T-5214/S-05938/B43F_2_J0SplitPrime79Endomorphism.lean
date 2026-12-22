import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B43F_2

def psi79 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (10 : ℤ) • P + (3 : ℤ) • φ P

def psi79d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (7 : ℤ) • P - (3 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 79` CM Endomorphism `[10 + 3*ω]`, Dual `[7 - 3*ω]` & Canonical
    `E[79] = ker(ψ79) ⊕ ker(ψ79d)` Direct-Sum Splitting Theorem. -/
theorem j0_split_prime_79_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi79d φ (psi79 φ P) = (79 : ℤ) • P ∧
              psi79 φ (psi79d φ P) = (79 : ℤ) • P ∧
              psi79 φ P + psi79d φ P = (17 : ℤ) • P) ∧
    (∀ P : G, psi79 φ (psi79 φ P) - (17 : ℤ) • psi79 φ P + (79 : ℤ) • P = 0) ∧
    (∀ P : G, (79 : ℤ) • P = 0 →
      let P1 := (14 : ℤ) • psi79d φ P
      let P2 := (14 : ℤ) • psi79 φ P
      P = P1 + P2 ∧ psi79 φ P1 = 0 ∧ psi79d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi79 φ Q1 = 0 → psi79d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi79 φ (P + Q) = psi79 φ P + psi79 φ Q := fun P Q => by
    unfold psi79; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi79d φ (P + Q) = psi79d φ P + psi79d φ Q := fun P Q => by
    unfold psi79d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi79 φ (k • P) = k • psi79 φ P := fun k P => by
    unfold psi79; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (10 : ℤ) k, mul_comm (3 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi79d φ (k • P) = k • psi79d φ P := fun k P => by
    unfold psi79d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (7 : ℤ) k, mul_comm (3 : ℤ) k]
  have hnorm1 : ∀ P : G, psi79d φ (psi79 φ P) = (79 : ℤ) • P := fun P => by
    unfold psi79d psi79
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h79 : (79 : ℤ) • P = (70 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h30 : (30 : ℤ) • φ P = (21 : ℤ) • φ P + (9 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h79, h30]; abel
  have hnorm2 : ∀ P : G, psi79 φ (psi79d φ P) = (79 : ℤ) • P := fun P => by
    unfold psi79 psi79d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h79 : (79 : ℤ) • P = (70 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h30 : (30 : ℤ) • φ P = (21 : ℤ) • φ P + (9 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h79, h30]; abel
  have htr : ∀ P : G, psi79 φ P + psi79d φ P = (17 : ℤ) • P := fun P => by
    unfold psi79 psi79d
    have h17 : (17 : ℤ) • P = (10 : ℤ) • P + (7 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h17]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi79 φ P)
    rw [hnorm1 P] at h1
    calc psi79 φ (psi79 φ P) - (17 : ℤ) • psi79 φ P + (79 : ℤ) • P
        = (psi79 φ (psi79 φ P) + (79 : ℤ) • P) - (17 : ℤ) • psi79 φ P := by abel
      _ = (17 : ℤ) • psi79 φ P - (17 : ℤ) • psi79 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h79
    dsimp only
    have hsum : (14 : ℤ) • psi79d φ P + (14 : ℤ) • psi79 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (14 * 17 : ℤ) = 1 + 3 * 79 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h79, zsmul_zero, add_zero]
    have hk1 : psi79 φ ((14 : ℤ) • psi79d φ P) = 0 := by
      rw [hsmul1, hnorm2 P, h79, zsmul_zero]
    have hk2 : psi79d φ ((14 : ℤ) • psi79 φ P) = 0 := by
      rw [hsmul2, hnorm1 P, h79, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_79 : (79 : ℤ) • Q1 = 0 := by
      rw [← hnorm1 Q1, hQ1]; unfold psi79d; simp [zsmul_zero]
    have hQ2_79 : (79 : ℤ) • Q2 = 0 := by
      rw [← hnorm2 Q2, hQ2]; unfold psi79; simp [zsmul_zero]
    have hd1 : psi79d φ P = (17 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi79 φ P = (17 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (14 * 17 : ℤ) = 1 + 3 * 79 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_79, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (14 * 17 : ℤ) = 1 + 3 * 79 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_79, zsmul_zero, add_zero]

end B43F_2

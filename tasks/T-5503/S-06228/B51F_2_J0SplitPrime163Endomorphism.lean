import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B51F_2

def psi163 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (14 : ℤ) • P + (3 : ℤ) • φ P

def psi163d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (11 : ℤ) • P - (3 : ℤ) • φ P

/-- `j = 0` Heegner Split-Prime `l = 163` CM Endomorphism `[14 + 3*ω]`, Dual `[11 - 3*ω]` & Canonical
    `E[163] = ker(ψ163) ⊕ ker(ψ163d)` Direct-Sum Splitting Theorem. -/
theorem j0_split_prime_163_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi163d φ (psi163 φ P) = (163 : ℤ) • P ∧
              psi163 φ (psi163d φ P) = (163 : ℤ) • P ∧
              psi163 φ P + psi163d φ P = (25 : ℤ) • P) ∧
    (∀ P : G, psi163 φ (psi163 φ P) - (25 : ℤ) • psi163 φ P + (163 : ℤ) • P = 0) ∧
    (∀ P : G, (163 : ℤ) • P = 0 →
      let P1 := (150 : ℤ) • psi163d φ P
      let P2 := (150 : ℤ) • psi163 φ P
      P = P1 + P2 ∧ psi163 φ P1 = 0 ∧ psi163d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi163 φ Q1 = 0 → psi163d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi163 φ (P + Q) = psi163 φ P + psi163 φ Q := fun P Q => by
    unfold psi163; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi163d φ (P + Q) = psi163d φ P + psi163d φ Q := fun P Q => by
    unfold psi163d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi163 φ (k • P) = k • psi163 φ P := fun k P => by
    unfold psi163; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (14 : ℤ) k, mul_comm (3 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi163d φ (k • P) = k • psi163d φ P := fun k P => by
    unfold psi163d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (11 : ℤ) k, mul_comm (3 : ℤ) k]
  have hnorm1 : ∀ P : G, psi163d φ (psi163 φ P) = (163 : ℤ) • P := fun P => by
    unfold psi163d psi163
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h163 : (163 : ℤ) • P = (154 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h42 : (42 : ℤ) • φ P = (33 : ℤ) • φ P + (9 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h163, h42]; abel
  have hnorm2 : ∀ P : G, psi163 φ (psi163d φ P) = (163 : ℤ) • P := fun P => by
    unfold psi163 psi163d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h163 : (163 : ℤ) • P = (154 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h42 : (42 : ℤ) • φ P = (33 : ℤ) • φ P + (9 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h163, h42]; abel
  have htr : ∀ P : G, psi163 φ P + psi163d φ P = (25 : ℤ) • P := fun P => by
    unfold psi163 psi163d
    have h25 : (25 : ℤ) • P = (14 : ℤ) • P + (11 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h25]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi163 φ P)
    rw [hnorm1 P] at h1
    calc psi163 φ (psi163 φ P) - (25 : ℤ) • psi163 φ P + (163 : ℤ) • P
        = (psi163 φ (psi163 φ P) + (163 : ℤ) • P) - (25 : ℤ) • psi163 φ P := by abel
      _ = (25 : ℤ) • psi163 φ P - (25 : ℤ) • psi163 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h163
    dsimp only
    have hsum : (150 : ℤ) • psi163d φ P + (150 : ℤ) • psi163 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (150 * 25 : ℤ) = 1 + 23 * 163 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h163, zsmul_zero, add_zero]
    have hk1 : psi163 φ ((150 : ℤ) • psi163d φ P) = 0 := by rw [hsmul1, hnorm2 P, h163, zsmul_zero]
    have hk2 : psi163d φ ((150 : ℤ) • psi163 φ P) = 0 := by rw [hsmul2, hnorm1 P, h163, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_163 : (163 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi163d; simp [zsmul_zero]
    have hQ2_163 : (163 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi163; simp [zsmul_zero]
    have hd1 : psi163d φ P = (25 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi163 φ P = (25 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (150 * 25 : ℤ) = 1 + 23 * 163 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_163, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (150 * 25 : ℤ) = 1 + 23 * 163 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_163, zsmul_zero, add_zero]

end B51F_2

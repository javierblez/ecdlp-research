import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel

namespace B41F_2

def psi67 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (9 : ℤ) • P + (2 : ℤ) • φ P

def psi67d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (7 : ℤ) • P - (2 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 67` CM Endomorphism `[9 + 2*ω]`, Dual `[7 - 2*ω]` & Canonical
    `E[67] = ker(ψ67) ⊕ ker(ψ67d)` Direct-Sum Splitting Theorem. -/
theorem j0_split_prime_67_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi67d φ (psi67 φ P) = (67 : ℤ) • P ∧
              psi67 φ (psi67d φ P) = (67 : ℤ) • P ∧
              psi67 φ P + psi67d φ P = (16 : ℤ) • P) ∧
    (∀ P : G, psi67 φ (psi67 φ P) - (16 : ℤ) • psi67 φ P + (67 : ℤ) • P = 0) ∧
    (∀ P : G, (67 : ℤ) • P = 0 →
      let P1 := (21 : ℤ) • psi67d φ P
      let P2 := (21 : ℤ) • psi67 φ P
      P = P1 + P2 ∧ psi67 φ P1 = 0 ∧ psi67d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi67 φ Q1 = 0 → psi67d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi67 φ (P + Q) = psi67 φ P + psi67 φ Q := fun P Q => by
    unfold psi67; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi67d φ (P + Q) = psi67d φ P + psi67d φ Q := fun P Q => by
    unfold psi67d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi67 φ (k • P) = k • psi67 φ P := fun k P => by
    unfold psi67; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (9 : ℤ) k, mul_comm (2 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi67d φ (k • P) = k • psi67d φ P := fun k P => by
    unfold psi67d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (7 : ℤ) k, mul_comm (2 : ℤ) k]
  have hnorm1 : ∀ P : G, psi67d φ (psi67 φ P) = (67 : ℤ) • P := fun P => by
    unfold psi67d psi67
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h67 : (67 : ℤ) • P = (63 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h18 : (18 : ℤ) • φ P = (14 : ℤ) • φ P + (4 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h67, h18]; abel
  have hnorm2 : ∀ P : G, psi67 φ (psi67d φ P) = (67 : ℤ) • P := fun P => by
    unfold psi67 psi67d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h67 : (67 : ℤ) • P = (63 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h18 : (18 : ℤ) • φ P = (14 : ℤ) • φ P + (4 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h67, h18]; abel
  have htr : ∀ P : G, psi67 φ P + psi67d φ P = (16 : ℤ) • P := fun P => by
    unfold psi67 psi67d
    have h16 : (16 : ℤ) • P = (9 : ℤ) • P + (7 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h16]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi67 φ P)
    rw [hnorm1 P] at h1
    calc psi67 φ (psi67 φ P) - (16 : ℤ) • psi67 φ P + (67 : ℤ) • P
        = (psi67 φ (psi67 φ P) + (67 : ℤ) • P) - (16 : ℤ) • psi67 φ P := by abel
      _ = (16 : ℤ) • psi67 φ P - (16 : ℤ) • psi67 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h67
    dsimp only
    have hsum : (21 : ℤ) • psi67d φ P + (21 : ℤ) • psi67 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (21 * 16 : ℤ) = 1 + 5 * 67 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h67, zsmul_zero, add_zero]
    have hk1 : psi67 φ ((21 : ℤ) • psi67d φ P) = 0 := by
      rw [hsmul1, hnorm2 P, h67, zsmul_zero]
    have hk2 : psi67d φ ((21 : ℤ) • psi67 φ P) = 0 := by
      rw [hsmul2, hnorm1 P, h67, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_67 : (67 : ℤ) • Q1 = 0 := by
      rw [← hnorm1 Q1, hQ1]; unfold psi67d; simp [zsmul_zero]
    have hQ2_67 : (67 : ℤ) • Q2 = 0 := by
      rw [← hnorm2 Q2, hQ2]; unfold psi67; simp [zsmul_zero]
    have hd1 : psi67d φ P = (16 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi67 φ P = (16 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (21 * 16 : ℤ) = 1 + 5 * 67 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_67, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (21 * 16 : ℤ) = 1 + 5 * 67 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_67, zsmul_zero, add_zero]

end B41F_2

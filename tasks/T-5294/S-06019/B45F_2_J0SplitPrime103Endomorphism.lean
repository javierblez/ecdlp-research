import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B45F_2

def psi103 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (11 : ℤ) • P + (2 : ℤ) • φ P

def psi103d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (9 : ℤ) • P - (2 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 103` CM Endomorphism `[11 + 2*ω]`, Dual `[9 - 2*ω]` & Canonical
    `E[103] = ker(ψ103) ⊕ ker(ψ103d)` Direct-Sum Splitting Theorem. -/
theorem j0_split_prime_103_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi103d φ (psi103 φ P) = (103 : ℤ) • P ∧
              psi103 φ (psi103d φ P) = (103 : ℤ) • P ∧
              psi103 φ P + psi103d φ P = (20 : ℤ) • P) ∧
    (∀ P : G, psi103 φ (psi103 φ P) - (20 : ℤ) • psi103 φ P + (103 : ℤ) • P = 0) ∧
    (∀ P : G, (103 : ℤ) • P = 0 →
      let P1 := (67 : ℤ) • psi103d φ P
      let P2 := (67 : ℤ) • psi103 φ P
      P = P1 + P2 ∧ psi103 φ P1 = 0 ∧ psi103d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi103 φ Q1 = 0 → psi103d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi103 φ (P + Q) = psi103 φ P + psi103 φ Q := fun P Q => by
    unfold psi103; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi103d φ (P + Q) = psi103d φ P + psi103d φ Q := fun P Q => by
    unfold psi103d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi103 φ (k • P) = k • psi103 φ P := fun k P => by
    unfold psi103; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (11 : ℤ) k, mul_comm (2 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi103d φ (k • P) = k • psi103d φ P := fun k P => by
    unfold psi103d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (9 : ℤ) k, mul_comm (2 : ℤ) k]
  have hnorm1 : ∀ P : G, psi103d φ (psi103 φ P) = (103 : ℤ) • P := fun P => by
    unfold psi103d psi103
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h103 : (103 : ℤ) • P = (99 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h22 : (22 : ℤ) • φ P = (18 : ℤ) • φ P + (4 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h103, h22]; abel
  have hnorm2 : ∀ P : G, psi103 φ (psi103d φ P) = (103 : ℤ) • P := fun P => by
    unfold psi103 psi103d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h103 : (103 : ℤ) • P = (99 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h22 : (22 : ℤ) • φ P = (18 : ℤ) • φ P + (4 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h103, h22]; abel
  have htr : ∀ P : G, psi103 φ P + psi103d φ P = (20 : ℤ) • P := fun P => by
    unfold psi103 psi103d
    have h20 : (20 : ℤ) • P = (11 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h20]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi103 φ P)
    rw [hnorm1 P] at h1
    calc psi103 φ (psi103 φ P) - (20 : ℤ) • psi103 φ P + (103 : ℤ) • P
        = (psi103 φ (psi103 φ P) + (103 : ℤ) • P) - (20 : ℤ) • psi103 φ P := by abel
      _ = (20 : ℤ) • psi103 φ P - (20 : ℤ) • psi103 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h103
    dsimp only
    have hsum : (67 : ℤ) • psi103d φ P + (67 : ℤ) • psi103 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (67 * 20 : ℤ) = 1 + 13 * 103 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h103, zsmul_zero, add_zero]
    have hk1 : psi103 φ ((67 : ℤ) • psi103d φ P) = 0 := by
      rw [hsmul1, hnorm2 P, h103, zsmul_zero]
    have hk2 : psi103d φ ((67 : ℤ) • psi103 φ P) = 0 := by
      rw [hsmul2, hnorm1 P, h103, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_103 : (103 : ℤ) • Q1 = 0 := by
      rw [← hnorm1 Q1, hQ1]; unfold psi103d; simp [zsmul_zero]
    have hQ2_103 : (103 : ℤ) • Q2 = 0 := by
      rw [← hnorm2 Q2, hQ2]; unfold psi103; simp [zsmul_zero]
    have hd1 : psi103d φ P = (20 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi103 φ P = (20 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (67 * 20 : ℤ) = 1 + 13 * 103 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_103, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (67 * 20 : ℤ) = 1 + 13 * 103 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_103, zsmul_zero, add_zero]

end B45F_2

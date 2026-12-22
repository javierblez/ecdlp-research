import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B64F_2

def psi331 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (21 : ℤ) • P + (10 : ℤ) • φ P

def psi331d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (11 : ℤ) • P - (10 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 331` CM Endomorphism `[21 + 10ω]`, Dual `[11 - 10ω]` & Canonical
    `E[331] = ker(ψ331) ⊕ ker(ψ331d)` Direct-Sum Splitting Theorem (`300*32 - 29*331 = 1`). -/
theorem j0_split_prime_331_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi331d φ (psi331 φ P) = (331 : ℤ) • P ∧
              psi331 φ (psi331d φ P) = (331 : ℤ) • P ∧
              psi331 φ P + psi331d φ P = (32 : ℤ) • P) ∧
    (∀ P : G, psi331 φ (psi331 φ P) - (32 : ℤ) • psi331 φ P + (331 : ℤ) • P = 0) ∧
    (∀ P : G, (331 : ℤ) • P = 0 →
      let P1 := (300 : ℤ) • psi331d φ P
      let P2 := (300 : ℤ) • psi331 φ P
      P = P1 + P2 ∧ psi331 φ P1 = 0 ∧ psi331d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi331 φ Q1 = 0 → psi331d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi331 φ (P + Q) = psi331 φ P + psi331 φ Q := fun P Q => by
    unfold psi331; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi331d φ (P + Q) = psi331d φ P + psi331d φ Q := fun P Q => by
    unfold psi331d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi331 φ (k • P) = k • psi331 φ P := fun k P => by
    unfold psi331; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                      mul_comm (21 : ℤ) k, mul_comm (10 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi331d φ (k • P) = k • psi331d φ P := fun k P => by
    unfold psi331d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                       mul_comm (11 : ℤ) k, mul_comm (10 : ℤ) k]
  have hnorm1 : ∀ P : G, psi331d φ (psi331 φ P) = (331 : ℤ) • P := fun P => by
    unfold psi331d psi331
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h331 : (331 : ℤ) • P = (231 : ℤ) • P + (100 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h210 : (210 : ℤ) • φ P = (110 : ℤ) • φ P + (100 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h331, h210]; abel
  have hnorm2 : ∀ P : G, psi331 φ (psi331d φ P) = (331 : ℤ) • P := fun P => by
    unfold psi331 psi331d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h331 : (331 : ℤ) • P = (231 : ℤ) • P + (100 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h210 : (210 : ℤ) • φ P = (110 : ℤ) • φ P + (100 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h331, h210]; abel
  have htr : ∀ P : G, psi331 φ P + psi331d φ P = (32 : ℤ) • P := fun P => by
    unfold psi331 psi331d
    have h32 : (32 : ℤ) • P = (21 : ℤ) • P + (11 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h32]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi331 φ P)
    rw [hnorm1 P] at h1
    calc psi331 φ (psi331 φ P) - (32 : ℤ) • psi331 φ P + (331 : ℤ) • P
        = (psi331 φ (psi331 φ P) + (331 : ℤ) • P) - (32 : ℤ) • psi331 φ P := by abel
      _ = (32 : ℤ) • psi331 φ P - (32 : ℤ) • psi331 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h331
    dsimp only
    have hsum : (300 : ℤ) • psi331d φ P + (300 : ℤ) • psi331 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (300 * 32 : ℤ) = 1 + 29 * 331 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h331, zsmul_zero, add_zero]
    have hk1 : psi331 φ ((300 : ℤ) • psi331d φ P) = 0 := by rw [hsmul1, hnorm2 P, h331, zsmul_zero]
    have hk2 : psi331d φ ((300 : ℤ) • psi331 φ P) = 0 := by rw [hsmul2, hnorm1 P, h331, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_331 : (331 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi331d; simp [zsmul_zero]
    have hQ2_331 : (331 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi331; simp [zsmul_zero]
    have hd1 : psi331d φ P = (32 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi331 φ P = (32 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (300 * 32 : ℤ) = 1 + 29 * 331 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_331, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (300 * 32 : ℤ) = 1 + 29 * 331 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_331, zsmul_zero, add_zero]

end B64F_2

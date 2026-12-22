import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B53F_2

def psi193 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (16 : ℤ) • P + (7 : ℤ) • φ P

def psi193d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (9 : ℤ) • P - (7 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 193` CM Endomorphism `[16 + 7*ω]`, Dual `[9 - 7*ω]` & Canonical
    `E[193] = ker(ψ193) ⊕ ker(ψ193d)` Direct-Sum Splitting Theorem (`139*25 - 18*193 = 1`). -/
theorem j0_split_prime_193_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi193d φ (psi193 φ P) = (193 : ℤ) • P ∧
              psi193 φ (psi193d φ P) = (193 : ℤ) • P ∧
              psi193 φ P + psi193d φ P = (25 : ℤ) • P) ∧
    (∀ P : G, psi193 φ (psi193 φ P) - (25 : ℤ) • psi193 φ P + (193 : ℤ) • P = 0) ∧
    (∀ P : G, (193 : ℤ) • P = 0 →
      let P1 := (139 : ℤ) • psi193d φ P
      let P2 := (139 : ℤ) • psi193 φ P
      P = P1 + P2 ∧ psi193 φ P1 = 0 ∧ psi193d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi193 φ Q1 = 0 → psi193d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi193 φ (P + Q) = psi193 φ P + psi193 φ Q := fun P Q => by
    unfold psi193; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi193d φ (P + Q) = psi193d φ P + psi193d φ Q := fun P Q => by
    unfold psi193d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi193 φ (k • P) = k • psi193 φ P := fun k P => by
    unfold psi193; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (16 : ℤ) k, mul_comm (7 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi193d φ (k • P) = k • psi193d φ P := fun k P => by
    unfold psi193d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (9 : ℤ) k, mul_comm (7 : ℤ) k]
  have hnorm1 : ∀ P : G, psi193d φ (psi193 φ P) = (193 : ℤ) • P := fun P => by
    unfold psi193d psi193
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h193 : (193 : ℤ) • P = (144 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h112 : (112 : ℤ) • φ P = (63 : ℤ) • φ P + (49 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h193, h112]; abel
  have hnorm2 : ∀ P : G, psi193 φ (psi193d φ P) = (193 : ℤ) • P := fun P => by
    unfold psi193 psi193d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h193 : (193 : ℤ) • P = (144 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h112 : (112 : ℤ) • φ P = (63 : ℤ) • φ P + (49 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h193, h112]; abel
  have htr : ∀ P : G, psi193 φ P + psi193d φ P = (25 : ℤ) • P := fun P => by
    unfold psi193 psi193d
    have h25 : (25 : ℤ) • P = (16 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h25]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi193 φ P)
    rw [hnorm1 P] at h1
    calc psi193 φ (psi193 φ P) - (25 : ℤ) • psi193 φ P + (193 : ℤ) • P
        = (psi193 φ (psi193 φ P) + (193 : ℤ) • P) - (25 : ℤ) • psi193 φ P := by abel
      _ = (25 : ℤ) • psi193 φ P - (25 : ℤ) • psi193 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h193
    dsimp only
    have hsum : (139 : ℤ) • psi193d φ P + (139 : ℤ) • psi193 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (139 * 25 : ℤ) = 1 + 18 * 193 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h193, zsmul_zero, add_zero]
    have hk1 : psi193 φ ((139 : ℤ) • psi193d φ P) = 0 := by rw [hsmul1, hnorm2 P, h193, zsmul_zero]
    have hk2 : psi193d φ ((139 : ℤ) • psi193 φ P) = 0 := by rw [hsmul2, hnorm1 P, h193, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_193 : (193 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi193d; simp [zsmul_zero]
    have hQ2_193 : (193 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi193; simp [zsmul_zero]
    have hd1 : psi193d φ P = (25 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi193 φ P = (25 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (139 * 25 : ℤ) = 1 + 18 * 193 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_193, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (139 * 25 : ℤ) = 1 + 18 * 193 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_193, zsmul_zero, add_zero]

end B53F_2

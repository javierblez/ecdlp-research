import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B44F_2

def psi97 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (11 : ℤ) • P + (3 : ℤ) • φ P

def psi97d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (8 : ℤ) • P - (3 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 97` CM Endomorphism `[11 + 3*ω]`, Dual `[8 - 3*ω]` & Canonical
    `E[97] = ker(ψ97) ⊕ ker(ψ97d)` Direct-Sum Splitting Theorem. -/
theorem j0_split_prime_97_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi97d φ (psi97 φ P) = (97 : ℤ) • P ∧
              psi97 φ (psi97d φ P) = (97 : ℤ) • P ∧
              psi97 φ P + psi97d φ P = (19 : ℤ) • P) ∧
    (∀ P : G, psi97 φ (psi97 φ P) - (19 : ℤ) • psi97 φ P + (97 : ℤ) • P = 0) ∧
    (∀ P : G, (97 : ℤ) • P = 0 →
      let P1 := (46 : ℤ) • psi97d φ P
      let P2 := (46 : ℤ) • psi97 φ P
      P = P1 + P2 ∧ psi97 φ P1 = 0 ∧ psi97d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi97 φ Q1 = 0 → psi97d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi97 φ (P + Q) = psi97 φ P + psi97 φ Q := fun P Q => by
    unfold psi97; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi97d φ (P + Q) = psi97d φ P + psi97d φ Q := fun P Q => by
    unfold psi97d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi97 φ (k • P) = k • psi97 φ P := fun k P => by
    unfold psi97; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (11 : ℤ) k, mul_comm (3 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi97d φ (k • P) = k • psi97d φ P := fun k P => by
    unfold psi97d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (8 : ℤ) k, mul_comm (3 : ℤ) k]
  have hnorm1 : ∀ P : G, psi97d φ (psi97 φ P) = (97 : ℤ) • P := fun P => by
    unfold psi97d psi97
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h97 : (97 : ℤ) • P = (88 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h33 : (33 : ℤ) • φ P = (24 : ℤ) • φ P + (9 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h97, h33]; abel
  have hnorm2 : ∀ P : G, psi97 φ (psi97d φ P) = (97 : ℤ) • P := fun P => by
    unfold psi97 psi97d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h97 : (97 : ℤ) • P = (88 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h33 : (33 : ℤ) • φ P = (24 : ℤ) • φ P + (9 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h97, h33]; abel
  have htr : ∀ P : G, psi97 φ P + psi97d φ P = (19 : ℤ) • P := fun P => by
    unfold psi97 psi97d
    have h19 : (19 : ℤ) • P = (11 : ℤ) • P + (8 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h19]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi97 φ P)
    rw [hnorm1 P] at h1
    calc psi97 φ (psi97 φ P) - (19 : ℤ) • psi97 φ P + (97 : ℤ) • P
        = (psi97 φ (psi97 φ P) + (97 : ℤ) • P) - (19 : ℤ) • psi97 φ P := by abel
      _ = (19 : ℤ) • psi97 φ P - (19 : ℤ) • psi97 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h97
    dsimp only
    have hsum : (46 : ℤ) • psi97d φ P + (46 : ℤ) • psi97 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (46 * 19 : ℤ) = 1 + 9 * 97 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h97, zsmul_zero, add_zero]
    have hk1 : psi97 φ ((46 : ℤ) • psi97d φ P) = 0 := by
      rw [hsmul1, hnorm2 P, h97, zsmul_zero]
    have hk2 : psi97d φ ((46 : ℤ) • psi97 φ P) = 0 := by
      rw [hsmul2, hnorm1 P, h97, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_97 : (97 : ℤ) • Q1 = 0 := by
      rw [← hnorm1 Q1, hQ1]; unfold psi97d; simp [zsmul_zero]
    have hQ2_97 : (97 : ℤ) • Q2 = 0 := by
      rw [← hnorm2 Q2, hQ2]; unfold psi97; simp [zsmul_zero]
    have hd1 : psi97d φ P = (19 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi97 φ P = (19 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (46 * 19 : ℤ) = 1 + 9 * 97 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_97, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (46 * 19 : ℤ) = 1 + 9 * 97 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_97, zsmul_zero, add_zero]

end B44F_2

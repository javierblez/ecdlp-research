import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B52F_2

def psi181 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (15 : ℤ) • P + (4 : ℤ) • φ P

def psi181d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (11 : ℤ) • P - (4 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 181` CM Endomorphism `[15 + 4*ω]`, Dual `[11 - 4*ω]` & Canonical
    `E[181] = ker(ψ181) ⊕ ker(ψ181d)` Direct-Sum Splitting Theorem (`7*26 - 181 = 1`). -/
theorem j0_split_prime_181_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi181d φ (psi181 φ P) = (181 : ℤ) • P ∧
              psi181 φ (psi181d φ P) = (181 : ℤ) • P ∧
              psi181 φ P + psi181d φ P = (26 : ℤ) • P) ∧
    (∀ P : G, psi181 φ (psi181 φ P) - (26 : ℤ) • psi181 φ P + (181 : ℤ) • P = 0) ∧
    (∀ P : G, (181 : ℤ) • P = 0 →
      let P1 := (7 : ℤ) • psi181d φ P
      let P2 := (7 : ℤ) • psi181 φ P
      P = P1 + P2 ∧ psi181 φ P1 = 0 ∧ psi181d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi181 φ Q1 = 0 → psi181d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi181 φ (P + Q) = psi181 φ P + psi181 φ Q := fun P Q => by
    unfold psi181; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi181d φ (P + Q) = psi181d φ P + psi181d φ Q := fun P Q => by
    unfold psi181d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi181 φ (k • P) = k • psi181 φ P := fun k P => by
    unfold psi181; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (15 : ℤ) k, mul_comm (4 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi181d φ (k • P) = k • psi181d φ P := fun k P => by
    unfold psi181d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (11 : ℤ) k, mul_comm (4 : ℤ) k]
  have hnorm1 : ∀ P : G, psi181d φ (psi181 φ P) = (181 : ℤ) • P := fun P => by
    unfold psi181d psi181
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h181 : (181 : ℤ) • P = (165 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h60 : (60 : ℤ) • φ P = (44 : ℤ) • φ P + (16 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h181, h60]; abel
  have hnorm2 : ∀ P : G, psi181 φ (psi181d φ P) = (181 : ℤ) • P := fun P => by
    unfold psi181 psi181d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h181 : (181 : ℤ) • P = (165 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h60 : (60 : ℤ) • φ P = (44 : ℤ) • φ P + (16 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h181, h60]; abel
  have htr : ∀ P : G, psi181 φ P + psi181d φ P = (26 : ℤ) • P := fun P => by
    unfold psi181 psi181d
    have h26 : (26 : ℤ) • P = (15 : ℤ) • P + (11 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h26]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi181 φ P)
    rw [hnorm1 P] at h1
    calc psi181 φ (psi181 φ P) - (26 : ℤ) • psi181 φ P + (181 : ℤ) • P
        = (psi181 φ (psi181 φ P) + (181 : ℤ) • P) - (26 : ℤ) • psi181 φ P := by abel
      _ = (26 : ℤ) • psi181 φ P - (26 : ℤ) • psi181 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h181
    dsimp only
    have hsum : (7 : ℤ) • psi181d φ P + (7 : ℤ) • psi181 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (7 * 26 : ℤ) = 1 + 1 * 181 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h181, zsmul_zero, add_zero]
    have hk1 : psi181 φ ((7 : ℤ) • psi181d φ P) = 0 := by rw [hsmul1, hnorm2 P, h181, zsmul_zero]
    have hk2 : psi181d φ ((7 : ℤ) • psi181 φ P) = 0 := by rw [hsmul2, hnorm1 P, h181, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_181 : (181 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi181d; simp [zsmul_zero]
    have hQ2_181 : (181 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi181; simp [zsmul_zero]
    have hd1 : psi181d φ P = (26 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi181 φ P = (26 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (7 * 26 : ℤ) = 1 + 1 * 181 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_181, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (7 * 26 : ℤ) = 1 + 1 * 181 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_181, zsmul_zero, add_zero]

end B52F_2

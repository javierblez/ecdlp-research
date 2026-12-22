import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B55F_2

def psi211 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (15 : ℤ) • P + φ P

def psi211d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (14 : ℤ) • P - φ P

/-- `j = 0` Split-Prime `l = 211` CM Endomorphism `[15 + ω]`, Dual `[14 - ω]` & Canonical
    `E[211] = ker(ψ211) ⊕ ker(ψ211d)` Direct-Sum Splitting Theorem (`131*29 - 18*211 = 1`). -/
theorem j0_split_prime_211_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi211d φ (psi211 φ P) = (211 : ℤ) • P ∧
              psi211 φ (psi211d φ P) = (211 : ℤ) • P ∧
              psi211 φ P + psi211d φ P = (29 : ℤ) • P) ∧
    (∀ P : G, psi211 φ (psi211 φ P) - (29 : ℤ) • psi211 φ P + (211 : ℤ) • P = 0) ∧
    (∀ P : G, (211 : ℤ) • P = 0 →
      let P1 := (131 : ℤ) • psi211d φ P
      let P2 := (131 : ℤ) • psi211 φ P
      P = P1 + P2 ∧ psi211 φ P1 = 0 ∧ psi211d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi211 φ Q1 = 0 → psi211d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi211 φ (P + Q) = psi211 φ P + psi211 φ Q := fun P Q => by
    unfold psi211; rw [map_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi211d φ (P + Q) = psi211d φ P + psi211d φ Q := fun P Q => by
    unfold psi211d; rw [map_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi211 φ (k • P) = k • psi211 φ P := fun k P => by
    unfold psi211; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, mul_comm (15 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi211d φ (k • P) = k • psi211d φ P := fun k P => by
    unfold psi211d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, mul_comm (14 : ℤ) k]
  have hnorm1 : ∀ P : G, psi211d φ (psi211 φ P) = (211 : ℤ) • P := fun P => by
    unfold psi211d psi211
    rw [map_add, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h211 : (211 : ℤ) • P = (210 : ℤ) • P + P := by
      calc (211 : ℤ) • P = (210 + 1 : ℤ) • P := by norm_num
        _ = (210 : ℤ) • P + P := by rw [add_zsmul, one_zsmul]
    have h15 : (15 : ℤ) • φ P = (14 : ℤ) • φ P + φ P := by
      calc (15 : ℤ) • φ P = (14 + 1 : ℤ) • φ P := by norm_num
        _ = (14 : ℤ) • φ P + φ P := by rw [add_zsmul, one_zsmul]
    norm_num; rw [h211, h15]; abel
  have hnorm2 : ∀ P : G, psi211 φ (psi211d φ P) = (211 : ℤ) • P := fun P => by
    unfold psi211 psi211d
    rw [map_sub, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h211 : (211 : ℤ) • P = (210 : ℤ) • P + P := by
      calc (211 : ℤ) • P = (210 + 1 : ℤ) • P := by norm_num
        _ = (210 : ℤ) • P + P := by rw [add_zsmul, one_zsmul]
    have h15 : (15 : ℤ) • φ P = (14 : ℤ) • φ P + φ P := by
      calc (15 : ℤ) • φ P = (14 + 1 : ℤ) • φ P := by norm_num
        _ = (14 : ℤ) • φ P + φ P := by rw [add_zsmul, one_zsmul]
    norm_num; rw [h211, h15]; abel
  have htr : ∀ P : G, psi211 φ P + psi211d φ P = (29 : ℤ) • P := fun P => by
    unfold psi211 psi211d
    have h29 : (29 : ℤ) • P = (15 : ℤ) • P + (14 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h29]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi211 φ P)
    rw [hnorm1 P] at h1
    calc psi211 φ (psi211 φ P) - (29 : ℤ) • psi211 φ P + (211 : ℤ) • P
        = (psi211 φ (psi211 φ P) + (211 : ℤ) • P) - (29 : ℤ) • psi211 φ P := by abel
      _ = (29 : ℤ) • psi211 φ P - (29 : ℤ) • psi211 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h211
    dsimp only
    have hsum : (131 : ℤ) • psi211d φ P + (131 : ℤ) • psi211 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (131 * 29 : ℤ) = 1 + 18 * 211 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h211, zsmul_zero, add_zero]
    have hk1 : psi211 φ ((131 : ℤ) • psi211d φ P) = 0 := by rw [hsmul1, hnorm2 P, h211, zsmul_zero]
    have hk2 : psi211d φ ((131 : ℤ) • psi211 φ P) = 0 := by rw [hsmul2, hnorm1 P, h211, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_211 : (211 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi211d; simp [zsmul_zero]
    have hQ2_211 : (211 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi211; simp [zsmul_zero]
    have hd1 : psi211d φ P = (29 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi211 φ P = (29 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (131 * 29 : ℤ) = 1 + 18 * 211 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_211, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (131 * 29 : ℤ) = 1 + 18 * 211 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_211, zsmul_zero, add_zero]

end B55F_2

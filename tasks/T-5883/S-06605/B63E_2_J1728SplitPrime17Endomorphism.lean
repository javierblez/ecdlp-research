import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B63E_2

def psi17 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (4 : ℤ) • P + φ P

def psi17d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (4 : ℤ) • P - φ P

/-- `j = 1728` Fermat Split-Prime `l = 17` CM Endomorphism `[4 + i]`, Dual `[4 - i]` & Canonical
    `E[17] = ker(ψ17) ⊕ ker(ψ17d)` Direct-Sum Splitting Theorem (`15*8 - 7*17 = 1`). -/
theorem j1728_split_prime_17_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi17d φ (psi17 φ P) = (17 : ℤ) • P ∧
              psi17 φ (psi17d φ P) = (17 : ℤ) • P ∧
              psi17 φ P + psi17d φ P = (8 : ℤ) • P) ∧
    (∀ P : G, psi17 φ (psi17 φ P) - (8 : ℤ) • psi17 φ P + (17 : ℤ) • P = 0) ∧
    (∀ P : G, (17 : ℤ) • P = 0 →
      let P1 := (15 : ℤ) • psi17d φ P
      let P2 := (15 : ℤ) • psi17 φ P
      P = P1 + P2 ∧ psi17 φ P1 = 0 ∧ psi17d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi17 φ Q1 = 0 → psi17d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hadd1 : ∀ P Q : G, psi17 φ (P + Q) = psi17 φ P + psi17 φ Q := fun P Q => by
    unfold psi17; rw [map_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi17d φ (P + Q) = psi17d φ P + psi17d φ Q := fun P Q => by
    unfold psi17d; rw [map_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi17 φ (k • P) = k • psi17 φ P := fun k P => by
    unfold psi17; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, mul_comm (4 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi17d φ (k • P) = k • psi17d φ P := fun k P => by
    unfold psi17d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, mul_comm (4 : ℤ) k]
  have hnorm1 : ∀ P : G, psi17d φ (psi17 φ P) = (17 : ℤ) • P := fun P => by
    unfold psi17d psi17
    rw [map_add, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have h17 : (17 : ℤ) • P = (16 : ℤ) • P + P := by
      calc (17 : ℤ) • P = (16 + 1 : ℤ) • P := by norm_num
        _ = (16 : ℤ) • P + P := by rw [add_zsmul, one_zsmul]
    norm_num; rw [h17]; abel
  have hnorm2 : ∀ P : G, psi17 φ (psi17d φ P) = (17 : ℤ) • P := fun P => by
    unfold psi17 psi17d
    rw [map_sub, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h17 : (17 : ℤ) • P = (16 : ℤ) • P + P := by
      calc (17 : ℤ) • P = (16 + 1 : ℤ) • P := by norm_num
        _ = (16 : ℤ) • P + P := by rw [add_zsmul, one_zsmul]
    norm_num; rw [h17]; abel
  have htr : ∀ P : G, psi17 φ P + psi17d φ P = (8 : ℤ) • P := fun P => by
    unfold psi17 psi17d
    have h8 : (8 : ℤ) • P = (4 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h8]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi17 φ P)
    rw [hnorm1 P] at h1
    calc psi17 φ (psi17 φ P) - (8 : ℤ) • psi17 φ P + (17 : ℤ) • P
        = (psi17 φ (psi17 φ P) + (17 : ℤ) • P) - (8 : ℤ) • psi17 φ P := by abel
      _ = (8 : ℤ) • psi17 φ P - (8 : ℤ) • psi17 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h17
    dsimp only
    have hsum : (15 : ℤ) • psi17d φ P + (15 : ℤ) • psi17 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (15 * 8 : ℤ) = 1 + 7 * 17 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h17, zsmul_zero, add_zero]
    have hk1 : psi17 φ ((15 : ℤ) • psi17d φ P) = 0 := by rw [hsmul1, hnorm2 P, h17, zsmul_zero]
    have hk2 : psi17d φ ((15 : ℤ) • psi17 φ P) = 0 := by rw [hsmul2, hnorm1 P, h17, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_17 : (17 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi17d; simp [zsmul_zero]
    have hQ2_17 : (17 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi17; simp [zsmul_zero]
    have hd1 : psi17d φ P = (8 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi17 φ P = (8 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (15 * 8 : ℤ) = 1 + 7 * 17 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_17, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (15 * 8 : ℤ) = 1 + 7 * 17 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_17, zsmul_zero, add_zero]

end B63E_2

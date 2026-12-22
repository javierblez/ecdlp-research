import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B62E_2

def psi13 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (3 : ℤ) • P + (2 : ℤ) • φ P

def psi13d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (3 : ℤ) • P - (2 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 13` CM Endomorphism `[3 + 2i]`, Dual `[3 - 2i]` & Canonical
    `E[13] = ker(ψ13) ⊕ ker(ψ13d)` Direct-Sum Splitting Theorem (`11*6 - 5*13 = 1`). -/
theorem j1728_split_prime_13_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi13d φ (psi13 φ P) = (13 : ℤ) • P ∧
              psi13 φ (psi13d φ P) = (13 : ℤ) • P ∧
              psi13 φ P + psi13d φ P = (6 : ℤ) • P) ∧
    (∀ P : G, psi13 φ (psi13 φ P) - (6 : ℤ) • psi13 φ P + (13 : ℤ) • P = 0) ∧
    (∀ P : G, (13 : ℤ) • P = 0 →
      let P1 := (11 : ℤ) • psi13d φ P
      let P2 := (11 : ℤ) • psi13 φ P
      P = P1 + P2 ∧ psi13 φ P1 = 0 ∧ psi13d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi13 φ Q1 = 0 → psi13d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hadd1 : ∀ P Q : G, psi13 φ (P + Q) = psi13 φ P + psi13 φ Q := fun P Q => by
    unfold psi13; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi13d φ (P + Q) = psi13d φ P + psi13d φ Q := fun P Q => by
    unfold psi13d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi13 φ (k • P) = k • psi13 φ P := fun k P => by
    unfold psi13; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                      mul_comm (3 : ℤ) k, mul_comm (2 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi13d φ (k • P) = k • psi13d φ P := fun k P => by
    unfold psi13d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                       mul_comm (3 : ℤ) k, mul_comm (2 : ℤ) k]
  have hnorm1 : ∀ P : G, psi13d φ (psi13 φ P) = (13 : ℤ) • P := fun P => by
    unfold psi13d psi13
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have h13 : (13 : ℤ) • P = (9 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h13]; abel
  have hnorm2 : ∀ P : G, psi13 φ (psi13d φ P) = (13 : ℤ) • P := fun P => by
    unfold psi13 psi13d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h13 : (13 : ℤ) • P = (9 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h13]; abel
  have htr : ∀ P : G, psi13 φ P + psi13d φ P = (6 : ℤ) • P := fun P => by
    unfold psi13 psi13d
    have h6 : (6 : ℤ) • P = (3 : ℤ) • P + (3 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h6]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi13 φ P)
    rw [hnorm1 P] at h1
    calc psi13 φ (psi13 φ P) - (6 : ℤ) • psi13 φ P + (13 : ℤ) • P
        = (psi13 φ (psi13 φ P) + (13 : ℤ) • P) - (6 : ℤ) • psi13 φ P := by abel
      _ = (6 : ℤ) • psi13 φ P - (6 : ℤ) • psi13 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h13
    dsimp only
    have hsum : (11 : ℤ) • psi13d φ P + (11 : ℤ) • psi13 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (11 * 6 : ℤ) = 1 + 5 * 13 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h13, zsmul_zero, add_zero]
    have hk1 : psi13 φ ((11 : ℤ) • psi13d φ P) = 0 := by rw [hsmul1, hnorm2 P, h13, zsmul_zero]
    have hk2 : psi13d φ ((11 : ℤ) • psi13 φ P) = 0 := by rw [hsmul2, hnorm1 P, h13, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_13 : (13 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi13d; simp [zsmul_zero]
    have hQ2_13 : (13 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi13; simp [zsmul_zero]
    have hd1 : psi13d φ P = (6 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi13 φ P = (6 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (11 * 6 : ℤ) = 1 + 5 * 13 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_13, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (11 * 6 : ℤ) = 1 + 5 * 13 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_13, zsmul_zero, add_zero]

end B62E_2

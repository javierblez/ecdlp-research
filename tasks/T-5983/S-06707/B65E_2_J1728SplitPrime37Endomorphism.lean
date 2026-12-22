import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B65E_2

def psi37 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (6 : ℤ) • P + φ P

def psi37d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (6 : ℤ) • P - φ P

/-- `j = 1728` Split-Prime `l = 37` CM Endomorphism `[6 + i]`, Dual `[6 - i]` & Canonical
    `E[37] = ker(ψ37) ⊕ ker(ψ37d)` Direct-Sum Splitting Theorem (`34*12 - 11*37 = 1`). -/
theorem j1728_split_prime_37_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi37d φ (psi37 φ P) = (37 : ℤ) • P ∧
              psi37 φ (psi37d φ P) = (37 : ℤ) • P ∧
              psi37 φ P + psi37d φ P = (12 : ℤ) • P) ∧
    (∀ P : G, psi37 φ (psi37 φ P) - (12 : ℤ) • psi37 φ P + (37 : ℤ) • P = 0) ∧
    (∀ P : G, (37 : ℤ) • P = 0 →
      let P1 := (34 : ℤ) • psi37d φ P
      let P2 := (34 : ℤ) • psi37 φ P
      P = P1 + P2 ∧ psi37 φ P1 = 0 ∧ psi37d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi37 φ Q1 = 0 → psi37d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hadd1 : ∀ P Q : G, psi37 φ (P + Q) = psi37 φ P + psi37 φ Q := fun P Q => by
    unfold psi37; rw [map_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi37d φ (P + Q) = psi37d φ P + psi37d φ Q := fun P Q => by
    unfold psi37d; rw [map_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi37 φ (k • P) = k • psi37 φ P := fun k P => by
    unfold psi37; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, mul_comm (6 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi37d φ (k • P) = k • psi37d φ P := fun k P => by
    unfold psi37d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, mul_comm (6 : ℤ) k]
  have hnorm1 : ∀ P : G, psi37d φ (psi37 φ P) = (37 : ℤ) • P := fun P => by
    unfold psi37d psi37
    rw [map_add, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have h37 : (37 : ℤ) • P = (36 : ℤ) • P + P := by
      calc (37 : ℤ) • P = (36 + 1 : ℤ) • P := by norm_num
        _ = (36 : ℤ) • P + P := by rw [add_zsmul, one_zsmul]
    norm_num; rw [h37]; abel
  have hnorm2 : ∀ P : G, psi37 φ (psi37d φ P) = (37 : ℤ) • P := fun P => by
    unfold psi37 psi37d
    rw [map_sub, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h37 : (37 : ℤ) • P = (36 : ℤ) • P + P := by
      calc (37 : ℤ) • P = (36 + 1 : ℤ) • P := by norm_num
        _ = (36 : ℤ) • P + P := by rw [add_zsmul, one_zsmul]
    norm_num; rw [h37]; abel
  have htr : ∀ P : G, psi37 φ P + psi37d φ P = (12 : ℤ) • P := fun P => by
    unfold psi37 psi37d
    have h12 : (12 : ℤ) • P = (6 : ℤ) • P + (6 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h12]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi37 φ P)
    rw [hnorm1 P] at h1
    calc psi37 φ (psi37 φ P) - (12 : ℤ) • psi37 φ P + (37 : ℤ) • P
        = (psi37 φ (psi37 φ P) + (37 : ℤ) • P) - (12 : ℤ) • psi37 φ P := by abel
      _ = (12 : ℤ) • psi37 φ P - (12 : ℤ) • psi37 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h37
    dsimp only
    have hsum : (34 : ℤ) • psi37d φ P + (34 : ℤ) • psi37 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (34 * 12 : ℤ) = 1 + 11 * 37 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h37, zsmul_zero, add_zero]
    have hk1 : psi37 φ ((34 : ℤ) • psi37d φ P) = 0 := by rw [hsmul1, hnorm2 P, h37, zsmul_zero]
    have hk2 : psi37d φ ((34 : ℤ) • psi37 φ P) = 0 := by rw [hsmul2, hnorm1 P, h37, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_37 : (37 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi37d; simp [zsmul_zero]
    have hQ2_37 : (37 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi37; simp [zsmul_zero]
    have hd1 : psi37d φ P = (12 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi37 φ P = (12 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (34 * 12 : ℤ) = 1 + 11 * 37 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_37, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (34 * 12 : ℤ) = 1 + 11 * 37 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_37, zsmul_zero, add_zero]

end B65E_2

import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B66E_2

def psi41 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (5 : ℤ) • P + (4 : ℤ) • φ P

def psi41d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (5 : ℤ) • P - (4 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 41` CM Endomorphism `[5 + 4i]`, Dual `[5 - 4i]` & Canonical
    `E[41] = ker(ψ41) ⊕ ker(ψ41d)` Direct-Sum Splitting Theorem (`37*10 - 9*41 = 1`). -/
theorem j1728_split_prime_41_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi41d φ (psi41 φ P) = (41 : ℤ) • P ∧
              psi41 φ (psi41d φ P) = (41 : ℤ) • P ∧
              psi41 φ P + psi41d φ P = (10 : ℤ) • P) ∧
    (∀ P : G, psi41 φ (psi41 φ P) - (10 : ℤ) • psi41 φ P + (41 : ℤ) • P = 0) ∧
    (∀ P : G, (41 : ℤ) • P = 0 →
      let P1 := (37 : ℤ) • psi41d φ P
      let P2 := (37 : ℤ) • psi41 φ P
      P = P1 + P2 ∧ psi41 φ P1 = 0 ∧ psi41d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi41 φ Q1 = 0 → psi41d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hadd1 : ∀ P Q : G, psi41 φ (P + Q) = psi41 φ P + psi41 φ Q := fun P Q => by
    unfold psi41; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi41d φ (P + Q) = psi41d φ P + psi41d φ Q := fun P Q => by
    unfold psi41d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi41 φ (k • P) = k • psi41 φ P := fun k P => by
    unfold psi41; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                      mul_comm (5 : ℤ) k, mul_comm (4 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi41d φ (k • P) = k • psi41d φ P := fun k P => by
    unfold psi41d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                       mul_comm (5 : ℤ) k, mul_comm (4 : ℤ) k]
  have hnorm1 : ∀ P : G, psi41d φ (psi41 φ P) = (41 : ℤ) • P := fun P => by
    unfold psi41d psi41
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have h41 : (41 : ℤ) • P = (25 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h41]; abel
  have hnorm2 : ∀ P : G, psi41 φ (psi41d φ P) = (41 : ℤ) • P := fun P => by
    unfold psi41 psi41d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h41 : (41 : ℤ) • P = (25 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h41]; abel
  have htr : ∀ P : G, psi41 φ P + psi41d φ P = (10 : ℤ) • P := fun P => by
    unfold psi41 psi41d
    have h10 : (10 : ℤ) • P = (5 : ℤ) • P + (5 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h10]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi41 φ P)
    rw [hnorm1 P] at h1
    calc psi41 φ (psi41 φ P) - (10 : ℤ) • psi41 φ P + (41 : ℤ) • P
        = (psi41 φ (psi41 φ P) + (41 : ℤ) • P) - (10 : ℤ) • psi41 φ P := by abel
      _ = (10 : ℤ) • psi41 φ P - (10 : ℤ) • psi41 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h41
    dsimp only
    have hsum : (37 : ℤ) • psi41d φ P + (37 : ℤ) • psi41 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (37 * 10 : ℤ) = 1 + 9 * 41 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h41, zsmul_zero, add_zero]
    have hk1 : psi41 φ ((37 : ℤ) • psi41d φ P) = 0 := by rw [hsmul1, hnorm2 P, h41, zsmul_zero]
    have hk2 : psi41d φ ((37 : ℤ) • psi41 φ P) = 0 := by rw [hsmul2, hnorm1 P, h41, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_41 : (41 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi41d; simp [zsmul_zero]
    have hQ2_41 : (41 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi41; simp [zsmul_zero]
    have hd1 : psi41d φ P = (10 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi41 φ P = (10 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (37 * 10 : ℤ) = 1 + 9 * 41 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_41, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (37 * 10 : ℤ) = 1 + 9 * 41 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_41, zsmul_zero, add_zero]

end B66E_2

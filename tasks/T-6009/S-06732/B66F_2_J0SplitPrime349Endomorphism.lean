import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B66F_2

def psi349 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (20 : ℤ) • P + (3 : ℤ) • φ P

def psi349d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (17 : ℤ) • P - (3 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 349` CM Endomorphism `[20 + 3ω]`, Dual `[17 - 3ω]` & Canonical
    `E[349] = ker(ψ349) ⊕ ker(ψ349d)` Direct-Sum Splitting Theorem (`283*37 - 30*349 = 1`). -/
theorem j0_split_prime_349_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi349d φ (psi349 φ P) = (349 : ℤ) • P ∧
              psi349 φ (psi349d φ P) = (349 : ℤ) • P ∧
              psi349 φ P + psi349d φ P = (37 : ℤ) • P) ∧
    (∀ P : G, psi349 φ (psi349 φ P) - (37 : ℤ) • psi349 φ P + (349 : ℤ) • P = 0) ∧
    (∀ P : G, (349 : ℤ) • P = 0 →
      let P1 := (283 : ℤ) • psi349d φ P
      let P2 := (283 : ℤ) • psi349 φ P
      P = P1 + P2 ∧ psi349 φ P1 = 0 ∧ psi349d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi349 φ Q1 = 0 → psi349d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi349 φ (P + Q) = psi349 φ P + psi349 φ Q := fun P Q => by
    unfold psi349; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi349d φ (P + Q) = psi349d φ P + psi349d φ Q := fun P Q => by
    unfold psi349d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi349 φ (k • P) = k • psi349 φ P := fun k P => by
    unfold psi349; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                      mul_comm (20 : ℤ) k, mul_comm (3 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi349d φ (k • P) = k • psi349d φ P := fun k P => by
    unfold psi349d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                       mul_comm (17 : ℤ) k, mul_comm (3 : ℤ) k]
  have hnorm1 : ∀ P : G, psi349d φ (psi349 φ P) = (349 : ℤ) • P := fun P => by
    unfold psi349d psi349
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h349 : (349 : ℤ) • P = (340 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h60 : (60 : ℤ) • φ P = (51 : ℤ) • φ P + (9 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h349, h60]; abel
  have hnorm2 : ∀ P : G, psi349 φ (psi349d φ P) = (349 : ℤ) • P := fun P => by
    unfold psi349 psi349d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h349 : (349 : ℤ) • P = (340 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h60 : (60 : ℤ) • φ P = (51 : ℤ) • φ P + (9 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h349, h60]; abel
  have htr : ∀ P : G, psi349 φ P + psi349d φ P = (37 : ℤ) • P := fun P => by
    unfold psi349 psi349d
    have h37 : (37 : ℤ) • P = (20 : ℤ) • P + (17 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h37]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi349 φ P)
    rw [hnorm1 P] at h1
    calc psi349 φ (psi349 φ P) - (37 : ℤ) • psi349 φ P + (349 : ℤ) • P
        = (psi349 φ (psi349 φ P) + (349 : ℤ) • P) - (37 : ℤ) • psi349 φ P := by abel
      _ = (37 : ℤ) • psi349 φ P - (37 : ℤ) • psi349 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h349
    dsimp only
    have hsum : (283 : ℤ) • psi349d φ P + (283 : ℤ) • psi349 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (283 * 37 : ℤ) = 1 + 30 * 349 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h349, zsmul_zero, add_zero]
    have hk1 : psi349 φ ((283 : ℤ) • psi349d φ P) = 0 := by rw [hsmul1, hnorm2 P, h349, zsmul_zero]
    have hk2 : psi349d φ ((283 : ℤ) • psi349 φ P) = 0 := by rw [hsmul2, hnorm1 P, h349, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_349 : (349 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi349d; simp [zsmul_zero]
    have hQ2_349 : (349 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi349; simp [zsmul_zero]
    have hd1 : psi349d φ P = (37 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi349 φ P = (37 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (283 * 37 : ℤ) = 1 + 30 * 349 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_349, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (283 * 37 : ℤ) = 1 + 30 * 349 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_349, zsmul_zero, add_zero]

end B66F_2

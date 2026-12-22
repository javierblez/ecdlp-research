import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B62F_2

def psi307 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (18 : ℤ) • P + φ P

def psi307d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (17 : ℤ) • P - φ P

/-- `j = 0` Split-Prime `l = 307` CM Endomorphism `[18 + ω]`, Dual `[17 - ω]` & Canonical
    `E[307] = ker(ψ307) ⊕ ker(ψ307d)` Direct-Sum Splitting Theorem (`193*35 - 22*307 = 1`). -/
theorem j0_split_prime_307_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi307d φ (psi307 φ P) = (307 : ℤ) • P ∧
              psi307 φ (psi307d φ P) = (307 : ℤ) • P ∧
              psi307 φ P + psi307d φ P = (35 : ℤ) • P) ∧
    (∀ P : G, psi307 φ (psi307 φ P) - (35 : ℤ) • psi307 φ P + (307 : ℤ) • P = 0) ∧
    (∀ P : G, (307 : ℤ) • P = 0 →
      let P1 := (193 : ℤ) • psi307d φ P
      let P2 := (193 : ℤ) • psi307 φ P
      P = P1 + P2 ∧ psi307 φ P1 = 0 ∧ psi307d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi307 φ Q1 = 0 → psi307d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi307 φ (P + Q) = psi307 φ P + psi307 φ Q := fun P Q => by
    unfold psi307; rw [map_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi307d φ (P + Q) = psi307d φ P + psi307d φ Q := fun P Q => by
    unfold psi307d; rw [map_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi307 φ (k • P) = k • psi307 φ P := fun k P => by
    unfold psi307; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, mul_comm (18 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi307d φ (k • P) = k • psi307d φ P := fun k P => by
    unfold psi307d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, mul_comm (17 : ℤ) k]
  have hnorm1 : ∀ P : G, psi307d φ (psi307 φ P) = (307 : ℤ) • P := fun P => by
    unfold psi307d psi307
    rw [map_add, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h307 : (307 : ℤ) • P = (306 : ℤ) • P + P := by
      calc (307 : ℤ) • P = (306 + 1 : ℤ) • P := by norm_num
        _ = (306 : ℤ) • P + P := by rw [add_zsmul, one_zsmul]
    have h18 : (18 : ℤ) • φ P = (17 : ℤ) • φ P + φ P := by
      calc (18 : ℤ) • φ P = (17 + 1 : ℤ) • φ P := by norm_num
        _ = (17 : ℤ) • φ P + φ P := by rw [add_zsmul, one_zsmul]
    norm_num; rw [h307, h18]; abel
  have hnorm2 : ∀ P : G, psi307 φ (psi307d φ P) = (307 : ℤ) • P := fun P => by
    unfold psi307 psi307d
    rw [map_sub, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h307 : (307 : ℤ) • P = (306 : ℤ) • P + P := by
      calc (307 : ℤ) • P = (306 + 1 : ℤ) • P := by norm_num
        _ = (306 : ℤ) • P + P := by rw [add_zsmul, one_zsmul]
    have h18 : (18 : ℤ) • φ P = (17 : ℤ) • φ P + φ P := by
      calc (18 : ℤ) • φ P = (17 + 1 : ℤ) • φ P := by norm_num
        _ = (17 : ℤ) • φ P + φ P := by rw [add_zsmul, one_zsmul]
    norm_num; rw [h307, h18]; abel
  have htr : ∀ P : G, psi307 φ P + psi307d φ P = (35 : ℤ) • P := fun P => by
    unfold psi307 psi307d
    have h35 : (35 : ℤ) • P = (18 : ℤ) • P + (17 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h35]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi307 φ P)
    rw [hnorm1 P] at h1
    calc psi307 φ (psi307 φ P) - (35 : ℤ) • psi307 φ P + (307 : ℤ) • P
        = (psi307 φ (psi307 φ P) + (307 : ℤ) • P) - (35 : ℤ) • psi307 φ P := by abel
      _ = (35 : ℤ) • psi307 φ P - (35 : ℤ) • psi307 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h307
    dsimp only
    have hsum : (193 : ℤ) • psi307d φ P + (193 : ℤ) • psi307 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (193 * 35 : ℤ) = 1 + 22 * 307 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h307, zsmul_zero, add_zero]
    have hk1 : psi307 φ ((193 : ℤ) • psi307d φ P) = 0 := by rw [hsmul1, hnorm2 P, h307, zsmul_zero]
    have hk2 : psi307d φ ((193 : ℤ) • psi307 φ P) = 0 := by rw [hsmul2, hnorm1 P, h307, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_307 : (307 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi307d; simp [zsmul_zero]
    have hQ2_307 : (307 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi307; simp [zsmul_zero]
    have hd1 : psi307d φ P = (35 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi307 φ P = (35 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (193 * 35 : ℤ) = 1 + 22 * 307 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_307, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (193 * 35 : ℤ) = 1 + 22 * 307 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_307, zsmul_zero, add_zero]

end B62F_2

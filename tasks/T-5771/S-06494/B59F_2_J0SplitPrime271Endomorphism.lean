import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B59F_2

def psi271 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (19 : ℤ) • P + (9 : ℤ) • φ P

def psi271d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (10 : ℤ) • P - (9 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 271` CM Endomorphism `[19 + 9ω]`, Dual `[10 - 9ω]` & Canonical
    `E[271] = ker(ψ271) ⊕ ker(ψ271d)` Direct-Sum Splitting Theorem (`243*29 - 26*271 = 1`). -/
theorem j0_split_prime_271_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi271d φ (psi271 φ P) = (271 : ℤ) • P ∧
              psi271 φ (psi271d φ P) = (271 : ℤ) • P ∧
              psi271 φ P + psi271d φ P = (29 : ℤ) • P) ∧
    (∀ P : G, psi271 φ (psi271 φ P) - (29 : ℤ) • psi271 φ P + (271 : ℤ) • P = 0) ∧
    (∀ P : G, (271 : ℤ) • P = 0 →
      let P1 := (243 : ℤ) • psi271d φ P
      let P2 := (243 : ℤ) • psi271 φ P
      P = P1 + P2 ∧ psi271 φ P1 = 0 ∧ psi271d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi271 φ Q1 = 0 → psi271d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi271 φ (P + Q) = psi271 φ P + psi271 φ Q := fun P Q => by
    unfold psi271; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi271d φ (P + Q) = psi271d φ P + psi271d φ Q := fun P Q => by
    unfold psi271d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi271 φ (k • P) = k • psi271 φ P := fun k P => by
    unfold psi271; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                       mul_comm (19 : ℤ) k, mul_comm (9 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi271d φ (k • P) = k • psi271d φ P := fun k P => by
    unfold psi271d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                        mul_comm (10 : ℤ) k, mul_comm (9 : ℤ) k]
  have hnorm1 : ∀ P : G, psi271d φ (psi271 φ P) = (271 : ℤ) • P := fun P => by
    unfold psi271d psi271
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h271 : (271 : ℤ) • P = (190 : ℤ) • P + (81 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h171 : (171 : ℤ) • φ P = (90 : ℤ) • φ P + (81 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h271, h171]; abel
  have hnorm2 : ∀ P : G, psi271 φ (psi271d φ P) = (271 : ℤ) • P := fun P => by
    unfold psi271 psi271d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h271 : (271 : ℤ) • P = (190 : ℤ) • P + (81 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h171 : (171 : ℤ) • φ P = (90 : ℤ) • φ P + (81 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h271, h171]; abel
  have htr : ∀ P : G, psi271 φ P + psi271d φ P = (29 : ℤ) • P := fun P => by
    unfold psi271 psi271d
    have h29 : (29 : ℤ) • P = (19 : ℤ) • P + (10 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h29]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi271 φ P)
    rw [hnorm1 P] at h1
    calc psi271 φ (psi271 φ P) - (29 : ℤ) • psi271 φ P + (271 : ℤ) • P
        = (psi271 φ (psi271 φ P) + (271 : ℤ) • P) - (29 : ℤ) • psi271 φ P := by abel
      _ = (29 : ℤ) • psi271 φ P - (29 : ℤ) • psi271 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h271
    dsimp only
    have hsum : (243 : ℤ) • psi271d φ P + (243 : ℤ) • psi271 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (243 * 29 : ℤ) = 1 + 26 * 271 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h271, zsmul_zero, add_zero]
    have hk1 : psi271 φ ((243 : ℤ) • psi271d φ P) = 0 := by rw [hsmul1, hnorm2 P, h271, zsmul_zero]
    have hk2 : psi271d φ ((243 : ℤ) • psi271 φ P) = 0 := by rw [hsmul2, hnorm1 P, h271, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_271 : (271 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi271d; simp [zsmul_zero]
    have hQ2_271 : (271 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi271; simp [zsmul_zero]
    have hd1 : psi271d φ P = (29 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi271 φ P = (29 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (243 * 29 : ℤ) = 1 + 26 * 271 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_271, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (243 * 29 : ℤ) = 1 + 26 * 271 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_271, zsmul_zero, add_zero]

end B59F_2

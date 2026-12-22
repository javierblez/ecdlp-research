import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B84F_2

def psi601 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (25 : ℤ) • P + (1 : ℤ) • φ P

def psi601d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (24 : ℤ) • P - (1 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 601` (`601 = 25^2 - 25*1 + 1^2`, trace `49`, Bezout `184*49 - 15*601 = 1`)
    CM Endomorphism `[25 + 1ω]`, Dual `[24 - 1ω]`, Cayley-Hamilton & Canonical `E[601]` Splitting Theorem. -/
theorem j0_split_prime_601_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi601 φ P + psi601d φ P = (49 : ℤ) • P) ∧
    (∀ P : G, psi601d φ (psi601 φ P) = (601 : ℤ) • P ∧ psi601 φ (psi601d φ P) = (601 : ℤ) • P) ∧
    (∀ P : G, psi601 φ (psi601 φ P) - (49 : ℤ) • psi601 φ P + (601 : ℤ) • P = 0) ∧
    (∀ P : G, psi601 φ P = 0 → (601 : ℤ) • P = 0) ∧
    (∀ P : G, psi601d φ P = 0 → (601 : ℤ) • P = 0) ∧
    (∀ P : G, psi601 φ P = 0 → psi601d φ P = 0 → P = 0) ∧
    (∀ P : G, (601 : ℤ) • P = 0 →
      let P1 := (184 : ℤ) • psi601d φ P
      let P2 := (184 : ℤ) • psi601 φ P
      P = P1 + P2 ∧ psi601 φ P1 = 0 ∧ psi601d φ P2 = 0 ∧
      (1 : ℤ) • φ P1 = (-25 : ℤ) • P1 ∧ (1 : ℤ) • φ P2 = (24 : ℤ) • P2) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi601 φ P + psi601d φ P = (49 : ℤ) • P := fun P => by
    unfold psi601 psi601d
    have htr_eq : (49 : ℤ) • P = (25 : ℤ) • P + (24 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi601d φ (psi601 φ P) = (601 : ℤ) • P := fun P => by
    unfold psi601d psi601
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (601 : ℤ) • P = (600 : ℤ) • P + (1 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (25 : ℤ) • φ P = (24 : ℤ) • φ P + (1 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi601 φ (psi601d φ P) = (601 : ℤ) • P := fun P => by
    unfold psi601 psi601d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (601 : ℤ) • P = (600 : ℤ) • P + (1 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (25 : ℤ) • φ P = (24 : ℤ) • φ P + (1 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi601 φ (psi601 φ P) - (49 : ℤ) • psi601 φ P + (601 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi601 φ P)
    rw [hnorm1 P] at h1
    calc psi601 φ (psi601 φ P) - (49 : ℤ) • psi601 φ P + (601 : ℤ) • P
        = (psi601 φ (psi601 φ P) + (601 : ℤ) • P) - (49 : ℤ) • psi601 φ P := by abel
      _ = (49 : ℤ) • psi601 φ P - (49 : ℤ) • psi601 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi601 φ P = 0 → (601 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi601d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi601d φ P = 0 → (601 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi601; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi601 φ P = 0 → psi601d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h601P : (601 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (49 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 184 * 49 - 15 * 601 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (184 * 49 - 15 * 601 : ℤ) • P := by congr 1
      _ = (184 : ℤ) • ((49 : ℤ) • P) - (15 : ℤ) • ((601 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h601P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h601P
  set P1 := (184 : ℤ) • psi601d φ P
  set P2 := (184 : ℤ) • psi601 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (184 * 49 : ℤ) = 1 + 15 * 601 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h601P, zsmul_zero, add_zero]
  have hk1 : psi601 φ P1 = 0 := by
    dsimp only [P1]; unfold psi601
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (25 : ℤ) 184, mul_comm (1 : ℤ) 184,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (25 : ℤ) • psi601d φ P + (1 : ℤ) • φ (psi601d φ P) = psi601 φ (psi601d φ P) := rfl
    rw [this, hnorm2 P, h601P, zsmul_zero]
  have hk2 : psi601d φ P2 = 0 := by
    dsimp only [P2]; unfold psi601d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (24 : ℤ) 184, mul_comm (1 : ℤ) 184,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (24 : ℤ) • psi601 φ P - (1 : ℤ) • φ (psi601 φ P) = psi601d φ (psi601 φ P) := rfl
    rw [this, hnorm1 P, h601P, zsmul_zero]
  have ha1 : (1 : ℤ) • φ P1 = (-25 : ℤ) • P1 := by
    unfold psi601 at hk1
    calc (1 : ℤ) • φ P1 = ((25 : ℤ) • P1 + (1 : ℤ) • φ P1) - (25 : ℤ) • P1 := by abel
      _ = 0 - (25 : ℤ) • P1 := by rw [hk1]
      _ = (-25 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (1 : ℤ) • φ P2 = (24 : ℤ) • P2 := by
    unfold psi601d at hk2
    calc (1 : ℤ) • φ P2 = (24 : ℤ) • P2 - ((24 : ℤ) • P2 - (1 : ℤ) • φ P2) := by abel
      _ = (24 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (24 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B84F_2

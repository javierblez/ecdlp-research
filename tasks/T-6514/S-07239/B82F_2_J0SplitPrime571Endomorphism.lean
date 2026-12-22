import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B82F_2

def psi571 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (26 : ℤ) • P + (5 : ℤ) • φ P

def psi571d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (21 : ℤ) • P - (5 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 571` (`571 = 26^2 - 26*5 + 5^2`, trace `47`, Bezout `243*47 - 20*571 = 1`)
    CM Endomorphism `[26 + 5ω]`, Dual `[21 - 5ω]`, Cayley-Hamilton & Canonical `E[571]` Splitting Theorem. -/
theorem j0_split_prime_571_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi571 φ P + psi571d φ P = (47 : ℤ) • P) ∧
    (∀ P : G, psi571d φ (psi571 φ P) = (571 : ℤ) • P ∧ psi571 φ (psi571d φ P) = (571 : ℤ) • P) ∧
    (∀ P : G, psi571 φ (psi571 φ P) - (47 : ℤ) • psi571 φ P + (571 : ℤ) • P = 0) ∧
    (∀ P : G, psi571 φ P = 0 → (571 : ℤ) • P = 0) ∧
    (∀ P : G, psi571d φ P = 0 → (571 : ℤ) • P = 0) ∧
    (∀ P : G, psi571 φ P = 0 → psi571d φ P = 0 → P = 0) ∧
    (∀ P : G, (571 : ℤ) • P = 0 →
      let P1 := (243 : ℤ) • psi571d φ P
      let P2 := (243 : ℤ) • psi571 φ P
      P = P1 + P2 ∧ psi571 φ P1 = 0 ∧ psi571d φ P2 = 0 ∧
      (5 : ℤ) • φ P1 = (-26 : ℤ) • P1 ∧ (5 : ℤ) • φ P2 = (21 : ℤ) • P2) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi571 φ P + psi571d φ P = (47 : ℤ) • P := fun P => by
    unfold psi571 psi571d
    have htr_eq : (47 : ℤ) • P = (26 : ℤ) • P + (21 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi571d φ (psi571 φ P) = (571 : ℤ) • P := fun P => by
    unfold psi571d psi571
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (571 : ℤ) • P = (546 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (130 : ℤ) • φ P = (105 : ℤ) • φ P + (25 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi571 φ (psi571d φ P) = (571 : ℤ) • P := fun P => by
    unfold psi571 psi571d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (571 : ℤ) • P = (546 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (130 : ℤ) • φ P = (105 : ℤ) • φ P + (25 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi571 φ (psi571 φ P) - (47 : ℤ) • psi571 φ P + (571 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi571 φ P)
    rw [hnorm1 P] at h1
    calc psi571 φ (psi571 φ P) - (47 : ℤ) • psi571 φ P + (571 : ℤ) • P
        = (psi571 φ (psi571 φ P) + (571 : ℤ) • P) - (47 : ℤ) • psi571 φ P := by abel
      _ = (47 : ℤ) • psi571 φ P - (47 : ℤ) • psi571 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi571 φ P = 0 → (571 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi571d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi571d φ P = 0 → (571 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi571; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi571 φ P = 0 → psi571d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h571P : (571 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (47 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 243 * 47 - 20 * 571 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (243 * 47 - 20 * 571 : ℤ) • P := by rw [hbez]
      _ = (243 : ℤ) • ((47 : ℤ) • P) - (20 : ℤ) • ((571 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h571P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h571P
  set P1 := (243 : ℤ) • psi571d φ P
  set P2 := (243 : ℤ) • psi571 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (243 * 47 : ℤ) = 1 + 20 * 571 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h571P, zsmul_zero, add_zero]
  have hk1 : psi571 φ P1 = 0 := by
    dsimp only [P1]; unfold psi571
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (26 : ℤ) 243, mul_comm (5 : ℤ) 243,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (26 : ℤ) • psi571d φ P + (5 : ℤ) • φ (psi571d φ P) = psi571 φ (psi571d φ P) := rfl
    rw [this, hnorm2 P, h571P, zsmul_zero]
  have hk2 : psi571d φ P2 = 0 := by
    dsimp only [P2]; unfold psi571d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (21 : ℤ) 243, mul_comm (5 : ℤ) 243,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (21 : ℤ) • psi571 φ P - (5 : ℤ) • φ (psi571 φ P) = psi571d φ (psi571 φ P) := rfl
    rw [this, hnorm1 P, h571P, zsmul_zero]
  have ha1 : (5 : ℤ) • φ P1 = (-26 : ℤ) • P1 := by
    unfold psi571 at hk1
    calc (5 : ℤ) • φ P1 = ((26 : ℤ) • P1 + (5 : ℤ) • φ P1) - (26 : ℤ) • P1 := by abel
      _ = 0 - (26 : ℤ) • P1 := by rw [hk1]
      _ = (-26 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (5 : ℤ) • φ P2 = (21 : ℤ) • P2 := by
    unfold psi571d at hk2
    calc (5 : ℤ) • φ P2 = (21 : ℤ) • P2 - ((21 : ℤ) • P2 - (5 : ℤ) • φ P2) := by abel
      _ = (21 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (21 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B82F_2

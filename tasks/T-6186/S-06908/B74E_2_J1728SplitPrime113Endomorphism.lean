import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B74E_2

def psi113 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (8 : ℤ) • P + (7 : ℤ) • φ P

def psi113d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (8 : ℤ) • P - (7 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 113` (`[8 + 7i]` / `[8 - 7i]`, `106*16 - 15*113 = 1`)
    CM Endomorphism, Cayley-Hamilton & Canonical `E[113] = ker(ψ113) ⊕ ker(ψ113d)` Splitting Theorem. -/
theorem j1728_split_prime_113_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi113 φ P + psi113d φ P = (16 : ℤ) • P) ∧
    (∀ P : G, psi113d φ (psi113 φ P) = (113 : ℤ) • P ∧ psi113 φ (psi113d φ P) = (113 : ℤ) • P) ∧
    (∀ P : G, psi113 φ (psi113 φ P) - (16 : ℤ) • psi113 φ P + (113 : ℤ) • P = 0) ∧
    (∀ P : G, psi113 φ P = 0 → (113 : ℤ) • P = 0) ∧
    (∀ P : G, psi113d φ P = 0 → (113 : ℤ) • P = 0) ∧
    (∀ P : G, psi113 φ P = 0 → psi113d φ P = 0 → P = 0) ∧
    (∀ P : G, (113 : ℤ) • P = 0 →
      P = (106 : ℤ) • psi113d φ P + (106 : ℤ) • psi113 φ P ∧
      psi113 φ ((106 : ℤ) • psi113d φ P) = 0 ∧
      psi113d φ ((106 : ℤ) • psi113 φ P) = 0 ∧
      (7 : ℤ) • φ ((106 : ℤ) • psi113d φ P) = (-8 : ℤ) • ((106 : ℤ) • psi113d φ P) ∧
      (7 : ℤ) • φ ((106 : ℤ) • psi113 φ P) = (8 : ℤ) • ((106 : ℤ) • psi113 φ P)) := by
  have htr : ∀ P : G, psi113 φ P + psi113d φ P = (16 : ℤ) • P := fun P => by
    unfold psi113 psi113d
    have htr_eq : (16 : ℤ) • P = (8 : ℤ) • P + (8 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi113d φ (psi113 φ P) = (113 : ℤ) • P := fun P => by
    unfold psi113d psi113
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (113 : ℤ) • P = (64 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi113 φ (psi113d φ P) = (113 : ℤ) • P := fun P => by
    unfold psi113 psi113d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (113 : ℤ) • P = (64 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi113 φ (psi113 φ P) - (16 : ℤ) • psi113 φ P + (113 : ℤ) • P = 0 := fun P => by
    have h1 : (16 : ℤ) • psi113 φ P = psi113 φ (psi113 φ P) + psi113d φ (psi113 φ P) := (htr (psi113 φ P)).symm
    have h2 : (113 : ℤ) • P = psi113d φ (psi113 φ P) := (hnorm1 P).symm
    calc psi113 φ (psi113 φ P) - (16 : ℤ) • psi113 φ P + (113 : ℤ) • P
        = psi113 φ (psi113 φ P) - (psi113 φ (psi113 φ P) + psi113d φ (psi113 φ P)) + psi113d φ (psi113 φ P) := by
          rw [h1, h2]
      _ = 0 := by abel
  have hinc1 : ∀ P : G, psi113 φ P = 0 → (113 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi113d; rw [map_zero, zsmul_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi113d φ P = 0 → (113 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi113; rw [map_zero, zsmul_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi113 φ P = 0 → psi113d φ P = 0 → P = 0 := fun P h1 h2 => by
    have hl : (113 : ℤ) • P = 0 := hinc1 P h1
    have htr0 : (16 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (106 * 16 + (-15) * 113 : ℤ) • P := by norm_num
      _ = (106 : ℤ) • ((16 : ℤ) • P) + (-15 : ℤ) • ((113 : ℤ) • P) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [htr0, hl, zsmul_zero, zsmul_zero, add_zero]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P hl
  have hdecomp : P = (106 : ℤ) • psi113d φ P + (106 : ℤ) • psi113 φ P := by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (106 * 16 : ℤ) = 1 + 15 * 113 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hl, zsmul_zero, add_zero]
  have hk1 : psi113 φ ((106 : ℤ) • psi113d φ P) = 0 := by
    unfold psi113
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (8 : ℤ) 106, mul_comm (7 : ℤ) 106,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (8 : ℤ) • psi113d φ P + (7 : ℤ) • φ (psi113d φ P) = psi113 φ (psi113d φ P) := rfl
    rw [this, hnorm2 P, hl, zsmul_zero]
  have hk2 : psi113d φ ((106 : ℤ) • psi113 φ P) = 0 := by
    unfold psi113d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (8 : ℤ) 106, mul_comm (7 : ℤ) 106,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (8 : ℤ) • psi113 φ P - (7 : ℤ) • φ (psi113 φ P) = psi113d φ (psi113 φ P) := rfl
    rw [this, hnorm1 P, hl, zsmul_zero]
  have he1 : (7 : ℤ) • φ ((106 : ℤ) • psi113d φ P) = (-8 : ℤ) • ((106 : ℤ) • psi113d φ P) := by
    unfold psi113 at hk1
    calc (7 : ℤ) • φ ((106 : ℤ) • psi113d φ P)
        = ((8 : ℤ) • ((106 : ℤ) • psi113d φ P) + (7 : ℤ) • φ ((106 : ℤ) • psi113d φ P)) -
          (8 : ℤ) • ((106 : ℤ) • psi113d φ P) := by abel
      _ = 0 - (8 : ℤ) • ((106 : ℤ) • psi113d φ P) := by rw [hk1]
      _ = (-8 : ℤ) • ((106 : ℤ) • psi113d φ P) := by rw [zero_sub, neg_zsmul]
  have he2 : (7 : ℤ) • φ ((106 : ℤ) • psi113 φ P) = (8 : ℤ) • ((106 : ℤ) • psi113 φ P) := by
    unfold psi113d at hk2
    calc (7 : ℤ) • φ ((106 : ℤ) • psi113 φ P)
        = (8 : ℤ) • ((106 : ℤ) • psi113 φ P) -
          ((8 : ℤ) • ((106 : ℤ) • psi113 φ P) - (7 : ℤ) • φ ((106 : ℤ) • psi113 φ P)) := by abel
      _ = (8 : ℤ) • ((106 : ℤ) • psi113 φ P) - 0 := by rw [hk2]
      _ = (8 : ℤ) • ((106 : ℤ) • psi113 φ P) := by abel
  exact ⟨hdecomp, hk1, hk2, he1, he2⟩

end B74E_2

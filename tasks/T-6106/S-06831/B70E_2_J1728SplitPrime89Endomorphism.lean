import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B70E_2

def psi89 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (8 : ℤ) • P + (5 : ℤ) • φ P

def psi89d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (8 : ℤ) • P - (5 : ℤ) • φ P

/-- `j = 1728` Fibonacci Split-Prime `l = 89` (`[8 + 5i]` / `[8 - 5i]`, `39*16 - 7*89 = 1`)
    CM Endomorphism, Cayley-Hamilton & Canonical `E[89] = ker(ψ89) ⊕ ker(ψ89d)` Splitting Theorem. -/
theorem j1728_split_prime_89_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi89 φ P + psi89d φ P = (16 : ℤ) • P) ∧
    (∀ P : G, psi89d φ (psi89 φ P) = (89 : ℤ) • P ∧ psi89 φ (psi89d φ P) = (89 : ℤ) • P) ∧
    (∀ P : G, psi89 φ (psi89 φ P) - (16 : ℤ) • psi89 φ P + (89 : ℤ) • P = 0) ∧
    (∀ P : G, psi89 φ P = 0 → (89 : ℤ) • P = 0) ∧
    (∀ P : G, psi89d φ P = 0 → (89 : ℤ) • P = 0) ∧
    (∀ P : G, psi89 φ P = 0 → psi89d φ P = 0 → P = 0) ∧
    (∀ P : G, (89 : ℤ) • P = 0 →
      P = (39 : ℤ) • psi89d φ P + (39 : ℤ) • psi89 φ P ∧
      psi89 φ ((39 : ℤ) • psi89d φ P) = 0 ∧
      psi89d φ ((39 : ℤ) • psi89 φ P) = 0 ∧
      (5 : ℤ) • φ ((39 : ℤ) • psi89d φ P) = (-8 : ℤ) • ((39 : ℤ) • psi89d φ P) ∧
      (5 : ℤ) • φ ((39 : ℤ) • psi89 φ P) = (8 : ℤ) • ((39 : ℤ) • psi89 φ P)) := by
  have htr : ∀ P : G, psi89 φ P + psi89d φ P = (16 : ℤ) • P := fun P => by
    unfold psi89 psi89d
    have h16 : (16 : ℤ) • P = (8 : ℤ) • P + (8 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h16]; abel
  have hnorm1 : ∀ P : G, psi89d φ (psi89 φ P) = (89 : ℤ) • P := fun P => by
    unfold psi89d psi89
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have h89 : (89 : ℤ) • P = (64 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h89]; abel
  have hnorm2 : ∀ P : G, psi89 φ (psi89d φ P) = (89 : ℤ) • P := fun P => by
    unfold psi89 psi89d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h89 : (89 : ℤ) • P = (64 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h89]; abel
  have hch : ∀ P : G, psi89 φ (psi89 φ P) - (16 : ℤ) • psi89 φ P + (89 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi89 φ P)
    have h2 := hnorm1 P
    calc psi89 φ (psi89 φ P) - (16 : ℤ) • psi89 φ P + (89 : ℤ) • P
        = psi89 φ (psi89 φ P) - (psi89 φ (psi89 φ P) + psi89d φ (psi89 φ P)) + psi89d φ (psi89 φ P) := by
          rw [h1, h2]
      _ = 0 := by abel
  have hinc1 : ∀ P : G, psi89 φ P = 0 → (89 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi89d; rw [map_zero, zsmul_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi89d φ P = 0 → (89 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi89; rw [map_zero, zsmul_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi89 φ P = 0 → psi89d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h89 : (89 : ℤ) • P = 0 := hinc1 P h1
    have h16 : (16 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (39 * 16 + (-7) * 89 : ℤ) • P := by norm_num
      _ = (39 : ℤ) • ((16 : ℤ) • P) + (-7 : ℤ) • ((89 : ℤ) • P) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h16, h89, zsmul_zero, zsmul_zero, add_zero]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h89
  have hdecomp : P = (39 : ℤ) • psi89d φ P + (39 : ℤ) • psi89 φ P := by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (39 * 16 : ℤ) = 1 + 7 * 89 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h89, zsmul_zero, add_zero]
  have hk1 : psi89 φ ((39 : ℤ) • psi89d φ P) = 0 := by
    unfold psi89
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (8 : ℤ) 39, mul_comm (5 : ℤ) 39,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (8 : ℤ) • psi89d φ P + (5 : ℤ) • φ (psi89d φ P) = psi89 φ (psi89d φ P) := rfl
    rw [this, hnorm2 P, h89, zsmul_zero]
  have hk2 : psi89d φ ((39 : ℤ) • psi89 φ P) = 0 := by
    unfold psi89d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (8 : ℤ) 39, mul_comm (5 : ℤ) 39,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (8 : ℤ) • psi89 φ P - (5 : ℤ) • φ (psi89 φ P) = psi89d φ (psi89 φ P) := rfl
    rw [this, hnorm1 P, h89, zsmul_zero]
  have he1 : (5 : ℤ) • φ ((39 : ℤ) • psi89d φ P) = (-8 : ℤ) • ((39 : ℤ) • psi89d φ P) := by
    unfold psi89 at hk1
    calc (5 : ℤ) • φ ((39 : ℤ) • psi89d φ P)
        = ((8 : ℤ) • ((39 : ℤ) • psi89d φ P) + (5 : ℤ) • φ ((39 : ℤ) • psi89d φ P)) -
          (8 : ℤ) • ((39 : ℤ) • psi89d φ P) := by abel
      _ = 0 - (8 : ℤ) • ((39 : ℤ) • psi89d φ P) := by rw [hk1]
      _ = (-8 : ℤ) • ((39 : ℤ) • psi89d φ P) := by rw [zero_sub, neg_zsmul]
  have he2 : (5 : ℤ) • φ ((39 : ℤ) • psi89 φ P) = (8 : ℤ) • ((39 : ℤ) • psi89 φ P) := by
    unfold psi89d at hk2
    calc (5 : ℤ) • φ ((39 : ℤ) • psi89 φ P)
        = (8 : ℤ) • ((39 : ℤ) • psi89 φ P) -
          ((8 : ℤ) • ((39 : ℤ) • psi89 φ P) - (5 : ℤ) • φ ((39 : ℤ) • psi89 φ P)) := by abel
      _ = (8 : ℤ) • ((39 : ℤ) • psi89 φ P) - 0 := by rw [hk2]
      _ = (8 : ℤ) • ((39 : ℤ) • psi89 φ P) := by abel
  exact ⟨hdecomp, hk1, hk2, he1, he2⟩

end B70E_2

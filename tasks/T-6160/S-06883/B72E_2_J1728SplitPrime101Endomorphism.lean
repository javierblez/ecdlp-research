import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B72E_2

def psi101 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (10 : ℤ) • P + (1 : ℤ) • φ P

def psi101d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (10 : ℤ) • P - (1 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 101` (`[10 + 1i]` / `[10 - 1i]`, `96*20 - 19*101 = 1`)
    CM Endomorphism, Cayley-Hamilton & Canonical `E[101] = ker(ψ101) ⊕ ker(ψ101d)` Splitting Theorem. -/
theorem j1728_split_prime_101_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi101 φ P + psi101d φ P = (20 : ℤ) • P) ∧
    (∀ P : G, psi101d φ (psi101 φ P) = (101 : ℤ) • P ∧ psi101 φ (psi101d φ P) = (101 : ℤ) • P) ∧
    (∀ P : G, psi101 φ (psi101 φ P) - (20 : ℤ) • psi101 φ P + (101 : ℤ) • P = 0) ∧
    (∀ P : G, psi101 φ P = 0 → (101 : ℤ) • P = 0) ∧
    (∀ P : G, psi101d φ P = 0 → (101 : ℤ) • P = 0) ∧
    (∀ P : G, psi101 φ P = 0 → psi101d φ P = 0 → P = 0) ∧
    (∀ P : G, (101 : ℤ) • P = 0 →
      P = (96 : ℤ) • psi101d φ P + (96 : ℤ) • psi101 φ P ∧
      psi101 φ ((96 : ℤ) • psi101d φ P) = 0 ∧
      psi101d φ ((96 : ℤ) • psi101 φ P) = 0 ∧
      (1 : ℤ) • φ ((96 : ℤ) • psi101d φ P) = (-10 : ℤ) • ((96 : ℤ) • psi101d φ P) ∧
      (1 : ℤ) • φ ((96 : ℤ) • psi101 φ P) = (10 : ℤ) • ((96 : ℤ) • psi101 φ P)) := by
  have htr : ∀ P : G, psi101 φ P + psi101d φ P = (20 : ℤ) • P := fun P => by
    unfold psi101 psi101d
    have htr_eq : (20 : ℤ) • P = (10 : ℤ) • P + (10 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi101d φ (psi101 φ P) = (101 : ℤ) • P := fun P => by
    unfold psi101d psi101
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (101 : ℤ) • P = (100 : ℤ) • P + (1 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi101 φ (psi101d φ P) = (101 : ℤ) • P := fun P => by
    unfold psi101 psi101d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (101 : ℤ) • P = (100 : ℤ) • P + (1 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi101 φ (psi101 φ P) - (20 : ℤ) • psi101 φ P + (101 : ℤ) • P = 0 := fun P => by
    have h1 : (20 : ℤ) • psi101 φ P = psi101 φ (psi101 φ P) + psi101d φ (psi101 φ P) := (htr (psi101 φ P)).symm
    have h2 : (101 : ℤ) • P = psi101d φ (psi101 φ P) := (hnorm1 P).symm
    calc psi101 φ (psi101 φ P) - (20 : ℤ) • psi101 φ P + (101 : ℤ) • P
        = psi101 φ (psi101 φ P) - (psi101 φ (psi101 φ P) + psi101d φ (psi101 φ P)) + psi101d φ (psi101 φ P) := by
          rw [h1, h2]
      _ = 0 := by abel
  have hinc1 : ∀ P : G, psi101 φ P = 0 → (101 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi101d; rw [map_zero, zsmul_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi101d φ P = 0 → (101 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi101; rw [map_zero, zsmul_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi101 φ P = 0 → psi101d φ P = 0 → P = 0 := fun P h1 h2 => by
    have hl : (101 : ℤ) • P = 0 := hinc1 P h1
    have htr0 : (20 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (96 * 20 + (-19) * 101 : ℤ) • P := by norm_num
      _ = (96 : ℤ) • ((20 : ℤ) • P) + (-19 : ℤ) • ((101 : ℤ) • P) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [htr0, hl, zsmul_zero, zsmul_zero, add_zero]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P hl
  have hdecomp : P = (96 : ℤ) • psi101d φ P + (96 : ℤ) • psi101 φ P := by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (96 * 20 : ℤ) = 1 + 19 * 101 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hl, zsmul_zero, add_zero]
  have hk1 : psi101 φ ((96 : ℤ) • psi101d φ P) = 0 := by
    unfold psi101
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (10 : ℤ) 96, mul_comm (1 : ℤ) 96,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (10 : ℤ) • psi101d φ P + (1 : ℤ) • φ (psi101d φ P) = psi101 φ (psi101d φ P) := rfl
    rw [this, hnorm2 P, hl, zsmul_zero]
  have hk2 : psi101d φ ((96 : ℤ) • psi101 φ P) = 0 := by
    unfold psi101d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (10 : ℤ) 96, mul_comm (1 : ℤ) 96,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (10 : ℤ) • psi101 φ P - (1 : ℤ) • φ (psi101 φ P) = psi101d φ (psi101 φ P) := rfl
    rw [this, hnorm1 P, hl, zsmul_zero]
  have he1 : (1 : ℤ) • φ ((96 : ℤ) • psi101d φ P) = (-10 : ℤ) • ((96 : ℤ) • psi101d φ P) := by
    unfold psi101 at hk1
    calc (1 : ℤ) • φ ((96 : ℤ) • psi101d φ P)
        = ((10 : ℤ) • ((96 : ℤ) • psi101d φ P) + (1 : ℤ) • φ ((96 : ℤ) • psi101d φ P)) -
          (10 : ℤ) • ((96 : ℤ) • psi101d φ P) := by abel
      _ = 0 - (10 : ℤ) • ((96 : ℤ) • psi101d φ P) := by rw [hk1]
      _ = (-10 : ℤ) • ((96 : ℤ) • psi101d φ P) := by rw [zero_sub, neg_zsmul]
  have he2 : (1 : ℤ) • φ ((96 : ℤ) • psi101 φ P) = (10 : ℤ) • ((96 : ℤ) • psi101 φ P) := by
    unfold psi101d at hk2
    calc (1 : ℤ) • φ ((96 : ℤ) • psi101 φ P)
        = (10 : ℤ) • ((96 : ℤ) • psi101 φ P) -
          ((10 : ℤ) • ((96 : ℤ) • psi101 φ P) - (1 : ℤ) • φ ((96 : ℤ) • psi101 φ P)) := by abel
      _ = (10 : ℤ) • ((96 : ℤ) • psi101 φ P) - 0 := by rw [hk2]
      _ = (10 : ℤ) • ((96 : ℤ) • psi101 φ P) := by abel
  exact ⟨hdecomp, hk1, hk2, he1, he2⟩

end B72E_2

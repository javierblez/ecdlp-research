import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B69E_2

def psi73 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (8 : ℤ) • P + (3 : ℤ) • φ P

def psi73d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (8 : ℤ) • P - (3 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 73` (`[8 + 3i]` / `[8 - 3i]`, `32*16 - 7*73 = 1`)
    CM Endomorphism, Cayley-Hamilton & Canonical `E[73] = ker(ψ73) ⊕ ker(ψ73d)` Splitting Theorem. -/
theorem j1728_split_prime_73_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi73 φ P + psi73d φ P = (16 : ℤ) • P) ∧
    (∀ P : G, psi73d φ (psi73 φ P) = (73 : ℤ) • P ∧ psi73 φ (psi73d φ P) = (73 : ℤ) • P) ∧
    (∀ P : G, psi73 φ (psi73 φ P) - (16 : ℤ) • psi73 φ P + (73 : ℤ) • P = 0) ∧
    (∀ P : G, psi73 φ P = 0 → (73 : ℤ) • P = 0) ∧
    (∀ P : G, psi73d φ P = 0 → (73 : ℤ) • P = 0) ∧
    (∀ P : G, psi73 φ P = 0 → psi73d φ P = 0 → P = 0) ∧
    (∀ P : G, (73 : ℤ) • P = 0 →
      P = (32 : ℤ) • psi73d φ P + (32 : ℤ) • psi73 φ P ∧
      psi73 φ ((32 : ℤ) • psi73d φ P) = 0 ∧
      psi73d φ ((32 : ℤ) • psi73 φ P) = 0 ∧
      (3 : ℤ) • φ ((32 : ℤ) • psi73d φ P) = (-8 : ℤ) • ((32 : ℤ) • psi73d φ P) ∧
      (3 : ℤ) • φ ((32 : ℤ) • psi73 φ P) = (8 : ℤ) • ((32 : ℤ) • psi73 φ P)) := by
  have htr : ∀ P : G, psi73 φ P + psi73d φ P = (16 : ℤ) • P := fun P => by
    unfold psi73 psi73d
    have h16 : (16 : ℤ) • P = (8 : ℤ) • P + (8 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h16]; abel
  have hnorm1 : ∀ P : G, psi73d φ (psi73 φ P) = (73 : ℤ) • P := fun P => by
    unfold psi73d psi73
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have h73 : (73 : ℤ) • P = (64 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h73]; abel
  have hnorm2 : ∀ P : G, psi73 φ (psi73d φ P) = (73 : ℤ) • P := fun P => by
    unfold psi73 psi73d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h73 : (73 : ℤ) • P = (64 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h73]; abel
  have hch : ∀ P : G, psi73 φ (psi73 φ P) - (16 : ℤ) • psi73 φ P + (73 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi73 φ P)
    have h2 := hnorm1 P
    calc psi73 φ (psi73 φ P) - (16 : ℤ) • psi73 φ P + (73 : ℤ) • P
        = psi73 φ (psi73 φ P) - (psi73 φ (psi73 φ P) + psi73d φ (psi73 φ P)) + psi73d φ (psi73 φ P) := by
          rw [h1, h2]
      _ = 0 := by abel
  have hinc1 : ∀ P : G, psi73 φ P = 0 → (73 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi73d; rw [map_zero, zsmul_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi73d φ P = 0 → (73 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi73; rw [map_zero, zsmul_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi73 φ P = 0 → psi73d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h73 : (73 : ℤ) • P = 0 := hinc1 P h1
    have h16 : (16 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (32 * 16 + (-7) * 73 : ℤ) • P := by norm_num
      _ = (32 : ℤ) • ((16 : ℤ) • P) + (-7 : ℤ) • ((73 : ℤ) • P) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h16, h73, zsmul_zero, zsmul_zero, add_zero]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h73
  have hdecomp : P = (32 : ℤ) • psi73d φ P + (32 : ℤ) • psi73 φ P := by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (32 * 16 : ℤ) = 1 + 7 * 73 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h73, zsmul_zero, add_zero]
  have hk1 : psi73 φ ((32 : ℤ) • psi73d φ P) = 0 := by
    unfold psi73
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (8 : ℤ) 32, mul_comm (3 : ℤ) 32,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (8 : ℤ) • psi73d φ P + (3 : ℤ) • φ (psi73d φ P) = psi73 φ (psi73d φ P) := rfl
    rw [this, hnorm2 P, h73, zsmul_zero]
  have hk2 : psi73d φ ((32 : ℤ) • psi73 φ P) = 0 := by
    unfold psi73d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (8 : ℤ) 32, mul_comm (3 : ℤ) 32,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (8 : ℤ) • psi73 φ P - (3 : ℤ) • φ (psi73 φ P) = psi73d φ (psi73 φ P) := rfl
    rw [this, hnorm1 P, h73, zsmul_zero]
  have he1 : (3 : ℤ) • φ ((32 : ℤ) • psi73d φ P) = (-8 : ℤ) • ((32 : ℤ) • psi73d φ P) := by
    unfold psi73 at hk1
    calc (3 : ℤ) • φ ((32 : ℤ) • psi73d φ P)
        = ((8 : ℤ) • ((32 : ℤ) • psi73d φ P) + (3 : ℤ) • φ ((32 : ℤ) • psi73d φ P)) -
          (8 : ℤ) • ((32 : ℤ) • psi73d φ P) := by abel
      _ = 0 - (8 : ℤ) • ((32 : ℤ) • psi73d φ P) := by rw [hk1]
      _ = (-8 : ℤ) • ((32 : ℤ) • psi73d φ P) := by rw [zero_sub, neg_zsmul]
  have he2 : (3 : ℤ) • φ ((32 : ℤ) • psi73 φ P) = (8 : ℤ) • ((32 : ℤ) • psi73 φ P) := by
    unfold psi73d at hk2
    calc (3 : ℤ) • φ ((32 : ℤ) • psi73 φ P)
        = (8 : ℤ) • ((32 : ℤ) • psi73 φ P) -
          ((8 : ℤ) • ((32 : ℤ) • psi73 φ P) - (3 : ℤ) • φ ((32 : ℤ) • psi73 φ P)) := by abel
      _ = (8 : ℤ) • ((32 : ℤ) • psi73 φ P) - 0 := by rw [hk2]
      _ = (8 : ℤ) • ((32 : ℤ) • psi73 φ P) := by abel
  exact ⟨hdecomp, hk1, hk2, he1, he2⟩

end B69E_2

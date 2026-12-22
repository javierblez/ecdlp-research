import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B67E_2

def psi53 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (7 : ℤ) • P + (2 : ℤ) • φ P

def psi53d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (7 : ℤ) • P - (2 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 53` (`[7 + 2i]` / `[7 - 2i]`, `19*14 - 5*53 = 1`)
    CM Endomorphism, Cayley-Hamilton & Canonical `E[53] = ker(ψ53) ⊕ ker(ψ53d)` Splitting Theorem. -/
theorem j1728_split_prime_53_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi53 φ P + psi53d φ P = (14 : ℤ) • P) ∧
    (∀ P : G, psi53d φ (psi53 φ P) = (53 : ℤ) • P ∧ psi53 φ (psi53d φ P) = (53 : ℤ) • P) ∧
    (∀ P : G, psi53 φ (psi53 φ P) - (14 : ℤ) • psi53 φ P + (53 : ℤ) • P = 0) ∧
    (∀ P : G, psi53 φ P = 0 → (53 : ℤ) • P = 0) ∧
    (∀ P : G, psi53d φ P = 0 → (53 : ℤ) • P = 0) ∧
    (∀ P : G, psi53 φ P = 0 → psi53d φ P = 0 → P = 0) ∧
    (∀ P : G, (53 : ℤ) • P = 0 →
      P = (19 : ℤ) • psi53d φ P + (19 : ℤ) • psi53 φ P ∧
      psi53 φ ((19 : ℤ) • psi53d φ P) = 0 ∧
      psi53d φ ((19 : ℤ) • psi53 φ P) = 0 ∧
      (2 : ℤ) • φ ((19 : ℤ) • psi53d φ P) = (-7 : ℤ) • ((19 : ℤ) • psi53d φ P) ∧
      (2 : ℤ) • φ ((19 : ℤ) • psi53 φ P) = (7 : ℤ) • ((19 : ℤ) • psi53 φ P)) := by
  have htr : ∀ P : G, psi53 φ P + psi53d φ P = (14 : ℤ) • P := fun P => by
    unfold psi53 psi53d
    have h14 : (14 : ℤ) • P = (7 : ℤ) • P + (7 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h14]; abel
  have hnorm1 : ∀ P : G, psi53d φ (psi53 φ P) = (53 : ℤ) • P := fun P => by
    unfold psi53d psi53
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have h53 : (53 : ℤ) • P = (49 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h53]; abel
  have hnorm2 : ∀ P : G, psi53 φ (psi53d φ P) = (53 : ℤ) • P := fun P => by
    unfold psi53 psi53d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h53 : (53 : ℤ) • P = (49 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h53]; abel
  have hch : ∀ P : G, psi53 φ (psi53 φ P) - (14 : ℤ) • psi53 φ P + (53 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi53 φ P)
    have h2 := hnorm1 P
    calc psi53 φ (psi53 φ P) - (14 : ℤ) • psi53 φ P + (53 : ℤ) • P
        = psi53 φ (psi53 φ P) - (psi53 φ (psi53 φ P) + psi53d φ (psi53 φ P)) + psi53d φ (psi53 φ P) := by
          rw [h1, h2]
      _ = 0 := by abel
  have hinc1 : ∀ P : G, psi53 φ P = 0 → (53 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi53d; rw [map_zero, zsmul_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi53d φ P = 0 → (53 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi53; rw [map_zero, zsmul_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi53 φ P = 0 → psi53d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h53 : (53 : ℤ) • P = 0 := hinc1 P h1
    have h14 : (14 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (19 * 14 + (-5) * 53 : ℤ) • P := by norm_num
      _ = (19 : ℤ) • ((14 : ℤ) • P) + (-5 : ℤ) • ((53 : ℤ) • P) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h14, h53, zsmul_zero, zsmul_zero, add_zero]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h53
  have hdecomp : P = (19 : ℤ) • psi53d φ P + (19 : ℤ) • psi53 φ P := by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (19 * 14 : ℤ) = 1 + 5 * 53 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h53, zsmul_zero, add_zero]
  have hk1 : psi53 φ ((19 : ℤ) • psi53d φ P) = 0 := by
    unfold psi53
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (7 : ℤ) 19, mul_comm (2 : ℤ) 19,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (7 : ℤ) • psi53d φ P + (2 : ℤ) • φ (psi53d φ P) = psi53 φ (psi53d φ P) := rfl
    rw [this, hnorm2 P, h53, zsmul_zero]
  have hk2 : psi53d φ ((19 : ℤ) • psi53 φ P) = 0 := by
    unfold psi53d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (7 : ℤ) 19, mul_comm (2 : ℤ) 19,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (7 : ℤ) • psi53 φ P - (2 : ℤ) • φ (psi53 φ P) = psi53d φ (psi53 φ P) := rfl
    rw [this, hnorm1 P, h53, zsmul_zero]
  have he1 : (2 : ℤ) • φ ((19 : ℤ) • psi53d φ P) = (-7 : ℤ) • ((19 : ℤ) • psi53d φ P) := by
    unfold psi53 at hk1
    calc (2 : ℤ) • φ ((19 : ℤ) • psi53d φ P)
        = ((7 : ℤ) • ((19 : ℤ) • psi53d φ P) + (2 : ℤ) • φ ((19 : ℤ) • psi53d φ P)) -
          (7 : ℤ) • ((19 : ℤ) • psi53d φ P) := by abel
      _ = 0 - (7 : ℤ) • ((19 : ℤ) • psi53d φ P) := by rw [hk1]
      _ = (-7 : ℤ) • ((19 : ℤ) • psi53d φ P) := by rw [zero_sub, neg_zsmul]
  have he2 : (2 : ℤ) • φ ((19 : ℤ) • psi53 φ P) = (7 : ℤ) • ((19 : ℤ) • psi53 φ P) := by
    unfold psi53d at hk2
    calc (2 : ℤ) • φ ((19 : ℤ) • psi53 φ P)
        = (7 : ℤ) • ((19 : ℤ) • psi53 φ P) -
          ((7 : ℤ) • ((19 : ℤ) • psi53 φ P) - (2 : ℤ) • φ ((19 : ℤ) • psi53 φ P)) := by abel
      _ = (7 : ℤ) • ((19 : ℤ) • psi53 φ P) - 0 := by rw [hk2]
      _ = (7 : ℤ) • ((19 : ℤ) • psi53 φ P) := by abel
  exact ⟨hdecomp, hk1, hk2, he1, he2⟩

end B67E_2

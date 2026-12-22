import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B71E_2

def psi97 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (9 : ℤ) • P + (4 : ℤ) • φ P

def psi97d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (9 : ℤ) • P - (4 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 97` (`[9 + 4i]` / `[9 - 4i]`, `27*18 - 5*97 = 1`)
    CM Endomorphism, Cayley-Hamilton & Canonical `E[97] = ker(ψ97) ⊕ ker(ψ97d)` Splitting Theorem. -/
theorem j1728_split_prime_97_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi97 φ P + psi97d φ P = (18 : ℤ) • P) ∧
    (∀ P : G, psi97d φ (psi97 φ P) = (97 : ℤ) • P ∧ psi97 φ (psi97d φ P) = (97 : ℤ) • P) ∧
    (∀ P : G, psi97 φ (psi97 φ P) - (18 : ℤ) • psi97 φ P + (97 : ℤ) • P = 0) ∧
    (∀ P : G, psi97 φ P = 0 → (97 : ℤ) • P = 0) ∧
    (∀ P : G, psi97d φ P = 0 → (97 : ℤ) • P = 0) ∧
    (∀ P : G, psi97 φ P = 0 → psi97d φ P = 0 → P = 0) ∧
    (∀ P : G, (97 : ℤ) • P = 0 →
      P = (27 : ℤ) • psi97d φ P + (27 : ℤ) • psi97 φ P ∧
      psi97 φ ((27 : ℤ) • psi97d φ P) = 0 ∧
      psi97d φ ((27 : ℤ) • psi97 φ P) = 0 ∧
      (4 : ℤ) • φ ((27 : ℤ) • psi97d φ P) = (-9 : ℤ) • ((27 : ℤ) • psi97d φ P) ∧
      (4 : ℤ) • φ ((27 : ℤ) • psi97 φ P) = (9 : ℤ) • ((27 : ℤ) • psi97 φ P)) := by
  have htr : ∀ P : G, psi97 φ P + psi97d φ P = (18 : ℤ) • P := fun P => by
    unfold psi97 psi97d
    have htr_eq : (18 : ℤ) • P = (9 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi97d φ (psi97 φ P) = (97 : ℤ) • P := fun P => by
    unfold psi97d psi97
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (97 : ℤ) • P = (81 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi97 φ (psi97d φ P) = (97 : ℤ) • P := fun P => by
    unfold psi97 psi97d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (97 : ℤ) • P = (81 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi97 φ (psi97 φ P) - (18 : ℤ) • psi97 φ P + (97 : ℤ) • P = 0 := fun P => by
    have h1 : (18 : ℤ) • psi97 φ P = psi97 φ (psi97 φ P) + psi97d φ (psi97 φ P) := (htr (psi97 φ P)).symm
    have h2 : (97 : ℤ) • P = psi97d φ (psi97 φ P) := (hnorm1 P).symm
    calc psi97 φ (psi97 φ P) - (18 : ℤ) • psi97 φ P + (97 : ℤ) • P
        = psi97 φ (psi97 φ P) - (psi97 φ (psi97 φ P) + psi97d φ (psi97 φ P)) + psi97d φ (psi97 φ P) := by
          rw [h1, h2]
      _ = 0 := by abel
  have hinc1 : ∀ P : G, psi97 φ P = 0 → (97 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi97d; rw [map_zero, zsmul_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi97d φ P = 0 → (97 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi97; rw [map_zero, zsmul_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi97 φ P = 0 → psi97d φ P = 0 → P = 0 := fun P h1 h2 => by
    have hl : (97 : ℤ) • P = 0 := hinc1 P h1
    have htr0 : (18 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (27 * 18 + (-5) * 97 : ℤ) • P := by norm_num
      _ = (27 : ℤ) • ((18 : ℤ) • P) + (-5 : ℤ) • ((97 : ℤ) • P) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [htr0, hl, zsmul_zero, zsmul_zero, add_zero]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P hl
  have hdecomp : P = (27 : ℤ) • psi97d φ P + (27 : ℤ) • psi97 φ P := by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (27 * 18 : ℤ) = 1 + 5 * 97 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hl, zsmul_zero, add_zero]
  have hk1 : psi97 φ ((27 : ℤ) • psi97d φ P) = 0 := by
    unfold psi97
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (9 : ℤ) 27, mul_comm (4 : ℤ) 27,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (9 : ℤ) • psi97d φ P + (4 : ℤ) • φ (psi97d φ P) = psi97 φ (psi97d φ P) := rfl
    rw [this, hnorm2 P, hl, zsmul_zero]
  have hk2 : psi97d φ ((27 : ℤ) • psi97 φ P) = 0 := by
    unfold psi97d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (9 : ℤ) 27, mul_comm (4 : ℤ) 27,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (9 : ℤ) • psi97 φ P - (4 : ℤ) • φ (psi97 φ P) = psi97d φ (psi97 φ P) := rfl
    rw [this, hnorm1 P, hl, zsmul_zero]
  have he1 : (4 : ℤ) • φ ((27 : ℤ) • psi97d φ P) = (-9 : ℤ) • ((27 : ℤ) • psi97d φ P) := by
    unfold psi97 at hk1
    calc (4 : ℤ) • φ ((27 : ℤ) • psi97d φ P)
        = ((9 : ℤ) • ((27 : ℤ) • psi97d φ P) + (4 : ℤ) • φ ((27 : ℤ) • psi97d φ P)) -
          (9 : ℤ) • ((27 : ℤ) • psi97d φ P) := by abel
      _ = 0 - (9 : ℤ) • ((27 : ℤ) • psi97d φ P) := by rw [hk1]
      _ = (-9 : ℤ) • ((27 : ℤ) • psi97d φ P) := by rw [zero_sub, neg_zsmul]
  have he2 : (4 : ℤ) • φ ((27 : ℤ) • psi97 φ P) = (9 : ℤ) • ((27 : ℤ) • psi97 φ P) := by
    unfold psi97d at hk2
    calc (4 : ℤ) • φ ((27 : ℤ) • psi97 φ P)
        = (9 : ℤ) • ((27 : ℤ) • psi97 φ P) -
          ((9 : ℤ) • ((27 : ℤ) • psi97 φ P) - (4 : ℤ) • φ ((27 : ℤ) • psi97 φ P)) := by abel
      _ = (9 : ℤ) • ((27 : ℤ) • psi97 φ P) - 0 := by rw [hk2]
      _ = (9 : ℤ) • ((27 : ℤ) • psi97 φ P) := by abel
  exact ⟨hdecomp, hk1, hk2, he1, he2⟩

end B71E_2

import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B31H_2

def j0Add {F : Type*} [Field F] (P Q : F × F) : F × F :=
  let s := (Q.2 - P.2) / (Q.1 - P.1)
  let x3 := s ^ 2 - P.1 - Q.1
  (x3, s * (P.1 - x3) - P.2)

def j0CM {R : Type*} [CommRing R] (β : R) (P : R × R) : R × R :=
  (β * P.1, P.2)

/-- Complete `j = 0` `2`-Torsion `E[2] = {O, P1, P2, P3}` Splitting, Exact Affine Chord Group Law
    (`ℤ/2ℤ × ℤ/2ℤ`) & Transitive `G_3` CM Action Theorem over ANY `Field F` (`3 ≠ 0`). -/
theorem j0_complete_e2_splitting_and_group_law {F : Type*} [Field F]
    (c β : F) (h3 : (3 : F) ≠ 0) (hc : c ≠ 0) (hβ : β ^ 2 + β + 1 = 0) :
    let P1 : F × F := (-c, 0)
    let P2 : F × F := (-β * c, 0)
    let P3 : F × F := (-β ^ 2 * c, 0)
    (∀ x : F, x ^ 3 + c ^ 3 = (x + c) * (x + β * c) * (x + β ^ 2 * c)) ∧
    (P1.2 ^ 2 = P1.1 ^ 3 + c ^ 3 ∧ P2.2 ^ 2 = P2.1 ^ 3 + c ^ 3 ∧ P3.2 ^ 2 = P3.1 ^ 3 + c ^ 3) ∧
    (P1 ≠ P2 ∧ P2 ≠ P3 ∧ P3 ≠ P1) ∧
    (j0Add P1 P2 = P3 ∧ j0Add P2 P1 = P3 ∧
     j0Add P2 P3 = P1 ∧ j0Add P3 P2 = P1 ∧
     j0Add P3 P1 = P2 ∧ j0Add P1 P3 = P2) ∧
    (j0CM β P1 = P2 ∧ j0CM β P2 = P3 ∧ j0CM β P3 = P1) := by
  dsimp only
  have hβ3 : β ^ 3 = 1 := by
    calc β ^ 3 = (β - 1) * (β ^ 2 + β + 1) + 1 := by ring
      _ = (β - 1) * 0 + 1 := by rw [hβ]
      _ = 1 := by ring
  have hβ6 : β ^ 6 = 1 := by
    calc β ^ 6 = (β ^ 3) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hβ3]
      _ = 1 := by ring
  have hβne1 : β ≠ 1 := by
    intro h1; apply h3
    calc (3 : F) = 1 ^ 2 + 1 + 1 := by ring
      _ = β ^ 2 + β + 1 := by rw [h1]
      _ = 0 := hβ
  have hβne0 : β ≠ 0 := by
    intro h0; rw [h0] at hβ3
    exact zero_ne_one (by calc (0 : F) = 0 ^ 3 := by ring
      _ = 1 := hβ3)
  have hβ2ne1 : β ^ 2 ≠ 1 := by
    intro h1; apply hβne1
    calc β = β * 1 := by ring
      _ = β * β ^ 2 := by rw [← h1]
      _ = β ^ 3 := by ring
      _ = 1 := hβ3
  refine ⟨?_, ⟨by ring, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro x; symm
    calc (x + c) * (x + β * c) * (x + β ^ 2 * c)
        = x ^ 3 + (β ^ 2 + β + 1) * c * x ^ 2 + (β ^ 2 + β + 1) * β * c ^ 2 * x + β ^ 3 * c ^ 3 := by ring
      _ = x ^ 3 + 0 * c * x ^ 2 + 0 * β * c ^ 2 * x + 1 * c ^ 3 := by rw [hβ, hβ3]
      _ = x ^ 3 + c ^ 3 := by ring
  · calc (0 : F) ^ 2 = -(1) * c ^ 3 + c ^ 3 := by ring
      _ = -(β ^ 3) * c ^ 3 + c ^ 3 := by rw [hβ3]
      _ = (-β * c) ^ 3 + c ^ 3 := by ring
  · calc (0 : F) ^ 2 = -(1) * c ^ 3 + c ^ 3 := by ring
      _ = -(β ^ 6) * c ^ 3 + c ^ 3 := by rw [hβ6]
      _ = (-β ^ 2 * c) ^ 3 + c ^ 3 := by ring
  · intro h; apply hβne1
    have h1 := congrArg Prod.fst h; dsimp only at h1
    have h2 : (β - 1) * c = 0 := by
      calc (β - 1) * c = (-c) - (-β * c) := by ring
        _ = (-β * c) - (-β * c) := by rw [h1]
        _ = 0 := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hc)
  · intro h; apply hβne1
    have h1 := congrArg Prod.fst h; dsimp only at h1
    have h2 : (β - 1) * (β * c) = 0 := by
      calc (β - 1) * (β * c) = (-β * c) - (-β ^ 2 * c) := by ring
        _ = (-β ^ 2 * c) - (-β ^ 2 * c) := by rw [h1]
        _ = 0 := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (mul_ne_zero hβne0 hc))
  · intro h; apply hβ2ne1
    have h1 := congrArg Prod.fst h; dsimp only at h1
    have h2 : (β ^ 2 - 1) * c = 0 := by
      calc (β ^ 2 - 1) * c = (-c) - (-β ^ 2 * c) := by ring
        _ = (-β ^ 2 * c) - (-β ^ 2 * c) := by rw [← h1]
        _ = 0 := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hc)
  · unfold j0Add; dsimp only; rw [sub_self, zero_div]
    apply Prod.ext <;> dsimp only
    · calc (0 : F) ^ 2 - -c - -β * c = (β ^ 2 + β + 1) * c - β ^ 2 * c := by ring
        _ = 0 * c - β ^ 2 * c := by rw [hβ]
        _ = -β ^ 2 * c := by ring
    · ring
  · unfold j0Add; dsimp only; rw [sub_self, zero_div]
    apply Prod.ext <;> dsimp only
    · calc (0 : F) ^ 2 - -β * c - -c = (β ^ 2 + β + 1) * c - β ^ 2 * c := by ring
        _ = 0 * c - β ^ 2 * c := by rw [hβ]
        _ = -β ^ 2 * c := by ring
    · ring
  · unfold j0Add; dsimp only; rw [sub_self, zero_div]
    apply Prod.ext <;> dsimp only
    · calc (0 : F) ^ 2 - -β * c - -β ^ 2 * c = (β ^ 2 + β + 1) * c - c := by ring
        _ = 0 * c - c := by rw [hβ]
        _ = -c := by ring
    · ring
  · unfold j0Add; dsimp only; rw [sub_self, zero_div]
    apply Prod.ext <;> dsimp only
    · calc (0 : F) ^ 2 - -β ^ 2 * c - -β * c = (β ^ 2 + β + 1) * c - c := by ring
        _ = 0 * c - c := by rw [hβ]
        _ = -c := by ring
    · ring
  · unfold j0Add; dsimp only; rw [sub_self, zero_div]
    apply Prod.ext <;> dsimp only
    · calc (0 : F) ^ 2 - -β ^ 2 * c - -c = (β ^ 2 + β + 1) * c - β * c := by ring
        _ = 0 * c - β * c := by rw [hβ]
        _ = -β * c := by ring
    · ring
  · unfold j0Add; dsimp only; rw [sub_self, zero_div]
    apply Prod.ext <;> dsimp only
    · calc (0 : F) ^ 2 - -c - -β ^ 2 * c = (β ^ 2 + β + 1) * c - β * c := by ring
        _ = 0 * c - β * c := by rw [hβ]
        _ = -β * c := by ring
    · ring
  · unfold j0CM; apply Prod.ext <;> ring
  · unfold j0CM; apply Prod.ext <;> ring
  · unfold j0CM; apply Prod.ext
    · calc β * (-β ^ 2 * c) = -(β ^ 3) * c := by ring
        _ = -1 * c := by rw [hβ3]
        _ = -c := by ring
    · rfl

end B31H_2

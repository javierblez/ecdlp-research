import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace ECDLP

variable {R : Type*} [CommRing R] [DecidableEq R] {n q : ℕ}

/-- Choose the increasing orientation of each pair of indices and retain only pairs of
distinct polynomials. This also handles a family with repeated entries. -/
noncomputable def distinctIndexPairs (P : Fin q → MvPolynomial (Fin n) R) :
    Finset (Fin q × Fin q) := by
  classical
  exact Finset.univ.filter fun ij => ij.1 < ij.2 ∧ P ij.1 ≠ P ij.2

/-- Grid points where a polynomial vanishes. -/
def gridZeros (S : Fin n → Finset R) (p : MvPolynomial (Fin n) R) :
    Finset (Fin n → R) :=
  (Fintype.piFinset S).filter fun x => MvPolynomial.eval x p = 0

/-- The grid points on which two distinct polynomials in the family have equal evaluations. -/
noncomputable def gridCollisions (S : Fin n → Finset R) (P : Fin q → MvPolynomial (Fin n) R) :
    Finset (Fin n → R) := by
  classical
  exact (distinctIndexPairs P).biUnion fun ij => gridZeros S (P ij.1 - P ij.2)

theorem mem_gridCollisions {S : Fin n → Finset R} {P : Fin q → MvPolynomial (Fin n) R}
    {x : Fin n → R} :
    x ∈ gridCollisions S P ↔ x ∈ Fintype.piFinset S ∧
      ∃ i j : Fin q, P i ≠ P j ∧ MvPolynomial.eval x (P i) = MvPolynomial.eval x (P j) := by
  classical
  simp only [gridCollisions, Finset.mem_biUnion, distinctIndexPairs, Finset.mem_filter,
    Finset.mem_univ, true_and, gridZeros, map_sub, sub_eq_zero]
  constructor
  · rintro ⟨ij, ⟨_, hP⟩, hx, heval⟩
    exact ⟨hx, ij.1, ij.2, hP, heval⟩
  · rintro ⟨hx, i, j, hP, heval⟩
    have hij : i ≠ j := fun h => hP (congrArg P h)
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨(i, j), ⟨h, hP⟩, hx, heval⟩
    · exact ⟨(j, i), ⟨h, hP.symm⟩, hx, heval.symm⟩

/-- The collision probability on a uniformly drawn finite nonempty product grid is at
most the sum of the coordinate-sensitive Schwartz–Zippel bounds for the nonzero
polynomial differences. All fractions are exact nonnegative rationals. -/
theorem grid_collision_fraction_le [IsDomain R] (S : Fin n → Finset R) (hS : ∀ i, (S i).Nonempty)
    (P : Fin q → MvPolynomial (Fin n) R) :
    ((gridCollisions S P).card : ℚ≥0) / ((Fintype.piFinset S).card : ℚ≥0) ≤
      ∑ ij ∈ distinctIndexPairs P, ∑ i : Fin n,
        (((P ij.1 - P ij.2).degreeOf i : ℕ) : ℚ≥0) / ((S i).card : ℚ≥0) := by
  classical
  let U := distinctIndexPairs P
  let Z (ij : Fin q × Fin q) := gridZeros S (P ij.1 - P ij.2)
  let D : ℚ≥0 := (Fintype.piFinset S).card
  have hD : 0 < D := by
    dsimp [D]
    rw [Fintype.card_piFinset, Nat.cast_prod]
    exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Finset.card_pos.mpr (hS i))
  have hcard : ((gridCollisions S P).card : ℚ≥0) ≤ ∑ ij ∈ U, ((Z ij).card : ℚ≥0) := by
    exact_mod_cast (Finset.card_biUnion_le (s := U) (t := Z))
  calc
    _ ≤ (∑ ij ∈ U, ((Z ij).card : ℚ≥0)) / D := (div_le_div_iff_of_pos_right hD).2 hcard
    _ = ∑ ij ∈ U, ((Z ij).card : ℚ≥0) / D := Finset.sum_div U _ D
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro ij hij
      have hpair : ij.1 < ij.2 ∧ P ij.1 ≠ P ij.2 := by
        simpa only [U, distinctIndexPairs, Finset.mem_filter, Finset.mem_univ, true_and] using hij
      have hp : P ij.1 - P ij.2 ≠ 0 := sub_ne_zero.mpr hpair.2
      simpa only [Z, gridZeros, D, Fintype.card_piFinset, Nat.cast_prod] using
        MvPolynomial.schwartz_zippel_sum_degreeOf hp S

end ECDLP

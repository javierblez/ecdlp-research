import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B66G_2

open Finset

/-- `Baloo` (Zapico-Gabizon-Khovratovich-Mallers-Ràfols, ASIACRYPT 2022) Almost-Optimal Preprocessed Lookup:
    1-Hot Expansion Matrix Row-Normalization, Table Expansion, Inner-Product Transposition & 2-Challenge Soundness. -/
theorem baloo_preprocessed_lookup_expansion
    {ρ ι F : Type*} [DecidableEq ρ] [DecidableEq ι] [Field F]
    (R : Finset ρ) (I : Finset ι) (t : ι → F) (f : ρ → F) (col : ρ → ι)
    (hcol : ∀ r ∈ R, col r ∈ I) (hval : ∀ r ∈ R, f r = t (col r)) :
    let M : ρ → ι → F := fun r c => if c = col r then 1 else 0
    (∀ r ∈ R, ∑ c ∈ I, M r c = 1) ∧
    (∀ r ∈ R, ∑ c ∈ I, M r c * t c = f r) ∧
    (∀ w : ρ → F, ∑ r ∈ R, w r * f r = ∑ c ∈ I, (∑ r ∈ R, w r * M r c) * t c) ∧
    (∀ (M' : ρ → ι → F) (w : ρ → F) (γ1 γ2 : F), γ1 ≠ γ2 →
      (∑ r ∈ R, w r * ((∑ c ∈ I, M' r c) - 1)) + γ1 * (∑ r ∈ R, w r * ((∑ c ∈ I, M' r c * t c) - f r)) = 0 →
      (∑ r ∈ R, w r * ((∑ c ∈ I, M' r c) - 1)) + γ2 * (∑ r ∈ R, w r * ((∑ c ∈ I, M' r c * t c) - f r)) = 0 →
      (∑ r ∈ R, w r * (∑ c ∈ I, M' r c) = ∑ r ∈ R, w r) ∧
      (∑ c ∈ I, (∑ r ∈ R, w r * M' r c) * t c = ∑ r ∈ R, w r * f r)) := by
  dsimp only
  set M : ρ → ι → F := fun r c => if c = col r then 1 else 0
  have hnorm : ∀ r ∈ R, ∑ c ∈ I, M r c = 1 := by
    intro r hr
    dsimp only [M]
    simp [hcol r hr]
  have hexp : ∀ r ∈ R, ∑ c ∈ I, M r c * t c = f r := by
    intro r hr
    dsimp only [M]
    have hite : ∀ c ∈ I, (if c = col r then (1 : F) else 0) * t c = if c = col r then t c else 0 := by
      intro c _; split_ifs <;> simp
    rw [sum_congr rfl hite]
    simp [hcol r hr, hval r hr]
  have htrans : ∀ (N : ρ → ι → F) (w : ρ → F),
      ∑ r ∈ R, w r * (∑ c ∈ I, N r c * t c) = ∑ c ∈ I, (∑ r ∈ R, w r * N r c) * t c := by
    intro N w
    calc ∑ r ∈ R, w r * (∑ c ∈ I, N r c * t c)
        = ∑ r ∈ R, ∑ c ∈ I, (w r * N r c) * t c := by
            refine sum_congr rfl fun r _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun c _ => by ring
      _ = ∑ c ∈ I, ∑ r ∈ R, (w r * N r c) * t c := Finset.sum_comm
      _ = ∑ c ∈ I, (∑ r ∈ R, w r * N r c) * t c := by
            refine sum_congr rfl fun c _ => ?_
            rw [sum_mul]
  refine ⟨hnorm, hexp, ?_, ?_⟩
  · intro w
    calc ∑ r ∈ R, w r * f r
        = ∑ r ∈ R, w r * (∑ c ∈ I, M r c * t c) := sum_congr rfl fun r hr => by rw [hexp r hr]
      _ = ∑ c ∈ I, (∑ r ∈ R, w r * M r c) * t c := htrans M w
  · intro M' w γ1 γ2 hne h1 h2
    set E1 := ∑ r ∈ R, w r * ((∑ c ∈ I, M' r c) - 1)
    set E2 := ∑ r ∈ R, w r * ((∑ c ∈ I, M' r c * t c) - f r)
    have hdiff : (γ1 - γ2) * E2 = 0 := by
      calc (γ1 - γ2) * E2 = (E1 + γ1 * E2) - (E1 + γ2 * E2) := by ring
        _ = 0 := by rw [h1, h2, sub_self]
    have hE2 : E2 = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    have hE1 : E1 = 0 := by
      calc E1 = (E1 + γ1 * E2) - γ1 * E2 := by ring
        _ = 0 := by rw [h1, hE2, mul_zero, sub_self]
    constructor
    · have hsub : (∑ r ∈ R, w r * (∑ c ∈ I, M' r c)) - (∑ r ∈ R, w r) = E1 := by
        dsimp only [E1]; rw [← sum_sub_distrib]
        exact sum_congr rfl fun r _ => by ring
      exact sub_eq_zero.mp (hsub.trans hE1)
    · have hsub : (∑ c ∈ I, (∑ r ∈ R, w r * M' r c) * t c) - (∑ r ∈ R, w r * f r) = E2 := by
        rw [← htrans M' w]
        dsimp only [E2]; rw [← sum_sub_distrib]
        exact sum_congr rfl fun r _ => by ring
      exact sub_eq_zero.mp (hsub.trans hE2)

end B66G_2

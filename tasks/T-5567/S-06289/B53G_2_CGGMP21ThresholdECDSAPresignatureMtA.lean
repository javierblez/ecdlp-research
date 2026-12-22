import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B53G_2

open Finset

private theorem my_sum_comm {α β M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β)
    (f : α → β → M) :
    ∑ i ∈ s, ∑ j ∈ t, f i j = ∑ j ∈ t, ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [sum_insert ha, ih, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => (sum_insert (f := fun i => f i j) ha).symm

private theorem mta_sum_conservation {ι F : Type*} [DecidableEq ι] [Field F]
    (S : Finset ι) (a b : ι → F) (u v : ι → ι → F)
    (hmta : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → u i j + v j i = a i * b j) :
    (∑ i ∈ S, ∑ j ∈ S, if i = j then a i * b i else u i j + v i j) =
      (∑ i ∈ S, a i) * (∑ j ∈ S, b j) := by
  have hsplit : (∑ i ∈ S, ∑ j ∈ S, if i = j then a i * b i else u i j + v i j) =
      (∑ i ∈ S, ∑ j ∈ S, if i = j then a i * b i else u i j) +
      (∑ i ∈ S, ∑ j ∈ S, if i = j then (0 : F) else v i j) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsplit, my_sum_comm (s := S) (t := S) (f := fun i j => if i = j then (0 : F) else v i j)]
  rw [← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    exact hmta i hi j hj hij

private theorem sum_smul_left {ι F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (S : Finset ι) (f : ι → F) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, (f i) • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_smul, ih]

/-- `CGGMP21` / `GG20` Threshold `n`-Party ECDSA Presignature `MtA`, Mask Cancellation,
    Online ECDSA Verification & Identifiable-Abort Aggregate Consistency over ANY `Field F` & `Module F G`. -/
theorem cggmp21_threshold_ecdsa_presignature_mta
    {ι F G : Type*} [DecidableEq ι] [Field F] [AddCommGroup G] [Module F G]
    (S : Finset ι) (G0 : G) (x k γ : ι → F) (α β μ ν : ι → ι → F)
    (hmta1 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → α i j + β j i = k i * γ j)
    (hmta2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → μ i j + ν j i = k i * x j) :
    let δ : ι → F := fun i => ∑ j ∈ S, if i = j then k i * γ i else α i j + β i j
    let χ : ι → F := fun i => ∑ j ∈ S, if i = j then k i * x i else μ i j + ν i j
    let K := ∑ i ∈ S, k i
    let X := ∑ i ∈ S, x i
    let Γs := ∑ i ∈ S, γ i
    let Γ := Γs • G0
    let PK := X • G0
    let δSum := ∑ i ∈ S, δ i
    let χSum := ∑ i ∈ S, χ i
    (δSum = K * Γs ∧ χSum = K * X) ∧
    (∑ i ∈ S, (δ i) • G0 = ∑ i ∈ S, (k i) • Γ) ∧
    (∀ (m r : F),
      let s : ι → F := fun i => m * k i + r * χ i
      let sSum := ∑ i ∈ S, s i
      K ≠ 0 → Γs ≠ 0 → sSum ≠ 0 →
      let R := δSum⁻¹ • Γ
      R = K⁻¹ • G0 ∧ sSum⁻¹ • (m • G0 + r • PK) = R) := by
  dsimp only
  have hδ : (∑ i ∈ S, ∑ j ∈ S, if i = j then k i * γ i else α i j + β i j) =
      (∑ i ∈ S, k i) * (∑ j ∈ S, γ j) := mta_sum_conservation S k γ α β hmta1
  have hχ : (∑ i ∈ S, ∑ j ∈ S, if i = j then k i * x i else μ i j + ν i j) =
      (∑ i ∈ S, k i) * (∑ j ∈ S, x j) := mta_sum_conservation S k x μ ν hmta2
  refine ⟨⟨hδ, hχ⟩, ?_, ?_⟩
  · rw [← sum_smul_left, hδ, ← sum_smul_left, smul_smul]
  · intro m r hK hΓ hs
    have hR : (∑ i ∈ S, ∑ j ∈ S, if i = j then k i * γ i else α i j + β i j)⁻¹ • ((∑ i ∈ S, γ i) • G0) =
        (∑ i ∈ S, k i)⁻¹ • G0 := by
      rw [hδ, smul_smul]
      congr 1
      field_simp [hK, hΓ]
    have hs_eq : (∑ i ∈ S, (m * k i + r * ∑ j ∈ S, if i = j then k i * x i else μ i j + ν i j)) =
        (∑ i ∈ S, k i) * (m + r * ∑ i ∈ S, x i) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hχ]; ring
    refine ⟨hR, ?_⟩
    rw [hR, smul_smul, ← add_smul, smul_smul]
    congr 1
    rw [hs_eq] at hs ⊢
    have hmr : m + r * ∑ i ∈ S, x i ≠ 0 := right_ne_zero_of_mul hs
    field_simp [hK, hmr]

end B53G_2

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.Basic

namespace B52E_2

open Polynomial Finset

noncomputable def vanishPoly {F : Type*} [Field F] (S : Finset F) : Polynomial F :=
  ∏ z ∈ S, (X - C z)

private theorem vanishPoly_dvd_iff {F : Type*} [Field F] (S : Finset F) (p : Polynomial F) :
    vanishPoly S ∣ p ↔ ∀ z ∈ S, p.eval z = 0 := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty => simp [vanishPoly]
  | insert a s ha ih =>
    unfold vanishPoly
    rw [prod_insert ha]
    constructor
    · rintro ⟨q, rfl⟩ z hz
      rw [mem_insert] at hz
      rcases hz with rfl | hzs
      · simp [eval_mul, eval_sub, eval_X, eval_C]
      · have hd : vanishPoly s ∣ (X - C a) * vanishPoly s * q :=
          ⟨(X - C a) * q, by ring⟩
        exact (ih _).mp hd z hzs
    · intro hall
      have hs : ∀ z ∈ s, p.eval z = 0 := fun z hz => hall z (mem_insert_of_mem hz)
      rcases (ih p).mpr hs with ⟨q, hq⟩
      have ha0 : p.eval a = 0 := hall a (mem_insert_self a s)
      rw [hq, eval_mul] at ha0
      have hZne : (vanishPoly s).eval a ≠ 0 := by
        unfold vanishPoly
        rw [eval_prod, prod_ne_zero_iff]
        intro z hz
        simp only [eval_sub, eval_X, eval_C]
        exact sub_ne_zero.mpr (fun h => ha (h ▸ hz))
      have hqa : q.eval a = 0 := (mul_eq_zero.mp ha0).resolve_left hZne
      rcases dvd_iff_isRoot.mpr hqa with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [hq, hr]; unfold vanishPoly; ring

/-- `KZG` Multi-Point Evaluation Opening via Exact Vanishing-Polynomial Quotient `f - I = Z_S * Q`
    over ANY `Field F`, `Finset S`, and Bilinear Pairing `e : G1 → G2 → GT`. -/
theorem kzg_multipoint_lagrange_quotient_opening
    {F G1 G2 GT : Type*} [Field F] [AddCommGroup G1] [Module F G1]
    [AddCommGroup G2] [Module F G2]
    (e : G1 → G2 → GT)
    (he_bilin : ∀ (a b : F) (P : G1) (Q : G2), e (a • P) (b • Q) = e ((a * b) • P) Q)
    (S : Finset F) (f I : Polynomial F) :
    ((∀ z ∈ S, f.eval z = I.eval z) ↔ vanishPoly S ∣ (f - I)) ∧
    (∀ (Q : Polynomial F) (τ : F) (g1 : G1) (g2 : G2),
      f - I = vanishPoly S * Q →
      let C := (f.eval τ) • g1
      let CI := (I.eval τ) • g1
      let W := (Q.eval τ) • g1
      let Z2 := ((vanishPoly S).eval τ) • g2
      e (C - CI) g2 = e W Z2) ∧
    (∀ (I1 Q1 I2 Q2 : Polynomial F),
      f - I1 = vanishPoly S * Q1 → f - I2 = vanishPoly S * Q2 →
      ∀ z ∈ S, I1.eval z = I2.eval z) := by
  have hiff : (∀ z ∈ S, f.eval z = I.eval z) ↔ vanishPoly S ∣ (f - I) := by
    rw [vanishPoly_dvd_iff]
    constructor <;> intro h z hz
    · rw [eval_sub, h z hz, sub_self]
    · exact sub_eq_zero.mp (by simpa [eval_sub] using h z hz)
  refine ⟨hiff, ?_, ?_⟩
  · intro Q τ g1 g2 hdiv
    dsimp only
    have hev : f.eval τ - I.eval τ = Q.eval τ * (vanishPoly S).eval τ := by
      have h1 := congrArg (eval τ) hdiv
      rw [eval_sub, eval_mul, mul_comm] at h1
      exact h1
    rw [← sub_smul, he_bilin, hev]
  · intro I1 Q1 I2 Q2 h1 h2 z hz
    have he1 : f.eval z = I1.eval z := sub_eq_zero.mp (by
      have := (vanishPoly_dvd_iff S (f - I1)).mp ⟨Q1, h1⟩ z hz
      simpa [eval_sub] using this)
    have he2 : f.eval z = I2.eval z := sub_eq_zero.mp (by
      have := (vanishPoly_dvd_iff S (f - I2)).mp ⟨Q2, h2⟩ z hz
      simpa [eval_sub] using this)
    rw [← he1, he2]

end B52E_2

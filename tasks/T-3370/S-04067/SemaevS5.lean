import Mathlib

/-!
# Explicit recursive Semaev `S_5` scalar resultant

This standalone file formalizes the explicit scalar evaluation of the fourth
Semaev summation polynomial

`S_4(a,b,x0,x1,x2,x3)`
and the recursive fifth polynomial

`S_5(a,b,x0,x1,x2,x3,x4) =
  Res_T(S_4(a,b,x0,x1,x2,T), S_3(a,b,x3,x4,T))`.

It proves the adjacent block-swap symmetries, common-root vanishing, and the
common-root characterization over algebraically closed fields.  The scalar
definitions use the explicit quadratic resultant of `S_3` blocks, so all
statements are valid over arbitrary commutative rings before passing to fields.
-/

open Polynomial

namespace SemaevS5

section ScalarDefinitions

variable {R : Type*} [CommRing R]

/-- Direct scalar evaluation of `S_3(a,b,u,v,w)`. -/
def s3eval (a b u v w : R) : R :=
  (u - v) ^ 2 * w ^ 2
    - 2 * ((u + v) * (u * v + a) + 2 * b) * w
    + ((u * v - a) ^ 2 - 4 * b * (u + v))

/-- Coefficient blocks of `S_3(a,b,u,v,T)` in the auxiliary variable `T`. -/
def pairA (u v : R) : R := (u - v) ^ 2

def pairB (a b u v : R) : R :=
  -2 * ((u + v) * (u * v + a) + 2 * b)

def pairC (a b u v : R) : R :=
  (u * v - a) ^ 2 - 4 * b * (u + v)

/-- Direct scalar evaluation of the quadratic resultant `S_4(a,b,u,v,s,r)`. -/
def s4eval (a b u v s r : R) : R :=
  let A1 := pairA u v
  let B1 := pairB a b u v
  let C1 := pairC a b u v
  let A2 := pairA s r
  let B2 := pairB a b s r
  let C2 := pairC a b s r
  (A1 * C2 - C1 * A2) ^ 2 -
    (A1 * B2 - B1 * A2) * (B1 * C2 - C1 * B2)

theorem s3eval_swap01 (a b u v w : R) :
    s3eval a b u v w = s3eval a b v u w := by
  unfold s3eval
  grind

theorem s3eval_swap12 (a b u v w : R) :
    s3eval a b u v w = s3eval a b u w v := by
  unfold s3eval
  grind

theorem s3eval_swap02 (a b u v w : R) :
    s3eval a b u v w = s3eval a b w v u := by
  rw [s3eval_swap01, s3eval_swap12, s3eval_swap01]

set_option maxRecDepth 2048 in
theorem s4eval_swap01 (a b u v s r : R) :
    s4eval a b u v s r = s4eval a b v u s r := by
  unfold s4eval pairA pairB pairC
  grind

set_option maxRecDepth 2048 in
theorem s4eval_swap12 (a b u v s r : R) :
    s4eval a b u v s r = s4eval a b u s v r := by
  unfold s4eval pairA pairB pairC
  grind

set_option maxRecDepth 2048 in
theorem s4eval_swap23 (a b u v s r : R) :
    s4eval a b u v s r = s4eval a b u v r s := by
  unfold s4eval pairA pairB pairC
  grind

theorem s4eval_swap02 (a b u v s r : R) :
    s4eval a b u v s r = s4eval a b s v u r := by
  rw [s4eval_swap01, s4eval_swap12, s4eval_swap01]

end ScalarDefinitions

section Polynomials

variable {R : Type*} [CommRing R]

/-- Univariate `S_3(a,b,x0,x1,T)` in `R[X]`. -/
noncomputable def s3poly (a b x0 x1 : R) : R[X] :=
  s3eval (C a) (C b) (C x0) (C x1) X

/-- Univariate `S_4(a,b,x0,x1,x2,T)` in `R[X]`. -/
noncomputable def s4poly (a b x0 x1 x2 : R) : R[X] :=
  s4eval (C a) (C b) (C x0) (C x1) (C x2) X

/-- Recursive scalar `S_5 = Res_T(S_4(x0,x1,x2,T), S_3(x3,x4,T))`. -/
noncomputable def s5eval (a b x0 x1 x2 x3 x4 : R) : R :=
  Polynomial.resultant (s4poly a b x0 x1 x2) (s3poly a b x3 x4)

@[simp] theorem eval_s3poly (a b x0 x1 t : R) :
    (s3poly a b x0 x1).eval t = s3eval a b x0 x1 t := by
  simp [s3poly, s3eval]

@[simp] theorem eval_s4poly (a b x0 x1 x2 t : R) :
    (s4poly a b x0 x1 x2).eval t = s4eval a b x0 x1 x2 t := by
  simp [s4poly, s4eval, pairA, pairB, pairC]

set_option maxRecDepth 2048 in
theorem s3poly_eq (a b x0 x1 : R) :
    s3poly a b x0 x1 =
      C ((x0 - x1) ^ 2) * X ^ 2 +
        C (-2 * ((x0 + x1) * (x0 * x1 + a) + 2 * b)) * X +
        C ((x0 * x1 - a) ^ 2 - 4 * b * (x0 + x1)) := by
  unfold s3poly s3eval
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_neg]
  grind

theorem s3poly_coeff_two (a b x0 x1 : R) :
    (s3poly a b x0 x1).coeff 2 = (x0 - x1) ^ 2 := by
  rw [s3poly_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
    Polynomial.coeff_X_pow, Polynomial.coeff_X]
  norm_num

theorem s3poly_swap (a b x0 x1 : R) :
    s3poly a b x0 x1 = s3poly a b x1 x0 := by
  unfold s3poly
  exact s3eval_swap01 (C a) (C b) (C x0) (C x1) X

theorem s4poly_swap01 (a b x0 x1 x2 : R) :
    s4poly a b x0 x1 x2 = s4poly a b x1 x0 x2 := by
  unfold s4poly
  exact s4eval_swap01 (C a) (C b) (C x0) (C x1) (C x2) X

theorem s4poly_swap12 (a b x0 x1 x2 : R) :
    s4poly a b x0 x1 x2 = s4poly a b x0 x2 x1 := by
  unfold s4poly
  exact s4eval_swap12 (C a) (C b) (C x0) (C x1) (C x2) X

theorem s4poly_swap02 (a b x0 x1 x2 : R) :
    s4poly a b x0 x1 x2 = s4poly a b x2 x1 x0 := by
  unfold s4poly
  exact s4eval_swap02 (C a) (C b) (C x0) (C x1) (C x2) X

theorem s5eval_swap01 (a b x0 x1 x2 x3 x4 : R) :
    s5eval a b x0 x1 x2 x3 x4 = s5eval a b x1 x0 x2 x3 x4 := by
  unfold s5eval
  rw [s4poly_swap01]

theorem s5eval_swap12 (a b x0 x1 x2 x3 x4 : R) :
    s5eval a b x0 x1 x2 x3 x4 = s5eval a b x0 x2 x1 x3 x4 := by
  unfold s5eval
  rw [s4poly_swap12]

theorem s5eval_swap34 (a b x0 x1 x2 x3 x4 : R) :
    s5eval a b x0 x1 x2 x3 x4 = s5eval a b x0 x1 x2 x4 x3 := by
  unfold s5eval
  rw [s3poly_swap]

theorem s5eval_swap02 (a b x0 x1 x2 x3 x4 : R) :
    s5eval a b x0 x1 x2 x3 x4 = s5eval a b x2 x1 x0 x3 x4 := by
  rw [s5eval_swap01, s5eval_swap12, s5eval_swap01]

end Polynomials

section CommonRoots

variable {F : Type*} [Field F]

/-- The quadratic resultant vanishes when two quadratics have a common root. -/
theorem quadratic_resultant_eq_zero_of_common_root
    (A1 B1 C1 A2 B2 C2 t : F)
    (hf : A1 * t ^ 2 + B1 * t + C1 = 0)
    (hg : A2 * t ^ 2 + B2 * t + C2 = 0) :
    (A1 * C2 - C1 * A2) ^ 2 -
      (A1 * B2 - B1 * A2) * (B1 * C2 - C1 * B2) = 0 := by
  let P := A1 * A2 * B2 * t - A1 * A2 * C2 + A1 * B2 ^ 2 -
    A2 ^ 2 * B1 * t + A2 ^ 2 * C1 - A2 * B1 * B2
  let Q := -A1 ^ 2 * B2 * t + A1 ^ 2 * C2 + A1 * A2 * B1 * t -
    A1 * A2 * C1 - A1 * B1 * B2 + A2 * B1 ^ 2
  linear_combination P * hf + Q * hg

theorem s4eval_eq_zero_of_common_root
    (a b u v s r t : F)
    (hf : s3eval a b u v t = 0)
    (hg : s3eval a b s r t = 0) :
    s4eval a b u v s r = 0 := by
  have hf' : pairA u v * t ^ 2 + pairB a b u v * t + pairC a b u v = 0 := by
    unfold s3eval at hf
    unfold pairA pairB pairC
    linear_combination hf
  have hg' : pairA s r * t ^ 2 + pairB a b s r * t + pairC a b s r = 0 := by
    unfold s3eval at hg
    unfold pairA pairB pairC
    linear_combination hg
  unfold s4eval
  exact quadratic_resultant_eq_zero_of_common_root _ _ _ _ _ _ t hf' hg'

/-- If `S_4(x0,x1,x2,T)` and `S_3(x3,x4,T)` share a root over a field with
`x3 ≠ x4`, then the recursive scalar resultant `S_5` vanishes. -/
theorem s5eval_eq_zero_of_common_root (a b x0 x1 x2 x3 x4 t : F)
    (hx34 : x3 ≠ x4)
    (h4 : s4eval a b x0 x1 x2 t = 0)
    (h3 : s3eval a b x3 x4 t = 0) :
    s5eval a b x0 x1 x2 x3 x4 = 0 := by
  let f : F[X] := s4poly a b x0 x1 x2
  let g : F[X] := s3poly a b x3 x4
  have hf_eval : f.eval t = 0 := by
    rw [show f = s4poly a b x0 x1 x2 from rfl, eval_s4poly, h4]
  have hg_eval : g.eval t = 0 := by
    rw [show g = s3poly a b x3 x4 from rfl, eval_s3poly, h3]
  have hg_ne : g ≠ 0 := by
    intro hg
    have hzero : (s3poly a b x3 x4).coeff 2 = 0 := by
      have := congrArg (fun q : F[X] => q.coeff 2) hg
      simpa [g] using this
    have hsq : (x3 - x4) ^ 2 = 0 := by
      rw [← s3poly_coeff_two a b x3 x4]
      exact hzero
    exact pow_ne_zero 2 (sub_ne_zero.mpr hx34) hsq
  unfold s5eval
  change Polynomial.resultant f g = 0
  apply Polynomial.resultant_eq_zero_iff.mpr
  refine ⟨Or.inr hg_ne, ?_⟩
  intro hcop
  rcases hcop with ⟨u, v, huv⟩
  have heval := congrArg (Polynomial.eval t) huv
  simp [hf_eval, hg_eval] at heval

/-- Three-`S_3`-root chain vanishing criterion for `S_5`. -/
theorem s5eval_eq_zero_of_three_s3_roots
    (a b x0 x1 x2 x3 x4 u t : F)
    (hx34 : x3 ≠ x4)
    (h0 : s3eval a b x0 x1 u = 0)
    (h1 : s3eval a b x2 t u = 0)
    (h2 : s3eval a b x3 x4 t = 0) :
    s5eval a b x0 x1 x2 x3 x4 = 0 := by
  have h4 : s4eval a b x0 x1 x2 t = 0 :=
    s4eval_eq_zero_of_common_root a b x0 x1 x2 t u h0 h1
  exact s5eval_eq_zero_of_common_root a b x0 x1 x2 x3 x4 t hx34 h4 h2

end CommonRoots

section AlgebraicallyClosed

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field, a vanishing resultant yields a common
root, including the degenerate case where one polynomial is zero. -/
theorem exists_common_root_of_resultant_eq_zero
    (f g : K[X]) (h : Polynomial.resultant f g = 0) :
    ∃ t : K, f.eval t = 0 ∧ g.eval t = 0 := by
  by_cases hf : f = 0
  · subst f
    have hg : g ≠ 0 := by
      intro hg
      subst g
      simp at h
    have hpos : 0 < g.natDegree := by
      by_contra hnonpos
      have hzero : g.natDegree = 0 := Nat.eq_zero_of_not_pos hnonpos
      rw [Polynomial.resultant_zero_left] at h
      simp [hzero] at h
    have hdeg : g.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hg]
      exact_mod_cast (ne_of_gt hpos)
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root g hdeg
    exact ⟨t, by simp, by simpa [Polynomial.IsRoot] using ht⟩
  · by_cases hg : g = 0
    · subst g
      have hpos : 0 < f.natDegree := by
        by_contra hnonpos
        have hzero : f.natDegree = 0 := Nat.eq_zero_of_not_pos hnonpos
        rw [Polynomial.resultant_zero_right] at h
        simp [hzero] at h
      have hdeg : f.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hf]
        exact_mod_cast (ne_of_gt hpos)
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root f hdeg
      exact ⟨t, by simpa [Polynomial.IsRoot] using ht, by simp⟩
    · have hnotcop : ¬ IsCoprime f g :=
        (Polynomial.resultant_eq_zero_iff.mp h).2
      by_contra hno
      apply hnotcop
      rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) (K := K) f g]
      intro a
      have hfa : Polynomial.aeval a f = Polynomial.eval a f := by simp
      have hga : Polynomial.aeval a g = Polynomial.eval a g := by simp
      rw [hfa, hga]
      by_cases hfroot : f.eval a = 0
      · right
        intro hgroot
        exact hno ⟨a, hfroot, hgroot⟩
      · left
        exact hfroot

/-- Vanishing of scalar `S_5` yields a common root of the `S_4` and `S_3`
blocks over an algebraically closed field. -/
theorem exists_common_root_of_s5eval_eq_zero
    (a b x0 x1 x2 x3 x4 : K)
    (hS5 : s5eval a b x0 x1 x2 x3 x4 = 0) :
    ∃ t : K, s4eval a b x0 x1 x2 t = 0 ∧ s3eval a b x3 x4 t = 0 := by
  let f : Polynomial K := s4poly a b x0 x1 x2
  let g : Polynomial K := s3poly a b x3 x4
  have hres : Polynomial.resultant f g = 0 := by
    simpa [s5eval, f, g] using hS5
  obtain ⟨t, hf, hg⟩ := exists_common_root_of_resultant_eq_zero f g hres
  refine ⟨t, ?_, ?_⟩
  · have hft : (s4poly a b x0 x1 x2).eval t = 0 := by simpa [f] using hf
    simpa using hft
  · have hgt : (s3poly a b x3 x4).eval t = 0 := by simpa [g] using hg
    simpa using hgt

/-- Common-root characterization of scalar `S_5` over an algebraically closed
field when the last pair of coordinates is distinct. -/
theorem s5eval_eq_zero_iff_exists_common_root
    (a b x0 x1 x2 x3 x4 : K) (hx34 : x3 ≠ x4) :
    s5eval a b x0 x1 x2 x3 x4 = 0 ↔
      ∃ t : K, s4eval a b x0 x1 x2 t = 0 ∧ s3eval a b x3 x4 t = 0 := by
  constructor
  · exact exists_common_root_of_s5eval_eq_zero a b x0 x1 x2 x3 x4
  · rintro ⟨t, h4, h3⟩
    exact s5eval_eq_zero_of_common_root a b x0 x1 x2 x3 x4 t hx34 h4 h3

end AlgebraicallyClosed

end SemaevS5

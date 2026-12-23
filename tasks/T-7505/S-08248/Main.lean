/-
T-7505 (J0-GLV-Babai.1, reduction R892).

Lean 4 formalization of the 2D Gallant-Lambert-Vanstone (GLV) Cramer-Babai
scalar decomposition, sharp L_infty and L_2 norm bounds, and the Eisenstein
Z[omega] norm inequality on j = 0 CM elliptic curves E_b / F_p : y^2 = x^3 + b.
-/

import Mathlib

namespace ECDLP
namespace R361J0

/-- Nearest-integer quotient `round(n / r)` over `ℤ` for `r > 0`. -/
def roundDiv (n r : ℤ) : ℤ :=
  (2 * n + r) / (2 * r)

/-- Nearest-integer rounding remainder bound: `2 * |n - r * roundDiv n r| ≤ r` for `r > 0`. -/
lemma roundDiv_err_bound (n r : ℤ) (hr : 0 < r) :
    2 * |n - r * roundDiv n r| ≤ r := by
  unfold roundDiv
  have hd_pos : (0 : ℤ) < 2 * r := by linarith
  have hd_ne : (2 * r : ℤ) ≠ 0 := by linarith
  have hdiv : (2 * r) * ((2 * n + r) / (2 * r)) + (2 * n + r) % (2 * r) = 2 * n + r :=
    Int.mul_ediv_add_emod (2 * n + r) (2 * r)
  have hm_nonneg : 0 ≤ (2 * n + r) % (2 * r) := Int.emod_nonneg (2 * n + r) hd_ne
  have hm_lt : (2 * n + r) % (2 * r) < 2 * r := Int.emod_lt_of_pos (2 * n + r) hd_pos
  set q := (2 * n + r) / (2 * r)
  set m := (2 * n + r) % (2 * r)
  have h2e : 2 * (n - r * q) = m - r := by linarith
  have habs2 : |2 * (n - r * q)| ≤ r := by
    rw [h2e]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmul : |2 * (n - r * q)| = 2 * |n - r * q| := by
    rw [abs_mul]
    norm_num
  linarith

/-- First Babai rounding coefficient `c_1 = round(b_2 * k / r)`. -/
def glvC1 (b2 k r : ℤ) : ℤ :=
  roundDiv (b2 * k) r

/-- Second Babai rounding coefficient `c_2 = round(-b_1 * k / r)`. -/
def glvC2 (b1 k r : ℤ) : ℤ :=
  roundDiv (-b1 * k) r

/-- First GLV decomposed scalar half `k_1 = k - c_1 * a_1 - c_2 * a_2`. -/
def glvK1 (a1 b1 a2 b2 k r : ℤ) : ℤ :=
  k - glvC1 b2 k r * a1 - glvC2 b1 k r * a2

/-- Second GLV decomposed scalar half `k_2 = -c_1 * b_1 - c_2 * b_2`. -/
def glvK2 (b1 b2 k r : ℤ) : ℤ :=
  -glvC1 b2 k r * b1 - glvC2 b1 k r * b2

/-- General modular congruence for any integer combination `(k - c1*a1 - c2*a2, -c1*b1 - c2*b2)`
subtracted from `(k, 0)` along kernel-lattice vectors satisfying `a_i + lam * b_i ≡ 0 (mod r)`. -/
theorem glv_mod_congruence_general (a1 b1 a2 b2 lam k c1 c2 r : ℤ)
    (hv1 : (a1 + lam * b1) ≡ 0 [ZMOD r])
    (hv2 : (a2 + lam * b2) ≡ 0 [ZMOD r]) :
    ((k - c1 * a1 - c2 * a2) + lam * (-c1 * b1 - c2 * b2)) ≡ k [ZMOD r] := by
  rw [Int.modEq_iff_dvd] at hv1 hv2 ⊢
  rcases hv1 with ⟨q1, hq1⟩
  rcases hv2 with ⟨q2, hq2⟩
  refine ⟨-c1 * q1 - c2 * q2, ?_⟩
  linear_combination -c1 * hq1 - c2 * hq2

/-- `glv_mod_congruence`: Exact Cramer-Babai GLV reconstruction congruence
`k_1 + lam * k_2 ≡ k (mod r)`. -/
theorem glv_mod_congruence (a1 b1 a2 b2 lam k r : ℤ)
    (hv1 : (a1 + lam * b1) ≡ 0 [ZMOD r])
    (hv2 : (a2 + lam * b2) ≡ 0 [ZMOD r]) :
    (glvK1 a1 b1 a2 b2 k r + lam * glvK2 b1 b2 k r) ≡ k [ZMOD r] := by
  unfold glvK1 glvK2
  exact glv_mod_congruence_general a1 b1 a2 b2 lam k (glvC1 b2 k r) (glvC2 b1 k r) r hv1 hv2

/-- `glv_babai_k1_bound`: Sharp `L_∞` bound `2 * |k_1| ≤ |a_1| + |a_2|` for `r > 0`
when `det(v_1, v_2) = a_1 * b_2 - b_1 * a_2 = r`. -/
theorem glv_babai_k1_bound (a1 b1 a2 b2 k r : ℤ)
    (hr : 0 < r)
    (hdet : a1 * b2 - b1 * a2 = r) :
    2 * |glvK1 a1 b1 a2 b2 k r| ≤ |a1| + |a2| := by
  set e1 := b2 * k - r * glvC1 b2 k r
  set e2 := -b1 * k - r * glvC2 b1 k r
  have he1 : 2 * |e1| ≤ r := roundDiv_err_bound (b2 * k) r hr
  have he2 : 2 * |e2| ≤ r := roundDiv_err_bound (-b1 * k) r hr
  have hrk1 : r * glvK1 a1 b1 a2 b2 k r = e1 * a1 + e2 * a2 := by
    unfold glvK1
    dsimp [e1, e2]
    linear_combination -k * hdet
  have hr_abs : |r| = r := abs_of_pos hr
  have h1 : 2 * r * |glvK1 a1 b1 a2 b2 k r| = 2 * |e1 * a1 + e2 * a2| := by
    calc 2 * r * |glvK1 a1 b1 a2 b2 k r|
        = 2 * (|r| * |glvK1 a1 b1 a2 b2 k r|) := by rw [hr_abs]; ring
      _ = 2 * |r * glvK1 a1 b1 a2 b2 k r| := by rw [← abs_mul]
      _ = 2 * |e1 * a1 + e2 * a2| := by rw [hrk1]
  have h2 : 2 * |e1 * a1 + e2 * a2| ≤ 2 * (|e1 * a1| + |e2 * a2|) := by
    linarith [abs_add_le (e1 * a1) (e2 * a2)]
  have h3 : 2 * (|e1 * a1| + |e2 * a2|) = (2 * |e1|) * |a1| + (2 * |e2|) * |a2| := by
    rw [abs_mul, abs_mul]
    ring
  have h4 : (2 * |e1|) * |a1| + (2 * |e2|) * |a2| ≤ r * (|a1| + |a2|) := by
    nlinarith [abs_nonneg a1, abs_nonneg a2, he1, he2]
  nlinarith

/-- `glv_babai_k2_bound`: Sharp `L_∞` bound `2 * |k_2| ≤ |b_1| + |b_2|` for `r > 0`. -/
theorem glv_babai_k2_bound (b1 b2 k r : ℤ)
    (hr : 0 < r) :
    2 * |glvK2 b1 b2 k r| ≤ |b1| + |b2| := by
  set e1 := b2 * k - r * glvC1 b2 k r
  set e2 := -b1 * k - r * glvC2 b1 k r
  have he1 : 2 * |e1| ≤ r := roundDiv_err_bound (b2 * k) r hr
  have he2 : 2 * |e2| ≤ r := roundDiv_err_bound (-b1 * k) r hr
  have hrk2 : r * glvK2 b1 b2 k r = e1 * b1 + e2 * b2 := by
    unfold glvK2
    dsimp [e1, e2]
    ring
  have hr_abs : |r| = r := abs_of_pos hr
  have h1 : 2 * r * |glvK2 b1 b2 k r| = 2 * |e1 * b1 + e2 * b2| := by
    calc 2 * r * |glvK2 b1 b2 k r|
        = 2 * (|r| * |glvK2 b1 b2 k r|) := by rw [hr_abs]; ring
      _ = 2 * |r * glvK2 b1 b2 k r| := by rw [← abs_mul]
      _ = 2 * |e1 * b1 + e2 * b2| := by rw [hrk2]
  have h2 : 2 * |e1 * b1 + e2 * b2| ≤ 2 * (|e1 * b1| + |e2 * b2|) := by
    linarith [abs_add_le (e1 * b1) (e2 * b2)]
  have h3 : 2 * (|e1 * b1| + |e2 * b2|) = (2 * |e1|) * |b1| + (2 * |e2|) * |b2| := by
    rw [abs_mul, abs_mul]
    ring
  have h4 : (2 * |e1|) * |b1| + (2 * |e2|) * |b2| ≤ r * (|b1| + |b2|) := by
    nlinarith [abs_nonneg b1, abs_nonneg b2, he1, he2]
  nlinarith

/-- `glv_babai_l2_bound`: Squared Euclidean norm bound
`2 * (k_1^2 + k_2^2) ≤ a_1^2 + b_1^2 + a_2^2 + b_2^2` for `r > 0` and `det(v_1, v_2) = r`. -/
theorem glv_babai_l2_bound (a1 b1 a2 b2 k r : ℤ)
    (hr : 0 < r)
    (hdet : a1 * b2 - b1 * a2 = r) :
    2 * ((glvK1 a1 b1 a2 b2 k r) ^ 2 + (glvK2 b1 b2 k r) ^ 2) ≤
      a1 ^ 2 + b1 ^ 2 + a2 ^ 2 + b2 ^ 2 := by
  have hk1 : 2 * |glvK1 a1 b1 a2 b2 k r| ≤ |a1| + |a2| :=
    glv_babai_k1_bound a1 b1 a2 b2 k r hr hdet
  have hk2 : 2 * |glvK2 b1 b2 k r| ≤ |b1| + |b2| :=
    glv_babai_k2_bound b1 b2 k r hr
  have hsq1 : 4 * (glvK1 a1 b1 a2 b2 k r) ^ 2 ≤ (|a1| + |a2|) ^ 2 := by
    have h0 : 0 ≤ 2 * |glvK1 a1 b1 a2 b2 k r| := by positivity
    have hle : (2 * |glvK1 a1 b1 a2 b2 k r|) ^ 2 ≤ (|a1| + |a2|) ^ 2 := by nlinarith
    have hrew : (2 * |glvK1 a1 b1 a2 b2 k r|) ^ 2 = 4 * (glvK1 a1 b1 a2 b2 k r) ^ 2 := by
      calc (2 * |glvK1 a1 b1 a2 b2 k r|) ^ 2
          = 4 * |glvK1 a1 b1 a2 b2 k r| ^ 2 := by ring
        _ = 4 * (glvK1 a1 b1 a2 b2 k r) ^ 2 := by rw [sq_abs]
    linarith
  have ham1 : (|a1| + |a2|) ^ 2 ≤ 2 * (a1 ^ 2 + a2 ^ 2) := by
    have hdiff : 0 ≤ (|a1| - |a2|) ^ 2 := sq_nonneg (|a1| - |a2|)
    nlinarith [sq_abs a1, sq_abs a2]
  have hsq2 : 4 * (glvK2 b1 b2 k r) ^ 2 ≤ (|b1| + |b2|) ^ 2 := by
    have h0 : 0 ≤ 2 * |glvK2 b1 b2 k r| := by positivity
    have hle : (2 * |glvK2 b1 b2 k r|) ^ 2 ≤ (|b1| + |b2|) ^ 2 := by nlinarith
    have hrew : (2 * |glvK2 b1 b2 k r|) ^ 2 = 4 * (glvK2 b1 b2 k r) ^ 2 := by
      calc (2 * |glvK2 b1 b2 k r|) ^ 2
          = 4 * |glvK2 b1 b2 k r| ^ 2 := by ring
        _ = 4 * (glvK2 b1 b2 k r) ^ 2 := by rw [sq_abs]
    linarith
  have ham2 : (|b1| + |b2|) ^ 2 ≤ 2 * (b1 ^ 2 + b2 ^ 2) := by
    have hdiff : 0 ≤ (|b1| - |b2|) ^ 2 := sq_nonneg (|b1| - |b2|)
    nlinarith [sq_abs b1, sq_abs b2]
  linarith

/-- Eisenstein `ℤ[ω]` determinant identity `a * (a - b) - b * (-b) = a^2 - a*b + b^2`. -/
theorem eisenstein_det_id (a b : ℤ) :
    a * (a - b) - b * (-b) = a ^ 2 - a * b + b ^ 2 := by
  ring

/-- Sharp Eisenstein norm inequality `a^2 + b^2 ≤ 2 * (a^2 - a*b + b^2)` for all `a, b ∈ ℤ`
(with equality iff `a = b`). -/
theorem eisenstein_norm_ineq (a b : ℤ) :
    a ^ 2 + b ^ 2 ≤ 2 * (a ^ 2 - a * b + b ^ 2) := by
  have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  linarith

/-- Corollary for `ℤ[ω]`-reduced GLV bases where `N(a + b ω) = a^2 - a*b + b^2 = r`:
the Euclidean squared norm satisfies `‖v_1‖^2 = a^2 + b^2 ≤ 2 * r`. -/
theorem eisenstein_v1_norm_le_two_r (a b r : ℤ)
    (hnorm : a ^ 2 - a * b + b ^ 2 = r) :
    a ^ 2 + b ^ 2 ≤ 2 * r := by
  linarith [eisenstein_norm_ineq a b]

/-- `ECDLP.R361J0.H1`: Master packaged theorem combining the GLV modular congruence,
sharp Babai `L_∞` bounds, squared Euclidean `L_2` bound, and Eisenstein `2r` norm inequality. -/
theorem H1 (a1 b1 a2 b2 lam k r a b : ℤ)
    (hr : 0 < r)
    (hdet : a1 * b2 - b1 * a2 = r)
    (hv1 : (a1 + lam * b1) ≡ 0 [ZMOD r])
    (hv2 : (a2 + lam * b2) ≡ 0 [ZMOD r]) :
    (glvK1 a1 b1 a2 b2 k r + lam * glvK2 b1 b2 k r) ≡ k [ZMOD r] ∧
    2 * |glvK1 a1 b1 a2 b2 k r| ≤ |a1| + |a2| ∧
    2 * |glvK2 b1 b2 k r| ≤ |b1| + |b2| ∧
    2 * ((glvK1 a1 b1 a2 b2 k r) ^ 2 + (glvK2 b1 b2 k r) ^ 2) ≤
      a1 ^ 2 + b1 ^ 2 + a2 ^ 2 + b2 ^ 2 ∧
    a ^ 2 + b ^ 2 ≤ 2 * (a ^ 2 - a * b + b ^ 2) :=
  ⟨glv_mod_congruence a1 b1 a2 b2 lam k r hv1 hv2,
   glv_babai_k1_bound a1 b1 a2 b2 k r hr hdet,
   glv_babai_k2_bound b1 b2 k r hr,
   glv_babai_l2_bound a1 b1 a2 b2 k r hr hdet,
   eisenstein_norm_ineq a b⟩

end R361J0
end ECDLP

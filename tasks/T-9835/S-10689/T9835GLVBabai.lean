import Mathlib.Tactic

/-!
# T-9835: GLV Babai-Rounding Scalar Decomposition, Modular Reconstruction, and Exact Coefficient Bounds

In Gallant-Lambert-Vanstone (GLV) scalar decomposition on an elliptic curve of order `r` with
endomorphism eigenvalue `lam (mod r)`, let `v1 = (a1, b1)` and `v2 = (a2, b2)` in `ℤ²` be a
2D lattice basis of determinant `D = a1 * b2 - a2 * b1` satisfying `r ∣ (a1 + b1 * lam)` and
`r ∣ (a2 + b2 * lam)`. For any scalar `k : ℤ` and rounding integers `c1, c2 : ℤ`:

  `k1 = k - c1 * a1 - c2 * a2`,   `k2 = -c1 * b1 - c2 * b2`,
  `e1 = k * b2 - c1 * D`,         `e2 = -k * b1 - c2 * D`.

This file proves over `ℤ` (zero `sorry`, zero custom axioms):
1. Exact modular reconstruction: `r ∣ ((k1 + k2 * lam) - k)`.
2. Exact Babai rounding representation: `D * k1 = e1 * a1 + e2 * a2` and `D * k2 = e1 * b1 + e2 * b2`.
3. Exact nearest-integer coefficient bounds: if `D ≠ 0`, `|2 * e1| ≤ |D|`, and `|2 * e2| ≤ |D|`,
   then `2 * |k1| ≤ |a1| + |a2|` and `2 * |k2| ≤ |b1| + |b2|`.
4. Universal existence of nearest-integer rounding `(c1, c2)` for every `k : ℤ` and `D ≠ 0`.
-/

namespace ECDLP.GLVBabai

section Definitions

/-- Determinant `D = a1 * b2 - a2 * b1` of the 2D GLV lattice basis `{(a1, b1), (a2, b2)}`. -/
def det (a1 b1 a2 b2 : ℤ) : ℤ :=
  a1 * b2 - a2 * b1

/-- First GLV decomposed scalar `k1 = k - c1 * a1 - c2 * a2`. -/
def k1 (a1 a2 k c1 c2 : ℤ) : ℤ :=
  k - c1 * a1 - c2 * a2

/-- Second GLV decomposed scalar `k2 = -c1 * b1 - c2 * b2`. -/
def k2 (b1 b2 c1 c2 : ℤ) : ℤ :=
  -c1 * b1 - c2 * b2

/-- First Babai rounding remainder `e1 = k * b2 - c1 * D`. -/
def e1 (a1 b1 a2 b2 k c1 : ℤ) : ℤ :=
  k * b2 - c1 * det a1 b1 a2 b2

/-- Second Babai rounding remainder `e2 = -k * b1 - c2 * D`. -/
def e2 (a1 b1 a2 b2 k c2 : ℤ) : ℤ :=
  -k * b1 - c2 * det a1 b1 a2 b2

end Definitions

section MainTheorems

/-- Algebraic identity behind modular reconstruction:
`(k1 + k2 * lam) - k = -(c1 * (a1 + b1 * lam) + c2 * (a2 + b2 * lam))`. -/
theorem reconstruction_diff_eq (lam a1 b1 a2 b2 k c1 c2 : ℤ) :
    (k1 a1 a2 k c1 c2 + k2 b1 b2 c1 c2 * lam) - k =
      -(c1 * (a1 + b1 * lam) + c2 * (a2 + b2 * lam)) := by
  unfold k1 k2
  ring

/-- **Theorem 1 (Exact Modular Reconstruction):** If `r ∣ (a1 + b1 * lam)` and
`r ∣ (a2 + b2 * lam)`, then `r ∣ ((k1 + k2 * lam) - k)` for all `k, c1, c2 : ℤ`. -/
theorem mod_reconstruction {r lam a1 b1 a2 b2 k c1 c2 : ℤ}
    (h1 : r ∣ (a1 + b1 * lam)) (h2 : r ∣ (a2 + b2 * lam)) :
    r ∣ ((k1 a1 a2 k c1 c2 + k2 b1 b2 c1 c2 * lam) - k) := by
  rw [reconstruction_diff_eq]
  exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right h1 c1) (dvd_mul_of_dvd_right h2 c2))

/-- **Theorem 2a (Babai Rounding Representation for `k1`):**
`D * k1 = e1 * a1 + e2 * a2`. -/
theorem babai_rep_k1 (a1 b1 a2 b2 k c1 c2 : ℤ) :
    det a1 b1 a2 b2 * k1 a1 a2 k c1 c2 =
      e1 a1 b1 a2 b2 k c1 * a1 + e2 a1 b1 a2 b2 k c2 * a2 := by
  unfold k1 e1 e2 det
  ring

/-- **Theorem 2b (Babai Rounding Representation for `k2`):**
`D * k2 = e1 * b1 + e2 * b2`. -/
theorem babai_rep_k2 (a1 b1 a2 b2 k c1 c2 : ℤ) :
    det a1 b1 a2 b2 * k2 b1 b2 c1 c2 =
      e1 a1 b1 a2 b2 k c1 * b1 + e2 a1 b1 a2 b2 k c2 * b2 := by
  unfold k2 e1 e2 det
  ring

/-- **Theorem 2 (Combined Babai Rounding Representation):** Both `D * k1` and `D * k2`
expressed as linear combinations of the rounding remainders `e1, e2`. -/
theorem babai_representation (a1 b1 a2 b2 k c1 c2 : ℤ) :
    det a1 b1 a2 b2 * k1 a1 a2 k c1 c2 =
        e1 a1 b1 a2 b2 k c1 * a1 + e2 a1 b1 a2 b2 k c2 * a2 ∧
      det a1 b1 a2 b2 * k2 b1 b2 c1 c2 =
        e1 a1 b1 a2 b2 k c1 * b1 + e2 a1 b1 a2 b2 k c2 * b2 :=
  ⟨babai_rep_k1 a1 b1 a2 b2 k c1 c2, babai_rep_k2 a1 b1 a2 b2 k c1 c2⟩

/-- Core integer cancellation lemma for Babai coefficient bounds:
if `D ≠ 0`, `D * x = u * p + v * q`, `|2 * u| ≤ |D|`, and `|2 * v| ≤ |D|`,
then `2 * |x| ≤ |p| + |q|`. -/
theorem abs_bound_of_weighted_rep {D x u v p q : ℤ}
    (hD : D ≠ 0) (hrep : D * x = u * p + v * q)
    (hu : |2 * u| ≤ |D|) (hv : |2 * v| ≤ |D|) :
    2 * |x| ≤ |p| + |q| := by
  have hDpos : 0 < |D| := abs_pos.mpr hD
  have hmul_eq : 2 * (D * x) = (2 * u) * p + (2 * v) * q := by
    calc
      2 * (D * x) = 2 * (u * p + v * q) := by rw [hrep]
      _ = (2 * u) * p + (2 * v) * q := by ring
  have hchain : |D| * (2 * |x|) ≤ |D| * (|p| + |q|) := by
    calc
      |D| * (2 * |x|) = |2 * (D * x)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
        ring
      _ = |(2 * u) * p + (2 * v) * q| := by rw [hmul_eq]
      _ ≤ |(2 * u) * p| + |(2 * v) * q| := abs_add_le _ _
      _ = |2 * u| * |p| + |2 * v| * |q| := by rw [abs_mul (2 * u) p, abs_mul (2 * v) q]
      _ ≤ |D| * |p| + |D| * |q| :=
        add_le_add
          (mul_le_mul_of_nonneg_right hu (abs_nonneg p))
          (mul_le_mul_of_nonneg_right hv (abs_nonneg q))
      _ = |D| * (|p| + |q|) := by ring
  exact le_of_mul_le_mul_left hchain hDpos

/-- **Theorem 3a (Nearest-Integer Bound on `k1`):**
If `D ≠ 0`, `|2 * e1| ≤ |D|`, and `|2 * e2| ≤ |D|`, then `2 * |k1| ≤ |a1| + |a2|`. -/
theorem bound_k1 {a1 b1 a2 b2 k c1 c2 : ℤ}
    (hD : det a1 b1 a2 b2 ≠ 0)
    (he1 : |2 * e1 a1 b1 a2 b2 k c1| ≤ |det a1 b1 a2 b2|)
    (he2 : |2 * e2 a1 b1 a2 b2 k c2| ≤ |det a1 b1 a2 b2|) :
    2 * |k1 a1 a2 k c1 c2| ≤ |a1| + |a2| :=
  abs_bound_of_weighted_rep hD (babai_rep_k1 a1 b1 a2 b2 k c1 c2) he1 he2

/-- **Theorem 3b (Nearest-Integer Bound on `k2`):**
If `D ≠ 0`, `|2 * e1| ≤ |D|`, and `|2 * e2| ≤ |D|`, then `2 * |k2| ≤ |b1| + |b2|`. -/
theorem bound_k2 {a1 b1 a2 b2 k c1 c2 : ℤ}
    (hD : det a1 b1 a2 b2 ≠ 0)
    (he1 : |2 * e1 a1 b1 a2 b2 k c1| ≤ |det a1 b1 a2 b2|)
    (he2 : |2 * e2 a1 b1 a2 b2 k c2| ≤ |det a1 b1 a2 b2|) :
    2 * |k2 b1 b2 c1 c2| ≤ |b1| + |b2| :=
  abs_bound_of_weighted_rep hD (babai_rep_k2 a1 b1 a2 b2 k c1 c2) he1 he2

/-- **Theorem 3 (Combined Exact Nearest-Integer Coefficient Bounds):**
Under `D ≠ 0`, `|2 * e1| ≤ |D|`, and `|2 * e2| ≤ |D|`, both `2 * |k1| ≤ |a1| + |a2|`
and `2 * |k2| ≤ |b1| + |b2|` hold. -/
theorem coefficient_bounds {a1 b1 a2 b2 k c1 c2 : ℤ}
    (hD : det a1 b1 a2 b2 ≠ 0)
    (he1 : |2 * e1 a1 b1 a2 b2 k c1| ≤ |det a1 b1 a2 b2|)
    (he2 : |2 * e2 a1 b1 a2 b2 k c2| ≤ |det a1 b1 a2 b2|) :
    2 * |k1 a1 a2 k c1 c2| ≤ |a1| + |a2| ∧
      2 * |k2 b1 b2 c1 c2| ≤ |b1| + |b2| :=
  ⟨bound_k1 hD he1 he2, bound_k2 hD he1 he2⟩

end MainTheorems

section ExistenceAndNonVacuity

/-- For any `N, D : ℤ` with `D ≠ 0`, there exists a nearest-integer quotient `c : ℤ`
such that `|2 * (N - c * D)| ≤ |D|`. -/
theorem exists_nearest_int (N : ℤ) {D : ℤ} (hD : D ≠ 0) :
    ∃ c : ℤ, |2 * (N - c * D)| ≤ |D| := by
  set M : ℤ := |D|
  have hMpos : 0 < M := abs_pos.mpr hD
  have h2Mpos : 0 < 2 * M := by linarith
  set q : ℤ := (2 * N + M) / (2 * M)
  set rem : ℤ := (2 * N + M) % (2 * M)
  have hdiv : 2 * M * q + rem = 2 * N + M := Int.mul_ediv_add_emod (2 * N + M) (2 * M)
  have hrem_lo : 0 ≤ rem := Int.emod_nonneg (2 * N + M) (ne_of_gt h2Mpos)
  have hrem_hi : rem < 2 * M := Int.emod_lt_of_pos (2 * N + M) h2Mpos
  have habs_M : |2 * (N - q * M)| ≤ M := by
    rw [abs_le]
    constructor <;> linarith
  by_cases hD0 : 0 ≤ D
  · refine ⟨q, ?_⟩
    have hMD : M = D := abs_of_nonneg hD0
    simpa [hMD] using habs_M
  · refine ⟨-q, ?_⟩
    have hMD : M = -D := abs_of_neg (lt_of_not_ge hD0)
    have heq : 2 * (N - -q * D) = 2 * (N - q * M) := by
      rw [hMD]
      ring
    rw [heq]
    exact habs_M

/-- **Universal Existence & Non-Vacuity Corollary:** For any non-degenerate GLV lattice basis
`r ∣ (a1 + b1 * lam)`, `r ∣ (a2 + b2 * lam)`, `D ≠ 0`, and any scalar `k : ℤ`, there exist
integers `c1, c2 : ℤ` simultaneously achieving modular reconstruction and both exact Babai
coefficient bounds. -/
theorem exists_bounded_glv_decomposition {r lam a1 b1 a2 b2 : ℤ}
    (h1 : r ∣ (a1 + b1 * lam)) (h2 : r ∣ (a2 + b2 * lam))
    (hD : det a1 b1 a2 b2 ≠ 0) (k : ℤ) :
    ∃ c1 c2 : ℤ,
      r ∣ ((k1 a1 a2 k c1 c2 + k2 b1 b2 c1 c2 * lam) - k) ∧
        2 * |k1 a1 a2 k c1 c2| ≤ |a1| + |a2| ∧
        2 * |k2 b1 b2 c1 c2| ≤ |b1| + |b2| := by
  obtain ⟨c1, hc1⟩ := exists_nearest_int (k * b2) hD
  obtain ⟨c2, hc2⟩ := exists_nearest_int (-k * b1) hD
  refine ⟨c1, c2, mod_reconstruction h1 h2, ?_⟩
  exact coefficient_bounds hD hc1 hc2

end ExistenceAndNonVacuity

end ECDLP.GLVBabai

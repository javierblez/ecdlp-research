import Mathlib

/-!
# ECDLP.R982: Frobenius conductor-index degree barrier

We model an overorder `O` of the Frobenius order `Z[pi]` in the imaginary
quadratic field `Q(pi)`, where `pi^2 = t*pi - p` and `D = t^2 - 4*p < 0`.
Writing `D = f^2 * D_K` with `D_K < 0`, and `m >= 1` the index of `O` in
`Z[pi]` with `f = m*c`, every element of `O` is represented as
`beta = (a + b*pi)/m`.

The main results are:
* `norm_identity`: the exact norm-discriminant identity;
* `degree_lower_bound`: if `b != 0` and the degree `N` is an integer, then
  `4*N >= c^2 * (-D_K) >= -D_K`;
* `isScalar_iff` / `nonscalar_of_b_ne_zero`: the scalar characterization;
* `threshold_corollary`: if `|D_K| > 4*B`, then every non-scalar element has
  degree `> B`;
* boundary lower bounds and explicit witnessing elements attaining the
  thresholds `ceil(|D_K|/4)` for `|D_K| in {3,4,7,8,11}`.

Scope: general ordinary prime-field Frobenius order model. No `j = 0`
restriction and no `o(sqrt(r))` claim.
-/

namespace ECDLP.R982

/-- The norm form `a^2 + a*b*t + b^2*p` of `a + b*pi`, where
`pi^2 = t*pi - p`. -/
def normForm (p t a b : ℤ) : ℤ := a^2 + a*b*t + b^2*p

/-- The exact norm-discriminant identity. -/
theorem norm_identity (p t a b : ℤ) :
    4 * normForm p t a b = (2*a + b*t)^2 + b^2 * (4*p - t^2) := by
  unfold normForm
  ring

/-- Integer degree of `(a + b*pi)/m`, expressed without division. -/
def HasDegree (p t a b m N : ℤ) : Prop :=
  normForm p t a b = m^2 * N

/-- The norm-degree identity: if `N = normForm / m^2` is an integer, then
`4*m^2*N` equals the discriminant-square form. -/
theorem degree_norm_identity (p t a b m N : ℤ) (hN : HasDegree p t a b m N) :
    4 * m^2 * N = (2*a + b*t)^2 + b^2 * (4*p - t^2) := by
  rw [show 4 * m^2 * N = 4 * (m^2 * N) by ring]
  have hN' : m^2 * N = normForm p t a b := hN.symm
  rw [hN', norm_identity]

/-- Rational-scalar representation: `(a + b*pi)/m` is a rational scalar iff
`b = 0` and `m` divides `a` (with value `q = a/m`). -/
def IsScalar (m a b : ℤ) : Prop := ∃ q : ℤ, b = 0 ∧ a = m*q

theorem isScalar_iff (m a b : ℤ) :
    IsScalar m a b ↔ b = 0 ∧ m ∣ a := by
  unfold IsScalar
  constructor
  · rintro ⟨q, hb, ha⟩
    exact ⟨hb, ⟨q, ha⟩⟩
  · rintro ⟨hb, ⟨q, hq⟩⟩
    exact ⟨q, hb, hq⟩

/-- If `b = 0` and `a = m*q`, then `(a + b*pi)/m` is the rational scalar `q`. -/
theorem scalar_of_dvd (m a b q : ℤ) (hb : b = 0) (ha : a = m*q) :
    IsScalar m a b :=
  ⟨q, hb, ha⟩

/-- Every element with `b != 0` is non-scalar. -/
theorem nonscalar_of_b_ne_zero (m a b : ℤ) (hb : b ≠ 0) :
    ¬ IsScalar m a b := by
  rintro ⟨q, hb0, _⟩
  exact hb hb0

/-- Bundled hypotheses for the Frobenius order model. -/
structure Data where
  p : ℤ
  t : ℤ
  D : ℤ
  D_K : ℤ
  f : ℤ
  m : ℤ
  c : ℤ
  a : ℤ
  b : ℤ
  N : ℤ
  hD : D = t^2 - 4*p
  hf : 1 ≤ f
  hDKneg : D_K < 0
  hDfac : D = f^2 * D_K
  hm : 1 ≤ m
  hc : 1 ≤ c
  hf_eq : f = m*c
  hN : HasDegree p t a b m N

/-- Conductor-index degree barrier: for a non-scalar element (`b != 0`) of
integer degree `N`, `4*N >= c^2 * |D_K| >= |D_K|`. -/
theorem degree_lower_bound (d : Data) (hb : d.b ≠ 0) :
    4*d.N ≥ d.c^2 * (-d.D_K) ∧ d.c^2 * (-d.D_K) ≥ (-d.D_K) := by
  have h4pt : 4*d.p - d.t^2 = -d.D := by
    linarith [d.hD]
  have hDval : -d.D = d.m^2 * d.c^2 * (-d.D_K) := by
    rw [d.hDfac, d.hf_eq]
    ring
  have hmain : 4 * (d.m^2 * d.N) =
      (2*d.a + d.b*d.t)^2 + d.b^2 * (d.m^2 * d.c^2 * (-d.D_K)) := by
    have hN' : normForm d.p d.t d.a d.b = d.m^2 * d.N := d.hN
    rw [← hN', norm_identity, h4pt, hDval]
  have hmpos : 0 < d.m := lt_of_lt_of_le zero_lt_one d.hm
  have hm2nn : 0 ≤ d.m^2 := sq_nonneg d.m
  have hm2ne : d.m^2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hmpos)
  have hm2 : 0 < d.m^2 := pow_pos hmpos 2
  have hb2nn : 0 ≤ d.b^2 := sq_nonneg d.b
  have hb2ne : d.b^2 ≠ 0 := pow_ne_zero 2 hb
  have hb2 : 1 ≤ d.b^2 := by omega
  have hcpos : 0 < d.c := lt_of_lt_of_le zero_lt_one d.hc
  have hc2nn : 0 ≤ d.c^2 := sq_nonneg d.c
  have hc2ne : d.c^2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hcpos)
  have hc2 : 1 ≤ d.c^2 := by omega
  have hKpos : 0 < -d.D_K := neg_pos.mpr d.hDKneg
  have hPnn : 0 ≤ d.m^2 * d.c^2 * (-d.D_K) :=
    mul_nonneg (mul_nonneg hm2nn hc2nn) (le_of_lt hKpos)
  have hmul : d.m^2 * d.c^2 * (-d.D_K) ≤
      d.b^2 * (d.m^2 * d.c^2 * (-d.D_K)) := by
    have := mul_le_mul_of_nonneg_right hb2 hPnn
    simpa using this
  have hsq : 0 ≤ (2*d.a + d.b*d.t)^2 := sq_nonneg _
  have hineq1 : d.m^2 * (d.c^2 * (-d.D_K)) ≤ 4 * (d.m^2 * d.N) := by
    linarith [hmain, hmul, hsq]
  have hineq2 : d.m^2 * (d.c^2 * (-d.D_K)) ≤ d.m^2 * (4*d.N) := by
    calc d.m^2 * (d.c^2 * (-d.D_K)) ≤ 4 * (d.m^2 * d.N) := hineq1
      _ = d.m^2 * (4*d.N) := by ring
  have hfinal : d.c^2 * (-d.D_K) ≤ 4*d.N := by
    exact (mul_le_mul_iff_of_pos_left hm2).mp hineq2
  have hc2K : -d.D_K ≤ d.c^2 * (-d.D_K) := by
    have := mul_le_mul_of_nonneg_right hc2 (le_of_lt hKpos)
    simpa using this
  exact ⟨hfinal, hc2K⟩

/-- Absolute-value form of the conductor-index degree barrier. -/
theorem degree_lower_abs (d : Data) (hb : d.b ≠ 0) :
    4*d.N ≥ |d.D_K| := by
  have h := degree_lower_bound d hb
  have habs : |d.D_K| = -d.D_K := abs_of_neg d.hDKneg
  have h2 : -d.D_K ≤ 4*d.N := le_trans h.2 h.1
  omega

/-- Full absolute-value barrier `4*N >= c^2*|D_K| >= |D_K|`. -/
theorem degree_lower_abs_full (d : Data) (hb : d.b ≠ 0) :
    4*d.N ≥ d.c^2 * |d.D_K| ∧ d.c^2 * |d.D_K| ≥ |d.D_K| := by
  have h := degree_lower_bound d hb
  have habs : |d.D_K| = -d.D_K := abs_of_neg d.hDKneg
  rw [habs]
  exact h

/-- Threshold corollary: if `|D_K| > 4*B`, every non-scalar element has
integer degree `N > B`. -/
theorem threshold_corollary (d : Data) (hb : d.b ≠ 0) (B : ℤ)
    (hthr : 4*B < |d.D_K|) : B < d.N := by
  have h := degree_lower_abs d hb
  omega

/-- Boundary lower bound for `|D_K| = 3`: degree at least `1`. -/
theorem boundary_3 (d : Data) (hb : d.b ≠ 0) (h : |d.D_K| = 3) : 1 ≤ d.N := by
  have hbnd := degree_lower_abs d hb
  omega

/-- Boundary lower bound for `|D_K| = 4`: degree at least `1`. -/
theorem boundary_4 (d : Data) (hb : d.b ≠ 0) (h : |d.D_K| = 4) : 1 ≤ d.N := by
  have hbnd := degree_lower_abs d hb
  omega

/-- Boundary lower bound for `|D_K| = 7`: degree at least `2`. -/
theorem boundary_7 (d : Data) (hb : d.b ≠ 0) (h : |d.D_K| = 7) : 2 ≤ d.N := by
  have hbnd := degree_lower_abs d hb
  omega

/-- Boundary lower bound for `|D_K| = 8`: degree at least `2`. -/
theorem boundary_8 (d : Data) (hb : d.b ≠ 0) (h : |d.D_K| = 8) : 2 ≤ d.N := by
  have hbnd := degree_lower_abs d hb
  omega

/-- Boundary lower bound for `|D_K| = 11`: degree at least `3`. -/
theorem boundary_11 (d : Data) (hb : d.b ≠ 0) (h : |d.D_K| = 11) : 3 ≤ d.N := by
  have hbnd := degree_lower_abs d hb
  omega

/-! ### Sharpness witnesses for the five small thresholds -/

def witness3 : Data where
  p := 7
  t := 5
  D := -3
  D_K := -3
  f := 1
  m := 1
  c := 1
  a := -2
  b := 1
  N := 1
  hD := by norm_num
  hf := by norm_num
  hDKneg := by norm_num
  hDfac := by norm_num
  hm := by norm_num
  hc := by norm_num
  hf_eq := by norm_num
  hN := by norm_num [HasDegree, normForm]

def witness4 : Data where
  p := 5
  t := 4
  D := -4
  D_K := -4
  f := 1
  m := 1
  c := 1
  a := -2
  b := 1
  N := 1
  hD := by norm_num
  hf := by norm_num
  hDKneg := by norm_num
  hDfac := by norm_num
  hm := by norm_num
  hc := by norm_num
  hf_eq := by norm_num
  hN := by norm_num [HasDegree, normForm]

def witness7 : Data where
  p := 11
  t := 4
  D := -28
  D_K := -7
  f := 2
  m := 2
  c := 1
  a := -1
  b := 1
  N := 2
  hD := by norm_num
  hf := by norm_num
  hDKneg := by norm_num
  hDfac := by norm_num
  hm := by norm_num
  hc := by norm_num
  hf_eq := by norm_num
  hN := by norm_num [HasDegree, normForm]

def witness8 : Data where
  p := 11
  t := 6
  D := -8
  D_K := -8
  f := 1
  m := 1
  c := 1
  a := -3
  b := 1
  N := 2
  hD := by norm_num
  hf := by norm_num
  hDKneg := by norm_num
  hDfac := by norm_num
  hm := by norm_num
  hc := by norm_num
  hf_eq := by norm_num
  hN := by norm_num [HasDegree, normForm]

def witness11 : Data where
  p := 5
  t := 3
  D := -11
  D_K := -11
  f := 1
  m := 1
  c := 1
  a := -1
  b := 1
  N := 3
  hD := by norm_num
  hf := by norm_num
  hDKneg := by norm_num
  hDfac := by norm_num
  hm := by norm_num
  hc := by norm_num
  hf_eq := by norm_num
  hN := by norm_num [HasDegree, normForm]

theorem boundary_3_sharp :
    ∃ d : Data, d.b ≠ 0 ∧ |d.D_K| = 3 ∧ d.N = 1 := by
  refine ⟨witness3, ?_, ?_, ?_⟩
  · norm_num [witness3]
  · norm_num [witness3]
  · norm_num [witness3]

theorem boundary_4_sharp :
    ∃ d : Data, d.b ≠ 0 ∧ |d.D_K| = 4 ∧ d.N = 1 := by
  refine ⟨witness4, ?_, ?_, ?_⟩
  · norm_num [witness4]
  · norm_num [witness4]
  · norm_num [witness4]

theorem boundary_7_sharp :
    ∃ d : Data, d.b ≠ 0 ∧ |d.D_K| = 7 ∧ d.N = 2 := by
  refine ⟨witness7, ?_, ?_, ?_⟩
  · norm_num [witness7]
  · norm_num [witness7]
  · norm_num [witness7]

theorem boundary_8_sharp :
    ∃ d : Data, d.b ≠ 0 ∧ |d.D_K| = 8 ∧ d.N = 2 := by
  refine ⟨witness8, ?_, ?_, ?_⟩
  · norm_num [witness8]
  · norm_num [witness8]
  · norm_num [witness8]

theorem boundary_11_sharp :
    ∃ d : Data, d.b ≠ 0 ∧ |d.D_K| = 11 ∧ d.N = 3 := by
  refine ⟨witness11, ?_, ?_, ?_⟩
  · norm_num [witness11]
  · norm_num [witness11]
  · norm_num [witness11]

/-- Packaged summary of the formalized results: exact identity, degree norm
identity, conductor-index barrier (both signed and absolute forms), scalar
characterization, threshold corollary, and the five boundary lower bounds. -/
theorem main :
    (∀ p t a b : ℤ, 4 * normForm p t a b =
      (2*a + b*t)^2 + b^2 * (4*p - t^2)) ∧
    (∀ p t a b m N : ℤ, HasDegree p t a b m N →
      4 * m^2 * N = (2*a + b*t)^2 + b^2 * (4*p - t^2)) ∧
    (∀ d : Data, d.b ≠ 0 →
      4*d.N ≥ d.c^2 * (-d.D_K) ∧ d.c^2 * (-d.D_K) ≥ (-d.D_K)) ∧
    (∀ d : Data, d.b ≠ 0 →
      4*d.N ≥ d.c^2 * |d.D_K| ∧ d.c^2 * |d.D_K| ≥ |d.D_K|) ∧
    (∀ m a b : ℤ, IsScalar m a b ↔ b = 0 ∧ m ∣ a) ∧
    (∀ d : Data, d.b ≠ 0 → ∀ B : ℤ, 4*B < |d.D_K| → B < d.N) ∧
    (∀ d : Data, d.b ≠ 0 → |d.D_K| = 3 → 1 ≤ d.N) ∧
    (∀ d : Data, d.b ≠ 0 → |d.D_K| = 4 → 1 ≤ d.N) ∧
    (∀ d : Data, d.b ≠ 0 → |d.D_K| = 7 → 2 ≤ d.N) ∧
    (∀ d : Data, d.b ≠ 0 → |d.D_K| = 8 → 2 ≤ d.N) ∧
    (∀ d : Data, d.b ≠ 0 → |d.D_K| = 11 → 3 ≤ d.N) := by
  refine ⟨norm_identity, ?_, degree_lower_bound, degree_lower_abs_full,
    isScalar_iff, ?_, boundary_3, boundary_4, boundary_7, boundary_8,
    boundary_11⟩
  · intro p t a b m N hN
    exact degree_norm_identity p t a b m N hN
  · intro d hb B hthr
    exact threshold_corollary d hb B hthr

end ECDLP.R982

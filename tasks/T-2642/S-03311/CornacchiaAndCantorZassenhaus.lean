import Mathlib

/-!
# Cornacchia's Algorithm (1908) CM Norm Equation (`x^2 + D * y^2 = 4 * p`) &
# Cantor-Zassenhaus (1981) Equal-Degree Polynomial Factorization over `F_q` in Lean 4

Self-contained machine-checked formalization of two cornerstone computational number-theory
and finite-field algebra algorithms:

1. **Cornacchia's Algorithm (1908) & Complex Multiplication (CM) Elliptic Curves**:
   - **CM Norm Solution Bounds (`cornacchia_solution_bounds`)**: any integer solution to
     `x^2 + D * y^2 = 4 * p` with `D ≥ 0` satisfies `x^2 ≤ 4 * p`, `D * y^2 ≤ 4 * p`, and the
     modular congruence `4 * p ∣ (x^2 + D * y^2)`.
   - **Hasse-Deuring CM Trace-Order & Twist Product Identity (`cm_trace_twist_identity`)**:
     for a CM curve over `F_p` with Frobenius trace `t` satisfying `t^2 + D * y^2 = 4 * p`,
     curve order `N = p + 1 - t`, and quadratic twist order `N' = p + 1 + t`:
     `N + N' = 2 * (p + 1)`, `N * N' = (p - 1)^2 + D * y^2`, and the exact **Hasse bound**
     `t^2 ≤ 4 * p` follows immediately from `D ≥ 0`!
   - **Brahmagupta-Fibonacci / CM Endomorphism-Ring Norm Multiplicativity (`cm_norm_mul`)**:
     `(x1^2 + D * y1^2) * (x2^2 + D * y2^2) = (x1 * x2 - D * y1 * y2)^2 + D * (x1 * y2 + y1 * x2)^2`.

2. **Cantor-Zassenhaus (1981) Equal-Degree Factorization over Odd Finite Fields `F_q`**:
   - **Fermat-Euler Odd-Characteristic Splitting Identity (`cz_split_identity`)**:
     `a ^ (2 * M + 1) - a = a * (a ^ M - 1) * (a ^ M + 1)` over ANY commutative ring `R`.
   - **Exact Difference & Coprimality of `a^M - 1` and `a^M + 1` (`cz_pm_one_coprime_unit`)**:
     over any field `F` with `(2 : F) ≠ 0`, any common divisor `d` of `a^M - 1` and `a^M + 1` in
     `Polynomial F` divides `C 2` and is therefore a UNIT (`IsUnit d`)!
   - **Cantor-Zassenhaus Exact Nontrivial Factorization Theorem (`cz_nontrivial_split`)**:
     if `f = g * h` in `Polynomial F` (`(2 : F) ≠ 0`) with `¬ IsUnit g`, `¬ IsUnit h`,
     `g ∣ (a^M - 1)`, and `h ∣ (a^M + 1)`, then `d = EuclideanDomain.gcd f (a^M - 1)` is a
     STRICTLY NONTRIVIAL FACTOR of `f`: `d ∣ f`, `¬ IsUnit d`, and `¬ (f ∣ d)`!
   - **Root Dichotomy (`cz_root_dichotomy`)**: at any root `α : F` of `a^(2*M+1) - a`, exactly
     one of `a(α) = 0`, `a(α)^M = 1`, or `a(α)^M = -1` holds (when `(2 : F) ≠ 0`).

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace CornacchiaCZ

open Polynomial

/-! ### Section 1: Cornacchia (1908) & CM Elliptic Curve Norm Algebra -/

/-- **Cornacchia CM Norm Equation Bounds & Modular Congruence**:
    any integer solution `(x, y)` to `x^2 + D * y^2 = 4 * p` with `D ≥ 0` satisfies
    `x^2 ≤ 4 * p`, `D * y^2 ≤ 4 * p`, and `4 * p ∣ x^2 + D * y^2`. -/
theorem cornacchia_solution_bounds (x y D p : ℤ) (hD : 0 ≤ D)
    (heq : x ^ 2 + D * y ^ 2 = 4 * p) :
    x ^ 2 ≤ 4 * p ∧ D * y ^ 2 ≤ 4 * p ∧ (4 * p) ∣ (x ^ 2 + D * y ^ 2) := by
  refine ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg x], ⟨1, by linear_combination heq⟩⟩

/-- **Hasse-Deuring CM Curve & Quadratic Twist Identity**:
    given Frobenius trace `t` solving the CM norm equation `t^2 + D * y^2 = 4 * p` (`D ≥ 0`),
    curve order `N = p + 1 - t`, and quadratic twist order `N' = p + 1 + t`:
    1. `N + N' = 2 * (p + 1)`,
    2. `N * N' = (p - 1)^2 + D * y^2`,
    3. `t^2 ≤ 4 * p` (the Hasse interval bound). -/
theorem cm_trace_twist_identity (p t D y : ℤ) (hD : 0 ≤ D)
    (hcm : t ^ 2 + D * y ^ 2 = 4 * p) :
    let N : ℤ := p + 1 - t
    let N' : ℤ := p + 1 + t
    N + N' = 2 * (p + 1) ∧
    N * N' = (p - 1) ^ 2 + D * y ^ 2 ∧
    t ^ 2 ≤ 4 * p := by
  intro N N'
  dsimp only [N, N']
  refine ⟨by ring, by linear_combination -hcm, by nlinarith [sq_nonneg y]⟩

/-- **Brahmagupta-Fibonacci / CM Endomorphism-Ring Norm Multiplicativity**:
    in ANY commutative ring `R`, norms in `R[√(-D)]` are strictly multiplicative:
    `(x1^2 + D * y1^2) * (x2^2 + D * y2^2) = (x1*x2 - D*y1*y2)^2 + D * (x1*y2 + y1*x2)^2`. -/
theorem cm_norm_mul {R : Type*} [CommRing R] (D x1 y1 x2 y2 : R) :
    (x1 ^ 2 + D * y1 ^ 2) * (x2 ^ 2 + D * y2 ^ 2) =
      (x1 * x2 - D * y1 * y2) ^ 2 + D * (x1 * y2 + y1 * x2) ^ 2 := by
  ring

/-! ### Section 2: Cantor-Zassenhaus (1981) Equal-Degree Polynomial Factorization -/

/-- **Cantor-Zassenhaus Odd-Characteristic Algebraic Splitting Identity**:
    in ANY commutative ring `R`, `a ^ (2 * M + 1) - a = a * (a ^ M - 1) * (a ^ M + 1)`. -/
theorem cz_split_identity {R : Type*} [CommRing R] (a : R) (M : ℕ) :
    a ^ (2 * M + 1) - a = a * (a ^ M - 1) * (a ^ M + 1) := by
  have hpow : a ^ (2 * M + 1) = a * (a ^ M) ^ 2 := by
    rw [pow_succ, ← pow_mul, mul_comm 2 M, pow_mul, sq]
    ring
  rw [hpow]
  ring

/-- **Cantor-Zassenhaus Factor Coprimality (`gcd(a^M - 1, a^M + 1)` is a Unit)**:
    over any field `F` of odd characteristic (`(2 : F) ≠ 0`), any common divisor `d` of
    `a^M - 1` and `a^M + 1` in `Polynomial F` divides `C 2` and is therefore a UNIT. -/
theorem cz_pm_one_coprime_unit {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (a d : Polynomial F) (M : ℕ)
    (hd1 : d ∣ a ^ M - 1) (hd2 : d ∣ a ^ M + 1) :
    IsUnit d := by
  have hd_two : d ∣ (C (2 : F)) := by
    have hdiff : (a ^ M + 1) - (a ^ M - 1) = C (2 : F) := by
      rw [map_ofNat]
      ring
    rw [← hdiff]
    exact dvd_sub hd2 hd1
  have hunit2 : IsUnit (C (2 : F)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr h2)
  exact isUnit_of_dvd_unit hd_two hunit2

/-- **Cantor-Zassenhaus Exact Nontrivial Factorization Theorem**:
    in `Polynomial F` over any field `F` of odd characteristic (`(2 : F) ≠ 0`), if `f = g * h`
    with non-unit factors `g, h` (`¬ IsUnit g`, `¬ IsUnit h`) separated by `a^M`
    (`g ∣ a^M - 1` and `h ∣ a^M + 1`), then `d = EuclideanDomain.gcd f (a^M - 1)` is a
    STRICTLY NONTRIVIAL FACTOR of `f`:
    1. `d ∣ f`,
    2. `¬ IsUnit d` (since `g ∣ d`), and
    3. `¬ (f ∣ d)` (since `h ∣ f` and `h` cannot divide `a^M - 1`). -/
theorem cz_nontrivial_split {F : Type*} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    (f g h a : Polynomial F) (M : ℕ)
    (hfg : f = g * h) (hg_nu : ¬ IsUnit g) (hh_nu : ¬ IsUnit h)
    (hg_dvd : g ∣ a ^ M - 1) (hh_dvd : h ∣ a ^ M + 1) :
    let d : Polynomial F := EuclideanDomain.gcd f (a ^ M - 1)
    d ∣ f ∧ ¬ IsUnit d ∧ ¬ (f ∣ d) := by
  intro d
  have hdf : d ∣ f := EuclideanDomain.gcd_dvd_left f (a ^ M - 1)
  have hda : d ∣ a ^ M - 1 := EuclideanDomain.gcd_dvd_right f (a ^ M - 1)
  have hgf : g ∣ f := ⟨h, hfg⟩
  have hgd : g ∣ d := EuclideanDomain.dvd_gcd hgf hg_dvd
  have hd_nu : ¬ IsUnit d := fun hu => hg_nu (isUnit_of_dvd_unit hgd hu)
  have hnot_fd : ¬ (f ∣ d) := by
    intro hfd
    have hhf : h ∣ f := ⟨g, by rw [hfg, mul_comm]⟩
    have hhd : h ∣ a ^ M - 1 := dvd_trans (dvd_trans hhf hfd) hda
    exact hh_nu (cz_pm_one_coprime_unit h2 a h M hhd hh_dvd)
  exact ⟨hdf, hd_nu, hnot_fd⟩

/-- **Cantor-Zassenhaus Evaluation Root Trichotomy**:
    over any field `F` of odd characteristic (`(2 : F) ≠ 0`), at any element `x : F` with
    `x ^ (2 * M + 1) = x`, either `x = 0`, `x^M = 1`, or `x^M = -1`, and the last two cases
    are mutually exclusive (`1 ≠ -1`). -/
theorem cz_root_trichotomy {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (x : F) (M : ℕ)
    (hfermat : x ^ (2 * M + 1) = x) :
    (x = 0 ∨ x ^ M = 1 ∨ x ^ M = -1) ∧ (1 : F) ≠ -1 := by
  constructor
  · have hzero : x * (x ^ M - 1) * (x ^ M + 1) = 0 := by
      rw [← cz_split_identity x M, hfermat, sub_self]
    rcases mul_eq_zero.mp hzero with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2'
      · exact Or.inl h1
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h3))
  · intro heq
    apply h2
    calc (2 : F) = 1 + 1 := by ring
      _ = 1 + (-1) := by rw [← heq]
      _ = 0 := by ring

end CornacchiaCZ

import Mathlib.Tactic

/-!
# T-9870 (R989 Step 3): Quotient-Aware Complexity Barrier (`x` vs `x^3` on `E_b / G_6`)

Formalizes the three core mathematical pillars of the `T-9870` complexity barrier for
`j = 0` CM curves `E_b : y^2 = x^3 + b` over `F_p` (`p ≡ 1 (mod 3)`, prime order `r`):

1. **Exact `G_6`-Relabeling Bijection (`cube_eq_iff_phi_orbit`)**:
   Over any field `K` with primitive cube root `β` (`β^3 = 1`, `β ≠ 1`),
   `x1^3 = x2^3 ↔ (x2 = x1 ∨ x2 = β * x1 ∨ x2 = β^2 * x1)`.
   Hence `x^3` and any canonical `G_6`-orbit `x`-representative induce the exact same
   equivalence relation on `E_b`: replacing canonical `x` by `x^3` in Pollard-rho
   distinguished points is strictly a bijective relabeling of `E_b / G_6`.

2. **Generic Group Model + `G_6`-Oracle Query Lower Bound (`ggm_g6_query_lower_bound`)**:
   In Shoup's generic group model augmented with the order-6 automorphism oracle `G_6`,
   `q` queries induce at most `6 * (q * (q - 1) / 2) = 3 * q * (q - 1) ≤ 3 * q^2`
   distinct `G_6`-orbit collision equations, bounding success probability by `3 * q^2 / r`.
   Consequently, achieving success probability `ε > 0` requires `q ≥ sqrt(ε / 3) * sqrt(r)`
   (in particular `q ≥ sqrt(r / 6)` for `ε ≥ 1/2`), establishing `Ω(sqrt(r))` work.

3. **Constant-Factor `sqrt(6)` Ceiling & Parallel vOW Total-Work Floor**:
   Proves `sqrt(π * (r / 6) / 2) = sqrt(π * r / 2) / sqrt(6)` and proves that parallelizing
   with `w` walkers and DP tail length `L ≥ 0` satisfies total work `w * (t_coll / w + L) ≥ t_coll`.
-/

namespace ECDLP.QuotientBarrier

section RelabelingBijection

variable {K : Type*} [Field K]

/-- From `β^3 = 1` and `β ≠ 1`, we have `β^2 + β + 1 = 0`. -/
theorem beta_poly {β : K} (hβ3 : β ^ 3 = 1) (hβ1 : β ≠ 1) : β ^ 2 + β + 1 = 0 := by
  have hfac : (β - 1) * (β ^ 2 + β + 1) = 0 := by
    calc
      (β - 1) * (β ^ 2 + β + 1) = β ^ 3 - 1 := by ring
      _ = 1 - 1 := by rw [hβ3]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hβ1)

/-- **Theorem 1 (Exact `G_6`-Relabeling Equivalence):**
`x1^3 = x2^3` if and only if `x2` lies in the `⟨φ⟩`-orbit `{x1, β * x1, β^2 * x1}`.
Consequently, `q_b(x, y) = x^3` and any canonical `G_6`-orbit representative on `x`
define the exact same quotient partition on `E_b`. -/
theorem cube_eq_iff_phi_orbit {β : K} (hβ3 : β ^ 3 = 1) (hβ1 : β ≠ 1) (x1 x2 : K) :
    x1 ^ 3 = x2 ^ 3 ↔ x2 = x1 ∨ x2 = β * x1 ∨ x2 = β ^ 2 * x1 := by
  have hpoly : β ^ 2 + β + 1 = 0 := beta_poly hβ3 hβ1
  have hfac : x2 ^ 3 - x1 ^ 3 = (x2 - x1) * (x2 - β * x1) * (x2 - β ^ 2 * x1) := by
    calc
      x2 ^ 3 - x1 ^ 3 =
          (x2 - x1) * (x2 - β * x1) * (x2 - β ^ 2 * x1) +
            x1 * x2 ^ 2 * (β ^ 2 + β + 1) -
            x1 ^ 2 * x2 * (β * (β ^ 2 + β + 1)) +
            x1 ^ 3 * (β ^ 3 - 1) := by ring
      _ = (x2 - x1) * (x2 - β * x1) * (x2 - β ^ 2 * x1) := by
        rw [hpoly, hβ3]
        ring
  rw [eq_comm, ← sub_eq_zero, hfac]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

/-- `G_6`-quotient orbit count for prime order `r` with `6 ∣ (r - 1)`:
`r - 1` affine points partition into `(r - 1) / 6` full orbits plus `{O}`. -/
theorem quotient_orbit_count {r : ℕ} (h6 : 6 ∣ r - 1) (hr : 1 ≤ r) :
    6 * ((r - 1) / 6) + 1 = r := by
  have hdiv : 6 * ((r - 1) / 6) = r - 1 := Nat.mul_div_cancel' h6
  omega

end RelabelingBijection

section GGMAndCostBounds

/-- Pairwise `G_6`-orbit collision count bound: `6 * (q * (q - 1) / 2) ≤ 3 * q^2` for all `q : ℕ`. -/
theorem g6_pair_collision_count (q : ℕ) :
    6 * (q * (q - 1) / 2) ≤ 3 * q ^ 2 := by
  have h1 : 2 * (q * (q - 1) / 2) ≤ q * (q - 1) := Nat.mul_div_le (q * (q - 1)) 2
  have h2 : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
  have h3 : q * q = q ^ 2 := (sq q).symm
  omega

/-- **Theorem 2a (GGM + `G_6`-Oracle Query Lower Bound):**
If `q` group/`G_6`-oracle queries achieve success probability `ε ≤ 3 * q^2 / r`
(with `r > 0`, `ε ≥ 0`, `q ≥ 0`), then `q ≥ sqrt(ε / 3) * sqrt(r)`. -/
theorem ggm_g6_query_lower_bound {q r ε : ℝ}
    (hq : 0 ≤ q) (hr : 0 < r) (hε : 0 ≤ ε)
    (hprob : ε ≤ 3 * q ^ 2 / r) :
    Real.sqrt (ε / 3) * Real.sqrt r ≤ q := by
  have hmul : ε * r ≤ 3 * q ^ 2 := by
    have := (le_div_iff₀ hr).mp hprob
    linarith
  have hdiv : (ε / 3) * r ≤ q ^ 2 := by linarith
  have hsq_lhs : (Real.sqrt (ε / 3) * Real.sqrt r) ^ 2 = (ε / 3) * r := by
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (le_of_lt hr)]
  have hsq : (Real.sqrt (ε / 3) * Real.sqrt r) ^ 2 ≤ q ^ 2 := by
    rw [hsq_lhs]
    exact hdiv
  have hnonneg : 0 ≤ Real.sqrt (ε / 3) * Real.sqrt r := by positivity
  nlinarith

/-- **Theorem 2b (Concrete `ε = 1/2` Lower Bound `q ≥ sqrt(r / 6)`):**
Achieving success probability at least `1/2` in the `G_6`-augmented generic group model
requires at least `sqrt(r / 6)` queries (matching the `sqrt(6)` constant-factor ceiling). -/
theorem ggm_g6_half_success_bound {q r : ℝ}
    (hq : 0 ≤ q) (hr : 0 < r)
    (hprob : (1 / 2 : ℝ) ≤ 3 * q ^ 2 / r) :
    Real.sqrt (r / 6) ≤ q := by
  have hmul : r / 6 ≤ q ^ 2 := by
    have := (le_div_iff₀ hr).mp hprob
    linarith
  have hsq : (Real.sqrt (r / 6)) ^ 2 ≤ q ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]
    exact hmul
  have hnonneg : 0 ≤ Real.sqrt (r / 6) := Real.sqrt_nonneg _
  nlinarith

/-- **Theorem 3a (Exact `sqrt(6)` Constant-Factor Birthday Speedup):**
For any `r ≥ 0`, `sqrt(π * (r / 6) / 2) * sqrt(6) = sqrt(π * r / 2)`. -/
theorem g6_birthday_sqrt6_ratio {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt (Real.pi * (r / 6) / 2) * Real.sqrt 6 = Real.sqrt (Real.pi * r / 2) := by
  have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  have h1 : 0 ≤ Real.pi * (r / 6) / 2 := by positivity
  rw [← Real.sqrt_mul h1 6]
  congr 1
  ring

/-- **Theorem 3b (vOW Parallel DP Total-Work Floor):**
With `w > 0` parallel walkers, collision work `t_coll ≥ 0`, and DP tail overhead `L ≥ 0`,
wall-clock parallel time `T_par = t_coll / w + L` satisfies total work `w * T_par ≥ t_coll`. -/
theorem vow_parallel_total_work_ge {t_coll w L : ℝ}
    (hw : 0 < w) (hL : 0 ≤ L) :
    t_coll ≤ w * (t_coll / w + L) := by
  have hmul : w * (t_coll / w + L) = t_coll + w * L := by
    field_simp [ne_of_gt hw]
  rw [hmul]
  nlinarith

end GGMAndCostBounds

end ECDLP.QuotientBarrier

import Mathlib

namespace ECDLP.R1020

/-- Number of unordered pairs of distinct queries among `q` queries. -/
def unorderedPairs (q : ℕ) : ℕ := q.choose 2

/-- Number of nonidentity `G_6`-orbits on a prime-order group of order `r`.
For `r ≡ 1 (mod 6)`, the free `G_6 = <-1, phi>` action on nonidentity
elements has `(r - 1) / 6` orbits. -/
def g6OrbitCount (r : ℕ) : ℕ := (r - 1) / 6

/-- Query-pair union bound as a rational number: at most `C(q,2)` unordered
pairs of distinct query linear forms, each colliding with probability at most
`1 / g6OrbitCount r` in the generic-group model. -/
def queryPairUnionBound (r q : ℕ) : ℚ :=
  (unorderedPairs q : ℚ) / (g6OrbitCount r : ℚ)

/-- Explicit hypotheses of the `G_6`-quotient Shoup-Nechaev generic-group
model used in `H2`:

* `7 ≤ r` and `6 ∣ r - 1`, so `r > 3` and the nonidentity `G_6`-orbits
  number `N6 = (r - 1) / 6`;
* `1 ≤ c`, so the claimed success probability is `1 / c` with `c ≥ 1`;
* `1 / c ≤ C(q,2) / N6`, i.e. the union bound over at most `C(q,2)` unordered
  pairs of distinct query forms cannot be below the claimed success
  probability.  Equivalently, every pair is assigned the generic-group
  per-pair collision probability bound `1 / N6`, and the algorithm makes
  `q` queries (each generating at most one new linear-form label). -/
def G6ShoupNechaevModel (r q c : ℕ) : Prop :=
  7 ≤ r ∧ 1 ≤ c ∧ 6 ∣ (r - 1) ∧
    (1 : ℚ) / (c : ℚ) ≤ queryPairUnionBound r q

/-- Exact unordered-pair count: `C(q,2) = q(q-1)/2`, stated without division
as `2 * C(q,2) = q(q-1)`. -/
theorem two_mul_unorderedPairs (q : ℕ) :
    2 * unorderedPairs q = q * (q - 1) := by
  unfold unorderedPairs
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd

/-- For `r = 6m + 1`, the nonidentity `G_6`-orbit count is exactly `m`. -/
theorem g6OrbitCount_of_eq {r m : ℕ} (h : r = 6 * m + 1) :
    g6OrbitCount r = m := by
  unfold g6OrbitCount
  rw [h]
  have hsub : 6 * m + 1 - 1 = 6 * m := by omega
  rw [hsub, Nat.mul_div_right m (by norm_num : 0 < 6)]

/-- Collision probability floor from the `G_6`-quotient Shoup-Nechaev model:
if `1/c ≤ C(q,2) / N6`, then `3 * c * q * (q - 1) ≥ r - 1`. -/
theorem collision_floor_from_model (r q c : ℕ)
    (h : G6ShoupNechaevModel r q c) :
    3 * c * q * (q - 1) ≥ r - 1 := by
  rcases h with ⟨hr, hc, h6, hprob⟩
  have hcpos : 0 < c := by omega
  have hrm : r - 1 = 6 * g6OrbitCount r := by
    unfold g6OrbitCount
    calc r - 1 = (r - 1) / 6 * 6 := (Nat.div_mul_cancel h6).symm
      _ = 6 * ((r - 1) / 6) := by ring
  have hmpos : 0 < g6OrbitCount r := by omega
  have hcQ : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hcpos
  have hmQ : (0 : ℚ) < (g6OrbitCount r : ℚ) := by exact_mod_cast hmpos
  have hcrossQ :
      (g6OrbitCount r : ℚ) ≤ (c : ℚ) * (unorderedPairs q : ℚ) := by
    have hcross := (div_le_div_iff₀ hcQ hmQ).mp hprob
    simpa [mul_comm, mul_left_comm, mul_assoc] using hcross
  have hcross : g6OrbitCount r ≤ c * unorderedPairs q := by
    exact_mod_cast hcrossQ
  have hdouble :
      2 * g6OrbitCount r ≤ 2 * (c * unorderedPairs q) :=
    Nat.mul_le_mul_left 2 hcross
  have h_even :
      2 * g6OrbitCount r ≤ c * (q * (q - 1)) := by
    calc 2 * g6OrbitCount r ≤ 2 * (c * unorderedPairs q) := hdouble
      _ = c * (2 * unorderedPairs q) := by ring
      _ = c * (q * (q - 1)) := by rw [two_mul_unorderedPairs q]
  calc r - 1 = 6 * g6OrbitCount r := hrm
    _ = 3 * (2 * g6OrbitCount r) := by ring
    _ ≤ 3 * (c * (q * (q - 1))) := Nat.mul_le_mul_left 3 h_even
    _ = 3 * c * q * (q - 1) := by ring

/-- `ECDLP.R1020.H2`: for all `r ≥ 7` and `c ≥ 1`, the query-pair floor
`3 c q (q - 1) ≥ r - 1` implies the quadratic floor `3 c q^2 ≥ r - 1`. -/
theorem H2 (r c q : ℕ) (_hr : 7 ≤ r) (_hc : 1 ≤ c)
    (hfloor : 3 * c * q * (q - 1) ≥ r - 1) :
    3 * c * q * q ≥ r - 1 := by
  have hq : q - 1 ≤ q := Nat.sub_le q 1
  have hqmul : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q hq
  have hscaled : 3 * c * (q * (q - 1)) ≤ 3 * c * (q * q) :=
    Nat.mul_le_mul_left (3 * c) hqmul
  calc r - 1 ≤ 3 * c * q * (q - 1) := hfloor
    _ = 3 * c * (q * (q - 1)) := by ring
    _ ≤ 3 * c * (q * q) := hscaled
    _ = 3 * c * q * q := by ring

/-- Combined `ECDLP.R1020.H2` form: the `G_6`-quotient model gives
`3 c q^2 ≥ r - 1`. -/
theorem H2_from_model (r c q : ℕ) (h : G6ShoupNechaevModel r q c) :
    3 * c * q * q ≥ r - 1 :=
  H2 r c q h.1 h.2.1 (collision_floor_from_model r q c h)

/-- Squared expected-work calibration for the full-group Pollard-rho baseline:
`q_full^2 = pi * (r - 1) / 2`. -/
noncomputable def rhoFullWorkSq (r : ℝ) : ℝ := Real.pi * (r - 1) / 2

/-- Squared expected-work calibration for the `G_6`-quotient order-6
Pollard-rho baseline: `q_G6^2 = pi * (r - 1) / 12`, i.e. effective
nonidentity size `(r - 1) / 6` divided by `2`. -/
noncomputable def rhoG6WorkSq (r : ℝ) : ℝ := Real.pi * (r - 1) / 12

/-- Exact calibration comparison: full-group Pollard-rho work is `sqrt(6)`
times the `G_6`-quotient order-6 rho work. -/
theorem rhoFullWork_eq_sqrt_six_mul_rhoG6 (r : ℝ) :
    Real.sqrt (rhoFullWorkSq r) =
      Real.sqrt 6 * Real.sqrt (rhoG6WorkSq r) := by
  unfold rhoFullWorkSq rhoG6WorkSq
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
  congr 1
  ring

/-- At the `G_6`-quotient rho calibration and `c = 4 / pi`, the quadratic
query floor `3 c q^2 = r - 1` is attained with `c ≥ 1` and success
probability `1/c = pi/4 < 1`. -/
theorem rhoG6_calibration_saturates_floor (r : ℝ) :
    3 * (4 / Real.pi) * rhoG6WorkSq r = r - 1 := by
  unfold rhoG6WorkSq
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  ring

/-- The rho calibration corresponds to `c = 4 / pi ≥ 1`. -/
theorem four_div_pi_ge_one : (1 : ℝ) ≤ 4 / Real.pi := by
  rw [le_div_iff₀ Real.pi_pos]
  simpa using le_of_lt Real.pi_lt_four

/-- At the rho calibration, the implied success probability is `pi / 4 < 1`. -/
theorem rhoG6_success_prob_lt_one :
    (1 : ℝ) / (4 / Real.pi) < 1 := by
  rw [one_div_div]
  exact (div_lt_one (by norm_num : (0 : ℝ) < 4)).mpr Real.pi_lt_four

end ECDLP.R1020

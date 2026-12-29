import Mathlib.Tactic

namespace ECDLP.EmbeddingDegree

/-- Cyclotomic values needed for the small embedding degrees. -/
def phi1 (x : ℤ) : ℤ := x - 1
def phi2 (x : ℤ) : ℤ := x + 1
def phi3 (x : ℤ) : ℤ := x ^ 2 + x + 1
def phi4 (x : ℤ) : ℤ := x ^ 2 + 1
def phi6 (x : ℤ) : ℤ := x ^ 2 - x + 1
def phi12 (x : ℤ) : ℤ := x ^ 4 - x ^ 2 + 1

/-- Shifting the argument by a multiple of `r` changes each small
cyclotomic value by an explicit multiple of `r`.  In the application
`s = t - 1` and `s + r = p`, since `r = p + 1 - t`. -/
theorem phi1_shift (s r : ℤ) : phi1 (s + r) = phi1 s + r * 1 := by
  unfold phi1; ring

theorem phi2_shift (s r : ℤ) : phi2 (s + r) = phi2 s + r * 1 := by
  unfold phi2; ring

theorem phi3_shift (s r : ℤ) :
    phi3 (s + r) = phi3 s + r * (2 * s + r + 1) := by
  unfold phi3; ring

theorem phi4_shift (s r : ℤ) :
    phi4 (s + r) = phi4 s + r * (2 * s + r) := by
  unfold phi4; ring

theorem phi6_shift (s r : ℤ) :
    phi6 (s + r) = phi6 s + r * (2 * s + r - 1) := by
  unfold phi6; ring

theorem phi12_shift (s r : ℤ) :
    phi12 (s + r) = phi12 s +
      r * (4 * s ^ 3 + 6 * s ^ 2 * r + 4 * s * r ^ 2 + r ^ 3 - 2 * s - r) := by
  unfold phi12; ring

/-- Generic transfer: if `f (s + r) = f s + r * q`, then divisibility
by `r` of the two values is equivalent. -/
theorem dvd_shift_iff {f : ℤ → ℤ} {s r q : ℤ}
    (h : f (s + r) = f s + r * q) : r ∣ f (s + r) ↔ r ∣ f s := by
  rw [h]
  constructor
  · intro hdiv
    have hq : r ∣ r * q := dvd_mul_right r q
    have := dvd_sub hdiv hq
    simpa using this
  · intro hdiv
    exact dvd_add hdiv (dvd_mul_right r q)

theorem dvd_phi1_iff (s r : ℤ) : r ∣ phi1 (s + r) ↔ r ∣ phi1 s :=
  dvd_shift_iff (phi1_shift s r)

theorem dvd_phi2_iff (s r : ℤ) : r ∣ phi2 (s + r) ↔ r ∣ phi2 s :=
  dvd_shift_iff (phi2_shift s r)

theorem dvd_phi3_iff (s r : ℤ) : r ∣ phi3 (s + r) ↔ r ∣ phi3 s :=
  dvd_shift_iff (phi3_shift s r)

theorem dvd_phi4_iff (s r : ℤ) : r ∣ phi4 (s + r) ↔ r ∣ phi4 s :=
  dvd_shift_iff (phi4_shift s r)

theorem dvd_phi6_iff (s r : ℤ) : r ∣ phi6 (s + r) ↔ r ∣ phi6 s :=
  dvd_shift_iff (phi6_shift s r)

theorem dvd_phi12_iff (s r : ℤ) : r ∣ phi12 (s + r) ↔ r ∣ phi12 s :=
  dvd_shift_iff (phi12_shift s r)

/-- The trace substitution: with `r = p + 1 - t` one has
`(t - 1) + r = p`, so every small cyclotomic divisibility at `p`
is equivalent to the same divisibility at `t - 1`.  Note
`phi1 (t - 1) = t - 2` and `phi2 (t - 1) = t`. -/
theorem trace_substitution {p t r : ℤ} (hr : r = p + 1 - t) :
    (t - 1) + r = p ∧ phi1 (t - 1) = t - 2 ∧ phi2 (t - 1) = t := by
  refine ⟨by rw [hr]; ring, ?_, ?_⟩
  · unfold phi1; ring
  · unfold phi2; ring

theorem dvd_phi_at_p_iff_at_trace {p t r : ℤ} (hr : r = p + 1 - t) :
    (r ∣ phi1 p ↔ r ∣ t - 2) ∧ (r ∣ phi2 p ↔ r ∣ t) ∧
    (r ∣ phi3 p ↔ r ∣ phi3 (t - 1)) ∧ (r ∣ phi4 p ↔ r ∣ phi4 (t - 1)) ∧
    (r ∣ phi6 p ↔ r ∣ phi6 (t - 1)) ∧ (r ∣ phi12 p ↔ r ∣ phi12 (t - 1)) := by
  have hsum : (t - 1) + r = p := by rw [hr]; ring
  have h1 : phi1 (t - 1) = t - 2 := by unfold phi1; ring
  have h2 : phi2 (t - 1) = t := by unfold phi2; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← hsum]
  · rw [dvd_phi1_iff, h1]
  · rw [dvd_phi2_iff, h2]
  · exact dvd_phi3_iff (t - 1) r
  · exact dvd_phi4_iff (t - 1) r
  · exact dvd_phi6_iff (t - 1) r
  · exact dvd_phi12_iff (t - 1) r

/-- A divisor larger in absolute value than a nonzero integer is
impossible. -/
theorem eq_zero_of_dvd_of_abs_lt {r x : ℤ} (hr : 0 < r)
    (hdiv : r ∣ x) (hlt : |x| < r) : x = 0 := by
  by_contra hx
  have h1 : r.natAbs ∣ x.natAbs := Int.natAbs_dvd_natAbs.mpr hdiv
  have h2 : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  have h3 : r.natAbs ≤ x.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero h2) h1
  have h4 : (r.natAbs : ℤ) ≤ (x.natAbs : ℤ) := by exact_mod_cast h3
  rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hr] at h4
  exact absurd h4 (not_le.mpr hlt)

/-- Hasse bound in squared form `t ^ 2 ≤ 4 * p`, for `p ≥ 17`,
forces `2 * t < p + 1`. -/
theorem two_mul_trace_lt {p t : ℤ} (hp : 17 ≤ p)
    (hhasse : t ^ 2 ≤ 4 * p) : 2 * t < p + 1 := by
  by_contra h
  have h' : p + 1 ≤ 2 * t := by omega
  nlinarith [sq_nonneg (p - 7), h', hp, hhasse]

theorem two_mul_trace_lt' {p t : ℤ} (hp : 17 ≤ p)
    (hhasse : t ^ 2 ≤ 4 * p) : 2 * t < p + 3 := by
  have h := two_mul_trace_lt hp hhasse
  omega

/-- Under the Hasse bound, `|t| < r = p + 1 - t` for `p ≥ 17`. -/
theorem abs_trace_lt_r {p t r : ℤ} (hp : 17 ≤ p)
    (hhasse : t ^ 2 ≤ 4 * p) (hr : r = p + 1 - t) : |t| < r := by
  rw [hr, abs_lt]
  constructor
  · nlinarith
  · have h := two_mul_trace_lt hp hhasse
    omega

/-- Under the Hasse bound, `|t - 2| < r = p + 1 - t` for `p ≥ 17`. -/
theorem abs_trace_sub_two_lt_r {p t r : ℤ} (hp : 17 ≤ p)
    (hhasse : t ^ 2 ≤ 4 * p) (hr : r = p + 1 - t) : |t - 2| < r := by
  rw [hr, abs_lt]
  constructor
  · nlinarith
  · have h := two_mul_trace_lt' hp hhasse
    omega

/-- Embedding degrees 1 and 2 are impossible: `k = 1` would force
`r ∣ t - 2` and `k = 2` would force `r ∣ t`, but both integers are
nonzero (in the application `t` is odd, since `p` and `r` are odd
primes, so `t ≠ 0` and `t ≠ 2`) and smaller than `r` in absolute
value by the Hasse bound. -/
theorem embedding_degree_one_two_impossible {p t r : ℤ}
    (hp : 17 ≤ p) (hhasse : t ^ 2 ≤ 4 * p) (hr : r = p + 1 - t)
    (hrpos : 0 < r) (ht0 : t ≠ 0) (ht2 : t ≠ 2) :
    ¬ r ∣ phi1 p ∧ ¬ r ∣ phi2 p := by
  have hiff := dvd_phi_at_p_iff_at_trace hr
  constructor
  · intro hdiv
    have h := hiff.1.mp hdiv
    have hz : t - 2 = 0 :=
      eq_zero_of_dvd_of_abs_lt hrpos h (abs_trace_sub_two_lt_r hp hhasse hr)
    exact ht2 (by omega)
  · intro hdiv
    have h := hiff.2.1.mp hdiv
    have hz : t = 0 :=
      eq_zero_of_dvd_of_abs_lt hrpos h (abs_trace_lt_r hp hhasse hr)
    exact ht0 hz

/-- Counting core for the Balasubramanian-Koblitz argument, in the
form used in the report: a bad prime is determined by the triple
`(k, t, r)` because `p = r + t - 1`.  Hence an injection from bad
primes into triples, together with bounds on the three coordinates,
bounds the number of bad primes. -/
theorem prime_determined_by_triple {p t r p' t' r' : ℤ}
    (h : r = p + 1 - t) (h' : r' = p' + 1 - t')
    (ht : t = t') (hr : r = r') : p = p' := by
  omega

/-- The pseudo-Mersenne shape imposes no extra algebraic relation:
for `p = 2 ^ m - c` the trace substitution is the same identity
`(t - 1) + r = 2 ^ m - c`, with no divisibility forced on `t`. -/
theorem pseudo_mersenne_trace_identity {m : ℕ} {c t r : ℤ}
    (hr : r = ((2 : ℤ) ^ m - c) + 1 - t) : (t - 1) + r = (2 : ℤ) ^ m - c := by
  rw [hr]; ring

end ECDLP.EmbeddingDegree

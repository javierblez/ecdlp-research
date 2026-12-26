import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# T-9478: Exact BSGS Quotient–Remainder Collision Completeness and `2⌈√r⌉` Bound

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.BSGSCompleteness`:
1. `bsgs_decomp`: for all `r m n : ℕ` with `r ≤ m ^ 2` and `n < r`, there exist `q j : ℕ`
   with `q < m`, `j < m`, and `n = q * m + j`.
2. `bsgs_unique`: uniqueness of `(q, j)` with `j < m` and `n = q * m + j`.
3. `bsgs_decomp_unique`: combined existence and uniqueness (`∃!`) on `[0, m) × [0, m)`.
4. `bsgs_group_collision`: for arbitrary `[AddCommGroup G]`, `P : G`, and `n = q * m + j`,
   `n • P - (q * m) • P = j • P` (and `Q = n • P → Q - (q * m) • P = j • P`).
5. Exact integer ceiling square root `ceilSqrt r`:
   - `ceilSqrt_sq_ge`: `r ≤ (ceilSqrt r) ^ 2`.
   - `ceilSqrt_minimal`: for `0 < r`, `(ceilSqrt r - 1) ^ 2 < r`.
   - `ceilSqrt_eq_natCeil_sqrt`: `ceilSqrt r = ⌈Real.sqrt (r : ℝ)⌉₊`.
   - `bsgs_completeness_and_2ceilSqrt_bound`: full algorithmic completeness for `m = ceilSqrt r`
     with baby steps `m`, giant steps `q + 1 ≤ m`, and total group steps `m + (q + 1) ≤ 2 * ceilSqrt r`.
6. `bsgs_collision_soundness` & `bsgs_exact_recovery`: from a collision `Q - (q * m) • P = j • P`
   with `Q = n • P` and `addOrderOf P = r`, proves `(q * m + j) % r = n % r`, hence exact
   recovery `q * m + j = n` whenever `q * m + j < r` and `n < r`.
7. `bsgs_amgm_lower_bound`: any baby-step / giant-step dimensions `(M, G)` covering `[0, r)`
   (`r ≤ M * G`) satisfy `4 * r ≤ (M + G) ^ 2` (so `2 * ceilSqrt r` is optimal up to `+1`).
-/

namespace ECDLP.BSGSCompleteness

/-! ## Section 1: Core Quotient–Remainder Completeness, Uniqueness & Group Collision -/

/-- Exact BSGS quotient–remainder decomposition:
for all `r, m, n : ℕ` with `r ≤ m ^ 2` and `n < r`, there exist `q, j : ℕ` such that
`q < m`, `j < m`, and `n = q * m + j`. -/
theorem bsgs_decomp {r m n : ℕ} (hrm : r ≤ m ^ 2) (hn : n < r) :
    ∃ q j : ℕ, q < m ∧ j < m ∧ n = q * m + j := by
  have hnm2 : n < m * m := by
    have : m ^ 2 = m * m := sq m
    omega
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    omega
  refine ⟨n / m, n % m, ?_, Nat.mod_lt n hm, ?_⟩
  · exact Nat.div_lt_of_lt_mul hnm2
  · have hdiv := Nat.div_add_mod n m
    linarith [mul_comm m (n / m)]

/-- Uniqueness of the BSGS quotient–remainder pair `(q, j)` with `j < m` and `n = q * m + j`. -/
theorem bsgs_unique {m n q1 j1 q2 j2 : ℕ}
    (hj1 : j1 < m) (hj2 : j2 < m)
    (h1 : n = q1 * m + j1) (h2 : n = q2 * m + j2) :
    q1 = q2 ∧ j1 = j2 := by
  have hm : 0 < m := by omega
  have heq : q1 * m + j1 = q2 * m + j2 := by omega
  have hq1 : (q1 * m + j1) / m = q1 := by
    rw [mul_comm q1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt hj1, add_zero]
  have hq2 : (q2 * m + j2) / m = q2 := by
    rw [mul_comm q2 m, Nat.mul_add_div hm, Nat.div_eq_of_lt hj2, add_zero]
  have hq : q1 = q2 := by
    rw [← hq1, heq, hq2]
  have hj : j1 = j2 := by
    subst hq
    omega
  exact ⟨hq, hj⟩

/-- Combined existence and uniqueness of the BSGS quotient–remainder pair on `[0, m) × [0, m)`. -/
theorem bsgs_decomp_unique {r m n : ℕ} (hrm : r ≤ m ^ 2) (hn : n < r) :
    ∃! p : ℕ × ℕ, p.1 < m ∧ p.2 < m ∧ n = p.1 * m + p.2 := by
  rcases bsgs_decomp hrm hn with ⟨q, j, hq, hj, hnj⟩
  refine ⟨(q, j), ⟨hq, hj, hnj⟩, ?_⟩
  rintro ⟨q', j'⟩ ⟨_, hj', hnj'⟩
  rcases bsgs_unique hj' hj hnj' hnj with ⟨rfl, rfl⟩
  rfl

/-- Exact BSGS group collision identity for an arbitrary `AddCommGroup G`:
whenever `n = q * m + j`, we have `n • P - (q * m) • P = j • P`. -/
theorem bsgs_group_collision {G : Type*} [AddCommGroup G] (P : G) {n q m j : ℕ}
    (h : n = q * m + j) :
    n • P - (q * m) • P = j • P := by
  rw [h, add_nsmul, add_sub_cancel_left]

/-- Target-point formulation of `bsgs_group_collision`:
given `Q = n • P` and `n = q * m + j`, the giant-step shift `Q - q • (m • P)` equals
the baby-step point `j • P`. -/
theorem bsgs_target_collision {G : Type*} [AddCommGroup G] {P Q : G} {n q m j : ℕ}
    (hQ : Q = n • P) (h : n = q * m + j) :
    Q - (q * m) • P = j • P ∧ Q - q • (m • P) = j • P := by
  have h1 : Q - (q * m) • P = j • P := by
    rw [hQ]
    exact bsgs_group_collision P h
  refine ⟨h1, ?_⟩
  rw [← mul_nsmul']
  exact h1

/-! ## Section 2: Exact `⌈√r⌉` Ceiling Square Root and `2⌈√r⌉` Step Bound -/

/-- Exact integer ceiling square root `⌈√r⌉` defined purely in `ℕ`. -/
def ceilSqrt (r : ℕ) : ℕ :=
  if (Nat.sqrt r) ^ 2 = r then Nat.sqrt r else Nat.sqrt r + 1

/-- `r ≤ (ceilSqrt r) ^ 2` for all `r : ℕ`. -/
theorem ceilSqrt_sq_ge (r : ℕ) : r ≤ (ceilSqrt r) ^ 2 := by
  unfold ceilSqrt
  split_ifs with h
  · exact le_of_eq h.symm
  · have hlt : r < (Nat.sqrt r + 1) * (Nat.sqrt r + 1) := Nat.lt_succ_sqrt r
    rw [sq]
    omega

/-- Strict minimality of `ceilSqrt r`: for `0 < r`, `(ceilSqrt r - 1) ^ 2 < r`. -/
theorem ceilSqrt_minimal {r : ℕ} (hr : 0 < r) : (ceilSqrt r - 1) ^ 2 < r := by
  unfold ceilSqrt
  split_ifs with h
  · have hs_pos : 0 < Nat.sqrt r := Nat.sqrt_pos.mpr hr
    have hlt : Nat.sqrt r - 1 < Nat.sqrt r := by omega
    have hsq : (Nat.sqrt r - 1) ^ 2 < (Nat.sqrt r) ^ 2 := by nlinarith
    omega
  · have hle : (Nat.sqrt r) ^ 2 ≤ r := by
      rw [sq]
      exact Nat.sqrt_le r
    have hne : (Nat.sqrt r) ^ 2 ≠ r := h
    have hsub : Nat.sqrt r + 1 - 1 = Nat.sqrt r := by omega
    rw [hsub]
    omega

/-- Equivalence between `ceilSqrt r` and the real ceiling `⌈Real.sqrt (r : ℝ)⌉₊`. -/
theorem ceilSqrt_eq_natCeil_sqrt (r : ℕ) : ceilSqrt r = ⌈Real.sqrt (r : ℝ)⌉₊ := by
  symm
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [ceilSqrt]
  · rw [Nat.ceil_eq_iff (by
      have hsq : 0 < (ceilSqrt r) ^ 2 := lt_of_lt_of_le hr (ceilSqrt_sq_ge r)
      by_contra h0
      have hc0 : ceilSqrt r = 0 := by omega
      rw [hc0] at hsq
      omega)]
    constructor
    · have hmin : ((ceilSqrt r - 1 : ℕ) : ℝ) ^ 2 < (r : ℝ) := by
        exact_mod_cast ceilSqrt_minimal hr
      have hrt : Real.sqrt (((ceilSqrt r - 1 : ℕ) : ℝ) ^ 2) < Real.sqrt (r : ℝ) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) hmin
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at hrt
    · have hge : (r : ℝ) ≤ (ceilSqrt r : ℝ) ^ 2 := by
        exact_mod_cast ceilSqrt_sq_ge r
      have hrt : Real.sqrt (r : ℝ) ≤ Real.sqrt ((ceilSqrt r : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt hge
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at hrt

/-- Full BSGS completeness and `2⌈√r⌉` worst-case operation bound in any `AddCommGroup G`:
setting `m = ceilSqrt r = ⌈√r⌉`, for every `n < r` and `Q = n • P`, there exists a unique
collision pair `(q, j) ∈ [0, m) × [0, m)` with `Q - (q * m) • P = j • P`, requiring
`m` baby-step table entries and `q + 1 ≤ m` giant-step probes, for at most
`m + (q + 1) ≤ 2 * ceilSqrt r` total group operations. -/
theorem bsgs_completeness_and_2ceilSqrt_bound {G : Type*} [AddCommGroup G]
    (P Q : G) {r n : ℕ} (hn : n < r) (hQ : Q = n • P) :
    let m := ceilSqrt r
    ∃ q j : ℕ,
      q < m ∧ j < m ∧
      n = q * m + j ∧
      Q - (q * m) • P = j • P ∧
      m + (q + 1) ≤ 2 * ceilSqrt r := by
  intro m
  have hrm : r ≤ m ^ 2 := ceilSqrt_sq_ge r
  rcases bsgs_decomp hrm hn with ⟨q, j, hq, hj, hnj⟩
  refine ⟨q, j, hq, hj, hnj, ?_, ?_⟩
  · exact (bsgs_target_collision hQ hnj).1
  · omega

/-! ## Section 3: Collision Soundness, Exact Recovery, and Sharp AM–GM Lower Bound -/

/-- Collision soundness: if `P : G` has exact additive order `addOrderOf P = r`, `Q = n • P`,
and `Q - (q * m) • P = j • P`, then `(q * m + j) % r = n % r`. -/
theorem bsgs_collision_soundness {G : Type*} [AddCommGroup G]
    {P Q : G} {r n q m j : ℕ}
    (hord : addOrderOf P = r)
    (hQ : Q = n • P)
    (hcoll : Q - (q * m) • P = j • P) :
    (q * m + j) % r = n % r := by
  have heq : (q * m + j) • P = n • P := by
    rw [add_nsmul, ← hcoll, hQ]
    abel
  have hmod := nsmul_eq_nsmul_iff_modEq.mp heq
  simpa [Nat.ModEq, hord] using hmod

/-- Exact canonical recovery: under the same hypotheses, if `q * m + j < r` and `n < r`,
then `q * m + j = n`. -/
theorem bsgs_exact_recovery {G : Type*} [AddCommGroup G]
    {P Q : G} {r n q m j : ℕ}
    (hord : addOrderOf P = r)
    (hQ : Q = n • P)
    (hcoll : Q - (q * m) • P = j • P)
    (hbound : q * m + j < r)
    (hn : n < r) :
    q * m + j = n := by
  have hmod := bsgs_collision_soundness hord hQ hcoll
  rwa [Nat.mod_eq_of_lt hbound, Nat.mod_eq_of_lt hn] at hmod

/-- Sharp AM–GM optimality lower bound in `ℕ`: any baby-step size `M` and giant-step count `G`
covering `[0, r)` (`r ≤ M * G`) satisfy `4 * r ≤ (M + G) ^ 2` (so `M + G ≥ 2 * √r`). -/
theorem bsgs_amgm_lower_bound {r M G : ℕ} (hcov : r ≤ M * G) :
    4 * r ≤ (M + G) ^ 2 := by
  zify
  have hcovZ : (r : ℤ) ≤ (M : ℤ) * (G : ℤ) := by exact_mod_cast hcov
  nlinarith [sq_nonneg ((M : ℤ) - (G : ℤ))]

end ECDLP.BSGSCompleteness

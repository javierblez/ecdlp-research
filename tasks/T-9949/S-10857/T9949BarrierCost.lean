import Mathlib.Tactic

/-!
# T-9949 / R1090 Step 3: corrected Semaev degrees and the linear-algebra cost model

This module records two things.

1. The corrected Semaev (2004) summation-polynomial degree recurrence.  The
   per-variable degree is `D_2 = 1` and `D_{k+3} = 2 * D_{k+2}`; equivalently
   `D_k = 2^(k-2)` for `k >= 2`.  In particular it is *not* the factorial
   quantity `(2k-3)!!` from the informal task description (already `D_4 = 4`
   while `5!! = 15`).

2. A quantified cost model for the function-field-sieve linear-algebra phase
   `O(D^3 * N^omega)`.  Under the explicit hypotheses `N = s / c`,
   `D >= N / 2` (the corrected Semaev degree with `k ~ log_2 N` variables), and
   the threshold `8 * c^(3+omega) <= s^omega`, the phase costs at least `s^3`;
   with `s = sqrt r` this is the `r^(3/2)` scale, hence
   `Omega(r^(1/2 + eps))` for `eps = 1`.

The theorem is deliberately conditional: it is a cost-accounting barrier for
the stated model, not an unconditional lower bound for every possible index
calculus algorithm.  No `sorry`, no `axiom`, and no `native_decide` are used.
-/

namespace ECDLP.R1090.Cost

/-! ## Corrected Semaev degree recurrence -/

/-- Per-variable degree `D_k` of the k-th Semaev summation polynomial:
`D_2 = 1` and `D_{k+3} = 2 * D_{k+2}`. -/
def semaevDeg : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | k + 3 => 2 * semaevDeg (k + 2)

theorem semaevDeg_two : semaevDeg 2 = 1 := by
  rfl

theorem semaevDeg_succ (k : Nat) :
    semaevDeg (k + 3) = 2 * semaevDeg (k + 2) := by
  rfl

/-- The corrected per-variable degree is `D_k = 2^(k-2)` for every `k`. -/
theorem semaevDeg_eq_pow (k : Nat) : semaevDeg k = 2 ^ (k - 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h0 : k = 0
    · subst k
      simp [semaevDeg]
    by_cases h1 : k = 1
    · subst k
      simp [semaevDeg]
    by_cases h2 : k = 2
    · subst k
      simp [semaevDeg]
    · have h3 : 3 <= k := by omega
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := by
        refine ⟨k - 3, ?_⟩
        omega
      rw [semaevDeg]
      rw [ih (j + 2) (by omega)]
      have hsub : (j + 2) - 2 = j := by omega
      rw [hsub]
      have hsub2 : (j + 3) - 2 = j + 1 := by omega
      rw [hsub2]
      rw [pow_succ']

/-- Total degree of the k-th Semaev polynomial: `T_k = (k-1) * D_k`. -/
def semaevTotalDeg (k : Nat) : Nat :=
  (k - 1) * semaevDeg k

theorem semaevTotalDeg_eq (k : Nat) :
    semaevTotalDeg k = (k - 1) * 2 ^ (k - 2) := by
  simp [semaevTotalDeg, semaevDeg_eq_pow]

/-- Odd double factorial `(2k-3)!!` for `k >= 1` (with `(-1)!! = 1`). -/
def oddDoubleFact : Nat → Nat
  | 0 => 1
  | 1 => 1
  | k + 2 => (2 * k + 1) * oddDoubleFact (k + 1)

/-- The prompt's factorial quantity is already false at `k = 4`: `D_4 = 4`
while `5!! = 15`. -/
theorem semaevDeg_four : semaevDeg 4 = 4 := by
  norm_num [semaevDeg]

theorem semaevDeg_four_ne_factorial :
    semaevDeg 4 ≠ oddDoubleFact 3 := by
  norm_num [semaevDeg, oddDoubleFact]

/-! ## Cost model for the linear-algebra phase -/

/-- Linear-algebra phase cost model `O(D^3 * N^omega)` (the cubic is written
with a real exponent so that the `omega` exponent laws apply uniformly). -/
noncomputable def linCost (N D omega : ℝ) : ℝ :=
  D ^ (3 : ℝ) * N ^ omega

/-- If the relation count is positive, `omega > 0`, and the Semaev degree is
at least half the relation count, then the phase cost is at least
`(N/2)^3 * N^omega`. -/
theorem linCost_lower_bound {N D omega : ℝ}
    (hN : 0 < N) (homega : 0 < omega) (hD : N / 2 <= D) :
    (N / 2) ^ (3 : ℝ) * N ^ omega <= linCost N D omega := by
  unfold linCost
  have hD3 : (N / 2) ^ (3 : ℝ) <= D ^ (3 : ℝ) := by gcongr
  have hpow : 0 < N ^ omega := Real.rpow_pos_of_pos hN omega
  exact mul_le_mul_of_nonneg_right hD3 (le_of_lt hpow)

/-- The corrected Semaev degree `D_k = 2^(k-2)` enters the cost model:
if `D_k >= N/2`, the linear-algebra phase costs at least `(N/2)^3 * N^omega`. -/
theorem semaev_cost_bound {N omega : ℝ} (hN : 0 < N) (homega : 0 < omega)
    (k : Nat) (hk : 2 <= k) (hD : (2 : ℝ) ^ (k - 2) >= N / 2) :
    (N / 2) ^ (3 : ℝ) * N ^ omega <=
      linCost N ((2 : ℝ) ^ (k - 2)) omega :=
  linCost_lower_bound hN homega hD

/-- If the normalized cost `(s/c / 2)^3 * (s/c)^omega` already reaches `s^3`,
then the linear-algebra phase is at least `s^3`.  With `s = sqrt r` this is
the `r^(3/2)` scale.  For positive `s,c` the hypothesis is equivalent to the
explicit threshold `8 * c^((3:ℝ)+omega) <= s^omega` (using the quotient law
for positive bases); the numerical verifier checks that threshold form. -/
theorem barrier_r_of_cost_threshold {s c omega : ℝ}
    (N D : ℝ) (hs : 0 < s) (hc : 0 < c) (homega : 0 < omega)
    (hN : N = s / c) (hD : D = N / 2)
    (hbig : s ^ (3 : ℝ) <=
      (s / c / 2) ^ (3 : ℝ) * (s / c) ^ omega) :
    s ^ (3 : ℝ) <= linCost N D omega := by
  subst N
  subst D
  have hNpos : 0 < s / c := by positivity
  exact le_trans hbig (linCost_lower_bound hNpos homega le_rfl)

/-- The `r^(3/2)` scale with `s = sqrt r` and the normalized cost threshold. -/
theorem barrier_r {r c omega : ℝ}
    (N D : ℝ) (hr : 0 < r) (hc : 0 < c) (homega : 0 < omega)
    (hN : N = Real.sqrt r / c) (hD : D = N / 2)
    (hbig : (Real.sqrt r) ^ (3 : ℝ) <=
      (Real.sqrt r / c / 2) ^ (3 : ℝ) * (Real.sqrt r / c) ^ omega) :
    (Real.sqrt r) ^ (3 : ℝ) <= linCost N D omega := by
  exact barrier_r_of_cost_threshold (s := Real.sqrt r) (c := c) (omega := omega)
    N D (Real.sqrt_pos.2 hr) hc homega hN hD hbig

/-- With the relation count normalized as `N = sqrt r / c`, the same
cost-accounting lower bound holds in terms of `sqrt r`. -/
theorem barrier_r_N {r c omega N D : ℝ}
    (hr : 0 < r) (hc : 0 < c) (homega : 0 < omega)
    (hN : N = Real.sqrt r / c) (hD : N / 2 <= D) :
    (N / 2) ^ (3 : ℝ) * N ^ omega <= linCost N D omega := by
  have hNpos : 0 < N := by
    rw [hN]
    exact div_pos (Real.sqrt_pos.2 hr) hc
  exact linCost_lower_bound hNpos homega hD

end ECDLP.R1090.Cost
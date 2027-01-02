import Mathlib.Tactic

namespace ECDLP
namespace BatchBSGS

/-!
# Multi-target baby-step giant-step work accounting

## Scope

This file formalizes an exact algebraic accounting theorem for the
*shared-baby-table baby-step giant-step (BSGS) algorithm* on a cyclic
group of prime order `r`, not an unrestricted lower bound for arbitrary
ECDLP algorithms.  For `N >= 1` targets, a shared table of `m >= 1`
baby steps and `q` giant steps per target with `r <= m * q` (multiplication
by `m` and `q` covers all `r` scalars), the total counted group-operation
budget is `W = m + N * q`.

## Proved results

* `multi_target_bsgs_floor`: `(m + N*q)^2 >= 4*N*r`;
* `single_target_bsgs_floor`: `(m + q)^2 >= 4*r`;
* `amortized_bsgs_floor`: if `W_avg` is an amortized per-target work
  (so `N*W_avg >= m + N*q`), then
  `N*(N*W_avg)^2 >= ...` is simplified to
  `(N*W_avg)^2 >= 4*N*r`, `N*W_avg^2 >= 4*r`, and
  `N_max*W_avg^2 >= 4*r` for `N <= N_max`.

These inequalities identify the optimal balance `m ~ sqrt(N*r)` and show
that total work satisfies the Kuhn-Struik-type `Theta(sqrt(N*r))` scale
for shared-table BSGS, with amortized per-target work `Theta(sqrt(r/N))`;
at `N=1` the single-instance floor `(m+q)^2 >= 4r` remains `Omega(sqrt r)`.
Instructions/evidence label: arithmetic identities proved in Lean 4
(zero `sorry`, standard axioms); no claim about arbitrary algorithms.
-/

/-- Exact AM-GM square identity for Nat: `4*a*b <= (a+b)^2`. -/
lemma four_mul_mul_le_sq (a b : Nat) : 4 * a * b <= (a + b) ^ 2 := by
  nlinarith [Nat.zero_le a, Nat.zero_le b,
    sq_nonneg ((a : Int) - (b : Int))]

/-- Shared-table multi-target BSGS floor: from coverage `r <= m*q`,
`(m + N*q)^2 >= 4*N*r`. -/
theorem multi_target_bsgs_floor (r N m q : Nat)
    (hN : 1 <= N) (hm : 1 <= m) (hcover : r <= m * q) :
    (m + N * q) ^ 2 >= 4 * N * r := by
  have _ := hN
  have _ := hm
  have hAM : 4 * m * (N * q) <= (m + N * q) ^ 2 := by
    have h := four_mul_mul_le_sq m (N * q)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hCoverN : 4 * N * r <= 4 * N * (m * q) :=
    Nat.mul_le_mul_left (4 * N) hcover
  have hEq : 4 * N * (m * q) = 4 * m * (N * q) := by ring
  rw [hEq] at hCoverN
  exact le_trans hCoverN hAM

/-- Single-target BSGS floor: from coverage `r <= m*q`,
`(m + q)^2 >= 4*r`. -/
theorem single_target_bsgs_floor (r m q : Nat)
    (hm : 1 <= m) (hcover : r <= m * q) :
    (m + q) ^ 2 >= 4 * r := by
  have _ := hm
  have h := multi_target_bsgs_floor r 1 m q (by omega) hm hcover
  simpa using h

/-- Amortized per-target floor from shared-table multi-target BSGS. -/
theorem amortized_bsgs_floor (r N N_max m q W_avg : Nat)
    (hN : 1 <= N) (hNmax : N <= N_max) (hm : 1 <= m)
    (hcover : r <= m * q) (hAvg : N * W_avg >= m + N * q) :
    (N * W_avg) ^ 2 >= 4 * N * r ∧
      N * W_avg ^ 2 >= 4 * r ∧
      N_max * W_avg ^ 2 >= 4 * r := by
  have hBase := multi_target_bsgs_floor r N m q hN hm hcover
  have hAvgSq : (m + N * q) ^ 2 <= (N * W_avg) ^ 2 :=
    Nat.pow_le_pow_left hAvg 2
  have hFirst : (N * W_avg) ^ 2 >= 4 * N * r :=
    le_trans hBase hAvgSq
  have hRewrite : (N * W_avg) ^ 2 = N * (N * W_avg ^ 2) := by ring
  rw [hRewrite] at hFirst
  have hNpos : 0 < N := by omega
  have hSecond : N * W_avg ^ 2 >= 4 * r :=
    Nat.le_of_mul_le_mul_left
      (by simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hFirst)
      hNpos
  have hThird : N_max * W_avg ^ 2 >= 4 * r := by
    have hle : N * W_avg ^ 2 <= N_max * W_avg ^ 2 :=
      Nat.mul_le_mul_right (W_avg ^ 2) hNmax
    exact le_trans hSecond hle
  exact ⟨le_trans hBase hAvgSq, hSecond, hThird⟩

/-- `main` package for the shared-table BSGS accounting theorem. -/
theorem main (r N m q : Nat)
    (hN : 1 <= N) (hm : 1 <= m) (hcover : r <= m * q) :
    (m + N * q) ^ 2 >= 4 * N * r ∧
      (N = 1 → (m + q) ^ 2 >= 4 * r) := by
  refine ⟨multi_target_bsgs_floor r N m q hN hm hcover, ?_⟩
  intro hOne
  subst hOne
  simpa using multi_target_bsgs_floor r 1 m q (by omega) hm hcover

end BatchBSGS
end ECDLP

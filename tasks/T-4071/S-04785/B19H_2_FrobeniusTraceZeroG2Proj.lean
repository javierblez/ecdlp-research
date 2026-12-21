import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Abel

namespace B19H_2

open Finset

/-- Frobenius trace map `Tr_k(π, Q) = ∑_{i < k} π^[i](Q)` for arbitrary embedding degree `k`. -/
def frobTrace {G : Type*} [AddCommGroup G] (π : G →+ G) (k : ℕ) (Q : G) : G :=
  ∑ i ∈ range k, π^[i] Q

/-- Anti-trace map `AntiTr_k(π, Q) = k • Q - Tr_k(π, Q)` projecting into the trace-zero subgroup `G_2`. -/
def antiTrace {G : Type*} [AddCommGroup G] (π : G →+ G) (k : ℕ) (Q : G) : G :=
  k • Q - frobTrace π k Q

private lemma iter_add {G : Type*} [AddCommGroup G] (π : G →+ G) :
    ∀ (i : ℕ) (x y : G), π^[i] (x + y) = π^[i] x + π^[i] y
  | 0, _, _ => rfl
  | i + 1, x, y => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', iter_add π i, map_add]

private lemma iter_sub {G : Type*} [AddCommGroup G] (π : G →+ G) :
    ∀ (i : ℕ) (x y : G), π^[i] (x - y) = π^[i] x - π^[i] y
  | 0, _, _ => rfl
  | i + 1, x, y => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', iter_sub π i, map_sub]

private lemma iter_nsmul {G : Type*} [AddCommGroup G] (π : G →+ G) :
    ∀ (i n : ℕ) (x : G), π^[i] (n • x) = n • π^[i] x
  | 0, _, _ => rfl
  | i + 1, n, x => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iter_nsmul π i, map_nsmul]

private lemma iter_fix {G : Type*} [AddCommGroup G] (π : G →+ G) (P : G) (hP : π P = P) :
    ∀ i : ℕ, π^[i] P = P
  | 0 => rfl
  | i + 1 => by rw [Function.iterate_succ_apply', iter_fix π P hP i, hP]

private lemma map_sum_hom {ι G : Type*} [AddCommGroup G] (π : G →+ G) (S : Finset ι) (f : ι → G) :
    π (∑ i ∈ S, f i) = ∑ i ∈ S, π (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, map_add, ih, sum_insert ha]

private lemma nsmul_sum_finset {ι G : Type*} [AddCommGroup G] (S : Finset ι) (n : ℕ) (f : ι → G) :
    n • (∑ i ∈ S, f i) = ∑ i ∈ S, n • f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, nsmul_add, ih, sum_insert ha]

/-- Frobenius Trace-Zero `G_2` Subgroup & Direct-Sum Decomposition Theorem over ANY `AddCommGroup G`
    and ANY embedding degree `k`:
    whenever `π^[k](Q) = Q`:
    1. `π(Tr_k(Q)) = Tr_k(Q)` (trace ALWAYS lands in the rational subgroup `G_1 = ker(π - 1)`!).
    2. For `P ∈ G_1` (`π P = P`), `Tr_k(P) = k • P` and `AntiTr_k(P) = 0`.
    3. `Tr_k(AntiTr_k(Q)) = 0` (anti-trace ALWAYS lands in the trace-zero subgroup `G_2 = ker(Tr_k)`!).
    4. Exact direct-sum identity `k • Q = Tr_k(Q) + AntiTr_k(Q)`! -/
theorem frobenius_trace_zero_g2_decomposition {G : Type*} [AddCommGroup G]
    (π : G →+ G) (k : ℕ) (Q : G) (hQk : π^[k] Q = Q) :
    (π (frobTrace π k Q) = frobTrace π k Q) ∧
    (∀ P : G, π P = P → frobTrace π k P = k • P ∧ antiTrace π k P = 0) ∧
    (frobTrace π k (antiTrace π k Q) = 0) ∧
    (k • Q = frobTrace π k Q + antiTrace π k Q) := by
  have htr_fix : π (frobTrace π k Q) = frobTrace π k Q := by
    unfold frobTrace
    rw [map_sum_hom]
    have hshift : ∑ i ∈ range k, π (π^[i] Q) = ∑ i ∈ range k, π^[i + 1] Q := by
      refine sum_congr rfl fun i _ => ?_
      rw [Function.iterate_succ_apply']
    rw [hshift]
    cases k with
    | zero => simp
    | succ m =>
        rw [sum_range_succ, sum_range_succ', Function.iterate_zero_apply, hQk]
  have hG1 : ∀ P : G, π P = P → frobTrace π k P = k • P ∧ antiTrace π k P = 0 := by
    intro P hP
    have htrP : frobTrace π k P = k • P := by
      unfold frobTrace
      calc ∑ i ∈ range k, π^[i] P = ∑ _i ∈ range k, P :=
            sum_congr rfl fun i _ => iter_fix π P hP i
        _ = k • P := by simp
    refine ⟨htrP, ?_⟩
    unfold antiTrace; rw [htrP, sub_self]
  refine ⟨htr_fix, hG1, ?_, by unfold antiTrace; abel⟩
  have htr_tr : frobTrace π k (frobTrace π k Q) = k • frobTrace π k Q :=
    (hG1 (frobTrace π k Q) htr_fix).1
  unfold antiTrace frobTrace at htr_tr ⊢
  calc ∑ i ∈ range k, π^[i] (k • Q - ∑ j ∈ range k, π^[j] Q)
      = ∑ i ∈ range k, (π^[i] (k • Q) - π^[i] (∑ j ∈ range k, π^[j] Q)) :=
          sum_congr rfl fun i _ => iter_sub π i _ _
    _ = (∑ i ∈ range k, π^[i] (k • Q)) - ∑ i ∈ range k, π^[i] (∑ j ∈ range k, π^[j] Q) := by
          rw [sum_sub_distrib]
    _ = (∑ i ∈ range k, k • π^[i] Q) - k • (∑ j ∈ range k, π^[j] Q) := by
          rw [htr_tr]
          congr 1
          exact sum_congr rfl fun i _ => iter_nsmul π i k Q
    _ = k • (∑ i ∈ range k, π^[i] Q) - k • (∑ j ∈ range k, π^[j] Q) := by
          rw [nsmul_sum_finset]
    _ = 0 := sub_self _

end B19H_2

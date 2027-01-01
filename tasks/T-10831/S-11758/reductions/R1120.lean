import Mathlib

/-!
# `ECDLP.R1120.H2`: Isogeny-Graph Weak-Target Density Conservation

This file proves, with zero `sorry` and zero custom axioms, the arithmetic
isogeny-graph weak-target density conservation statement `ECDLP.R1120.H2`.

## Mathematical setting

Consider a prime-field elliptic curve
`E / F_p : y^2 = x^3 + a x + b` (`p > 3`, `4 a^3 + 27 b^2 != 0 mod p`)
with a prime-order subgroup `<P>` of order `r`.  An isogeny transfer along
`ell`-isogenies moves the problem to an isogeny class containing
`N_iso` isomorphism classes.  A weak-target search touches `M_weak` weak
targets per class, and the search budget `K` is bounded by the work available
`W_find`.

The proved content is purely the following two algebraic implications over
`ℕ`:

1. **Density conservation.**  If `p_num * N_iso <= K * M_weak * p_den`,
   `p_den <= c * p_num`, `1 <= p_den`, `1 <= c`, and `1 <= M_weak`, then
   `N_iso <= c * K * M_weak`.  The proof first shows `p_num > 0` from the
   hypotheses, multiplies the first inequality by the weak-target count, and
   cancels the positive `p_num`.

2. **Work floor.**  Under the density bound and `K <= W_find`, any
   `r` satisfying `(c * M_weak)^2 * r <= N_iso^2` obeys `r <= W_find^2`.
   The proof squares the density bound, rewrites the resulting right-hand
   side as `(c * M_weak)^2 * W_find^2`, and cancels the positive factor
   `(c * M_weak)^2`.

The heuristic/conditional input `N_iso = h(O) ~ Theta(sqrt(p))` for ordinary
curves over `F_p` is **not** part of this formal theorem: the Lean statement
treats `N_iso` and `M_weak` as abstract natural numbers.  The report
separates the proved inequality from that number-theoretic heuristic.

The file is standalone: it imports only `Mathlib`, contains no `sorry`, no
custom axioms, and no `#eval`/`#command` artifacts.
-/

namespace ECDLP
namespace R1120

/-- Isogeny-graph weak-target density conservation.

For natural numbers `N_iso`, `M_weak`, `K`, `p_num`, `p_den`, `c`,
`W_find`, and `r`, assume `1 <= p_den`, `1 <= c`, `1 <= M_weak`,
`p_num * N_iso <= K * M_weak * p_den`, `p_den <= c * p_num`, and
`K <= W_find`.  Then `N_iso <= c * K * M_weak`, and whenever
`(c * M_weak)^2 * r <= N_iso^2` one has `r <= W_find^2`. -/
theorem H2 (N_iso M_weak K p_num p_den c W_find r : ℕ)
    (h_den : 1 ≤ p_den)
    (h_c : 1 ≤ c)
    (hM : 1 ≤ M_weak)
    (h_mul : p_num * N_iso ≤ K * M_weak * p_den)
    (h_den_le : p_den ≤ c * p_num)
    (hK : K ≤ W_find) :
    N_iso ≤ c * K * M_weak ∧
    ((c * M_weak) ^ 2 * r ≤ N_iso ^ 2 → r ≤ W_find ^ 2) := by
  -- `p_den <= c * p_num` together with `1 <= p_den` forces `c * p_num > 0`.
  have hcp1 : 1 ≤ c * p_num := le_trans h_den h_den_le
  have hcp_pos : 0 < c * p_num := lt_of_lt_of_le zero_lt_one hcp1
  have hpm_ne : p_num ≠ 0 := by
    intro hp
    rw [hp, mul_zero] at hcp_pos
    exact (lt_irrefl 0) hcp_pos
  have hpm_pos : 0 < p_num := Nat.pos_of_ne_zero hpm_ne
  -- Multiply the density bound by `M_weak` and the denominator bound by
  -- `K * M_weak`, then cancel the positive `p_num`.
  have hle2 : p_num * N_iso ≤ K * M_weak * (c * p_num) := by
    exact le_trans h_mul (Nat.mul_le_mul_left (K * M_weak) h_den_le)
  have hle3 : K * M_weak * (c * p_num) = (K * M_weak * c) * p_num := by
    ring
  have hle4raw : p_num * N_iso ≤ (K * M_weak * c) * p_num := by
    simpa [hle3] using hle2
  have hle4 : p_num * N_iso ≤ p_num * (K * M_weak * c) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hle4raw
  have hcancel : N_iso ≤ K * M_weak * c := by
    exact Nat.le_of_mul_le_mul_left hle4 hpm_pos
  have hN : N_iso ≤ c * K * M_weak := by
    calc
      N_iso ≤ K * M_weak * c := hcancel
      _ = c * K * M_weak := by ring
  -- Square the density bound and use `K <= W_find`.
  have hK' : c * K * M_weak ≤ c * W_find * M_weak := by
    have h1 : c * K ≤ c * W_find := Nat.mul_le_mul_left c hK
    exact Nat.mul_le_mul_right M_weak h1
  have hN2 : N_iso ≤ c * W_find * M_weak := le_trans hN hK'
  have hsq : N_iso ^ 2 ≤ (c * W_find * M_weak) ^ 2 :=
    Nat.pow_le_pow_left hN2 2
  refine ⟨hN, ?_⟩
  intro hcond
  -- The conditional work floor, with cancellation of `(c * M_weak)^2`.
  have hfloor : (c * M_weak) ^ 2 * r ≤ (c * W_find * M_weak) ^ 2 := by
    exact le_trans hcond hsq
  have heq : (c * W_find * M_weak) ^ 2 = (c * M_weak) ^ 2 * W_find ^ 2 := by
    ring
  have hmul : (c * M_weak) ^ 2 * r ≤ (c * M_weak) ^ 2 * W_find ^ 2 := by
    simpa [heq] using hfloor
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one h_c
  have hM_pos : 0 < M_weak := lt_of_lt_of_le zero_lt_one hM
  have hpos : 0 < (c * M_weak) ^ 2 :=
    Nat.pow_pos (Nat.mul_pos hc_pos hM_pos)
  have hcancel2 : r ≤ W_find ^ 2 :=
    Nat.le_of_mul_le_mul_left hmul hpos
  exact hcancel2

/-- First component of `H2`: the isogeny-class density bound. -/
theorem H2_first (N_iso M_weak K p_num p_den c W_find r : ℕ)
    (h_den : 1 ≤ p_den)
    (h_c : 1 ≤ c)
    (hM : 1 ≤ M_weak)
    (h_mul : p_num * N_iso ≤ K * M_weak * p_den)
    (h_den_le : p_den ≤ c * p_num)
    (hK : K ≤ W_find) :
    N_iso ≤ c * K * M_weak :=
  (H2 N_iso M_weak K p_num p_den c W_find r h_den h_c hM h_mul h_den_le hK).1

/-- Second component of `H2`: the isogeny-finding work floor. -/
theorem H2_work (N_iso M_weak K p_num p_den c W_find r : ℕ)
    (h_den : 1 ≤ p_den)
    (h_c : 1 ≤ c)
    (hM : 1 ≤ M_weak)
    (h_mul : p_num * N_iso ≤ K * M_weak * p_den)
    (h_den_le : p_den ≤ c * p_num)
    (hK : K ≤ W_find)
    (hcond : (c * M_weak) ^ 2 * r ≤ N_iso ^ 2) :
    r ≤ W_find ^ 2 :=
  (H2 N_iso M_weak K p_num p_den c W_find r h_den h_c hM h_mul h_den_le hK).2 hcond

/-- Wrapper with the same hypotheses and conclusion as `H2`. -/
theorem prove_H2 (N_iso M_weak K p_num p_den c W_find r : ℕ)
    (h_den : 1 ≤ p_den)
    (h_c : 1 ≤ c)
    (hM : 1 ≤ M_weak)
    (h_mul : p_num * N_iso ≤ K * M_weak * p_den)
    (h_den_le : p_den ≤ c * p_num)
    (hK : K ≤ W_find) :
    N_iso ≤ c * K * M_weak ∧
    ((c * M_weak) ^ 2 * r ≤ N_iso ^ 2 → r ≤ W_find ^ 2) :=
  H2 N_iso M_weak K p_num p_den c W_find r h_den h_c hM h_mul h_den_le hK

/-- Main entry point, identical to `H2`. -/
theorem main (N_iso M_weak K p_num p_den c W_find r : ℕ)
    (h_den : 1 ≤ p_den)
    (h_c : 1 ≤ c)
    (hM : 1 ≤ M_weak)
    (h_mul : p_num * N_iso ≤ K * M_weak * p_den)
    (h_den_le : p_den ≤ c * p_num)
    (hK : K ≤ W_find) :
    N_iso ≤ c * K * M_weak ∧
    ((c * M_weak) ^ 2 * r ≤ N_iso ^ 2 → r ≤ W_find ^ 2) :=
  H2 N_iso M_weak K p_num p_den c W_find r h_den h_c hM h_mul h_den_le hK

end R1120
end ECDLP

/-- Top-level alias matching the naming used by the surrounding R1120 reduction. -/
theorem ECDLP_R1120_H2 (N_iso M_weak K p_num p_den c W_find r : ℕ)
    (h_den : 1 ≤ p_den)
    (h_c : 1 ≤ c)
    (hM : 1 ≤ M_weak)
    (h_mul : p_num * N_iso ≤ K * M_weak * p_den)
    (h_den_le : p_den ≤ c * p_num)
    (hK : K ≤ W_find) :
    N_iso ≤ c * K * M_weak ∧
    ((c * M_weak) ^ 2 * r ≤ N_iso ^ 2 → r ≤ W_find ^ 2) :=
  ECDLP.R1120.H2 N_iso M_weak K p_num p_den c W_find r h_den h_c hM h_mul h_den_le hK
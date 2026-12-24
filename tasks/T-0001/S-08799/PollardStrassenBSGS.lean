import Mathlib

/-!
# T-0001: Pollard–Strassen Coordinate-Polynomial BSGS Reduction, Signed `x`-Coordinate
# Completeness, Subproduct-Tree Multipoint Evaluation Soundness, and Exact `Ω(√r)`
# Coverage/Degree Barrier for General Prime-Field ECDLP

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) proving:

1. `unsigned_bsgs_amgm_barrier`: any unsigned baby-step/giant-step cover `r ≤ M * K`
   satisfies `4 * r ≤ (M + K)^2` (`M + K ≥ 2√r`).
2. `signed_bsgs_amgm_barrier`: any signed `±` (`x`-coordinate) cover `r ≤ K * (2 * M + 1)`
   satisfies `8 * r ≤ (2 * M + 2 * K + 1)^2` (`M + K ≥ √(2r) - 1/2`, exact `√2` constant-factor
   improvement, still `Ω(√r)`).
3. `signed_bsgs_decomposition`: exact completeness of signed BSGS — for `r ≥ 1`, `K ≥ 1`
   with `r ≤ K * (2 * M + 1)` and any `n < r`, there exist `j < K`, `i ≤ M`, and a sign
   `s : Bool` such that `(n : ZMod r) = (j * (2 * M + 1) : ℕ) ± i`.
4. `weierstrass_same_x_iff_eq_or_neg`: on any short Weierstrass curve `y^2 = x^3 + a*x + b`
   over any field `F`, equal `x`-coordinates force `y₁ = y₂ ∨ y₁ = -y₂`.
5. `babyPoly_monic`, `babyPoly_natDegree`, and `babyPoly_eval_eq_zero_iff`:
   the baby-step coordinate polynomial `F(X) = ∏_{i < M} (X - C (f i))` over any field `F`
   is monic of exact degree `M` (no degree collapse) and vanishes at `x` iff `∃ i < M, f i = x`.
6. `subproduct_tree_rem_eval`: exact algebraic soundness of top-down subproduct-tree
   remainder multipoint evaluation — for any `P, D : Polynomial F` with `D.eval x = 0`,
   `(P % D).eval x = P.eval x`.
7. `pollard_strassen_collision_recovery`: combining the polynomial zero condition with
   the 2-to-1 `x`-coordinate negation property in any `AddCommGroup` yields exact signed
   discrete-log recovery `Q = (j * L + i) • P ∨ Q = ((j * L : ℤ) - i) • P`.
-/

namespace PollardStrassenBSGS

open Polynomial

section BarriersAndCompleteness

/-- **Unsigned BSGS `Ω(√r)` AM-GM coverage barrier**:
if `r ≤ M * K`, then `4 * r ≤ (M + K)^2` (i.e., `M + K ≥ 2√r`). -/
theorem unsigned_bsgs_amgm_barrier (r M K : ℕ) (hcov : r ≤ M * K) :
    4 * r ≤ (M + K) ^ 2 := by
  have hsq : (0 : ℤ) ≤ ((M : ℤ) - (K : ℤ)) ^ 2 := sq_nonneg _
  have h1 : (4 * r : ℤ) ≤ 4 * ((M : ℤ) * (K : ℤ)) := by exact_mod_cast Nat.mul_le_mul_left 4 hcov
  have h2 : (4 * r : ℤ) ≤ ((M : ℤ) + (K : ℤ)) ^ 2 := by nlinarith
  exact_mod_cast h2

/-- **Signed `±` (`x`-coordinate) BSGS `Ω(√r)` AM-GM coverage barrier**:
since each giant step `j` paired with baby steps `0, ±1, ..., ±M` covers at most `2 * M + 1`
residues modulo `r`, full coverage requires `r ≤ K * (2 * M + 1)`, which forces
`8 * r ≤ (2 * M + 2 * K + 1)^2` (i.e., `M + K ≥ √(2r) - 1/2`, exact `√2` constant factor). -/
theorem signed_bsgs_amgm_barrier (r M K : ℕ) (hcov : r ≤ K * (2 * M + 1)) :
    8 * r ≤ (2 * M + 2 * K + 1) ^ 2 := by
  have hsq : (0 : ℤ) ≤ ((2 * (M : ℤ) + 1) - 2 * (K : ℤ)) ^ 2 := sq_nonneg _
  have h1 : (8 * r : ℤ) ≤ 8 * ((K : ℤ) * (2 * (M : ℤ) + 1)) := by
    exact_mod_cast Nat.mul_le_mul_left 8 hcov
  have h2 : (8 * r : ℤ) ≤ (2 * (M : ℤ) + 2 * (K : ℤ) + 1) ^ 2 := by nlinarith
  exact_mod_cast h2

/-- **Exact completeness of signed `x`-coordinate BSGS over `ZMod r`**:
for any `r ≥ 1`, `M : ℕ`, `K ≥ 1` with `r ≤ K * (2 * M + 1)` and any `n < r`,
there exist `j < K`, `i ≤ M`, and `pos : Bool` such that
`(n : ZMod r) = ((j * (2 * M + 1) : ℕ) : ZMod r) + (if pos then (i : ZMod r) else -(i : ZMod r))`. -/
theorem signed_bsgs_decomposition (r M K n : ℕ)
    (_hr : 0 < r) (hK : 0 < K) (hcov : r ≤ K * (2 * M + 1)) (hn : n < r) :
    ∃ j < K, ∃ i ≤ M, ∃ pos : Bool,
      (n : ZMod r) =
        ((j * (2 * M + 1) : ℕ) : ZMod r) +
          if pos then (i : ZMod r) else -(i : ZMod r) := by
  set L : ℕ := 2 * M + 1
  have hL : 0 < L := by omega
  set q : ℕ := n / L
  set rem : ℕ := n % L
  have hdiv : n = q * L + rem := by
    have h := Nat.div_add_mod n L
    rw [Nat.mul_comm] at h
    exact h.symm
  have hrem_lt : rem < L := Nat.mod_lt n hL
  have hq_lt : q < K := by
    by_contra hge
    have hq_ge : K ≤ q := Nat.le_of_not_lt hge
    have hmul : K * L ≤ q * L := Nat.mul_le_mul_right L hq_ge
    omega
  by_cases hsmall : rem ≤ M
  · refine ⟨q, hq_lt, rem, hsmall, true, ?_⟩
    simp only [↓reduceIte]
    rw [hdiv, Nat.cast_add]
  · have hrem_gt : M < rem := Nat.lt_of_not_ge hsmall
    by_cases hq_next : q + 1 < K
    · refine ⟨q + 1, hq_next, L - rem, by omega, false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      have heq_nat : n + (L - rem) = (q + 1) * L := by
        rw [hdiv, Nat.add_mul, one_mul]
        omega
      have heq_z : ((n + (L - rem) : ℕ) : ZMod r) = (((q + 1) * L : ℕ) : ZMod r) :=
        congrArg (fun k : ℕ => (k : ZMod r)) heq_nat
      rw [Nat.cast_add] at heq_z
      linear_combination heq_z
    · -- Top wrap-around block: `q = K - 1`, so `r - n ≤ M`, covered by `j = 0`, negative sign `- (r - n)`!
      have hq_eq : q = K - 1 := by omega
      have hwrap_le : r - n ≤ M := by
        have hKL : K * L = (K - 1) * L + L := by
          cases K with
          | zero => omega
          | succ k => simp [Nat.succ_mul]
        have : n = (K - 1) * L + rem := by rw [← hq_eq]; exact hdiv
        omega
      refine ⟨0, hK, r - n, hwrap_le, false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, Nat.cast_zero, zero_add]
      have hsum : n + (r - n) = r := Nat.add_sub_cancel' (Nat.le_of_lt hn)
      have hsum_z : ((n + (r - n) : ℕ) : ZMod r) = (r : ZMod r) :=
        congrArg (fun k : ℕ => (k : ZMod r)) hsum
      rw [Nat.cast_add, ZMod.natCast_self] at hsum_z
      linear_combination hsum_z

end BarriersAndCompleteness

section CoordinatePolynomial

variable {F : Type*} [Field F]

/-- **Short Weierstrass 2-to-1 `x`-coordinate property**:
over any field `F`, two affine points `(x₁, y₁)` and `(x₂, y₂)` on `y^2 = x^3 + a*x + b`
with `x₁ = x₂` satisfy `y₁ = y₂ ∨ y₁ = -y₂`. -/
theorem weierstrass_same_x_iff_eq_or_neg (a b x₁ y₁ x₂ y₂ : F)
    (h1 : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b)
    (h2 : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b)
    (hx : x₁ = x₂) :
    y₁ = y₂ ∨ y₁ = -y₂ := by
  rw [hx] at h1
  have hfac : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.mp hfac with hpos | hneg
  · exact Or.inl (sub_eq_zero.mp hpos)
  · exact Or.inr (by linear_combination hneg)

/-- The Pollard–Strassen baby-step coordinate polynomial
`F(X) = ∏_{i ∈ Finset.range M} (X - C (f i))`. -/
noncomputable def babyPoly (f : ℕ → F) (M : ℕ) : Polynomial F :=
  ∏ i ∈ Finset.range M, (X - C (f i))

/-- `babyPoly f M` is monic. -/
theorem babyPoly_monic (f : ℕ → F) (M : ℕ) : (babyPoly f M).Monic := by
  unfold babyPoly
  exact monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (f i))

/-- **Exact degree barrier (no degree collapse)**: `babyPoly f M` has exact degree `M`. -/
theorem babyPoly_natDegree (f : ℕ → F) (M : ℕ) : (babyPoly f M).natDegree = M := by
  unfold babyPoly
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (f i))]
  simp

/-- **Exact root-collision characterization**: `(babyPoly f M).eval x = 0 ↔ ∃ i < M, f i = x`. -/
theorem babyPoly_eval_eq_zero_iff (f : ℕ → F) (M : ℕ) (x : F) :
    (babyPoly f M).eval x = 0 ↔ ∃ i < M, f i = x := by
  unfold babyPoly
  rw [eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi, hev⟩
    refine ⟨i, Finset.mem_range.mp hi, ?_⟩
    simp only [eval_sub, eval_X, eval_C] at hev
    exact (sub_eq_zero.mp hev).symm
  · rintro ⟨i, hi, hfx⟩
    refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
    simp [hfx]

/-- **Subproduct-tree remainder multipoint evaluation soundness**:
for any `P, D : Polynomial F` and any root `x` of `D` (`D.eval x = 0`),
evaluating the remainder `P % D` at `x` yields `P.eval x`. -/
theorem subproduct_tree_rem_eval (P D : Polynomial F) (x : F) (hDx : D.eval x = 0) :
    (P % D).eval x = P.eval x := by
  have hdiv : P % D + P / D * D = P := EuclideanDomain.mod_add_div' P D
  have hev := congrArg (fun q : Polynomial F => q.eval x) hdiv
  simp only [eval_add, eval_mul, hDx, mul_zero, add_zero] at hev
  exact hev

/-- **End-to-end Pollard–Strassen collision recovery**:
in any `AddCommGroup G` with an `x`-coordinate projection `xCoord : G → F` satisfying the
Weierstrass 2-to-1 property (`xCoord A = xCoord B → A = B ∨ A = -B`), if the baby-step
coordinate polynomial `babyPoly (fun i => xCoord (i • P)) (M + 1)` vanishes at
`xCoord (Q - (j * L) • P)`, then `Q` is recovered up to sign as `(j * L + i) • P`
or `((j * L : ℤ) - i) • P` for some `i ≤ M`. -/
theorem pollard_strassen_collision_recovery {G : Type*} [AddCommGroup G]
    (xCoord : G → F)
    (h2to1 : ∀ A B : G, xCoord A = xCoord B → A = B ∨ A = -B)
    (P Q : G) (M j L : ℕ)
    (hzero : (babyPoly (fun i => xCoord (i • P)) (M + 1)).eval
      (xCoord (Q - (j * L) • P)) = 0) :
    ∃ i ≤ M,
      Q = ((j * L + i : ℤ)) • P ∨ Q = ((j * L : ℤ) - (i : ℤ)) • P := by
  rcases (babyPoly_eval_eq_zero_iff (fun i => xCoord (i • P)) (M + 1) _).mp hzero with
    ⟨i, hi, hxeq⟩
  refine ⟨i, Nat.lt_succ_iff.mp hi, ?_⟩
  rcases h2to1 (i • P) (Q - (j * L) • P) hxeq with hpos | hneg
  · left
    have hQ : Q = (j * L) • P + i • P := by
      rw [hpos]; abel
    rw [hQ, ← add_nsmul, ← natCast_zsmul]
    push_cast
    rfl
  · right
    have hQ : Q = (j * L) • P - i • P := by
      have : Q - (j * L) • P = -(i • P) := by rw [hneg, neg_neg]
      calc Q = (j * L) • P + (Q - (j * L) • P) := by abel
        _ = (j * L) • P + -(i • P) := by rw [this]
        _ = (j * L) • P - i • P := by abel
    rw [hQ, sub_zsmul, ← Nat.cast_mul, natCast_zsmul, natCast_zsmul]; abel

end CoordinatePolynomial

end PollardStrassenBSGS

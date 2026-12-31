import Mathlib

/-!
# ECDLP.R1118 — Single-target and synthetic-target collapse

Step 3 (`ECDLP.R1118.H3`) formalizes the arithmetic core showing that
multi-target speedups collapse at `M = 1` and that synthetic-target batching
`Q_i = Q + [u_i] P` does not transfer amortized multi-target gains to a
single-target discrete logarithm.

Model assumptions:
* `M >= 1` synthetic targets;
* multi-target BSGS table size `B`, giant-step count `G` per target with
  `B * G >= r`, total work `W_batch >= B + M * G`, and amortized work
  `W_avg` with `M * W_avg >= W_batch`;
* synthetic-target joint pair-counting `(M + W_search)^2 >= r`;
* synthetic-target total work `W_syn >= M + W_search`;
* independent-target floor `M * W_search^2 >= r`.

Conclusions:
(a) at `M = 1`, `W_batch^2 >= 4 * r >= r` and `W_avg^2 >= r`;
(b) `W_syn^2 >= r` under joint pair-counting;
(c) `W_syn^3 >= 3 * r` even under independent-target floors.

All proofs are natural-number arithmetic with no `sorry` and no custom axioms.
-/

namespace ECDLP.R1118

/-- Integer AM-GM inequality `(x + y)^2 >= 4*x*y` transferred to `Nat`. -/
theorem amgm_sq (x y : ℕ) : (x + y) ^ 2 ≥ 4 * (x * y) := by
  have h_int : (4 : ℤ) * ((x * y : ℕ) : ℤ) ≤ (((x + y : ℕ) ^ 2) : ℤ) := by
    push_cast
    nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ))]
  exact_mod_cast h_int

/-- At `M = 1`, batch BSGS and amortized work collapse to `Omega(sqrt r)`. -/
theorem H3_batch_single
    (B G r W_batch W_avg : ℕ)
    (hBG : B * G ≥ r)
    (hWbatch : W_batch ≥ B + G)
    (hWavg : W_avg ≥ W_batch) :
    W_batch ^ 2 ≥ 4 * r ∧ W_batch ^ 2 ≥ r ∧ W_avg ^ 2 ≥ r := by
  have hamgm : (B + G) ^ 2 ≥ 4 * (B * G) := amgm_sq B G
  have hscale : 4 * (B * G) ≥ 4 * r := Nat.mul_le_mul_left 4 hBG
  have hsq : W_batch ^ 2 ≥ (B + G) ^ 2 := Nat.pow_le_pow_left hWbatch 2
  have hb4 : W_batch ^ 2 ≥ 4 * r := by
    calc
      W_batch ^ 2 ≥ (B + G) ^ 2 := hsq
      _ ≥ 4 * (B * G) := hamgm
      _ ≥ 4 * r := hscale
  have hr4 : r ≤ 4 * r := by
    calc
      r = 1 * r := by ring
      _ ≤ 4 * r := Nat.mul_le_mul_right r (by norm_num)
  have hbr : W_batch ^ 2 ≥ r := le_trans hr4 hb4
  have havg_sq : W_avg ^ 2 ≥ W_batch ^ 2 := Nat.pow_le_pow_left hWavg 2
  have har : W_avg ^ 2 ≥ r := le_trans hbr havg_sq
  exact ⟨hb4, hbr, har⟩

/-- Joint pair-counting collapse for synthetic-target batching. -/
theorem H3_joint
    (M W_search W_syn r : ℕ)
    (hpair : r ≤ (M + W_search) ^ 2)
    (hWsyn : W_syn ≥ M + W_search) :
    W_syn ^ 2 ≥ r := by
  have hsq : (M + W_search) ^ 2 ≤ W_syn ^ 2 := Nat.pow_le_pow_left hWsyn 2
  exact le_trans hpair hsq

/-- Cubic collapse under independent-target floors `M * W_search^2 >= r`. -/
theorem H3_independent
    (M W_search W_syn r : ℕ)
    (hind : r ≤ M * W_search ^ 2)
    (hWsyn : W_syn ≥ M + W_search) :
    W_syn ^ 3 ≥ 3 * r := by
  have hexp : (M + W_search) ^ 3 =
      M ^ 3 + 3 * M ^ 2 * W_search + 3 * M * W_search ^ 2 +
        W_search ^ 3 := by ring
  have hterm : 3 * M * W_search ^ 2 ≤ (M + W_search) ^ 3 := by
    rw [hexp]
    have hfirst : 3 * M * W_search ^ 2 ≤
        (M ^ 3 + 3 * M ^ 2 * W_search) + 3 * M * W_search ^ 2 :=
      Nat.le_add_left (3 * M * W_search ^ 2) (M ^ 3 + 3 * M ^ 2 * W_search)
    exact le_trans hfirst
      (Nat.le_add_right ((M ^ 3 + 3 * M ^ 2 * W_search) +
        3 * M * W_search ^ 2) (W_search ^ 3))
  have hscale : 3 * r ≤ 3 * (M * W_search ^ 2) :=
    Nat.mul_le_mul_left 3 hind
  have hrewrite : 3 * (M * W_search ^ 2) = 3 * M * W_search ^ 2 := by ring
  have hmid : 3 * r ≤ (M + W_search) ^ 3 := by
    rw [hrewrite] at hscale
    exact le_trans hscale hterm
  have hcube : (M + W_search) ^ 3 ≤ W_syn ^ 3 :=
    Nat.pow_le_pow_left hWsyn 3
  exact le_trans hmid hcube

/-- Combined theorem `ECDLP.R1118.H3`: single-target collapse and both
synthetic-target barriers. -/
theorem H3
    (M B G r W_batch W_avg W_search W_syn : ℕ)
    (hM : M ≥ 1)
    (hBG : B * G ≥ r)
    (hWbatch : W_batch ≥ B + M * G)
    (hWavg : M * W_avg ≥ W_batch)
    (hpair : r ≤ (M + W_search) ^ 2)
    (hWsyn : W_syn ≥ M + W_search)
    (hind : r ≤ M * W_search ^ 2) :
    ((M = 1) → (W_batch ^ 2 ≥ 4 * r ∧ W_batch ^ 2 ≥ r ∧
      W_avg ^ 2 ≥ r)) ∧
    (W_syn ^ 2 ≥ r) ∧
    (W_syn ^ 3 ≥ 3 * r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hMone
    subst hMone
    have hWbatch' : W_batch ≥ B + G := by simpa using hWbatch
    have hWavg' : W_avg ≥ W_batch := by simpa using hWavg
    exact H3_batch_single B G r W_batch W_avg hBG hWbatch' hWavg'
  · exact H3_joint M W_search W_syn r hpair hWsyn
  · exact H3_independent M W_search W_syn r hind hWsyn

/-- Main theorem of reduction wave R1118, Step 3. -/
theorem main
    (M B G r W_batch W_avg W_search W_syn : ℕ)
    (hM : M ≥ 1)
    (hBG : B * G ≥ r)
    (hWbatch : W_batch ≥ B + M * G)
    (hWavg : M * W_avg ≥ W_batch)
    (hpair : r ≤ (M + W_search) ^ 2)
    (hWsyn : W_syn ≥ M + W_search)
    (hind : r ≤ M * W_search ^ 2) :
    ((M = 1) → (W_batch ^ 2 ≥ 4 * r ∧ W_batch ^ 2 ≥ r ∧
      W_avg ^ 2 ≥ r)) ∧
    (W_syn ^ 2 ≥ r) ∧
    (W_syn ^ 3 ≥ 3 * r) :=
  H3 M B G r W_batch W_avg W_search W_syn hM hBG hWbatch hWavg hpair hWsyn hind

/-- Semantic barrier form: amortized multi-target gains vanish at `M = 1`,
and synthetic-target randomization obeys the square and cubic work floors. -/
theorem barrier
    (M B G r W_batch W_avg W_search W_syn : ℕ)
    (hM : M ≥ 1)
    (hBG : B * G ≥ r)
    (hWbatch : W_batch ≥ B + M * G)
    (hWavg : M * W_avg ≥ W_batch)
    (hpair : r ≤ (M + W_search) ^ 2)
    (hWsyn : W_syn ≥ M + W_search)
    (hind : r ≤ M * W_search ^ 2) :
    ((M = 1) → (W_batch ^ 2 ≥ 4 * r ∧ W_batch ^ 2 ≥ r ∧
      W_avg ^ 2 ≥ r)) ∧
    (W_syn ^ 2 ≥ r) ∧
    (W_syn ^ 3 ≥ 3 * r) :=
  main M B G r W_batch W_avg W_search W_syn hM hBG hWbatch hWavg hpair hWsyn hind

end ECDLP.R1118

-- Endpoint abbreviations matching task names `ECDLP.R1118.H3` and
-- `ECDLP.R1118.main`.
theorem ECDLP_R1118_H3
    (M B G r W_batch W_avg W_search W_syn : ℕ)
    (hM : M ≥ 1)
    (hBG : B * G ≥ r)
    (hWbatch : W_batch ≥ B + M * G)
    (hWavg : M * W_avg ≥ W_batch)
    (hpair : r ≤ (M + W_search) ^ 2)
    (hWsyn : W_syn ≥ M + W_search)
    (hind : r ≤ M * W_search ^ 2) :
    ((M = 1) → (W_batch ^ 2 ≥ 4 * r ∧ W_batch ^ 2 ≥ r ∧
      W_avg ^ 2 ≥ r)) ∧
    (W_syn ^ 2 ≥ r) ∧
    (W_syn ^ 3 ≥ 3 * r) :=
  ECDLP.R1118.H3 M B G r W_batch W_avg W_search W_syn hM hBG hWbatch hWavg hpair hWsyn hind

theorem ECDLP_R1118_main
    (M B G r W_batch W_avg W_search W_syn : ℕ)
    (hM : M ≥ 1)
    (hBG : B * G ≥ r)
    (hWbatch : W_batch ≥ B + M * G)
    (hWavg : M * W_avg ≥ W_batch)
    (hpair : r ≤ (M + W_search) ^ 2)
    (hWsyn : W_syn ≥ M + W_search)
    (hind : r ≤ M * W_search ^ 2) :
    ((M = 1) → (W_batch ^ 2 ≥ 4 * r ∧ W_batch ^ 2 ≥ r ∧
      W_avg ^ 2 ≥ r)) ∧
    (W_syn ^ 2 ≥ r) ∧
    (W_syn ^ 3 ≥ 3 * r) :=
  ECDLP.R1118.main M B G r W_batch W_avg W_search W_syn hM hBG hWbatch hWavg hpair hWsyn hind

import Mathlib

/-!
# T-7693: Cheon / Brown-Gallant `d = 2` Auxiliary-Input ECDLP Collision Recovery & Exact Cost

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only, no `native_decide`
or `#` commands) of the Brown-Gallant (2004) / Cheon (2006) `d = 2` auxiliary-input discrete
logarithm collision algorithm over `ZMod r` (`r` prime) and any `ZMod r`-module `G` (e.g., a
prime-order elliptic curve subgroup `E(F_p)[r]`).

Given base point `P ≠ 0`, target `Q = a • P`, and quadratic auxiliary input `R = (a^2) • P`:
1. **Baby/Giant Point Identities & Incremental Recurrences**:
   - `babyPoint P Q R j = R - (2 * j) • Q + (j^2) • P = ((a - j)^2) • P` (`babyPoint_eq_sq_smul`).
   - `giantPoint P u i = ((i * u)^2) • P`.
   - Exact O(1)-per-step incremental recurrences `babyPoint_succ` and `giantPoint_succ`.
2. **Product Factorization & Recovery Soundness**:
   - `collision_iff_product_zero`: `babyPoint P Q R j = giantPoint P u i ↔ (a - j - i*u)*(a - j + i*u) = 0`.
   - `collision_determines_a`: every collision forces `a = j + i*u ∨ a = j - i*u` in `ZMod r`.
   - `collision_candidate_set_spec`: the 2-element candidate set `{j + i*u, j - i*u}` always contains
     `a` and has cardinality `≤ 2` (at most 1 false sign candidate per collision).
3. **One-Branch Completeness & Exact Cost (`u = ceilSqrt r = ⌈√r⌉`)**:
   - `le_ceilSqrt_sq` and `ceilSqrt_le_of_sq_ge`: exact specification of `ceilSqrt r`.
   - `oneBranch_completeness`: for every `a < r`, the Euclidean split `i = a / u < u`, `j = a % u < u`
     produces `babyPoint P Q R j = giantPoint P u i` with `a = j + i*u`.
   - `oneBranch_cost_le`: total table size `2 * ceilSqrt r`, non-trivial evaluations
     `2 * (ceilSqrt r - 1) ≤ 2 * ceilSqrt r` (and with 2 verification checks, `≤ 2 * ceilSqrt r + 2`).
4. **Two-Branch `±` Variant Completeness & Exact Cost (`u = ceilSqrtHalf r = ⌈√(r/2)⌉`)**:
   - `le_two_mul_ceilSqrtHalf_sq` and `ceilSqrtHalf_le_of_two_mul_sq_ge`: exact specification of
     `ceilSqrtHalf r = ceilSqrt ((r + 1) / 2)`.
   - `twoBranch_completeness`: for every `a < r`, there exist `i ≤ u` and `j < u` with
     `babyPoint P Q R j = giantPoint P u i` (via `a = j + i*u` for `a < u^2`, and
     `a ≡ j - i*u (mod r)` for `u^2 ≤ a < r`).
   - `twoBranch_cost_le`: non-trivial evaluations `(u - 1) + u = 2 * u - 1 ≤ 2 * ceilSqrtHalf r`,
     full table size `2 * ceilSqrtHalf r + 1`.
5. **Exact Characterization & Cardinality Bounds on Collisions / Spurious Collisions**:
   - `collidingPairs_eq_union`: exact decomposition into `+`-branch and `-`-branch index pairs.
   - `plusPairs_card_le`, `minusPairs_card_le`, and `collidingPairs_card_le`: whenever `M * u ≤ k * r`,
     there are at most `k` solutions on each branch and at most `2 * k` total colliding pairs.
   - `collidingPairs_card_le_two_of_le`: when `M * u ≤ r`, at most 2 total colliding pairs (≤ 1 spurious).
   - `oneBranch_collidingPairs_card_le_four` & `twoBranch_collidingPairs_card_le_four`: for every
     prime `r`, both the full `⌈√r⌉` table and the full `⌈√(r/2)⌉` table have at most **4** total
     colliding index pairs (at most 3 beyond the canonical split).

Scope: auxiliary-input (`(P, [a]P, [a^2]P)`) ECDLP collision analysis; makes no sub-`√r` claim for
standard `(P, [a]P)` ECDLP without auxiliary inputs.
-/

namespace ECDLP.CheonD2

/-! ### Exact Integer Ceilings `ceilSqrt r = ⌈√r⌉` and `ceilSqrtHalf r = ⌈√(r/2)⌉` -/

/-- Exact integer ceiling `⌈√r⌉`. -/
def ceilSqrt (r : ℕ) : ℕ :=
  if (Nat.sqrt r) ^ 2 = r then Nat.sqrt r else Nat.sqrt r + 1

/-- Exact integer ceiling `⌈√(r/2)⌉`, characterized as the least `u` with `r ≤ 2 * u^2`. -/
def ceilSqrtHalf (r : ℕ) : ℕ :=
  ceilSqrt ((r + 1) / 2)

theorem le_ceilSqrt_sq (r : ℕ) : r ≤ (ceilSqrt r) ^ 2 := by
  unfold ceilSqrt
  split_ifs with h
  · exact h.ge
  · have hlt : r < (Nat.sqrt r + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt r
      nlinarith
    exact hlt.le

theorem ceilSqrt_le_of_sq_ge {r k : ℕ} (hk : r ≤ k ^ 2) : ceilSqrt r ≤ k := by
  unfold ceilSqrt
  split_ifs with h
  · have hsq : (Nat.sqrt r) ^ 2 ≤ k ^ 2 := by rw [h]; exact hk
    nlinarith
  · have hlt : (Nat.sqrt r) ^ 2 < r := lt_of_le_of_ne (by simpa [sq] using Nat.sqrt_le r) h
    have hlt2 : (Nat.sqrt r) ^ 2 < k ^ 2 := lt_of_lt_of_le hlt hk
    have hsk : Nat.sqrt r < k := by nlinarith
    omega

theorem ceilSqrt_pos {r : ℕ} (hr : 0 < r) : 0 < ceilSqrt r := by
  have h := le_ceilSqrt_sq r
  by_contra h0
  push Not at h0
  have hz : ceilSqrt r = 0 := Nat.eq_zero_of_le_zero h0
  rw [hz] at h
  omega

theorem pred_ceilSqrt_sq_lt {r : ℕ} (hr : 0 < r) : (ceilSqrt r - 1) ^ 2 < r := by
  have hpos : 0 < ceilSqrt r := ceilSqrt_pos hr
  by_contra hge
  push Not at hge
  have hle := ceilSqrt_le_of_sq_ge hge
  omega

theorem ceilSqrt_sq_le_two_mul {r : ℕ} (hr : 0 < r) : (ceilSqrt r) ^ 2 ≤ 2 * r := by
  set u := ceilSqrt r
  have hpos : 0 < u := ceilSqrt_pos hr
  have hlt : (u - 1) ^ 2 < r := pred_ceilSqrt_sq_lt hr
  have hge : (u - 1) ^ 2 + 1 ≤ r := hlt
  have hident : 2 * ((u - 1) ^ 2 + 1) = u ^ 2 + (if u ≥ 2 then (u - 2) ^ 2 else 1) := by
    rcases (show u = 1 ∨ u ≥ 2 by omega) with hu1 | hu2
    · rw [hu1]; norm_num
    · have : u = (u - 2) + 2 := by omega
      have h1 : u - 1 = (u - 2) + 1 := by omega
      simp [hu2]
      rw [h1]
      nth_rw 2 [this]
      ring
  have hnonneg : u ^ 2 ≤ 2 * ((u - 1) ^ 2 + 1) := by
    rw [hident]
    exact Nat.le_add_right _ _
  omega

theorem le_two_mul_ceilSqrtHalf_sq (r : ℕ) : r ≤ 2 * (ceilSqrtHalf r) ^ 2 := by
  have h := le_ceilSqrt_sq ((r + 1) / 2)
  change (r + 1) / 2 ≤ (ceilSqrtHalf r) ^ 2 at h
  omega

theorem ceilSqrtHalf_le_of_two_mul_sq_ge {r k : ℕ} (hk : r ≤ 2 * k ^ 2) :
    ceilSqrtHalf r ≤ k := by
  unfold ceilSqrtHalf
  apply ceilSqrt_le_of_sq_ge
  omega

theorem ceilSqrtHalf_pos {r : ℕ} (hr : 0 < r) : 0 < ceilSqrtHalf r := by
  unfold ceilSqrtHalf
  exact ceilSqrt_pos (by omega)

theorem ceilSqrtHalf_le_ceilSqrt (r : ℕ) : ceilSqrtHalf r ≤ ceilSqrt r := by
  apply ceilSqrtHalf_le_of_two_mul_sq_ge
  have h := le_ceilSqrt_sq r
  omega

theorem ceilSqrtHalf_mul_succ_le_two_mul {r : ℕ} (hr : 2 ≤ r) :
    (ceilSqrtHalf r + 1) * ceilSqrtHalf r ≤ 2 * r := by
  set u := ceilSqrtHalf r with hu_def
  have hpos : 0 < u := ceilSqrtHalf_pos (by omega)
  by_cases hu : u ≤ 2
  · rcases (show u = 1 ∨ u = 2 by omega) with hu1 | hu2
    · rw [hu1]; omega
    · by_cases hr2 : r = 2
      · subst hr2
        have h1 : ceilSqrtHalf 2 = 1 := by decide
        omega
      · rw [hu2]; omega
  · have hu3 : 3 ≤ u := by omega
    set t := (u - 1) ^ 2 with ht_def
    have hlt : t < (r + 1) / 2 := pred_ceilSqrt_sq_lt (by omega)
    have h2r : 2 * t ≤ r := by omega
    have haux : (u + 1) * u ≤ 4 * t := by
      rw [ht_def]
      have : u = (u - 3) + 3 := by omega
      have h1 : u - 1 = (u - 3) + 2 := by omega
      rw [h1]
      nth_rw 1 [this]
      nth_rw 2 [this]
      nlinarith
    omega

/-! ### Group-Level Baby/Giant Table Definitions and Algebraic Identities -/

section GroupTheory

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G] [Module (ZMod r) G]

/-- Baby-step point `B_j = R - (2j) • Q + (j^2) • P` in a `ZMod r`-module `G`. -/
def babyPoint (r : ℕ) [Module (ZMod r) G] (P Q R : G) (j : ℕ) : G :=
  R - (2 * (j : ZMod r)) • Q + ((j : ZMod r) ^ 2) • P

/-- Giant-step point `C_i = ((i * u)^2) • P` in a `ZMod r`-module `G`. -/
def giantPoint (r : ℕ) [Module (ZMod r) G] (P : G) (u i : ℕ) : G :=
  (((i : ZMod r) * (u : ZMod r)) ^ 2) • P

/-- Fundamental baby-step identity: when `Q = a • P` and `R = (a^2) • P`,
`B_j = ((a - j)^2) • P`. -/
theorem babyPoint_eq_sq_smul (P : G) (a : ZMod r) (j : ℕ) :
    babyPoint r P (a • P) ((a ^ 2) • P) j = ((a - (j : ZMod r)) ^ 2) • P := by
  unfold babyPoint
  rw [smul_smul, ← sub_smul, ← add_smul]
  congr 1
  ring

/-- Exact O(1)-operation incremental recurrence for `B_{j+1}` from `B_j`:
`B_{j+1} = B_j - 2 • Q + (2j + 1) • P`. -/
theorem babyPoint_succ (P Q R : G) (j : ℕ) :
    babyPoint r P Q R (j + 1) =
      babyPoint r P Q R j - (2 : ZMod r) • Q + (2 * (j : ZMod r) + 1) • P := by
  unfold babyPoint
  push_cast
  have hQ : (2 * ((j : ZMod r) + 1)) • Q = (2 * (j : ZMod r)) • Q + (2 : ZMod r) • Q := by
    rw [← add_smul]
    congr 1
    ring
  have hP : (((j : ZMod r) + 1) ^ 2) • P =
      ((j : ZMod r) ^ 2) • P + (2 * (j : ZMod r) + 1) • P := by
    rw [← add_smul]
    congr 1
    ring
  rw [hQ, hP]
  abel

/-- Exact O(1)-operation incremental recurrence for `C_{i+1}` from `C_i`:
`C_{i+1} = C_i + ((2i + 1) * u^2) • P`. -/
theorem giantPoint_succ (P : G) (u i : ℕ) :
    giantPoint r P u (i + 1) =
      giantPoint r P u i + ((2 * (i : ZMod r) + 1) * (u : ZMod r) ^ 2) • P := by
  unfold giantPoint
  push_cast
  rw [← add_smul]
  congr 1
  ring

/-- Base-case initializations: `B_0 = R` and `C_0 = 0` (zero extra point operations). -/
theorem babyPoint_zero (P Q R : G) : babyPoint r P Q R 0 = R := by
  simp [babyPoint]

theorem giantPoint_zero (P : G) (u : ℕ) : giantPoint r P u 0 = 0 := by
  simp [giantPoint]

/-- Scalar-multiplication injectivity on `ZMod r` (`r` prime) for any nonzero `P : G`. -/
theorem smul_injective_of_ne_zero {P : G} (hP : P ≠ 0) {c₁ c₂ : ZMod r}
    (h : c₁ • P = c₂ • P) : c₁ = c₂ := by
  have hsub : (c₁ - c₂) • P = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp hsub with hc | hp
  · exact sub_eq_zero.mp hc
  · exact absurd hp hP

/-- Exact two-factor product characterization of a baby/giant collision `B_j = C_i`:
`B_j = C_i ↔ (a - j - i*u) * (a - j + i*u) = 0` in `ZMod r`. -/
theorem collision_iff_product_zero {P : G} (hP : P ≠ 0) (a : ZMod r) (u i j : ℕ) :
    babyPoint r P (a • P) ((a ^ 2) • P) j = giantPoint r P u i ↔
      (a - (j : ZMod r) - (i : ZMod r) * (u : ZMod r)) *
        (a - (j : ZMod r) + (i : ZMod r) * (u : ZMod r)) = 0 := by
  rw [babyPoint_eq_sq_smul, giantPoint]
  constructor
  · intro h
    have hsq : (a - (j : ZMod r)) ^ 2 = ((i : ZMod r) * (u : ZMod r)) ^ 2 :=
      smul_injective_of_ne_zero hP h
    linear_combination hsq
  · intro hprod
    have hsq : (a - (j : ZMod r)) ^ 2 = ((i : ZMod r) * (u : ZMod r)) ^ 2 := by
      linear_combination hprod
    rw [hsq]

/-- Soundness of collision recovery: any collision `B_j = C_i` determines `a mod r` as
`j + i*u` or `j - i*u` in `ZMod r`. -/
theorem collision_determines_a {P : G} (hP : P ≠ 0) (a : ZMod r) (u i j : ℕ)
    (hcol : babyPoint r P (a • P) ((a ^ 2) • P) j = giantPoint r P u i) :
    a = (j : ZMod r) + (i : ZMod r) * (u : ZMod r) ∨
      a = (j : ZMod r) - (i : ZMod r) * (u : ZMod r) := by
  have hprod := (collision_iff_product_zero hP a u i j).mp hcol
  rcases mul_eq_zero.mp hprod with h1 | h2
  · left; linear_combination h1
  · right; linear_combination h2

/-- Converse: either branch `a = j + i*u` or `a = j - i*u` produces a collision `B_j = C_i`. -/
theorem collision_of_a_eq_pm (P : G) (a : ZMod r) (u i j : ℕ)
    (h : a = (j : ZMod r) + (i : ZMod r) * (u : ZMod r) ∨
      a = (j : ZMod r) - (i : ZMod r) * (u : ZMod r)) :
    babyPoint r P (a • P) ((a ^ 2) • P) j = giantPoint r P u i := by
  rw [babyPoint_eq_sq_smul, giantPoint]
  congr 1
  rcases h with h1 | h2
  · rw [h1]; ring
  · rw [h2]; ring

/-- Candidate-level spurious bound: every collision `B_j = C_i` yields a candidate set
`{j + i*u, j - i*u}` of size `≤ 2` containing the true scalar `a` (hence at most 1 false
sign candidate per collision). -/
theorem collision_candidate_set_spec {P : G} (hP : P ≠ 0) (a : ZMod r) (u i j : ℕ)
    (hcol : babyPoint r P (a • P) ((a ^ 2) • P) j = giantPoint r P u i) :
    let cands : Finset (ZMod r) :=
      {(j : ZMod r) + (i : ZMod r) * (u : ZMod r),
       (j : ZMod r) - (i : ZMod r) * (u : ZMod r)}
    a ∈ cands ∧ cands.card ≤ 2 ∧ (cands.erase a).card ≤ 1 := by
  intro cands
  have hmem : a ∈ cands := by
    simp only [cands, Finset.mem_insert, Finset.mem_singleton]
    exact collision_determines_a hP a u i j hcol
  have hcard : cands.card ≤ 2 := Finset.card_le_two
  have herase : (cands.erase a).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hmem]
    omega
  exact ⟨hmem, hcard, herase⟩

/-! ### Part 1: One-Branch Completeness and Cost (`u = ceilSqrt r`) -/

/-- One-branch completeness: for any `a < r` and `u = ceilSqrt r`, the canonical Euclidean
split `i = a / u`, `j = a % u` satisfies `i < u`, `j < u`, `a = i * u + j`, and produces a
collision `B_j = C_i`. -/
theorem oneBranch_completeness (P : G) (a : ℕ) (ha : a < r) :
    let u := ceilSqrt r
    let i := a / u
    let j := a % u
    i < u ∧ j < u ∧ a = i * u + j ∧
      babyPoint r P ((a : ZMod r) • P) (((a : ZMod r) ^ 2) • P) j = giantPoint r P u i := by
  have hrpos : 0 < r := (Fact.out : Nat.Prime r).pos
  have hu : 0 < ceilSqrt r := ceilSqrt_pos hrpos
  have hsq : r ≤ (ceilSqrt r) ^ 2 := le_ceilSqrt_sq r
  have ha_sq : a < ceilSqrt r * ceilSqrt r := by
    have : (ceilSqrt r) ^ 2 = ceilSqrt r * ceilSqrt r := sq (ceilSqrt r)
    omega
  have hi : a / ceilSqrt r < ceilSqrt r := Nat.div_lt_of_lt_mul ha_sq
  have hj : a % ceilSqrt r < ceilSqrt r := Nat.mod_lt a hu
  have hsplit : a = a / ceilSqrt r * ceilSqrt r + a % ceilSqrt r := by
    have := Nat.div_add_mod a (ceilSqrt r)
    linarith
  refine ⟨hi, hj, hsplit, ?_⟩
  apply collision_of_a_eq_pm
  left
  have hcast : (a : ZMod r) = ((a / ceilSqrt r * ceilSqrt r + a % ceilSqrt r : ℕ) : ZMod r) := by
    congr 1
  rw [hcast]
  push_cast
  ring

/-- One-branch cost lemma: building `{B_0..B_{u-1}}` and `{C_0..C_{u-1}}` has total table size
`2 * ceilSqrt r`, requires `2 * (ceilSqrt r - 1) ≤ 2 * ceilSqrt r` non-trivial step evaluations
(since `B_0 = R` and `C_0 = 0`), and at most `2 * ceilSqrt r + 2` operations including both
candidate verification checks. -/
theorem oneBranch_cost_le (r : ℕ) :
    let u := ceilSqrt r
    let tableEntries := u + u
    let nontrivialStepOps := (u - 1) + (u - 1)
    let totalWithVerify := nontrivialStepOps + 2
    tableEntries = 2 * ceilSqrt r ∧
      nontrivialStepOps ≤ 2 * ceilSqrt r ∧
      totalWithVerify ≤ 2 * ceilSqrt r + 2 := by
  dsimp only
  omega

/-! ### Part 2: Two-Branch `±` Variant Completeness and Cost (`u = ceilSqrtHalf r`) -/

/-- Two-branch `±` completeness: with `u = ceilSqrtHalf r = ⌈√(r/2)⌉` (`r ≤ 2 * u^2`),
every `a < r` produces a collision `B_j = C_i` with `0 ≤ j < u` and `0 ≤ i ≤ u`:
- If `a < u^2`: `+` branch `i = a / u < u`, `j = a % u < u`, `a = j + i*u`.
- If `u^2 ≤ a < r`: `-` branch with `m = r - a ∈ [1, u^2]`, `i = (m - 1) / u + 1 ∈ [1, u]`,
  `j = u - 1 - (m - 1) % u ∈ [0, u - 1]`, giving `a ≡ j - i*u (mod r)`. -/
theorem twoBranch_completeness (P : G) (a : ℕ) (ha : a < r) :
    let u := ceilSqrtHalf r
    ∃ i j : ℕ, i ≤ u ∧ j < u ∧
      babyPoint r P ((a : ZMod r) • P) (((a : ZMod r) ^ 2) • P) j = giantPoint r P u i := by
  set u := ceilSqrtHalf r
  have hrpos : 0 < r := (Fact.out : Nat.Prime r).pos
  have hu : 0 < u := ceilSqrtHalf_pos hrpos
  have h2sq : r ≤ 2 * u ^ 2 := le_two_mul_ceilSqrtHalf_sq r
  by_cases hlt : a < u ^ 2
  · have ha_sq : a < u * u := by simpa [sq] using hlt
    refine ⟨a / u, a % u, (Nat.div_lt_of_lt_mul ha_sq).le, Nat.mod_lt a hu, ?_⟩
    apply collision_of_a_eq_pm
    left
    have hsplit : a = a / u * u + a % u := by
      have := Nat.div_add_mod a u
      linarith
    have hcast : (a : ZMod r) = ((a / u * u + a % u : ℕ) : ZMod r) := by congr 1
    rw [hcast]
    push_cast
    ring
  · push Not at hlt
    set m := r - a with hm_def
    have hm_pos : 1 ≤ m := by omega
    have hm_le : m ≤ u ^ 2 := by omega
    have hm1_lt : m - 1 < u * u := by
      have : u ^ 2 = u * u := sq u
      omega
    set q := (m - 1) / u
    set s := (m - 1) % u
    have hq_lt : q < u := Nat.div_lt_of_lt_mul hm1_lt
    have hs_lt : s < u := Nat.mod_lt (m - 1) hu
    refine ⟨q + 1, u - 1 - s, by omega, by omega, ?_⟩
    apply collision_of_a_eq_pm
    right
    have hdm : u * q + s = m - 1 := Nat.div_add_mod (m - 1) u
    have hnat : a + (q + 1) * u = r + (u - 1 - s) := by
      have h1 : (q + 1) * u = u * q + u := by ring
      have h2 : u = (u - 1 - s) + s + 1 := by omega
      omega
    have hcast : ((a + (q + 1) * u : ℕ) : ZMod r) = ((r + (u - 1 - s) : ℕ) : ZMod r) := by
      congr 1
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_add] at hcast
    linear_combination hcast

/-- Two-branch `±` cost lemma: building `{B_0..B_{u-1}}` and `{C_0..C_u}` with `u = ceilSqrtHalf r`
requires `(u - 1) + u = 2 * u - 1 ≤ 2 * ceilSqrtHalf r` non-trivial step evaluations (since
`B_0 = R` and `C_0 = 0`), has full table size `2 * ceilSqrtHalf r + 1`, and never exceeds
the one-branch size `2 * ceilSqrt r`. -/
theorem twoBranch_cost_le (r : ℕ) (hr : 0 < r) :
    let u := ceilSqrtHalf r
    let nontrivialStepOps := (u - 1) + u
    let tableEntries := u + (u + 1)
    nontrivialStepOps = 2 * ceilSqrtHalf r - 1 ∧
      nontrivialStepOps ≤ 2 * ceilSqrtHalf r ∧
      tableEntries = 2 * ceilSqrtHalf r + 1 ∧
      nontrivialStepOps ≤ 2 * ceilSqrt r := by
  have hu : 0 < ceilSqrtHalf r := ceilSqrtHalf_pos hr
  have hle : ceilSqrtHalf r ≤ ceilSqrt r := ceilSqrtHalf_le_ceilSqrt r
  dsimp only
  omega

/-! ### Part 3: Exact Characterization & Cardinality Bounds on Spurious Collisions -/

/-- Set of colliding index pairs `(i, j) ∈ [0, M) × [0, u)` where `B_j = C_i`. -/
noncomputable def collidingPairs (r : ℕ) [Module (ZMod r) G] (P : G) (a : ZMod r) (u M : ℕ) :
    Finset (ℕ × ℕ) :=
  letI := Classical.decEq G
  (Finset.range M ×ˢ Finset.range u).filter fun p =>
    babyPoint r P (a • P) ((a ^ 2) • P) p.2 = giantPoint r P u p.1

/-- Set of `+`-branch pairs `(i, j) ∈ [0, M) × [0, u)` with `j + i*u = a` in `ZMod r`. -/
def plusPairs (r : ℕ) (a : ZMod r) (u M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range M ×ˢ Finset.range u).filter fun p =>
    (p.2 : ZMod r) + (p.1 : ZMod r) * (u : ZMod r) = a

/-- Set of `-`-branch pairs `(i, j) ∈ [0, M) × [0, u)` with `j - i*u = a` in `ZMod r`. -/
def minusPairs (r : ℕ) (a : ZMod r) (u M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range M ×ˢ Finset.range u).filter fun p =>
    (p.2 : ZMod r) - (p.1 : ZMod r) * (u : ZMod r) = a

/-- Exact characterization of all colliding index pairs via the two-factor product identity:
`collidingPairs = plusPairs ∪ minusPairs`. -/
theorem collidingPairs_eq_union {P : G} (hP : P ≠ 0) (a : ZMod r) (u M : ℕ) :
    collidingPairs r P a u M = plusPairs r a u M ∪ minusPairs r a u M := by
  ext ⟨i, j⟩
  simp only [collidingPairs, plusPairs, minusPairs, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hmem, hcol⟩
    rcases collision_determines_a hP a u i j hcol with h1 | h2
    · left; exact ⟨hmem, h1.symm⟩
    · right; exact ⟨hmem, h2.symm⟩
  · rintro (⟨hmem, h1⟩ | ⟨hmem, h2⟩)
    · exact ⟨hmem, collision_of_a_eq_pm P a u i j (Or.inl h1.symm)⟩
    · exact ⟨hmem, collision_of_a_eq_pm P a u i j (Or.inr h2.symm)⟩

/-- Helper: Euclidean uniqueness for `i * u + j`. -/
private theorem nat_mul_add_inj {u i₁ j₁ i₂ j₂ : ℕ}
    (hj₁ : j₁ < u) (hj₂ : j₂ < u) (h : i₁ * u + j₁ = i₂ * u + j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hu : 0 < u := Nat.pos_of_ne_zero (by omega)
  have hd₁ : (i₁ * u + j₁) / u = i₁ := by
    rw [mul_comm i₁ u, Nat.mul_add_div hu, Nat.div_eq_of_lt hj₁, add_zero]
  have hd₂ : (i₂ * u + j₂) / u = i₂ := by
    rw [mul_comm i₂ u, Nat.mul_add_div hu, Nat.div_eq_of_lt hj₂, add_zero]
  have hi : i₁ = i₂ := by rw [← hd₁, h, hd₂]
  exact ⟨hi, by subst hi; omega⟩

/-- Exact cardinality bound for `+`-branch solutions: whenever `M * u ≤ k * r`,
`(plusPairs r a u M).card ≤ k`. -/
theorem plusPairs_card_le (a : ZMod r) {u M k : ℕ} (hMu : M * u ≤ k * r) :
    (plusPairs r a u M).card ≤ k := by
  have hr : 0 < r := (Fact.out : Nat.Prime r).pos
  have : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let g : ℕ × ℕ → ℕ := fun p => (p.1 * u + p.2) / r
  calc
    (plusPairs r a u M).card ≤ (Finset.range k).card := by
      apply Finset.card_le_card_of_injOn g
      · intro p hp
        simp only [Finset.mem_coe, plusPairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hp
        rcases hp with ⟨⟨hp1, hp2⟩, _⟩
        simp only [Finset.mem_coe, Finset.mem_range, g]
        have hlt : p.1 * u + p.2 < k * r := by
          have h1 : p.1 * u + p.2 < (p.1 + 1) * u := by nlinarith
          have h2 : (p.1 + 1) * u ≤ M * u := Nat.mul_le_mul_right u hp1
          omega
        exact Nat.div_lt_of_lt_mul (by linarith)
      · intro p hp q hq hgpq
        simp only [Finset.mem_coe, plusPairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hp hq
        rcases hp with ⟨⟨hp1, hp2⟩, hpa⟩
        rcases hq with ⟨⟨hq1, hq2⟩, hqa⟩
        have hcast : ((p.1 * u + p.2 : ℕ) : ZMod r) = ((q.1 * u + q.2 : ℕ) : ZMod r) := by
          push_cast
          linear_combination hpa - hqa
        have hmod : (p.1 * u + p.2) % r = (q.1 * u + q.2) % r := by
          have hv := congrArg ZMod.val hcast
          rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
        have hdiv : (p.1 * u + p.2) / r = (q.1 * u + q.2) / r := hgpq
        have heq : p.1 * u + p.2 = q.1 * u + q.2 := by
          rw [← Nat.div_add_mod (p.1 * u + p.2) r, ← Nat.div_add_mod (q.1 * u + q.2) r,
            hdiv, hmod]
        obtain ⟨hi, hj⟩ := nat_mul_add_inj hp2 hq2 heq
        exact Prod.ext hi hj
    _ = k := Finset.card_range k

/-- Exact cardinality bound for `-`-branch solutions: whenever `M * u ≤ k * r`,
`(minusPairs r a u M).card ≤ k`. -/
theorem minusPairs_card_le (a : ZMod r) {u M k : ℕ} (hMu : M * u ≤ k * r) :
    (minusPairs r a u M).card ≤ k := by
  have hr : 0 < r := (Fact.out : Nat.Prime r).pos
  have : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let h : ℕ × ℕ → ℕ := fun p => (M - 1 - p.1) * u + p.2
  let g : ℕ × ℕ → ℕ := fun p => h p / r
  calc
    (minusPairs r a u M).card ≤ (Finset.range k).card := by
      apply Finset.card_le_card_of_injOn g
      · intro p hp
        simp only [Finset.mem_coe, minusPairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hp
        rcases hp with ⟨⟨hp1, hp2⟩, _⟩
        simp only [Finset.mem_coe, Finset.mem_range, g, h]
        have hlt : (M - 1 - p.1) * u + p.2 < k * r := by
          have h1 : (M - 1 - p.1) * u + p.2 < (M - 1 - p.1 + 1) * u := by nlinarith
          have h2 : (M - 1 - p.1 + 1) * u ≤ M * u := Nat.mul_le_mul_right u (by omega)
          omega
        exact Nat.div_lt_of_lt_mul (by linarith)
      · intro p hp q hq hgpq
        simp only [Finset.mem_coe, minusPairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hp hq
        rcases hp with ⟨⟨hp1, hp2⟩, hpa⟩
        rcases hq with ⟨⟨hq1, hq2⟩, hqa⟩
        have hM1p : ((M - 1 - p.1 : ℕ) : ZMod r) = ((M - 1 : ℕ) : ZMod r) - (p.1 : ZMod r) := by
          rw [Nat.cast_sub (by omega)]
        have hM1q : ((M - 1 - q.1 : ℕ) : ZMod r) = ((M - 1 : ℕ) : ZMod r) - (q.1 : ZMod r) := by
          rw [Nat.cast_sub (by omega)]
        have hcast : ((h p : ℕ) : ZMod r) = ((h q : ℕ) : ZMod r) := by
          dsimp only [h]
          push_cast
          rw [hM1p, hM1q]
          linear_combination hpa - hqa
        have hmod : h p % r = h q % r := by
          have hv := congrArg ZMod.val hcast
          rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
        have hdiv : h p / r = h q / r := hgpq
        have heq : (M - 1 - p.1) * u + p.2 = (M - 1 - q.1) * u + q.2 := by
          change h p = h q
          rw [← Nat.div_add_mod (h p) r, ← Nat.div_add_mod (h q) r, hdiv, hmod]
        obtain ⟨hi', hj⟩ := nat_mul_add_inj hp2 hq2 heq
        have hi : p.1 = q.1 := by omega
        exact Prod.ext hi hj
    _ = k := Finset.card_range k

/-- Master collision-count bound: whenever `M * u ≤ k * r`, the total number of colliding
index pairs `(i, j) ∈ [0, M) × [0, u)` is at most `2 * k`. -/
theorem collidingPairs_card_le {P : G} (hP : P ≠ 0) (a : ZMod r) {u M k : ℕ}
    (hMu : M * u ≤ k * r) :
    (collidingPairs r P a u M).card ≤ 2 * k := by
  rw [collidingPairs_eq_union hP]
  calc
    (plusPairs r a u M ∪ minusPairs r a u M).card
        ≤ (plusPairs r a u M).card + (minusPairs r a u M).card := Finset.card_union_le _ _
    _ ≤ k + k := Nat.add_le_add (plusPairs_card_le a hMu) (minusPairs_card_le a hMu)
    _ = 2 * k := by ring

/-- Sub-`r` table bound: whenever `M * u ≤ r`, there are at most `2` total colliding index pairs
(at most 1 on the `+` branch and at most 1 on the `-` branch, hence at most 1 spurious pair). -/
theorem collidingPairs_card_le_two_of_le {P : G} (hP : P ≠ 0) (a : ZMod r) {u M : ℕ}
    (hMu : M * u ≤ r) :
    (collidingPairs r P a u M).card ≤ 2 := by
  have h := collidingPairs_card_le (P := P) hP a (k := 1) (by simpa using hMu)
  simpa using h

/-- Exact collision-count bound for the full one-branch table (`M = u = ceilSqrt r`):
for every prime `r`, at most `4` colliding index pairs occur (at most 3 beyond the true split). -/
theorem oneBranch_collidingPairs_card_le_four {P : G} (hP : P ≠ 0) (a : ZMod r) :
    (collidingPairs r P a (ceilSqrt r) (ceilSqrt r)).card ≤ 4 := by
  have hr : 0 < r := (Fact.out : Nat.Prime r).pos
  have hMu : ceilSqrt r * ceilSqrt r ≤ 2 * r := by
    simpa [sq] using ceilSqrt_sq_le_two_mul hr
  exact collidingPairs_card_le (P := P) hP a (k := 2) hMu

/-- Exact collision-count bound for the full two-branch `±` table (`M = u + 1`, `u = ceilSqrtHalf r`):
for every prime `r`, at most `4` colliding index pairs occur (at most 3 beyond the true split). -/
theorem twoBranch_collidingPairs_card_le_four {P : G} (hP : P ≠ 0) (a : ZMod r) :
    (collidingPairs r P a (ceilSqrtHalf r) (ceilSqrtHalf r + 1)).card ≤ 4 := by
  have hr2 : 2 ≤ r := (Fact.out : Nat.Prime r).two_le
  have hMu : (ceilSqrtHalf r + 1) * ceilSqrtHalf r ≤ 2 * r :=
    ceilSqrtHalf_mul_succ_le_two_mul hr2
  exact collidingPairs_card_le (P := P) hP a (k := 2) hMu

end GroupTheory

end ECDLP.CheonD2

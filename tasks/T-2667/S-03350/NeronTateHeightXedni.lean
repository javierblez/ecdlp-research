import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Neron-Tate Canonical Height Quadraticity, Tate Limit Convergence, & Xedni Obstruction

Standalone Lean 4 + Mathlib formalization for `T-2667` (`D-08`):
1. Abstract parallelogram-law quadratic height and Neron-Tate height pairing on any
   additive commutative group `G`:
   - `h(0) = 0`, evenness `h(-P) = h(P)`, doubling `h(2 • P) = 4 * h(P)`,
   - Exact quadratic scaling `h(n • P) = n^2 * h(P)` for all `n : ℕ` and all `n : ℤ`,
   - Torsion vanishing (`m ≠ 0 → m • P = 0 → h(P) = 0`),
   - Neron-Tate pairing `<P, Q> = (h(P + Q) - h(P) - h(Q)) / 2`: symmetry, self-evaluation
     `<P, P> = h(P)`, exact bi-additivity `<P + R, Q> = <P, Q> + <R, Q>`, and `ℤ`-bilinearity,
   - Exact binary quadratic expansion `h(a • P + b • Q) = a^2 * h(P) + 2*a*b*<P, Q> + b^2 * h(Q)`.
2. Tate's telescoping canonical-height limit `h_hat(P) = lim_{k → ∞} 4^(-k) * h(2^k • P)`
   under bounded duplication error `|h(2 • P) - 4 * h(P)| ≤ C`:
   - Exact telescoping step and Cauchy tail bound `|tateSeq h P n - tateSeq h P m| ≤ (C / 3) * 4^(-m)`,
   - `CauchySeq` convergence in `ℝ` to `canonicalHeight h P`,
   - Exact duplication scaling `canonicalHeight h (2 • P) = 4 * canonicalHeight h P`,
   - Exact naive-to-canonical bound `|canonicalHeight h P - h P| ≤ C / 3`,
   - Uniqueness of any quadratic height within `O(1)` of `h`,
   - Exact parallelogram law for `canonicalHeight h` whenever `h` satisfies an `O(1)`
     approximate parallelogram law, yielding full `ℤ`-quadraticity `canonicalHeight h (n • P) = n^2 * canonicalHeight h P`.
3. Xedni global `ℚ`-lift height-explosion obstruction:
   - Any non-torsion lift with `h_hat(P) ≥ h_min > 0` forces `h_hat(n • P) ≥ n^2 * h_min`
     and naive height `h(n • P) ≥ n^2 * h_min - C / 3`, exceeding any finite bit-length
     budget `B` once `n^2 * h_min > B + C / 3`.
-/

namespace NeronTateHeightXedni

open Filter Topology

/-! ## Part 1: Parallelogram-Law Quadratic Forms & Neron-Tate Pairing -/

section ParallelogramLaw

variable {G : Type*} [AddCommGroup G]

/-- Abstract parallelogram law on an additive commutative group `G`. -/
def SatisfiesParallelogram (h : G → ℝ) : Prop :=
  ∀ P Q : G, h (P + Q) + h (P - Q) = 2 * h P + 2 * h Q

/-- Any parallelogram-law height vanishes at the identity: `h(0) = 0`. -/
theorem para_zero {h : G → ℝ} (hp : SatisfiesParallelogram h) : h 0 = 0 := by
  have h0 := hp 0 0
  simp only [add_zero, sub_zero] at h0
  linarith

/-- Any parallelogram-law height is even: `h(-P) = h(P)`. -/
theorem para_neg {h : G → ℝ} (hp : SatisfiesParallelogram h) (P : G) : h (-P) = h P := by
  have h0 := para_zero hp
  have h1 := hp 0 P
  simp only [zero_add, zero_sub, h0] at h1
  linarith

/-- Exact doubling law: `h(2 • P) = 4 * h(P)`. -/
theorem para_two_nsmul {h : G → ℝ} (hp : SatisfiesParallelogram h) (P : G) :
    h (2 • P) = 4 * h P := by
  have h0 := para_zero hp
  have h1 := hp P P
  rw [sub_self, h0, ← two_nsmul] at h1
  linarith

/-- Exact natural-number quadratic scaling: `h(n • P) = n^2 * h(P)` for all `n : ℕ`. -/
theorem para_nsmul {h : G → ℝ} (hp : SatisfiesParallelogram h) (P : G) (n : ℕ) :
    h (n • P) = (n : ℝ) ^ 2 * h P := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
      match k with
      | 0 =>
          simp [para_zero hp]
      | 1 =>
          simp
      | m + 2 =>
          have hm1 : h ((m + 1) • P) = ((m + 1 : ℕ) : ℝ) ^ 2 * h P := ih (m + 1) (by omega)
          have hm0 : h (m • P) = (m : ℝ) ^ 2 * h P := ih m (by omega)
          have hstep := hp ((m + 1) • P) P
          have hadd : (m + 1) • P + P = (m + 2) • P := (succ_nsmul P (m + 1)).symm
          have hsub : (m + 1) • P - P = m • P := by
            rw [succ_nsmul, add_sub_cancel_right]
          rw [hadd, hsub, hm1, hm0] at hstep
          push_cast at hstep ⊢
          linarith

/-- Exact integer quadratic scaling: `h(n • P) = n^2 * h(P)` for all `n : ℤ`. -/
theorem para_zsmul {h : G → ℝ} (hp : SatisfiesParallelogram h) (P : G) (n : ℤ) :
    h (n • P) = (n : ℝ) ^ 2 * h P := by
  cases n with
  | ofNat m =>
      simp only [Int.ofNat_eq_natCast, natCast_zsmul, Int.cast_natCast]
      exact para_nsmul hp P m
  | negSucc m =>
      rw [negSucc_zsmul, para_neg hp, para_nsmul hp]
      push_cast
      ring

/-- Torsion vanishing (natural order): if `m ≠ 0` and `m • P = 0`, then `h(P) = 0`. -/
theorem para_torsion_nat_eq_zero {h : G → ℝ} (hp : SatisfiesParallelogram h) {P : G} {m : ℕ}
    (hm : m ≠ 0) (htor : m • P = 0) : h P = 0 := by
  have h1 : h (m • P) = (m : ℝ) ^ 2 * h P := para_nsmul hp P m
  rw [htor, para_zero hp] at h1
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hsq_ne : (m : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hm_ne
  exact (mul_eq_zero.mp h1.symm).resolve_left hsq_ne

/-- Torsion vanishing (integer order): if `m ≠ 0` and `m • P = 0`, then `h(P) = 0`. -/
theorem para_torsion_int_eq_zero {h : G → ℝ} (hp : SatisfiesParallelogram h) {P : G} {m : ℤ}
    (hm : m ≠ 0) (htor : m • P = 0) : h P = 0 := by
  have h1 : h (m • P) = (m : ℝ) ^ 2 * h P := para_zsmul hp P m
  rw [htor, para_zero hp] at h1
  have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hsq_ne : (m : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hm_ne
  exact (mul_eq_zero.mp h1.symm).resolve_left hsq_ne

/-- Neron-Tate bilinear height pairing `<P, Q> = (h(P + Q) - h(P) - h(Q)) / 2`. -/
noncomputable def ntPairing (h : G → ℝ) (P Q : G) : ℝ :=
  (h (P + Q) - h P - h Q) / 2

/-- Symmetry of the Neron-Tate pairing: `<P, Q> = <Q, P>`. -/
theorem ntPairing_symm (h : G → ℝ) (P Q : G) :
    ntPairing h P Q = ntPairing h Q P := by
  unfold ntPairing
  rw [add_comm P Q]
  ring

/-- Self-evaluation recovers the canonical height: `<P, P> = h(P)`. -/
theorem ntPairing_self {h : G → ℝ} (hp : SatisfiesParallelogram h) (P : G) :
    ntPairing h P P = h P := by
  unfold ntPairing
  have h2 := para_two_nsmul hp P
  rw [two_nsmul] at h2
  linarith

/-- Left zero vanishing: `<0, Q> = 0`. -/
theorem ntPairing_zero_left {h : G → ℝ} (hp : SatisfiesParallelogram h) (Q : G) :
    ntPairing h 0 Q = 0 := by
  unfold ntPairing
  rw [zero_add, para_zero hp]
  ring

/-- Right zero vanishing: `<P, 0> = 0`. -/
theorem ntPairing_zero_right {h : G → ℝ} (hp : SatisfiesParallelogram h) (P : G) :
    ntPairing h P 0 = 0 := by
  rw [ntPairing_symm]
  exact ntPairing_zero_left hp P

/-- Left negation: `<-P, Q> = -<P, Q>`. -/
theorem ntPairing_neg_left {h : G → ℝ} (hp : SatisfiesParallelogram h) (P Q : G) :
    ntPairing h (-P) Q = -ntPairing h P Q := by
  unfold ntPairing
  have h1 := hp Q P
  have hneg : h (-P) = h P := para_neg hp P
  have heq1 : Q + P = P + Q := add_comm Q P
  have heq2 : Q - P = -P + Q := by abel
  rw [heq1, heq2] at h1
  rw [hneg]
  linarith

/-- **Exact Left Additivity of the Neron-Tate Pairing**:
`<P + R, Q> = <P, Q> + <R, Q>`. -/
theorem ntPairing_add_left {h : G → ℝ} (hp : SatisfiesParallelogram h) (P R Q : G) :
    ntPairing h (P + R) Q = ntPairing h P Q + ntPairing h R Q := by
  unfold ntPairing
  have eq1 := hp (P + Q) R
  have eq2 := hp (P - R) Q
  have eq3 := hp P (R + Q)
  have eq4 := hp P R
  have h1 : P + Q + R = P + R + Q := by abel
  have h2 : P + Q - R = P - R + Q := by abel
  have h3 : P + (R + Q) = P + R + Q := by abel
  have h4 : P - (R + Q) = P - R - Q := by abel
  rw [h1, h2] at eq1
  rw [h3, h4] at eq3
  linarith

/-- **Exact Right Additivity of the Neron-Tate Pairing**:
`<P, Q + R> = <P, Q> + <P, R>`. -/
theorem ntPairing_add_right {h : G → ℝ} (hp : SatisfiesParallelogram h) (P Q R : G) :
    ntPairing h P (Q + R) = ntPairing h P Q + ntPairing h P R := by
  rw [ntPairing_symm, ntPairing_add_left hp, ntPairing_symm h Q P, ntPairing_symm h R P]

/-- Left `ℕ`-linearity of the Neron-Tate pairing: `<n • P, Q> = n * <P, Q>`. -/
theorem ntPairing_nsmul_left {h : G → ℝ} (hp : SatisfiesParallelogram h) (n : ℕ) (P Q : G) :
    ntPairing h (n • P) Q = (n : ℝ) * ntPairing h P Q := by
  induction n with
  | zero =>
      simp [ntPairing_zero_left hp]
  | succ k ih =>
      rw [succ_nsmul, ntPairing_add_left hp, ih]
      push_cast
      ring

/-- Left `ℤ`-linearity of the Neron-Tate pairing: `<n • P, Q> = n * <P, Q>`. -/
theorem ntPairing_zsmul_left {h : G → ℝ} (hp : SatisfiesParallelogram h) (n : ℤ) (P Q : G) :
    ntPairing h (n • P) Q = (n : ℝ) * ntPairing h P Q := by
  cases n with
  | ofNat m =>
      simp only [Int.ofNat_eq_natCast, natCast_zsmul, Int.cast_natCast]
      exact ntPairing_nsmul_left hp m P Q
  | negSucc m =>
      rw [negSucc_zsmul, ntPairing_neg_left hp, ntPairing_nsmul_left hp]
      push_cast
      ring

/-- Right `ℤ`-linearity of the Neron-Tate pairing: `<P, n • Q> = n * <P, Q>`. -/
theorem ntPairing_zsmul_right {h : G → ℝ} (hp : SatisfiesParallelogram h) (P Q : G) (n : ℤ) :
    ntPairing h P (n • Q) = (n : ℝ) * ntPairing h P Q := by
  rw [ntPairing_symm, ntPairing_zsmul_left hp, ntPairing_symm]

/-- Exact binary quadratic-form expansion:
`h(a • P + b • Q) = a^2 * h(P) + 2*a*b * <P, Q> + b^2 * h(Q)`. -/
theorem para_linear_comb_sq {h : G → ℝ} (hp : SatisfiesParallelogram h) (a b : ℤ) (P Q : G) :
    h (a • P + b • Q) =
      (a : ℝ) ^ 2 * h P + 2 * (a : ℝ) * (b : ℝ) * ntPairing h P Q + (b : ℝ) ^ 2 * h Q := by
  have hpair : ntPairing h (a • P) (b • Q) = (a : ℝ) * (b : ℝ) * ntPairing h P Q := by
    rw [ntPairing_zsmul_left hp, ntPairing_zsmul_right hp]
    ring
  have hdef : h (a • P + b • Q) = h (a • P) + h (b • Q) + 2 * ntPairing h (a • P) (b • Q) := by
    unfold ntPairing
    ring
  rw [hdef, para_zsmul hp, para_zsmul hp, hpair]
  ring

end ParallelogramLaw

/-! ## Part 2: Tate's Telescoping Limit Construction & Convergence -/

section TateLimit

variable {G : Type*} [AddCommGroup G]

/-- Tate's dyadic rescaling sequence `tateSeq h P k = 4^(-k) * h(2^k • P)`. -/
noncomputable def tateSeq (h : G → ℝ) (P : G) (k : ℕ) : ℝ :=
  (4 : ℝ)⁻¹ ^ k * h ((2 ^ k) • P)

/-- At `k = 0`, `tateSeq h P 0 = h P`. -/
theorem tateSeq_zero (h : G → ℝ) (P : G) : tateSeq h P 0 = h P := by
  simp [tateSeq]

/-- Scaling shift identity: `tateSeq h (2 • P) k = 4 * tateSeq h P (k + 1)`. -/
theorem tateSeq_two_nsmul (h : G → ℝ) (P : G) (k : ℕ) :
    tateSeq h (2 • P) k = 4 * tateSeq h P (k + 1) := by
  unfold tateSeq
  have hsmul : (2 ^ k) • (2 • P) = (2 ^ (k + 1)) • P := by
    rw [← mul_nsmul, ← pow_succ']
  rw [hsmul, pow_succ]
  ring

/-- Single telescoping step bound under `|h(2 • Q) - 4 * h(Q)| ≤ C`:
`|tateSeq h P (k + 1) - tateSeq h P k| ≤ C * (4 : ℝ)⁻¹ ^ (k + 1)`. -/
theorem tateSeq_step_bound {h : G → ℝ} {C : ℝ}
    (hdup : ∀ Q : G, |h (2 • Q) - 4 * h Q| ≤ C) (P : G) (k : ℕ) :
    |tateSeq h P (k + 1) - tateSeq h P k| ≤ C * (4 : ℝ)⁻¹ ^ (k + 1) := by
  unfold tateSeq
  have hsmul : (2 ^ (k + 1)) • P = 2 • ((2 ^ k) • P) := by
    rw [pow_succ, mul_nsmul]
  rw [hsmul]
  have hfactor :
      (4 : ℝ)⁻¹ ^ (k + 1) * h (2 • ((2 ^ k) • P)) - (4 : ℝ)⁻¹ ^ k * h ((2 ^ k) • P) =
        (4 : ℝ)⁻¹ ^ (k + 1) * (h (2 • ((2 ^ k) • P)) - 4 * h ((2 ^ k) • P)) := by
    rw [pow_succ]
    ring
  rw [hfactor, abs_mul]
  have hpos : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ (k + 1) := by positivity
  rw [abs_of_nonneg hpos]
  calc
    (4 : ℝ)⁻¹ ^ (k + 1) * |h (2 • ((2 ^ k) • P)) - 4 * h ((2 ^ k) • P)|
        ≤ (4 : ℝ)⁻¹ ^ (k + 1) * C := mul_le_mul_of_nonneg_left (hdup ((2 ^ k) • P)) hpos
    _ = C * (4 : ℝ)⁻¹ ^ (k + 1) := mul_comm _ _

/-- Exact geometric telescoping tail bound for `m ≤ n`:
`|tateSeq h P n - tateSeq h P m| ≤ (C / 3) * ((4 : ℝ)⁻¹ ^ m - (4 : ℝ)⁻¹ ^ n)`. -/
theorem tateSeq_tail_exact {h : G → ℝ} {C : ℝ}
    (hdup : ∀ Q : G, |h (2 • Q) - 4 * h Q| ≤ C) (P : G) {m n : ℕ} (hmn : m ≤ n) :
    |tateSeq h P n - tateSeq h P m| ≤ (C / 3) * ((4 : ℝ)⁻¹ ^ m - (4 : ℝ)⁻¹ ^ n) := by
  induction n, hmn using Nat.le_induction with
  | base =>
      simp
  | succ k hmk ih =>
      have hstep := tateSeq_step_bound hdup P k
      have htri :
          |tateSeq h P (k + 1) - tateSeq h P m| ≤
            |tateSeq h P (k + 1) - tateSeq h P k| + |tateSeq h P k - tateSeq h P m| := by
        simpa [sub_add_sub_cancel] using
          abs_add_le (tateSeq h P (k + 1) - tateSeq h P k) (tateSeq h P k - tateSeq h P m)
      have hgeom :
          C * (4 : ℝ)⁻¹ ^ (k + 1) + (C / 3) * ((4 : ℝ)⁻¹ ^ m - (4 : ℝ)⁻¹ ^ k) =
            (C / 3) * ((4 : ℝ)⁻¹ ^ m - (4 : ℝ)⁻¹ ^ (k + 1)) := by
        rw [pow_succ]
        ring
      linarith

/-- Simplified tail bound for `m ≤ n`:
`|tateSeq h P n - tateSeq h P m| ≤ (C / 3) * (4 : ℝ)⁻¹ ^ m`. -/
theorem tateSeq_tail_le {h : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hdup : ∀ Q : G, |h (2 • Q) - 4 * h Q| ≤ C) (P : G) {m n : ℕ} (hmn : m ≤ n) :
    |tateSeq h P n - tateSeq h P m| ≤ (C / 3) * (4 : ℝ)⁻¹ ^ m := by
  have hex := tateSeq_tail_exact hdup P hmn
  have hnn : (0 : ℝ) ≤ (C / 3) * (4 : ℝ)⁻¹ ^ n := by positivity
  linarith

/-- **Tate's Sequence is Cauchy**: under bounded duplication error `|h(2 • Q) - 4 * h Q| ≤ C`,
`tateSeq h P` is a Cauchy sequence in `ℝ`. -/
theorem tateSeq_cauchySeq {h : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hdup : ∀ Q : G, |h (2 • Q) - 4 * h Q| ≤ C) (P : G) :
    CauchySeq (tateSeq h P) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hbase : (0 : ℝ) ≤ (4 : ℝ)⁻¹ := by norm_num
  have hlt1 : (4 : ℝ)⁻¹ < 1 := by norm_num
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / (C + 1) by positivity) hlt1
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  have hbound : (C / 3) * (4 : ℝ)⁻¹ ^ N < ε := by
    have h1 : (C / 3) * (4 : ℝ)⁻¹ ^ N ≤ (C + 1) * (4 : ℝ)⁻¹ ^ N := by
      have hpow_nn : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ N := by positivity
      nlinarith
    have h2 : (C + 1) * (4 : ℝ)⁻¹ ^ N < (C + 1) * (ε / (C + 1)) :=
      mul_lt_mul_of_pos_left hN (by linarith)
    have h3 : (C + 1) * (ε / (C + 1)) = ε := mul_div_cancel₀ ε (by linarith)
    linarith
  rcases le_total m n with hmn | hnm
  · have hle := tateSeq_tail_le hC hdup P hmn
    have hpow : (4 : ℝ)⁻¹ ^ m ≤ (4 : ℝ)⁻¹ ^ N :=
      pow_le_pow_of_le_one hbase (le_of_lt hlt1) hm
    have hstep : (C / 3) * (4 : ℝ)⁻¹ ^ m ≤ (C / 3) * (4 : ℝ)⁻¹ ^ N :=
      mul_le_mul_of_nonneg_left hpow (by linarith)
    rw [abs_sub_comm]
    linarith
  · have hle := tateSeq_tail_le hC hdup P hnm
    have hpow : (4 : ℝ)⁻¹ ^ n ≤ (4 : ℝ)⁻¹ ^ N :=
      pow_le_pow_of_le_one hbase (le_of_lt hlt1) hn
    have hstep : (C / 3) * (4 : ℝ)⁻¹ ^ n ≤ (C / 3) * (4 : ℝ)⁻¹ ^ N :=
      mul_le_mul_of_nonneg_left hpow (by linarith)
    linarith

/-- Tate's canonical height `h_hat(P) = lim_{k → ∞} 4^(-k) * h(2^k • P)`. -/
noncomputable def canonicalHeight (h : G → ℝ) (P : G) : ℝ :=
  limUnder atTop (tateSeq h P)

/-- `tateSeq h P` converges to `canonicalHeight h P`. -/
theorem tateSeq_tendsto_canonicalHeight {h : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hdup : ∀ Q : G, |h (2 • Q) - 4 * h Q| ≤ C) (P : G) :
    Tendsto (tateSeq h P) atTop (nhds (canonicalHeight h P)) :=
  (tateSeq_cauchySeq hC hdup P).tendsto_limUnder

/-- **Exact Doubling Law for Tate's Canonical Height**:
`canonicalHeight h (2 • P) = 4 * canonicalHeight h P`. -/
theorem canonicalHeight_two_nsmul {h : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hdup : ∀ Q : G, |h (2 • Q) - 4 * h Q| ≤ C) (P : G) :
    canonicalHeight h (2 • P) = 4 * canonicalHeight h P := by
  have ht1 := tateSeq_tendsto_canonicalHeight hC hdup (2 • P)
  have ht2 := tateSeq_tendsto_canonicalHeight hC hdup P
  have ht2_shift : Tendsto (fun k => tateSeq h P (k + 1)) atTop (nhds (canonicalHeight h P)) :=
    ht2.comp (tendsto_add_atTop_nat 1)
  have ht2_mul : Tendsto (fun k => 4 * tateSeq h P (k + 1)) atTop (nhds (4 * canonicalHeight h P)) :=
    ht2_shift.const_mul 4
  have hfun : tateSeq h (2 • P) = fun k => 4 * tateSeq h P (k + 1) := by
    funext k
    exact tateSeq_two_nsmul h P k
  rw [hfun] at ht1
  exact tendsto_nhds_unique ht1 ht2_mul

/-- **Exact Naive-to-Canonical Height Error Bound**:
`|canonicalHeight h P - h P| ≤ C / 3`. -/
theorem canonicalHeight_sub_naive_le {h : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hdup : ∀ Q : G, |h (2 • Q) - 4 * h Q| ≤ C) (P : G) :
    |canonicalHeight h P - h P| ≤ C / 3 := by
  have ht := tateSeq_tendsto_canonicalHeight hC hdup P
  have ht_abs : Tendsto (fun k => |tateSeq h P k - h P|) atTop (nhds |canonicalHeight h P - h P|) :=
    (ht.sub_const (h P)).abs
  refine le_of_tendsto ht_abs (Eventually.of_forall fun k => ?_)
  have hle := tateSeq_tail_le hC hdup P (Nat.zero_le k)
  simpa [tateSeq_zero] using hle

/-- **Uniqueness of Tate's Canonical Height**:
any function `g : G → ℝ` satisfying exact doubling `g(2 • Q) = 4 * g Q` and `|g Q - h Q| ≤ B`
must equal `canonicalHeight h` identically. -/
theorem canonicalHeight_unique {h g : G → ℝ} {C B : ℝ} (hC : 0 ≤ C)
    (hdup : ∀ Q : G, |h (2 • Q) - 4 * h Q| ≤ C)
    (hg_dup : ∀ Q : G, g (2 • Q) = 4 * g Q)
    (hg_bdd : ∀ Q : G, |g Q - h Q| ≤ B) (P : G) :
    g P = canonicalHeight h P := by
  have hg_pow : ∀ k : ℕ, g ((2 ^ k) • P) = 4 ^ k * g P := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, mul_nsmul, hg_dup, ih, pow_succ]
        ring
  have hdiff_zero : Tendsto (fun k => g P - tateSeq h P k) atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun k : ℕ => B * (4 : ℝ)⁻¹ ^ k) (fun k => ?_) ?_
    · rw [Real.norm_eq_abs]
      have heq : g P - tateSeq h P k = (4 : ℝ)⁻¹ ^ k * (g ((2 ^ k) • P) - h ((2 ^ k) • P)) := by
        unfold tateSeq
        rw [hg_pow k]
        have h4 : (4 : ℝ)⁻¹ ^ k * 4 ^ k = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_pow]
        calc
          g P - (4 : ℝ)⁻¹ ^ k * h ((2 ^ k) • P)
              = ((4 : ℝ)⁻¹ ^ k * 4 ^ k) * g P - (4 : ℝ)⁻¹ ^ k * h ((2 ^ k) • P) := by rw [h4, one_mul]
          _ = (4 : ℝ)⁻¹ ^ k * (4 ^ k * g P - h ((2 ^ k) • P)) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ k)]
      calc
        (4 : ℝ)⁻¹ ^ k * |g ((2 ^ k) • P) - h ((2 ^ k) • P)|
            ≤ (4 : ℝ)⁻¹ ^ k * B := mul_le_mul_of_nonneg_left (hg_bdd _) (by positivity)
        _ = B * (4 : ℝ)⁻¹ ^ k := mul_comm _ _
    · have hpow : Tendsto (fun k : ℕ => (4 : ℝ)⁻¹ ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using hpow.const_mul B
  have ht_g : Tendsto (tateSeq h P) atTop (nhds (g P)) := by
    have hsub : Tendsto (fun k => g P - (g P - tateSeq h P k)) atTop (nhds (g P - 0)) :=
      tendsto_const_nhds.sub hdiff_zero
    simpa [sub_sub_cancel] using hsub
  exact tendsto_nhds_unique ht_g (tateSeq_tendsto_canonicalHeight hC hdup P)

/-- **Exact Parallelogram Law from Bounded Approximate Parallelogram Error**:
if `h` satisfies `|h(2 • Q) - 4 * h Q| ≤ C` and `|h(A + B) + h(A - B) - 2*h(A) - 2*h(B)| ≤ C₂`,
then `canonicalHeight h` satisfies the EXACT parallelogram law. -/
theorem canonicalHeight_parallelogram {h : G → ℝ} {C C₂ : ℝ} (hC : 0 ≤ C)
    (hdup : ∀ Q : G, |h (2 • Q) - 4 * h Q| ≤ C)
    (happrox : ∀ A B : G, |h (A + B) + h (A - B) - 2 * h A - 2 * h B| ≤ C₂) :
    SatisfiesParallelogram (canonicalHeight h) := by
  intro P Q
  have h1 := tateSeq_tendsto_canonicalHeight hC hdup (P + Q)
  have h2 := tateSeq_tendsto_canonicalHeight hC hdup (P - Q)
  have h3 := tateSeq_tendsto_canonicalHeight hC hdup P
  have h4 := tateSeq_tendsto_canonicalHeight hC hdup Q
  have hcomb :
      Tendsto
        (fun k => tateSeq h (P + Q) k + tateSeq h (P - Q) k - 2 * tateSeq h P k - 2 * tateSeq h Q k)
        atTop
        (nhds (canonicalHeight h (P + Q) + canonicalHeight h (P - Q)
          - 2 * canonicalHeight h P - 2 * canonicalHeight h Q)) :=
    ((h1.add h2).sub (h3.const_mul 2)).sub (h4.const_mul 2)
  have hzero :
      Tendsto
        (fun k => tateSeq h (P + Q) k + tateSeq h (P - Q) k - 2 * tateSeq h P k - 2 * tateSeq h Q k)
        atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun k : ℕ => C₂ * (4 : ℝ)⁻¹ ^ k) (fun k => ?_) ?_
    · rw [Real.norm_eq_abs]
      unfold tateSeq
      rw [smul_add, smul_sub]
      have hfac :
          (4 : ℝ)⁻¹ ^ k * h ((2 ^ k) • P + (2 ^ k) • Q)
          + (4 : ℝ)⁻¹ ^ k * h ((2 ^ k) • P - (2 ^ k) • Q)
          - 2 * ((4 : ℝ)⁻¹ ^ k * h ((2 ^ k) • P))
          - 2 * ((4 : ℝ)⁻¹ ^ k * h ((2 ^ k) • Q)) =
            (4 : ℝ)⁻¹ ^ k * (h ((2 ^ k) • P + (2 ^ k) • Q)
              + h ((2 ^ k) • P - (2 ^ k) • Q)
              - 2 * h ((2 ^ k) • P) - 2 * h ((2 ^ k) • Q)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ k)]
      calc
        (4 : ℝ)⁻¹ ^ k *
            |h ((2 ^ k) • P + (2 ^ k) • Q) + h ((2 ^ k) • P - (2 ^ k) • Q)
              - 2 * h ((2 ^ k) • P) - 2 * h ((2 ^ k) • Q)|
            ≤ (4 : ℝ)⁻¹ ^ k * C₂ := mul_le_mul_of_nonneg_left (happrox _ _) (by positivity)
        _ = C₂ * (4 : ℝ)⁻¹ ^ k := mul_comm _ _
    · have hpow : Tendsto (fun k : ℕ => (4 : ℝ)⁻¹ ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using hpow.const_mul C₂
  have heq0 := tendsto_nhds_unique hcomb hzero
  linarith

/-- Full `ℤ`-quadratic scaling of `canonicalHeight h` directly from approximate parallelogram law. -/
theorem canonicalHeight_zsmul {h : G → ℝ} {C C₂ : ℝ} (hC : 0 ≤ C)
    (hdup : ∀ Q : G, |h (2 • Q) - 4 * h Q| ≤ C)
    (happrox : ∀ A B : G, |h (A + B) + h (A - B) - 2 * h A - 2 * h B| ≤ C₂)
    (P : G) (n : ℤ) :
    canonicalHeight h (n • P) = (n : ℝ) ^ 2 * canonicalHeight h P :=
  para_zsmul (canonicalHeight_parallelogram hC hdup happrox) P n

end TateLimit

/-! ## Part 3: Xedni Global `ℚ`-Lift Height-Explosion Obstruction -/

section XedniObstruction

variable {G : Type*} [AddCommGroup G]

/-- **Xedni Canonical-Height Quadratic Lower Bound**:
any non-torsion lift with `h_min ≤ h_hat(P)` satisfies `n^2 * h_min ≤ h_hat(n • P)` for all `n : ℤ`. -/
theorem xedni_canonical_height_lower_bound {h_hat : G → ℝ} (hp : SatisfiesParallelogram h_hat)
    {P : G} {h_min : ℝ} (hmin : h_min ≤ h_hat P) (n : ℤ) :
    (n : ℝ) ^ 2 * h_min ≤ h_hat (n • P) := by
  rw [para_zsmul hp]
  exact mul_le_mul_of_nonneg_left hmin (sq_nonneg (n : ℝ))

/-- **Xedni Naive-Height Explosion Theorem**:
under Tate's duplication bound `|h(2 • Q) - 4 * h Q| ≤ C` and approximate parallelogram law,
any global `ℚ`-lift with `h_min ≤ canonicalHeight h P` forces naive logarithmic height
`h(n • P) ≥ n^2 * h_min - C / 3` for every `n : ℤ`. -/
theorem xedni_naive_height_explosion {h : G → ℝ} {C C₂ h_min : ℝ} (hC : 0 ≤ C)
    (hdup : ∀ Q : G, |h (2 • Q) - 4 * h Q| ≤ C)
    (happrox : ∀ A B : G, |h (A + B) + h (A - B) - 2 * h A - 2 * h B| ≤ C₂)
    {P : G} (hmin : h_min ≤ canonicalHeight h P) (n : ℤ) :
    (n : ℝ) ^ 2 * h_min - C / 3 ≤ h (n • P) := by
  have hquad : (n : ℝ) ^ 2 * h_min ≤ canonicalHeight h (n • P) :=
    xedni_canonical_height_lower_bound (canonicalHeight_parallelogram hC hdup happrox) hmin n
  have herr : |canonicalHeight h (n • P) - h (n • P)| ≤ C / 3 :=
    canonicalHeight_sub_naive_le hC hdup (n • P)
  have hle : canonicalHeight h (n • P) - h (n • P) ≤ C / 3 := (abs_le.mp herr).2
  linarith

/-- **Quantitative Bit-Length Budget Obstruction**:
for any finite bit-length budget `B : ℝ`, whenever `B + C / 3 < n^2 * h_min`,
the lifted multiple `n • P` strictly exceeds budget `B` (`B < h(n • P)`). -/
theorem xedni_exceeds_bit_budget {h : G → ℝ} {C C₂ h_min B : ℝ} (hC : 0 ≤ C)
    (hdup : ∀ Q : G, |h (2 • Q) - 4 * h Q| ≤ C)
    (happrox : ∀ A B : G, |h (A + B) + h (A - B) - 2 * h A - 2 * h B| ≤ C₂)
    {P : G} (hmin : h_min ≤ canonicalHeight h P) {n : ℤ}
    (hbig : B + C / 3 < (n : ℝ) ^ 2 * h_min) :
    B < h (n • P) := by
  have hexp := xedni_naive_height_explosion hC hdup happrox hmin n
  linarith

end XedniObstruction

end NeronTateHeightXedni

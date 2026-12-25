import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# T-0001 (`ECDLP.T0001.GeneralG2Barrier`):
General Prime-Field Elliptic Curve `G_2 = {±1}` Quotient Structure, Division-Polynomial
Doubling Preservation, and Unconditional BSGS / Generic-Group Collision Lower Bounds.

Standalone zero-sorry Lean 4 + Mathlib formalization (standard axioms only).
-/

namespace ECDLP.T0001.GeneralG2Barrier

section GeneralWeierstrassAlgebra

/-- Short Weierstrass curve predicate `y^2 = x^3 + a*x + b` over any commutative ring `R`. -/
def OnShortWeier {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- Division-polynomial doubling numerator `φ₂(a, b, x) = x^4 - 2*a*x^2 - 8*b*x + a^2`. -/
def phi2 {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2

/-- Division-polynomial doubling `y`-numerator
    `ω₂(a, b, x) = x^6 + 5*a*x^4 + 20*b*x^3 - 5*a^2*x^2 - 4*a*b*x - 8*b^2 - a^3`. -/
def omega2 {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 - 4 * a * b * x - 8 * b ^ 2 - a ^ 3

/-- Squared 2-division denominator `ψ₂²(a, b, x) = 4*(x^3 + a*x + b)`. -/
def psi2Sq {R : Type*} [CommRing R] (a b x : R) : R :=
  4 * (x ^ 3 + a * x + b)

/-- Negation `(x, -y)` preserves the short Weierstrass equation and is an involution. -/
theorem weier_neg_preserves_and_invol {R : Type*} [CommRing R] (a b x y : R)
    (h : OnShortWeier a b x y) :
    OnShortWeier a b x (-y) ∧ -(-y) = y := by
  refine ⟨?_, neg_neg y⟩
  unfold OnShortWeier at h ⊢
  linear_combination h

/-- Over any field of characteristic ≠ 2, negation fixes `(x, y)` iff `y = 0` (2-torsion). -/
theorem weier_neg_fixed_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (y : K) :
    -y = y ↔ y = 0 := by
  constructor
  · intro h
    have h2y : (2 : K) * y = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2y).resolve_left h2
  · intro h
    rw [h, neg_zero]

/-- Universal cleared-denominator Weierstrass doubling preservation via division polynomials:
    `ω₂(x)^2 = φ₂(x)^3 + a * φ₂(x) * (4*y^2)^2 + b * (4*y^2)^3` whenever `y^2 = x^3 + a*x + b`. -/
theorem weier_divpoly_doubling_preservation {R : Type*} [CommRing R] (a b x y : R)
    (h : OnShortWeier a b x y) :
    omega2 a b x ^ 2 =
      phi2 a b x ^ 3 + a * phi2 a b x * (4 * y ^ 2) ^ 2 + b * (4 * y ^ 2) ^ 3 := by
  unfold OnShortWeier at h
  unfold omega2 phi2
  have h1 : 4 * y ^ 2 = psi2Sq a b x := by
    unfold psi2Sq
    linear_combination 4 * h
  rw [h1]
  unfold psi2Sq
  ring

/-- Universal polynomial identity linking `φ₂`, `ω₂`, and `ψ₂²` without any `y` variable,
    showing the doubling `x`-coordinate map depends strictly on `x` (invariant under `G_2 = {±1}`). -/
theorem weier_divpoly_x_only_identity {R : Type*} [CommRing R] (a b x : R) :
    omega2 a b x ^ 2 =
      phi2 a b x ^ 3 + a * phi2 a b x * psi2Sq a b x ^ 2 + b * psi2Sq a b x ^ 3 := by
  unfold omega2 phi2 psi2Sq
  ring

end GeneralWeierstrassAlgebra

section G2OrbitsOverZMod

variable {r : ℕ}

/-- The negation automorphism scalar subgroup `G_2 = {1, -1}` in `ZMod r`. -/
def g2Finset (r : ℕ) : Finset (ZMod r) :=
  {1, -1}

/-- The `G_2`-orbit `{x, -x}` of a scalar `x : ZMod r`. -/
def g2Orbit (x : ZMod r) : Finset (ZMod r) :=
  (g2Finset r).image (fun u => u * x)

/-- For any odd prime `r > 2`, `2 ≠ 0` and `1 ≠ -1` in `ZMod r`. -/
theorem one_ne_neg_one_zmod (_hr : Nat.Prime r) (hr2 : 2 < r) :
    (2 : ZMod r) ≠ 0 ∧ (1 : ZMod r) ≠ -1 := by
  have h2 : (2 : ZMod r) ≠ 0 := by
    intro h
    have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  refine ⟨h2, ?_⟩
  intro h
  apply h2
  linear_combination h

/-- `g2Finset r` has cardinality `2` for every odd prime `r > 2`. -/
theorem g2Finset_card (hr : Nat.Prime r) (hr2 : 2 < r) :
    (g2Finset r).card = 2 := by
  have hne : (1 : ZMod r) ≠ -1 := (one_ne_neg_one_zmod hr hr2).2
  simp [g2Finset, hne]

/-- Every nonzero scalar `x : ZMod r` has `G_2`-orbit cardinality exactly `2` (no fixed points). -/
theorem g2Orbit_card_eq_two (hr : Nat.Prime r) (hr2 : 2 < r) {x : ZMod r} (hx : x ≠ 0) :
    (g2Orbit x).card = 2 := by
  unfold g2Orbit
  have hinj : Set.InjOn (fun u : ZMod r => u * x) (g2Finset r : Set (ZMod r)) := by
    intro u _ v _ huv
    have : Fact (Nat.Prime r) := ⟨hr⟩
    have hsub : (u - v) * x = 0 := by linear_combination huv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hx)
  rw [Finset.card_image_of_injOn hinj]
  exact g2Finset_card hr hr2

/-- Any odd prime `r > 2` satisfies `2 ∣ (r - 1)`. -/
theorem two_dvd_pred_r (hr : Nat.Prime r) (hr2 : 2 < r) : 2 ∣ (r - 1) := by
  have hodd : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h | h
    · omega
    · exact h
  omega

end G2OrbitsOverZMod

section UnconditionalBSGSBarrier

/-- Sum of bucket cardinalities `∑ c_i`. -/
def bucketSum : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + bucketSum cs

/-- 1-indexed weighted step sum `∑_{i=1}^K i * c_i` (total giant steps across all `r` targets). -/
def weightedSteps : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + bucketSum cs + weightedSteps cs

/-- Auxiliary check: shifting index by 1 adds `bucketSum cs` to `weightedSteps cs`. -/
theorem weightedSteps_cons (c : ℕ) (cs : List ℕ) :
    weightedSteps (c :: cs) = c + bucketSum cs + weightedSteps cs := rfl

/--
**Core Unconditional Bucket-Packing Inequality (exact over `ℕ`)**:
For any bucket capacity `W : ℕ` and any list of bucket sizes `cs : List ℕ` with `∀ c ∈ cs, c ≤ W`,
letting `r = bucketSum cs` and `S = weightedSteps cs = ∑_{i=1}^K i * c_i`:
`r^2 + r * W ≤ 2 * W * S`.
-/
theorem bucket_weighted_steps_lower_bound (W : ℕ) :
    ∀ cs : List ℕ, (∀ c ∈ cs, c ≤ W) →
      bucketSum cs ^ 2 + bucketSum cs * W ≤ 2 * W * weightedSteps cs
  | [], _ => by simp [bucketSum, weightedSteps]
  | c :: cs, hcap => by
    have hc : c ≤ W := hcap c (by simp)
    have hcs : ∀ x ∈ cs, x ≤ W := fun x hx => hcap x (by simp [hx])
    have ih := bucket_weighted_steps_lower_bound W cs hcs
    simp only [bucketSum, weightedSteps]
    have hcc : c ^ 2 ≤ c * W := by nlinarith
    nlinarith

/--
**Unconditional Plain-BSGS Average-Case Lower Bound**:
If each giant step covers at most `W = M + 1` targets (storing `M` nonzero baby steps plus `0`)
and `cs` partitions all `r` targets (`bucketSum cs = r`), then total work `r * M + S`
(where `E[T_total] = M + S / r`) satisfies:
`(2 * (r * M + S) + r)^2 ≥ 8 * r^3`, i.e., `M + E[T_giant] ≥ √(2r) - 1/2`.
-/
theorem plain_bsgs_avg_lower_bound (M r : ℕ) (cs : List ℕ)
    (hsum : bucketSum cs = r) (hcap : ∀ c ∈ cs, c ≤ M + 1) :
    8 * r ^ 3 ≤ (2 * (r * M + weightedSteps cs) + r) ^ 2 := by
  have hpack := bucket_weighted_steps_lower_bound (M + 1) cs hcap
  rw [hsum] at hpack
  set W : ℕ := M + 1
  set S : ℕ := weightedSteps cs
  have hWpos : 0 < W := Nat.succ_pos M
  have hlin : r * (2 * W ^ 2 + r) ≤ W * (2 * (r * M + S) + r) := by
    calc
      r * (2 * W ^ 2 + r) = 2 * W * r * M + (r ^ 2 + r * W) + r * W := by
        have hW : W = M + 1 := rfl
        rw [hW]
        ring
      _ ≤ 2 * W * r * M + 2 * W * S + r * W := by
        have := hpack
        omega
      _ = W * (2 * (r * M + S) + r) := by ring
  have hsq : (r * (2 * W ^ 2 + r)) ^ 2 ≤ (W * (2 * (r * M + S) + r)) ^ 2 :=
    Nat.pow_le_pow_left hlin 2
  have hamgm : 8 * W ^ 2 * r ^ 3 ≤ (r * (2 * W ^ 2 + r)) ^ 2 := by
    have hdiff : (2 * (W : ℤ) ^ 2 - (r : ℤ)) ^ 2 ≥ 0 := sq_nonneg _
    have hZ : (8 * W ^ 2 * r ^ 3 : ℤ) ≤ ((r * (2 * W ^ 2 + r)) ^ 2 : ℤ) := by nlinarith
    exact_mod_cast hZ
  have hcomb : W ^ 2 * (8 * r ^ 3) ≤ W ^ 2 * (2 * (r * M + S) + r) ^ 2 := by
    calc
      W ^ 2 * (8 * r ^ 3) = 8 * W ^ 2 * r ^ 3 := by ring
      _ ≤ (r * (2 * W ^ 2 + r)) ^ 2 := hamgm
      _ ≤ (W * (2 * (r * M + S) + r)) ^ 2 := hsq
      _ = W ^ 2 * (2 * (r * M + S) + r) ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_left hcomb (by positivity)

/--
**Unconditional `G_2`-Negation-Folded BSGS Average-Case Lower Bound (ZERO additive slack)**:
If each giant step covers at most `W = 2*M + 1` targets (`±b_j` for `M` nonzero baby steps plus `0`)
and `cs` partitions all `r` targets (`bucketSum cs = r`), then total work `r * M + S`
(where `E[T_total] = M + S / r`) satisfies:
`r^3 ≤ (r * M + S)^2`, i.e., `M + E[T_giant] ≥ √r` unconditionally!
-/
theorem g2_bsgs_avg_lower_bound (M r : ℕ) (cs : List ℕ)
    (hsum : bucketSum cs = r) (hcap : ∀ c ∈ cs, c ≤ 2 * M + 1) :
    r ^ 3 ≤ (r * M + weightedSteps cs) ^ 2 := by
  have hpack := bucket_weighted_steps_lower_bound (2 * M + 1) cs hcap
  rw [hsum] at hpack
  set W : ℕ := 2 * M + 1
  set S : ℕ := weightedSteps cs
  have hWpos : 0 < W := Nat.succ_pos (2 * M)
  have hlin : r * (W ^ 2 + r) ≤ 2 * W * (r * M + S) := by
    calc
      r * (W ^ 2 + r) = 2 * W * r * M + (r ^ 2 + r * W) := by
        have hW : W = 2 * M + 1 := rfl
        rw [hW]
        ring
      _ ≤ 2 * W * r * M + 2 * W * S := by
        have := hpack
        omega
      _ = 2 * W * (r * M + S) := by ring
  have hsq : (r * (W ^ 2 + r)) ^ 2 ≤ (2 * W * (r * M + S)) ^ 2 :=
    Nat.pow_le_pow_left hlin 2
  have hamgm : 4 * W ^ 2 * r ^ 3 ≤ (r * (W ^ 2 + r)) ^ 2 := by
    have hdiff : ((W : ℤ) ^ 2 - (r : ℤ)) ^ 2 ≥ 0 := sq_nonneg _
    have hZ : (4 * W ^ 2 * r ^ 3 : ℤ) ≤ ((r * (W ^ 2 + r)) ^ 2 : ℤ) := by nlinarith
    exact_mod_cast hZ
  have hcomb : (4 * W ^ 2) * r ^ 3 ≤ (4 * W ^ 2) * (r * M + S) ^ 2 := by
    calc
      (4 * W ^ 2) * r ^ 3 = 4 * W ^ 2 * r ^ 3 := by ring
      _ ≤ (r * (W ^ 2 + r)) ^ 2 := hamgm
      _ ≤ (2 * W * (r * M + S)) ^ 2 := hsq
      _ = (4 * W ^ 2) * (r * M + S) ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_left hcomb (by positivity)

/--
**Worst-Case `G_2`-BSGS Pigeonhole Lower Bound**:
If `K` giant steps of width at most `2*M + 1` cover all `r` targets (`r ≤ K * (2*M + 1)`),
then `(2*(M + K) + 1)^2 ≥ 8 * r`, i.e., worst-case work `M + K ≥ √(2r) - 1/2`.
-/
theorem g2_bsgs_worst_case_lower_bound (M K r : ℕ) (hcov : r ≤ K * (2 * M + 1)) :
    8 * r ≤ (2 * (M + K) + 1) ^ 2 := by
  have hdiff : (2 * (K : ℤ) - (2 * (M : ℤ) + 1)) ^ 2 ≥ 0 := sq_nonneg _
  have hZ : (8 * r : ℤ) ≤ ((2 * (M + K) + 1) ^ 2 : ℤ) := by
    have hcovZ : (r : ℤ) ≤ (K : ℤ) * (2 * (M : ℤ) + 1) := by exact_mod_cast hcov
    nlinarith
  exact_mod_cast hZ

/--
**Shoup `G_2`-Quotient Generic-Group Collision Bound**:
With `q` queries producing at most `q*(q - 1)/2` unordered pairs and at most `2` linear
collision roots per pair (accounting for `±` negation folding), at most `q*(q - 1)` secret
values can collide. Hence achieving collision fraction `≥ 1/2` (i.e., `r ≤ 2 * q * (q - 1)`)
forces `r < 2 * q^2` (for `q ≥ 1`), i.e., `q > √(r / 2)`.
-/
theorem g2_generic_group_collision_bound (q r : ℕ) (hq : 1 ≤ q)
    (hsucc : r ≤ 2 * (q * (q - 1))) :
    r < 2 * q ^ 2 := by
  have hsub : q * (q - 1) < q ^ 2 := by
    have h1 : q - 1 < q := Nat.sub_lt hq (by decide)
    calc
      q * (q - 1) < q * q := Nat.mul_lt_mul_of_pos_left h1 hq
      _ = q ^ 2 := (sq q).symm
  omega

end UnconditionalBSGSBarrier

end ECDLP.T0001.GeneralG2Barrier

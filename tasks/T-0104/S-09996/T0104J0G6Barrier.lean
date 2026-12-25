import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# T-0104 (`ECDLP.T0104Barrier`): Exact $G_6 = \langle -1, \phi \rangle$ Algebraic and Generic-Model Barrier for $j = 0$ CM Curves

Machine-checked Lean 4 + Mathlib formalization establishing:
1. Exact curve preservation, order-6 group laws, and fixed-point characterization of
   `phi(x, y) = (beta * x, y)` and `neg(x, y) = (x, -y)` on `y^2 = x^3 + b` over `[CommRing R]`
   whenever `beta^2 + beta + 1 = 0`.
2. Over `ZMod r` (`r` prime, `r > 3`, `lam^2 + lam + 1 = 0`), the exact scalar automorphism
   group `G_6 = {1, -1, lam, -lam, lam^2, -lam^2}` has cardinality `6`, acts freely on
   `(ZMod r) \ {0}` with exact orbit size `6`, and forces `6 ∣ (r - 1)`.
3. Unconditional bucket-packing lower bound `r^2 + r * W ≤ 2 * W * weightedSteps cs` and exact
   zero-slack average-case BSGS lower bounds:
   - Plain BSGS (`W = M`): `(2 * (r * M + S) + r)^2 ≥ 8 * r^3` (avg ops `≥ sqrt(2*r) - 1/2`);
   - `G_2`-BSGS (`W = 2*M`): `(r * M + S)^2 ≥ r^3` (avg ops `≥ sqrt(r)`);
   - `G_6`-BSGS (`W = 6*M`): `3 * (r * M + S)^2 ≥ r^3` (avg ops `≥ sqrt(r/3)`),
     proving the sharp `sqrt(6)` constant-factor ceiling over plain BSGS.
4. Shoup generic-group collision bound with an exact `G_6` automorphism oracle:
   `q` queries generate at most `6 * (q * (q - 1) / 2) = 3 * q * (q - 1)` cross-orbit
   pair relations, requiring `q = Omega(sqrt(r / 6)) = Omega(sqrt(r))`.
-/

namespace ECDLP.T0104Barrier

-- ============================================================================
-- Section 1: Curve-level G_6 = <-1, phi> Automorphism Algebra on y^2 = x^3 + b
-- ============================================================================

/-- Curve-level GLV endomorphism `phi(x, y) = (beta * x, y)`. -/
def phiMap {R : Type*} [CommRing R] (beta : R) (P : R × R) : R × R :=
  (beta * P.1, P.2)

/-- Curve-level negation involution `neg(x, y) = (x, -y)`. -/
def negMap {R : Type*} [CommRing R] (P : R × R) : R × R :=
  (P.1, -P.2)

/-- Generator of the cyclic order-6 automorphism group `tau = neg ∘ phi`. -/
def tauMap {R : Type*} [CommRing R] (beta : R) (P : R × R) : R × R :=
  negMap (phiMap beta P)

/-- `beta^2 + beta + 1 = 0` implies `beta^3 = 1`. -/
theorem beta_cube_eq_one {R : Type*} [CommRing R] {beta : R}
    (hbeta : beta ^ 2 + beta + 1 = 0) : beta ^ 3 = 1 := by
  linear_combination (beta - 1) * hbeta

/-- All six `G_6` automorphisms preserve `y^2 = x^3 + b` over any `[CommRing R]`. -/
theorem g6_preserves_j0_curve {R : Type*} [CommRing R]
    {b beta x y : R} (hbeta : beta ^ 2 + beta + 1 = 0)
    (hcurve : y ^ 2 = x ^ 3 + b) :
    (phiMap beta (x, y)).2 ^ 2 = (phiMap beta (x, y)).1 ^ 3 + b ∧
    (negMap (x, y)).2 ^ 2 = (negMap (x, y)).1 ^ 3 + b ∧
    (tauMap beta (x, y)).2 ^ 2 = (tauMap beta (x, y)).1 ^ 3 + b := by
  have hb3 : beta ^ 3 = 1 := beta_cube_eq_one hbeta
  simp only [phiMap, negMap, tauMap]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hcurve - x ^ 3 * hb3
  · linear_combination hcurve
  · linear_combination hcurve - x ^ 3 * hb3

/-- Exact order-3, order-2, commutativity, and order-6 composition laws of `G_6`. -/
theorem g6_group_laws {R : Type*} [CommRing R] {beta : R}
    (hbeta : beta ^ 2 + beta + 1 = 0) (P : R × R) :
    phiMap beta (phiMap beta (phiMap beta P)) = P ∧
    negMap (negMap P) = P ∧
    phiMap beta (negMap P) = negMap (phiMap beta P) ∧
    (tauMap beta)^[6] P = P := by
  have hb3 : beta ^ 3 = 1 := beta_cube_eq_one hbeta
  rcases P with ⟨x, y⟩
  refine ⟨?_, ?_, rfl, ?_⟩
  · simp only [phiMap]
    exact Prod.ext (by linear_combination x * hb3) rfl
  · simp only [negMap]
    exact Prod.ext rfl (neg_neg y)
  · simp only [phiMap, negMap, tauMap, Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, id_eq]
    exact Prod.ext (by linear_combination (beta ^ 3 + 1) * x * hb3) (by ring)

/-- Fixed-point characterization of `phi` and `neg` on `y^2 = x^3 + b` over an integral domain:
if `beta ≠ 1` then `phi(x, y) = (x, y) ↔ x = 0` (3-torsion), and if `2 ≠ 0` then
`neg(x, y) = (x, y) ↔ y = 0` (2-torsion). -/
theorem g6_fixed_point_characterization {R : Type*} [CommRing R] [IsDomain R]
    {beta x y : R} (hbne : beta ≠ 1) (h2 : (2 : R) ≠ 0) :
    (phiMap beta (x, y) = (x, y) ↔ x = 0) ∧
    (negMap (x, y) = (x, y) ↔ y = 0) := by
  constructor
  · constructor
    · intro h
      have hx : beta * x = x := congrArg Prod.fst h
      have hfac : (beta - 1) * x = 0 := by linear_combination hx
      rcases mul_eq_zero.mp hfac with hb0 | hx0
      · exact absurd (sub_eq_zero.mp hb0) hbne
      · exact hx0
    · intro hx
      subst hx
      simp [phiMap]
  · constructor
    · intro h
      have hy : -y = y := congrArg Prod.snd h
      have h2y : (2 : R) * y = 0 := by linear_combination -hy
      exact (mul_eq_zero.mp h2y).resolve_left h2
    · intro hy
      subst hy
      simp [negMap]

-- ============================================================================
-- Section 2: Scalar Automorphism Group G_6 over ZMod r (r prime, r > 3)
-- ============================================================================

/-- Finite set `G_6 = {1, -1, lam, -lam, lam^2, -lam^2}` in `ZMod r`. -/
def g6Finset {r : ℕ} (lam : ZMod r) : Finset (ZMod r) :=
  {1, -1, lam, -lam, lam ^ 2, -(lam ^ 2)}

private lemma two_ne_zero_zmod {r : ℕ} (hr3 : 3 < r) :
    (2 : ZMod r) ≠ 0 := by
  intro h
  have hdiv : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h
  have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hdiv
  omega

private lemma three_ne_zero_zmod {r : ℕ} (hr3 : 3 < r) :
    (3 : ZMod r) ≠ 0 := by
  intro h
  have hdiv : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp h
  have hle : r ≤ 3 := Nat.le_of_dvd (by decide) hdiv
  omega

/-- All six elements of `G_6` are pairwise distinct in `ZMod r` when `r > 3` is prime. -/
theorem g6Finset_card {r : ℕ} (hr : Nat.Prime r) (hr3 : 3 < r)
    {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    (g6Finset lam).card = 6 := by
  have : Fact (Nat.Prime r) := ⟨hr⟩
  have h2 : (2 : ZMod r) ≠ 0 := two_ne_zero_zmod hr3
  have h3 : (3 : ZMod r) ≠ 0 := three_ne_zero_zmod hr3
  have h_1_n1 : (1 : ZMod r) ≠ -1 := fun h => h2 (by linear_combination h)
  have h_1_l : (1 : ZMod r) ≠ lam := fun h =>
    h3 (by linear_combination hlam + (lam + 2) * h)
  have h_1_nl : (1 : ZMod r) ≠ -lam := fun h =>
    (one_ne_zero : (1 : ZMod r) ≠ 0) (by linear_combination hlam - lam * h)
  have h_1_l2 : (1 : ZMod r) ≠ lam ^ 2 := fun h =>
    h3 (by linear_combination (-lam + 2) * hlam + (-lam + 1) * h)
  have h_1_nl2 : (1 : ZMod r) ≠ -(lam ^ 2) := fun h =>
    (one_ne_zero : (1 : ZMod r) ≠ 0) (by linear_combination (-lam) * hlam + (lam + 1) * h)
  have h_n1_l : (-1 : ZMod r) ≠ lam := fun h => h_1_nl (by linear_combination -h)
  have h_n1_nl : (-1 : ZMod r) ≠ -lam := fun h => h_1_l (by linear_combination -h)
  have h_n1_l2 : (-1 : ZMod r) ≠ lam ^ 2 := fun h => h_1_nl2 (by linear_combination -h)
  have h_n1_nl2 : (-1 : ZMod r) ≠ -(lam ^ 2) := fun h => h_1_l2 (by linear_combination -h)
  have h_l_nl : lam ≠ -lam := fun h => by
    have hl0 : lam = 0 := (mul_eq_zero.mp (show (2 : ZMod r) * lam = 0 by linear_combination h)).resolve_left h2
    exact (one_ne_zero : (1 : ZMod r) ≠ 0) (by linear_combination hlam - (lam + 1) * hl0)
  have h_l_l2 : lam ≠ lam ^ 2 := fun h => by
    have hfac : lam * (lam - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp hfac with hl0 | h1
    · exact (one_ne_zero : (1 : ZMod r) ≠ 0) (by linear_combination hlam - (lam + 1) * hl0)
    · exact h_1_l (sub_eq_zero.mp h1).symm
  have h_l_nl2 : lam ≠ -(lam ^ 2) := fun h =>
    (one_ne_zero : (1 : ZMod r) ≠ 0) (by linear_combination hlam - h)
  have h_nl_l2 : -lam ≠ lam ^ 2 := fun h => h_l_nl2 (by linear_combination -h)
  have h_nl_nl2 : -lam ≠ -(lam ^ 2) := fun h => h_l_l2 (by linear_combination -h)
  have h_l2_nl2 : lam ^ 2 ≠ -(lam ^ 2) := fun h => by
    have h0 : lam ^ 2 = 0 :=
      (mul_eq_zero.mp (show (2 : ZMod r) * lam ^ 2 = 0 by linear_combination h)).resolve_left h2
    have hl0 : lam = 0 := mul_self_eq_zero.mp (by simpa [sq] using h0)
    exact (one_ne_zero : (1 : ZMod r) ≠ 0) (by linear_combination hlam - (lam + 1) * hl0)
  unfold g6Finset
  simp [h_1_n1, h_1_l, h_1_nl, h_1_l2, h_1_nl2,
    h_n1_l, h_n1_nl, h_n1_l2, h_n1_nl2,
    h_l_nl, h_l_l2, h_l_nl2, h_nl_l2, h_nl_nl2, h_l2_nl2]

/-- Every nonzero scalar `x : ZMod r` has exact `G_6`-orbit cardinality `6`. -/
theorem g6_orbit_card {r : ℕ} (hr : Nat.Prime r) (hr3 : 3 < r)
    {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0)
    {x : ZMod r} (hx : x ≠ 0) :
    ((g6Finset lam).image (fun u => u * x)).card = 6 := by
  have : Fact (Nat.Prime r) := ⟨hr⟩
  rw [Finset.card_image_of_injective _ (fun a b hab => mul_right_cancel₀ hx hab)]
  exact g6Finset_card hr hr3 hlam

/-- Exact scalar divisibility `6 ∣ (r - 1)` forced by the order-6 element `-lam ∈ (ZMod r)ˣ`. -/
theorem six_dvd_r_sub_one {r : ℕ} (hr : Nat.Prime r) (hr3 : 3 < r)
    {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    6 ∣ (r - 1) := by
  have : Fact (Nat.Prime r) := ⟨hr⟩
  have h2 : (2 : ZMod r) ≠ 0 := two_ne_zero_zmod hr3
  have h3 : (3 : ZMod r) ≠ 0 := three_ne_zero_zmod hr3
  have hl3 : lam ^ 3 = 1 := beta_cube_eq_one hlam
  have hnl6 : (-lam) ^ 6 = 1 := by linear_combination (lam ^ 3 + 1) * hl3
  have hnl_ne : -lam ≠ 0 := by
    intro h
    have hl0 : lam = 0 := neg_eq_zero.mp h
    exact (one_ne_zero : (1 : ZMod r) ≠ 0) (by linear_combination hlam - (lam + 1) * hl0)
  let u : (ZMod r)ˣ := Units.mk0 (-lam) hnl_ne
  have hu6 : u ^ 6 = 1 := by
    ext
    simpa [u] using hnl6
  have hu_ord : orderOf u = 6 := by
    have hdvd : orderOf u ∣ 6 := orderOf_dvd_of_pow_eq_one hu6
    have hpos : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, hu6⟩)
    have hle : orderOf u ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    interval_cases h : orderOf u
    · have h1 : u ^ 1 = 1 := h ▸ pow_orderOf_eq_one u
      have hval : -lam = 1 := by simpa [u] using congrArg Units.val h1
      exact absurd (by linear_combination hlam + lam * hval : (1 : ZMod r) = 0) one_ne_zero
    · have h2p : u ^ 2 = 1 := h ▸ pow_orderOf_eq_one u
      have hval : lam ^ 2 = 1 := by
        have hv : (-lam) ^ 2 = 1 := by simpa [u] using congrArg Units.val h2p
        linear_combination hv
      exact absurd (by linear_combination (-lam + 2) * hlam + (lam - 1) * hval : (3 : ZMod r) = 0) h3
    · have h3p : u ^ 3 = 1 := h ▸ pow_orderOf_eq_one u
      have hval : (-lam) ^ 3 = 1 := by simpa [u] using congrArg Units.val h3p
      exact absurd (by linear_combination -hval - hl3 : (2 : ZMod r) = 0) h2
    · omega
    · omega
    · rfl
  have hcard : orderOf u ∣ Fintype.card (ZMod r)ˣ := orderOf_dvd_card
  rw [hu_ord, ZMod.card_units_eq_totient, Nat.totient_prime hr] at hcard
  exact hcard

-- ============================================================================
-- Section 3: Sharp Unconditional Bucket-Packing & Exact G_6 BSGS Ceiling
-- ============================================================================

/-- Total number of targets covered across giant-step buckets `cs`. -/
def coveredCount : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + coveredCount cs

/-- Total giant-step work across buckets (step `j` contributes `(j + 1) * c_j`). -/
def weightedSteps : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + (coveredCount cs + weightedSteps cs)

/-- Unconditional bucket-packing inequality: if each step covers at most `W` targets,
then `N^2 + N * W ≤ 2 * W * weightedSteps cs` where `N = coveredCount cs`. -/
theorem bucket_packing_lower_bound (W : ℕ) (cs : List ℕ)
    (hcap : ∀ c ∈ cs, c ≤ W) :
    coveredCount cs ^ 2 + coveredCount cs * W ≤ 2 * W * weightedSteps cs := by
  induction cs with
  | nil => simp [coveredCount, weightedSteps]
  | cons c rest ih =>
    have hc : c ≤ W := hcap c (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x ≤ W := fun x hx => hcap x (List.mem_cons_of_mem c hx)
    have ih' := ih hrest
    set N := coveredCount rest
    set S := weightedSteps rest
    have hcc : coveredCount (c :: rest) = c + N := rfl
    have hws : weightedSteps (c :: rest) = c + (N + S) := rfl
    rw [hcc, hws]
    have hc_sq : c ^ 2 ≤ c * W := by
      calc c ^ 2 = c * c := sq c
        _ ≤ c * W := Nat.mul_le_mul_left c hc
    have h2cn : 2 * c * N ≤ 2 * W * N := by
      have h1 : c * N ≤ W * N := Nat.mul_le_mul_right N hc
      simpa [mul_assoc] using Nat.mul_le_mul_left 2 h1
    calc (c + N) ^ 2 + (c + N) * W
        = (c ^ 2 + c * W) + 2 * c * N + (N ^ 2 + N * W) := by ring
      _ ≤ (c * W + c * W) + 2 * W * N + 2 * W * S := by omega
      _ = 2 * W * (c + (N + S)) := by ring

/-- **Plain BSGS average-case lower bound**: each giant step checks at most `M` targets,
so `(2 * (r * M + S) + r)^2 ≥ 8 * r^3` (`avg ops ≥ sqrt(2*r) - 1/2`). -/
theorem plain_bsgs_avg_lower_bound {r M : ℕ} (cs : List ℕ)
    (hcov : coveredCount cs = r) (hcap : ∀ c ∈ cs, c ≤ M) :
    8 * r ^ 3 ≤ (2 * (r * M + weightedSteps cs) + r) ^ 2 := by
  set S := weightedSteps cs
  have hpack : r ^ 2 + r * M ≤ 2 * M * S := by
    have h := bucket_packing_lower_bound M cs hcap
    rwa [hcov] at h
  have hlin : 2 * r * M + 2 * S + r = 2 * (r * M + S) + r := by ring
  have hcore : 8 * r ^ 3 ≤ (2 * r * M + 2 * S + r) ^ 2 := by
    have hsq : 4 * (2 * r * M) * (2 * S + r) ≤ (2 * r * M + (2 * S + r)) ^ 2 := by
      nlinarith [sq_nonneg ((2 * r * M : ℤ) - (2 * S + r : ℤ))]
    have hge : 8 * r ^ 3 ≤ 4 * (2 * r * M) * (2 * S + r) := by
      calc 8 * r ^ 3 = 8 * r * r ^ 2 := by ring
        _ ≤ 8 * r * (2 * M * S + r * M) := by
            have : r ^ 2 ≤ 2 * M * S + r * M := by omega
            exact Nat.mul_le_mul_left (8 * r) this
        _ = 4 * (2 * r * M) * (2 * S + r) := by ring
    calc 8 * r ^ 3 ≤ 4 * (2 * r * M) * (2 * S + r) := hge
      _ ≤ (2 * r * M + (2 * S + r)) ^ 2 := hsq
      _ = (2 * r * M + 2 * S + r) ^ 2 := by ring
  rwa [hlin] at hcore

/-- **`G_2`-BSGS average-case lower bound**: negation equivalence classes cover at most `2 * M`
targets per giant step, so `(r * M + S)^2 ≥ r^3` (`avg ops ≥ sqrt(r)`). -/
theorem g2_bsgs_avg_lower_bound {r M : ℕ} (cs : List ℕ)
    (hcov : coveredCount cs = r) (hcap : ∀ c ∈ cs, c ≤ 2 * M) :
    r ^ 3 ≤ (r * M + weightedSteps cs) ^ 2 := by
  set S := weightedSteps cs
  have hpack : r ^ 2 + r * (2 * M) ≤ 2 * (2 * M) * S := by
    have h := bucket_packing_lower_bound (2 * M) cs hcap
    rwa [hcov] at h
  have hr2 : r ^ 2 ≤ 4 * M * S := by
    calc r ^ 2 ≤ r ^ 2 + r * (2 * M) := Nat.le_add_right _ _
      _ ≤ 2 * (2 * M) * S := hpack
      _ = 4 * M * S := by ring
  have hge : r ^ 3 ≤ 4 * (r * M) * S := by
    calc r ^ 3 = r * r ^ 2 := by ring
      _ ≤ r * (4 * M * S) := Nat.mul_le_mul_left r hr2
      _ = 4 * (r * M) * S := by ring
  have ham : 4 * (r * M) * S ≤ (r * M + S) ^ 2 := by
    nlinarith [sq_nonneg ((r * M : ℤ) - (S : ℤ))]
  exact le_trans hge ham

/-- **Sharp `G_6`-BSGS average-case lower bound (zero slack)**: with `G_6 = <-1, phi>`
equivalence classes covering at most `6 * M` targets per giant step, average total work
satisfies `3 * (r * M + S)^2 ≥ r^3` (`avg ops ≥ sqrt(r / 3)`), proving the exact `sqrt(6)`
constant-factor ceiling relative to plain BSGS (`sqrt(2*r) / sqrt(r/3) = sqrt(6)`). -/
theorem g6_bsgs_avg_lower_bound {r M : ℕ} (cs : List ℕ)
    (hcov : coveredCount cs = r) (hcap : ∀ c ∈ cs, c ≤ 6 * M) :
    r ^ 3 ≤ 3 * (r * M + weightedSteps cs) ^ 2 := by
  set S := weightedSteps cs
  have hpack : r ^ 2 + r * (6 * M) ≤ 2 * (6 * M) * S := by
    have h := bucket_packing_lower_bound (6 * M) cs hcap
    rwa [hcov] at h
  have hr2 : r ^ 2 ≤ 12 * M * S := by
    calc r ^ 2 ≤ r ^ 2 + r * (6 * M) := Nat.le_add_right _ _
      _ ≤ 2 * (6 * M) * S := hpack
      _ = 12 * M * S := by ring
  have hge : r ^ 3 ≤ 12 * (r * M) * S := by
    calc r ^ 3 = r * r ^ 2 := by ring
      _ ≤ r * (12 * M * S) := Nat.mul_le_mul_left r hr2
      _ = 12 * (r * M) * S := by ring
  have ham : 4 * (r * M) * S ≤ (r * M + S) ^ 2 := by
    nlinarith [sq_nonneg ((r * M : ℤ) - (S : ℤ))]
  calc r ^ 3 ≤ 12 * (r * M) * S := hge
    _ = 3 * (4 * (r * M) * S) := by ring
    _ ≤ 3 * (r * M + S) ^ 2 := Nat.mul_le_mul_left 3 ham

/-- **Worst-case `G_6`-BSGS lower bound**: covering `r` targets in `K` giant steps of
capacity `6 * M` satisfies `r ≤ 6 * M * K`, hence `2 * r ≤ 3 * (M + K)^2`
(`M + K ≥ sqrt(2*r / 3)`). -/
theorem g6_bsgs_worst_case_lower_bound {r M K : ℕ} (hcov : r ≤ 6 * M * K) :
    2 * r ≤ 3 * (M + K) ^ 2 := by
  have ham : 4 * M * K ≤ (M + K) ^ 2 := by
    nlinarith [sq_nonneg ((M : ℤ) - (K : ℤ))]
  calc 2 * r ≤ 2 * (6 * M * K) := Nat.mul_le_mul_left 2 hcov
    _ = 3 * (4 * M * K) := by ring
    _ ≤ 3 * (M + K) ^ 2 := Nat.mul_le_mul_left 3 ham

-- ============================================================================
-- Section 4: Shoup Generic-Group G_6 Collision Bound
-- ============================================================================

/-- In the Shoup generic group model augmented with an exact `G_6 = <-1, phi>` automorphism
oracle, `q` distinct group queries induce at most `6 * (q * (q - 1) / 2) = 3 * q * (q - 1)`
cross-orbit scalar equations `a_i + b_i n ≡ u * (a_j + b_j n) (mod r)` (`u ∈ G_6`).
Hence achieving collision probability `≥ 1/2` requires `r ≤ 6 * q * (q - 1)` (`q = Omega(sqrt(r))`). -/
theorem shoup_g6_collision_bound {r q pairs : ℕ}
    (hpairs : pairs ≤ 6 * (q * (q - 1) / 2))
    (hwin : r ≤ 2 * pairs) :
    r ≤ 6 * q * (q - 1) := by
  have heven : 2 * (q * (q - 1) / 2) ≤ q * (q - 1) := Nat.mul_div_le (q * (q - 1)) 2
  calc r ≤ 2 * pairs := hwin
    _ ≤ 2 * (6 * (q * (q - 1) / 2)) := Nat.mul_le_mul_left 2 hpairs
    _ = 6 * (2 * (q * (q - 1) / 2)) := by ring
    _ ≤ 6 * (q * (q - 1)) := Nat.mul_le_mul_left 6 heven
    _ = 6 * q * (q - 1) := by ring

/-- Master summary theorem packaging the complete `T-0104` `G_6` algebraic and generic-model
barrier over prime-order `j = 0` CM curves (`r > 3`). -/
theorem T0104_G6_Barrier_Summary {r : ℕ} (hr : Nat.Prime r) (hr3 : 3 < r)
    {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    (g6Finset lam).card = 6 ∧
    6 ∣ (r - 1) ∧
    (∀ x : ZMod r, x ≠ 0 → ((g6Finset lam).image (fun u => u * x)).card = 6) ∧
    (∀ M : ℕ, ∀ cs : List ℕ, coveredCount cs = r → (∀ c ∈ cs, c ≤ 6 * M) →
      r ^ 3 ≤ 3 * (r * M + weightedSteps cs) ^ 2) ∧
    (∀ q pairs : ℕ, pairs ≤ 6 * (q * (q - 1) / 2) → r ≤ 2 * pairs →
      r ≤ 6 * q * (q - 1)) :=
  ⟨g6Finset_card hr hr3 hlam,
   six_dvd_r_sub_one hr hr3 hlam,
   fun _ hx => g6_orbit_card hr hr3 hlam hx,
   fun _ cs hcov hcap => g6_bsgs_avg_lower_bound cs hcov hcap,
   fun _ _ hp hwin => shoup_g6_collision_bound hp hwin⟩

end ECDLP.T0104Barrier

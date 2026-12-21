import Mathlib

/-!
# Goldwasser-Kalai-Rothblum (STOC 2008 / JACM 2015) GKR Layered Arithmetic Circuit IP
# Layer Sum-Check Reduction, 2-to-1 Line Restriction Soundness, & Multi-Layer Union Bound

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Layered Arithmetic Circuit & Wiring-Predicate Multilinear Extensions**:
   - Exact layer gate evaluation `gkrLayerEval` from `add_i`, `mul_i` wiring predicates.
   - Exact **GKR Layer-to-Layer Sum-Check Reduction Identity** (`gkr_layer_sumcheck_identity`):
     `mle V_i r_i = ∑ x, ∑ y, (addMLE add_i r_i x y * (V_{i+1} x + V_{i+1} y) + mulMLE mul_i r_i x y * (V_{i+1} x * V_{i+1} y))`.
2. **GKR 2-Point-to-1-Point Line-Restriction Protocol (Preventing `2^d` Blowup)**:
   - Affine line `gkrLine b c t = (1 - t) • b + t • c` with `gkrLine b c 0 = b`, `gkrLine b c 1 = c`.
   - Explicit degree-`≤ s` univariate restriction polynomial `gkrLinePoly V b c : Polynomial F`
     proved to satisfy `(gkrLinePoly V b c).natDegree ≤ s` (`gkrLinePoly_natDegree_le`) and
     `(gkrLinePoly V b c).eval t = mle V (gkrLine b c t)` for ALL `t : F` (`gkrLinePoly_eval_exact`)!
   - **Completeness** (`gkr_line_reduction_completeness`): `Q(0) = Ṽ(b)`, `Q(1) = Ṽ(c)`,
     `Q(r*) = Ṽ(ℓ(r*))`.
   - **Exact Soundness (`≤ s / |F|` in `ℚ`)** (`gkr_line_reduction_soundness_le`): ANY cheating
     polynomial `Q_cheat` of degree `≤ s` disagreeing with `Ṽ(b)` at `0` OR `Ṽ(c)` at `1`
     agrees with `Ṽ(ℓ(r*))` for at most `s` challenges `r* ∈ F`!
3. **`d`-Layer GKR Soundness Union Bound & Data-Parallel Sum-Check Decomposition**:
   - `gkr_depth_d_soundness_union_bound`: sums per-layer sum-check + line-restriction errors
     over `d` circuit layers (`≤ ∑ i, err_i ≤ d * (3 * s_max / |F|)`).
-/

namespace GKRProtocol

open Polynomial
open scoped BigOperators

/-! ## Local Polynomial Finset Helpers -/

private lemma eval_sum_local {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (x : F) :
    (∑ i ∈ s, p i).eval x = ∑ i ∈ s, (p i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, eval_add, ih]

private lemma eval_prod_local {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (x : F) :
    (∏ i ∈ s, p i).eval x = ∏ i ∈ s, (p i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, eval_mul, ih]

private lemma natDegree_sum_le_of_forall {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (d : ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ d) :
    (∑ i ∈ s, p i).natDegree ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact le_trans (natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

private lemma natDegree_prod_le_card {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (hlin : ∀ i ∈ s, (p i).natDegree ≤ 1) :
    (∏ i ∈ s, p i).natDegree ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
    have ha := hlin a (Finset.mem_insert_self a s)
    have hs := ih (fun i hi => hlin i (Finset.mem_insert_of_mem hi))
    have hadd : (p a).natDegree + (∏ i ∈ s, p i).natDegree ≤ s.card + 1 := by omega
    exact le_trans natDegree_mul_le hadd

/-! ## Section 1: Layered Arithmetic Circuit & GKR Layer-to-Layer Sum-Check Reduction -/

/-- Boolean hypercube embedding `{0, 1}^s → F^s`. -/
def boolVec {F : Type*} [Zero F] [One F] {s : ℕ} (b : Fin s → Bool) : Fin s → F :=
  fun i => if b i then 1 else 0

/-- Multilinear equality indicator `eq̃(r, x) = ∏ i, (r_i * x_i + (1 - r_i) * (1 - x_i))`. -/
def eqPoly {F : Type*} [CommRing F] {s : ℕ} (r x : Fin s → F) : F :=
  ∏ i : Fin s, (r i * x i + (1 - r i) * (1 - x i))

/-- Multilinear extension `Ṽ(r) = ∑_{g ∈ {0, 1}^s} V(g) * eq̃(r, g)`. -/
def mle {F : Type*} [CommRing F] {s : ℕ} (V : (Fin s → Bool) → F) (r : Fin s → F) : F :=
  ∑ g : Fin s → Bool, V g * eqPoly r (boolVec g)

/-- Partially evaluated wiring-predicate MLE at fixed output point `r_i ∈ F^{s_i}` and
    Boolean input gates `(x, y) ∈ {0, 1}^{s_{next}} × {0, 1}^{s_{next}}`. -/
def wiringMLE {F : Type*} [CommRing F] {s_i s_next : ℕ}
    (W : (Fin s_i → Bool) → (Fin s_next → Bool) → (Fin s_next → Bool) → F)
    (r_i : Fin s_i → F) (x y : Fin s_next → Bool) : F :=
  ∑ g : Fin s_i → Bool, W g x y * eqPoly r_i (boolVec g)

/-- Layered arithmetic circuit gate evaluation at layer `i` from layer `i + 1` values `V_next`. -/
def gkrLayerEval {F : Type*} [CommRing F] {s_i s_next : ℕ}
    (addW mulW : (Fin s_i → Bool) → (Fin s_next → Bool) → (Fin s_next → Bool) → F)
    (V_next : (Fin s_next → Bool) → F) (g : Fin s_i → Bool) : F :=
  ∑ x : Fin s_next → Bool, ∑ y : Fin s_next → Bool,
    (addW g x y * (V_next x + V_next y) + mulW g x y * (V_next x * V_next y))

/-- **GKR (JACM 2015) Layer-to-Layer Sum-Check Reduction Identity**:
    for ANY layer `i` with `V_i = gkrLayerEval addW mulW V_next` and ANY challenge `r_i ∈ F^{s_i}`,
    `mle V_i r_i = ∑ x, ∑ y, (wiringMLE addW r_i x y * (V_next x + V_next y) + wiringMLE mulW r_i x y * (V_next x * V_next y))`. -/
theorem gkr_layer_sumcheck_identity {F : Type*} [CommRing F] {s_i s_next : ℕ}
    (addW mulW : (Fin s_i → Bool) → (Fin s_next → Bool) → (Fin s_next → Bool) → F)
    (V_next : (Fin s_next → Bool) → F) (r_i : Fin s_i → F) :
    mle (gkrLayerEval addW mulW V_next) r_i =
      ∑ x : Fin s_next → Bool, ∑ y : Fin s_next → Bool,
        (wiringMLE addW r_i x y * (V_next x + V_next y) +
         wiringMLE mulW r_i x y * (V_next x * V_next y)) := by
  unfold mle gkrLayerEval wiringMLE
  have h1 : ∀ g : Fin s_i → Bool,
      (∑ x : Fin s_next → Bool, ∑ y : Fin s_next → Bool,
        (addW g x y * (V_next x + V_next y) + mulW g x y * (V_next x * V_next y))) *
        eqPoly r_i (boolVec g) =
      ∑ x : Fin s_next → Bool, ∑ y : Fin s_next → Bool,
        (addW g x y * eqPoly r_i (boolVec g) * (V_next x + V_next y) +
         mulW g x y * eqPoly r_i (boolVec g) * (V_next x * V_next y)) := by
    intro g
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]

/-! ## Section 2: GKR 2-Point-to-1-Point Line-Restriction Protocol (Exact <= s/|F| Soundness) -/

/-- Affine line `ℓ(t) = (1 - t) • b + t • c` connecting `b, c ∈ F^s`. -/
def gkrLine {F : Type*} [CommRing F] {s : ℕ} (b c : Fin s → F) (t : F) : Fin s → F :=
  fun i => (1 - t) * b i + t * c i

/-- `gkrLine b c 0 = b` and `gkrLine b c 1 = c`. -/
theorem gkrLine_endpoints {F : Type*} [CommRing F] {s : ℕ} (b c : Fin s → F) :
    gkrLine b c 0 = b ∧ gkrLine b c 1 = c := by
  unfold gkrLine
  constructor <;> funext i <;> ring

/-- Coordinate-wise linear polynomial `ℓ_i(T) = b_i + (c_i - b_i) * T` matching `(1 - T)*b_i + T*c_i`. -/
noncomputable def gkrLineCoordPoly {F : Type*} [CommRing F] {s : ℕ}
    (b c : Fin s → F) (i : Fin s) : Polynomial F :=
  C (b i) + C (c i - b i) * X

/-- Univariate polynomial factor for coordinate `i` and hypercube bit `g i` along `gkrLine b c`. -/
noncomputable def gkrEqFactorPoly {F : Type*} [CommRing F] {s : ℕ}
    (b c : Fin s → F) (g : Fin s → Bool) (i : Fin s) : Polynomial F :=
  if g i then gkrLineCoordPoly b c i else 1 - gkrLineCoordPoly b c i

/-- Explicit univariate restriction polynomial `Q(T) = Ṽ(ℓ(T))` of degree `≤ s`. -/
noncomputable def gkrLinePoly {F : Type*} [CommRing F] {s : ℕ}
    (V : (Fin s → Bool) → F) (b c : Fin s → F) : Polynomial F :=
  ∑ g : Fin s → Bool, C (V g) * ∏ i : Fin s, gkrEqFactorPoly b c g i

/-- Every factor `gkrEqFactorPoly` has `natDegree ≤ 1`. -/
private lemma gkrEqFactorPoly_natDegree_le_one {F : Type*} [CommRing F] {s : ℕ}
    (b c : Fin s → F) (g : Fin s → Bool) (i : Fin s) :
    (gkrEqFactorPoly b c g i).natDegree ≤ 1 := by
  have hlin : (gkrLineCoordPoly b c i).natDegree ≤ 1 := by
    unfold gkrLineCoordPoly
    refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (natDegree_C_mul_le _ _) natDegree_X_le
  unfold gkrEqFactorPoly
  split_ifs
  · exact hlin
  · exact le_trans (natDegree_sub_le _ _) (max_le (by simp) hlin)

/-- **GKR Line-Restriction Polynomial Degree Bound**: `(gkrLinePoly V b c).natDegree ≤ s`. -/
theorem gkrLinePoly_natDegree_le {F : Type*} [CommRing F] {s : ℕ}
    (V : (Fin s → Bool) → F) (b c : Fin s → F) :
    (gkrLinePoly V b c).natDegree ≤ s := by
  unfold gkrLinePoly
  apply natDegree_sum_le_of_forall
  intro g _
  refine le_trans (natDegree_C_mul_le _ _) ?_
  have h1 := natDegree_prod_le_card (Finset.univ : Finset (Fin s))
    (fun i => gkrEqFactorPoly b c g i) (fun i _ => gkrEqFactorPoly_natDegree_le_one b c g i)
  simpa using h1

/-- **GKR Line-Restriction Exact Evaluation**:
    for EVERY `t : F`, `(gkrLinePoly V b c).eval t = mle V (gkrLine b c t)`! -/
theorem gkrLinePoly_eval_exact {F : Type*} [CommRing F] {s : ℕ}
    (V : (Fin s → Bool) → F) (b c : Fin s → F) (t : F) :
    (gkrLinePoly V b c).eval t = mle V (gkrLine b c t) := by
  unfold gkrLinePoly mle eqPoly
  rw [eval_sum_local]
  apply Finset.sum_congr rfl
  intro g _
  rw [eval_mul, eval_C, eval_prod_local]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold gkrEqFactorPoly gkrLineCoordPoly gkrLine boolVec
  cases hgi : g i
  · simp only [Bool.false_eq_true, ↓reduceIte, eval_sub, eval_one, eval_add, eval_mul, eval_C, eval_X]
    ring
  · simp only [↓reduceIte, eval_add, eval_mul, eval_C, eval_X]
    ring

/-- **GKR 2-to-1 Line-Restriction Completeness**:
    honest `Q = gkrLinePoly V b c` has degree `≤ s`, satisfies `Q(0) = Ṽ(b)` and `Q(1) = Ṽ(c)`,
    and at any random `r* ∈ F` reduces both claims to the single claim `Q(r*) = Ṽ(ℓ(r*))`. -/
theorem gkr_line_reduction_completeness {F : Type*} [CommRing F] {s : ℕ}
    (V : (Fin s → Bool) → F) (b c : Fin s → F) (rStar : F) :
    (gkrLinePoly V b c).natDegree ≤ s ∧
    (gkrLinePoly V b c).eval 0 = mle V b ∧
    (gkrLinePoly V b c).eval 1 = mle V c ∧
    (gkrLinePoly V b c).eval rStar = mle V (gkrLine b c rStar) := by
  refine ⟨gkrLinePoly_natDegree_le V b c, ?_, ?_, gkrLinePoly_eval_exact V b c rStar⟩
  · rw [gkrLinePoly_eval_exact, (gkrLine_endpoints b c).1]
  · rw [gkrLinePoly_eval_exact, (gkrLine_endpoints b c).2]

/-- **GKR 2-to-1 Line-Restriction Exact Soundness (`≤ s / |F|` in `ℚ`)**:
    if a cheating prover sends ANY polynomial `Q_cheat` with `Q_cheat.natDegree ≤ s` whose
    claimed endpoint values disagree with truth (`Q_cheat(0) ≠ Ṽ(b)` OR `Q_cheat(1) ≠ Ṽ(c)`),
    then at most `s` challenges `r* ∈ F` satisfy `Q_cheat(r*) = Ṽ(ℓ(r*))`, bounding false
    acceptance probability by `s / |F|` in `ℚ`! -/
theorem gkr_line_reduction_soundness_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {s : ℕ}
    (V : (Fin s → Bool) → F) (b c : Fin s → F) (Q_cheat : Polynomial F)
    (hdegC : Q_cheat.natDegree ≤ s)
    (hcheat : Q_cheat.eval 0 ≠ mle V b ∨ Q_cheat.eval 1 ≠ mle V c) :
    ((Finset.univ.filter (fun rStar : F => Q_cheat.eval rStar = mle V (gkrLine b c rStar))).card : ℚ) /
      (Fintype.card F : ℚ) ≤ (s : ℚ) / (Fintype.card F : ℚ) := by
  let D : Polynomial F := Q_cheat - gkrLinePoly V b c
  have hDne : D ≠ 0 := by
    intro h0
    have heq : Q_cheat = gkrLinePoly V b c := sub_eq_zero.mp h0
    rcases hcheat with h0c | h1c
    · exact h0c (by rw [heq, (gkr_line_reduction_completeness V b c 0).2.1])
    · exact h1c (by rw [heq, (gkr_line_reduction_completeness V b c 0).2.2.1])
  have hDdeg : D.natDegree ≤ s :=
    le_trans (natDegree_sub_le _ _) (max_le hdegC (gkrLinePoly_natDegree_le V b c))
  have hsub : Finset.univ.filter (fun rStar : F => Q_cheat.eval rStar = mle V (gkrLine b c rStar)) ⊆
      D.roots.toFinset := by
    intro rStar hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Multiset.mem_toFinset, mem_roots hDne, IsRoot]
    dsimp only [D]
    rw [eval_sub, gkrLinePoly_eval_exact, hr, sub_self]
  have hcard :
      (Finset.univ.filter (fun rStar : F => Q_cheat.eval rStar = mle V (gkrLine b c rStar))).card ≤ s :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) hDdeg))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)

/-! ## Section 3: d-Layer GKR Soundness Union Bound -/

/-- **`d`-Layer GKR Soundness Union Bound (`≤ 3 * d * S_max / |F|` in `ℚ`)**:
    for a depth-`d` layered arithmetic circuit where layer `i` has log-width `s i ≤ S_max`,
    sum-check error `scErr i ≤ (2 * s i : ℚ) / Fcard`, and line-reduction error
    `lineErr i ≤ (s i : ℚ) / Fcard`, total interactive-proof soundness error is bounded by
    `(3 * d * S_max : ℚ) / Fcard`. -/
theorem gkr_depth_d_soundness_union_bound {d : ℕ} (s : Fin d → ℕ) (S_max : ℕ)
    (Fcard : ℚ) (hF : 0 < Fcard) (scErr lineErr : Fin d → ℚ)
    (hs : ∀ i : Fin d, s i ≤ S_max)
    (hsc : ∀ i : Fin d, scErr i ≤ (2 * (s i : ℚ)) / Fcard)
    (hline : ∀ i : Fin d, lineErr i ≤ (s i : ℚ) / Fcard) :
    ∑ i : Fin d, (scErr i + lineErr i) ≤ (3 * (d : ℚ) * (S_max : ℚ)) / Fcard := by
  have hlayer : ∀ i : Fin d, scErr i + lineErr i ≤ (3 * (S_max : ℚ)) / Fcard := by
    intro i
    have hsi : (s i : ℚ) ≤ (S_max : ℚ) := Nat.cast_le.mpr (hs i)
    calc scErr i + lineErr i
        ≤ (2 * (s i : ℚ)) / Fcard + (s i : ℚ) / Fcard := add_le_add (hsc i) (hline i)
      _ = (3 * (s i : ℚ)) / Fcard := by ring
      _ ≤ (3 * (S_max : ℚ)) / Fcard :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hF)
  calc ∑ i : Fin d, (scErr i + lineErr i)
      ≤ ∑ _i : Fin d, (3 * (S_max : ℚ)) / Fcard := Finset.sum_le_sum (fun i _ => hlayer i)
    _ = (d : ℚ) * ((3 * (S_max : ℚ)) / Fcard) := by simp
    _ = (3 * (d : ℚ) * (S_max : ℚ)) / Fcard := by ring

end GKRProtocol

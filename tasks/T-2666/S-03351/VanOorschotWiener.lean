import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# van Oorschot-Wiener (1999) Parallel Distinguished-Point Collision Search
# & k-Target Multi-Target ECDLP sqrt(k * r) Scaling Law

Standalone Lean 4 + Mathlib formalization for T-2666 (D-04), building on
S-00958 (Shoup generic cyclic-group collision counting bound) and S-01763
(finite adaptive degree-d GGM lower bound).

Formalizes:
1. Prime-order abelian group DP trail representation `X = a • P + b • Q`,
   single-step and list-fold trail invariance, exact collision extraction
   `n = (a₁ - a₂) * (b₂ - b₁)⁻¹` over `ZMod r` when `b₁ ≠ b₂`, uniqueness
   and direct group verification `[extract]P = Q`, exact Robin-Hood /
   useless-collision degeneracy characterization (`b₁ = b₂`), and the exact
   fruitful-pair fraction `(r - 1) / r` over `ℚ`.
2. Exact finite-space multi-target union bound over uniform
   `(f, T) ∈ (Fin q → ZMod r) × (Fin k → ZMod r)`: probability of a target
   hit or self-collision is at most `k * q / r + q * (q - 1) / (2 * r)` in `ℚ`,
   plus the fixed-query target-hit bound `k * q / r`, the `k = 1` Shoup
   specialization, the quadratic query lower bound at threshold `1 / 2`, and
   an affine multi-target collision bound bridging to S-01763.
3. Exact `m`-processor parallel work conservation over both `ℚ` and `ℝ`:
   `W_total = m * (W_coll / m + 1 / θ) = W_coll + m / θ`, overhead threshold
   `m / θ ≤ ε * W_coll ↔ m ≤ ε * θ * W_coll`, preservation of `Ω(√r)` total
   work under arbitrary parallelism, and exact `k`-target scaling:
   Cauchy-Schwarz work-allocation lower bound, `√k`-fold per-target work
   reduction, sharp harmonic envelope
   `√k ≤ ∑_{j=1}^k 1 / √j ≤ 2√k - 1` (and `2(√(k+1) - 1) ≤ ∑_{j=1}^k 1 / √j`),
   exact `Θ(√(k * r))` sequential all-targets work bounds, and parallel
   multi-target DP work conservation.

Strictly uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
No `o(√r)` or wall-clock claims are made.
-/

namespace VanOorschotWiener

/-! ## Part 1: Prime-order group DP trails, collision extraction, and Robin-Hood degeneracy -/

section DPTrailExtraction

variable {r : ℕ} [Fact r.Prime]

/-- Symbolic linear-combination representation of a point `a • P + b • Q` along a DP trail. -/
@[ext]
structure DPTrail (r : ℕ) where
  a : ZMod r
  b : ZMod r
deriving DecidableEq

/-- Group evaluation of a DP trail `(a, b)` at base point `P` and target `Q`. -/
def evalTrail {G : Type*} [AddCommGroup G] (P Q : G) (t : DPTrail r) : G :=
  t.a.val • P + t.b.val • Q

/-- Extracted discrete-log candidate `(a₁ - a₂) * (b₂ - b₁)⁻¹` in `ZMod r`. -/
def extractLog (t₁ t₂ : DPTrail r) : ZMod r :=
  (t₁.a - t₂.a) * (t₂.b - t₁.b)⁻¹

/-- A single deterministic linear-step update `(Δa, Δb)` on trail coefficients. -/
def stepTrail (t : DPTrail r) (da db : ZMod r) : DPTrail r :=
  ⟨t.a + da, t.b + db⟩

/-- Iterating a list of step increments starting from initial trail `t₀`. -/
def walkTrail (t₀ : DPTrail r) (steps : List (ZMod r × ZMod r)) : DPTrail r :=
  steps.foldl (fun t s => stepTrail t s.1 s.2) t₀

private lemma zmod_val_nsmul_add {G : Type*} [AddCommGroup G] (P : G) (hP : r • P = 0)
    (x y : ZMod r) : (x + y).val • P = x.val • P + y.val • P := by
  rw [ZMod.val_add, ← add_nsmul]
  have hdiv : r * ((x.val + y.val) / r) + (x.val + y.val) % r = x.val + y.val :=
    Nat.div_add_mod (x.val + y.val) r
  conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, hP, smul_zero, zero_add]

private lemma zmod_val_nsmul_mul {G : Type*} [AddCommGroup G] (P : G) (hP : r • P = 0)
    (x y : ZMod r) : (x * y).val • P = x.val • (y.val • P) := by
  rw [ZMod.val_mul, ← mul_nsmul, mul_comm y.val x.val]
  have hdiv : r * ((x.val * y.val) / r) + (x.val * y.val) % r = x.val * y.val :=
    Nat.div_add_mod (x.val * y.val) r
  conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, hP, smul_zero, zero_add]

private lemma zmod_val_nsmul_eq_zero_iff {G : Type*} [AddCommGroup G] (P : G)
    (hP : r • P = 0) (hne : P ≠ 0) (x : ZMod r) : x.val • P = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hprime : r.Prime := Fact.out
    have hord_dvd : addOrderOf P ∣ r := addOrderOf_dvd_of_nsmul_eq_zero hP
    have hord_eq : addOrderOf P = r := by
      rcases hprime.eq_one_or_self_of_dvd _ hord_dvd with h1 | hr'
      · have hzero : 1 • P = 0 := h1 ▸ addOrderOf_nsmul_eq_zero P
        exact absurd (by simpa using hzero) hne
      · exact hr'
    have hdvd_ord : addOrderOf P ∣ x.val := addOrderOf_dvd_of_nsmul_eq_zero hx
    have hdvd : r ∣ x.val := hord_eq ▸ hdvd_ord
    exact (ZMod.val_eq_zero x).mp (Nat.eq_zero_of_dvd_of_lt hdvd x.val_lt)
  · rintro rfl
    simp

lemma zmod_val_nsmul_injective {G : Type*} [AddCommGroup G] (P : G)
    (hP : r • P = 0) (hne : P ≠ 0) {x y : ZMod r} (h : x.val • P = y.val • P) : x = y := by
  have hsub : (x - y).val • P = 0 := by
    have heq : ((x - y) + y).val • P = (x - y).val • P + y.val • P :=
      zmod_val_nsmul_add P hP (x - y) y
    have hxy : (x - y) + y = x := sub_add_cancel x y
    rw [hxy, h] at heq
    exact add_right_cancel (by rw [zero_add]; exact heq.symm)
  exact sub_eq_zero.mp ((zmod_val_nsmul_eq_zero_iff P hP hne (x - y)).mp hsub)

/-- Single-step invariant: updating `(a, b)` by `(da, db)` adds `da • P + db • Q`. -/
theorem evalTrail_step {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hQ : r • Q = 0) (t : DPTrail r) (da db : ZMod r) :
    evalTrail P Q (stepTrail t da db) = evalTrail P Q t + (da.val • P + db.val • Q) := by
  simp only [evalTrail, stepTrail]
  rw [zmod_val_nsmul_add P hP, zmod_val_nsmul_add Q hQ]
  abel

/-- Trail-walk invariant by induction: the point reached equals `evalTrail` of the endpoint. -/
theorem evalTrail_walk_invariant {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hQ : r • Q = 0) (t₀ : DPTrail r)
    (steps : List (ZMod r × ZMod r)) :
    steps.foldl (fun X s => X + (s.1.val • P + s.2.val • Q)) (evalTrail P Q t₀) =
      evalTrail P Q (walkTrail t₀ steps) := by
  induction steps generalizing t₀ with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.foldl_cons, walkTrail]
    rw [← evalTrail_step P Q hP hQ t₀ s.1 s.2]
    exact ih (stepTrail t₀ s.1 s.2)

/-- Expressing a trail point as a single scalar multiple of `P` when `Q = n • P`. -/
theorem evalTrail_as_scalar {G : Type*} [AddCommGroup G] (P Q : G) (hP : r • P = 0)
    (n : ZMod r) (hQn : Q = n.val • P) (t : DPTrail r) :
    evalTrail P Q t = (t.a + t.b * n).val • P := by
  simp only [evalTrail, hQn]
  rw [zmod_val_nsmul_add P hP, zmod_val_nsmul_mul P hP]

/-- Exact linear equation characterizing a collision between two trails. -/
theorem dp_collision_linear_eq {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hne : P ≠ 0) (n : ZMod r) (hQn : Q = n.val • P)
    (t₁ t₂ : DPTrail r) :
    evalTrail P Q t₁ = evalTrail P Q t₂ ↔
      t₁.a + t₁.b * n = t₂.a + t₂.b * n := by
  rw [evalTrail_as_scalar P Q hP n hQn t₁, evalTrail_as_scalar P Q hP n hQn t₂]
  constructor
  · exact zmod_val_nsmul_injective P hP hne
  · intro h; rw [h]

/-- Rearranged collision congruence `(b₂ - b₁) * n = a₁ - a₂` over `ZMod r`. -/
theorem dp_collision_diff_eq {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hne : P ≠ 0) (n : ZMod r) (hQn : Q = n.val • P)
    (t₁ t₂ : DPTrail r) :
    evalTrail P Q t₁ = evalTrail P Q t₂ ↔
      (t₂.b - t₁.b) * n = t₁.a - t₂.a := by
  rw [dp_collision_linear_eq P Q hP hne n hQn t₁ t₂]
  constructor <;> intro h <;> linear_combination -h

/-- Main van Oorschot-Wiener collision extraction theorem:
    two trails meeting at the same distinguished point with `b₁ ≠ b₂`
    recover `n = (a₁ - a₂) * (b₂ - b₁)⁻¹` in `ZMod r`. -/
theorem dp_collision_extract {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hne : P ≠ 0) (isDP : G → Prop)
    (n : ZMod r) (hQn : Q = n.val • P) (t₁ t₂ : DPTrail r)
    (_hdp : isDP (evalTrail P Q t₁))
    (hcoll : evalTrail P Q t₁ = evalTrail P Q t₂)
    (hb : t₁.b ≠ t₂.b) :
    n = extractLog t₁ t₂ := by
  have hdiff : (t₂.b - t₁.b) * n = t₁.a - t₂.a :=
    (dp_collision_diff_eq P Q hP hne n hQn t₁ t₂).mp hcoll
  have hsub_ne : t₂.b - t₁.b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  unfold extractLog
  field_simp [hsub_ne]
  linear_combination hdiff

/-- Direct group verification of the extracted scalar: `[extractLog t₁ t₂]P = Q`. -/
theorem dp_collision_extract_satisfies {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hne : P ≠ 0) (isDP : G → Prop)
    (n : ZMod r) (hQn : Q = n.val • P) (t₁ t₂ : DPTrail r)
    (hdp : isDP (evalTrail P Q t₁))
    (hcoll : evalTrail P Q t₁ = evalTrail P Q t₂)
    (hb : t₁.b ≠ t₂.b) :
    (extractLog t₁ t₂).val • P = Q := by
  rw [← dp_collision_extract P Q hP hne isDP n hQn t₁ t₂ hdp hcoll hb, hQn]

/-- Uniqueness of the recovered discrete logarithm in `ZMod r`. -/
theorem dp_collision_extract_unique {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hne : P ≠ 0) (isDP : G → Prop)
    (n : ZMod r) (hQn : Q = n.val • P) (t₁ t₂ : DPTrail r)
    (hdp : isDP (evalTrail P Q t₁))
    (hcoll : evalTrail P Q t₁ = evalTrail P Q t₂)
    (hb : t₁.b ≠ t₂.b) (x : ZMod r) (hx : x.val • P = Q) :
    x = extractLog t₁ t₂ := by
  have hxn : x = n := zmod_val_nsmul_injective P hP hne (hx.trans hQn)
  rw [hxn]
  exact dp_collision_extract P Q hP hne isDP n hQn t₁ t₂ hdp hcoll hb

/-- For any collision, `b₁ = b₂` forces `a₁ = a₂`, hence identical trail coefficients `t₁ = t₂`. -/
theorem dp_collision_robin_hood_eq {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hne : P ≠ 0) (n : ZMod r) (hQn : Q = n.val • P)
    (t₁ t₂ : DPTrail r) (hcoll : evalTrail P Q t₁ = evalTrail P Q t₂)
    (hb : t₁.b = t₂.b) :
    t₁ = t₂ := by
  have hdiff : (t₂.b - t₁.b) * n = t₁.a - t₂.a :=
    (dp_collision_diff_eq P Q hP hne n hQn t₁ t₂).mp hcoll
  have ha : t₁.a = t₂.a := sub_eq_zero.mp (by rw [← hdiff, hb, sub_self, zero_mul])
  exact DPTrail.ext ha hb

/-- For any nontrivial target `Q ≠ 0` (`n ≠ 0`), a collision is Robin-Hood (`t₁ = t₂`)
    if and only if `b₁ = b₂` (equivalently `a₁ = a₂`). -/
theorem dp_collision_robin_hood_iff_of_ne_zero {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hne : P ≠ 0) (n : ZMod r) (hQn : Q = n.val • P)
    (hQne : Q ≠ 0) (t₁ t₂ : DPTrail r)
    (hcoll : evalTrail P Q t₁ = evalTrail P Q t₂) :
    t₁.b = t₂.b ↔ t₁ = t₂ := by
  have hn_ne : n ≠ 0 := by
    intro h0
    apply hQne
    rw [hQn, h0]
    simp
  constructor
  · exact dp_collision_robin_hood_eq P Q hP hne n hQn t₁ t₂ hcoll
  · intro heq; rw [heq]

/-- Universal useless-collision characterization (holds for all `Q`, including `Q = 0`):
    a colliding pair satisfies `b₁ = b₂` if and only if every `x ∈ ZMod r` solves the
    collision congruence `(b₂ - b₁) * x = a₁ - a₂` (zero information about `n`). -/
theorem dp_collision_useless_iff {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hne : P ≠ 0) (n : ZMod r) (hQn : Q = n.val • P)
    (t₁ t₂ : DPTrail r) (hcoll : evalTrail P Q t₁ = evalTrail P Q t₂) :
    t₁.b = t₂.b ↔ ∀ x : ZMod r, (t₂.b - t₁.b) * x = t₁.a - t₂.a := by
  have hdiff : (t₂.b - t₁.b) * n = t₁.a - t₂.a :=
    (dp_collision_diff_eq P Q hP hne n hQn t₁ t₂).mp hcoll
  constructor
  · intro hb x
    have ht : t₁ = t₂ := dp_collision_robin_hood_eq P Q hP hne n hQn t₁ t₂ hcoll hb
    rw [ht, sub_self, sub_self, zero_mul]
  · intro hall
    have h0 : (t₂.b - t₁.b) * 0 = t₁.a - t₂.a := hall 0
    have h1 : (t₂.b - t₁.b) * 1 = t₁.a - t₂.a := hall 1
    simp only [mul_zero, mul_one] at h0 h1
    have : t₂.b - t₁.b = 0 := by rw [h1, ← h0]
    exact (sub_eq_zero.mp this).symm

/-- Universal fruitful-collision characterization: a colliding pair uniquely determines `n`
    from `(b₂ - b₁) * x = a₁ - a₂` if and only if `b₁ ≠ b₂`. -/
theorem dp_collision_fruitful_iff {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hne : P ≠ 0) (n : ZMod r) (hQn : Q = n.val • P)
    (t₁ t₂ : DPTrail r) (hcoll : evalTrail P Q t₁ = evalTrail P Q t₂) :
    t₁.b ≠ t₂.b ↔ ∃! x : ZMod r, (t₂.b - t₁.b) * x = t₁.a - t₂.a := by
  have hdiff : (t₂.b - t₁.b) * n = t₁.a - t₂.a :=
    (dp_collision_diff_eq P Q hP hne n hQn t₁ t₂).mp hcoll
  constructor
  · intro hb
    refine ⟨n, hdiff, ?_⟩
    intro x hx
    have hsub_ne : t₂.b - t₁.b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
    exact mul_left_cancel₀ hsub_ne (hx.trans hdiff.symm)
  · rintro ⟨x, _, huniq⟩ hb
    have ht : t₁ = t₂ := dp_collision_robin_hood_eq P Q hP hne n hQn t₁ t₂ hcoll hb
    have h0 : x = 0 := (huniq 0 (by simp [ht])).symm
    have h1 : x = 1 := (huniq 1 (by simp [ht])).symm
    exact zero_ne_one (h0.symm.trans h1)

/-- Exact count of degenerate coefficient pairs `(b₁, b₂) ∈ (ZMod r)²` with `b₁ = b₂`. -/
theorem dp_collision_degen_card (r : ℕ) [NeZero r] :
    (Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 = p.2)).card = r := by
  have heq : Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 = p.2) =
      Finset.univ.image (fun b : ZMod r => (b, b)) := by
    ext ⟨b₁, b₂⟩
    simp [eq_comm]
  rw [heq, Finset.card_image_of_injective]
  · simp [ZMod.card]
  · intro x y h; exact congrArg Prod.fst h

/-- Exact count of fruitful coefficient pairs `(b₁, b₂) ∈ (ZMod r)²` with `b₁ ≠ b₂`. -/
theorem dp_collision_fruitful_card (r : ℕ) [NeZero r] :
    (Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 ≠ p.2)).card = r * (r - 1) := by
  have hcomp :
      (Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 ≠ p.2)).card +
      (Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 = p.2)).card = r * r := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ZMod r × ZMod r))) (fun p => p.1 = p.2)
    simpa [ZMod.card, add_comm, mul_comm] using this
  rw [dp_collision_degen_card r] at hcomp
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hsub : r * (r - 1) + r = r * r := by
    calc r * (r - 1) + r = r * (r - 1) + r * 1 := by rw [mul_one]
      _ = r * ((r - 1) + 1) := by rw [← mul_add]
      _ = r * r := by rw [Nat.sub_add_cancel hr]
  omega

/-- Exact fruitful-collision fraction in `ℚ`: `(r - 1) / r = 1 - 1 / r`. -/
theorem dp_collision_fruitful_fraction (r : ℕ) [NeZero r] :
    ((Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 ≠ p.2)).card : ℚ) /
      ((r : ℚ) * (r : ℚ)) = 1 - 1 / (r : ℚ) := by
  rw [dp_collision_fruitful_card r]
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [Nat.cast_mul, Nat.cast_sub hr_pos, Nat.cast_one]
  field_simp [hr_ne]

end DPTrailExtraction

/-! ## Part 2: Exact finite-space multi-target union bound in `ℚ` -/

section MultiTargetUnionBound

/-- Event that some query evaluation hits one of `k` targets in `ZMod r`. -/
def hitEvent (r q k : ℕ) [NeZero r] :
    Finset ((Fin q → ZMod r) × (Fin k → ZMod r)) :=
  Finset.univ.filter (fun ω => ∃ i : Fin q, ∃ j : Fin k, ω.1 i = ω.2 j)

/-- Event that two distinct queries collide with each other in `ZMod r`. -/
def collEvent (r q k : ℕ) [NeZero r] :
    Finset ((Fin q → ZMod r) × (Fin k → ZMod r)) :=
  Finset.univ.filter (fun ω => ∃ i j : Fin q, i < j ∧ ω.1 i = ω.1 j)

/-- Combined multi-target bad event (target hit OR self-collision). -/
def multiTargetBadEvent (r q k : ℕ) [NeZero r] :
    Finset ((Fin q → ZMod r) × (Fin k → ZMod r)) :=
  hitEvent r q k ∪ collEvent r q k

/-- Exact count of ordered index pairs `{(i, j) ∈ Fin q × Fin q | i < j}` is `q * (q - 1) / 2`. -/
lemma card_strict_pairs (q : ℕ) :
    (Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2)).card = q * (q - 1) / 2 := by
  have hlt_gt :
      (Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2)).card =
      (Finset.univ.filter (fun p : Fin q × Fin q => p.2 < p.1)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(p.2, p.1), by simp [hp], rfl⟩
  have heq :
      (Finset.univ.filter (fun p : Fin q × Fin q => p.1 = p.2)).card = q := by
    have hset : Finset.univ.filter (fun p : Fin q × Fin q => p.1 = p.2) =
        Finset.univ.image (fun i : Fin q => (i, i)) := by
      ext ⟨i, j⟩
      simp [eq_comm]
    rw [hset, Finset.card_image_of_injective]
    · simp
    · intro x y h; exact congrArg Prod.fst h
  have hpart :
      (Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2)).card +
      (Finset.univ.filter (fun p : Fin q × Fin q => p.2 < p.1)).card +
      (Finset.univ.filter (fun p : Fin q × Fin q => p.1 = p.2)).card = q * q := by
    have hdisj1 : Disjoint
        (Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2))
        (Finset.univ.filter (fun p : Fin q × Fin q => p.2 < p.1)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; exact lt_asymm h1 h2
    have hdisj2 : Disjoint
        (Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2) ∪
          Finset.univ.filter (fun p : Fin q × Fin q => p.2 < p.1))
        (Finset.univ.filter (fun p : Fin q × Fin q => p.1 = p.2)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1 with h | h <;> rw [hp2] at h <;> exact lt_irrefl _ h
    have hunion :
        (Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2) ∪
          Finset.univ.filter (fun p : Fin q × Fin q => p.2 < p.1)) ∪
          Finset.univ.filter (fun p : Fin q × Fin q => p.1 = p.2) = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_trichotomy p.1 p.2 |> fun h => by
        rcases h with h1 | h2 | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h2
        · exact Or.inl (Or.inr h3)
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion]
    simp
  rw [← hlt_gt, heq] at hpart
  have hmul : q * (q - 1) + q = q * q := by
    cases q with
    | zero => simp
    | succ m => simp [Nat.mul_succ, add_comm]
  have h2 : 2 * (Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2)).card = q * (q - 1) := by
    omega
  omega

/-- Updating a single coordinate `j` of a function `Fin k → α` gives a bijection showing
    `#{T : Fin k → ZMod r | T j = v} = r ^ (k - 1)`. -/
private lemma card_fun_coord_eq (r k : ℕ) [NeZero r] (j : Fin k) (v : ZMod r) :
    (Finset.univ.filter (fun T : Fin k → ZMod r => T j = v)).card = r ^ (k - 1) := by
  let S := Finset.univ.filter (fun T : Fin k → ZMod r => T j = v)
  let R := {j' : Fin k // j' ≠ j} → ZMod r
  have hcard : S.card = Fintype.card R := by
    refine Finset.card_bij (fun T _ => fun x : {j' : Fin k // j' ≠ j} => T x.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro T₁ h₁ T₂ h₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      funext x
      by_cases hx : x = j
      · rw [hx, h₁, h₂]
      · exact congrFun heq ⟨x, hx⟩
    · intro g _
      refine ⟨fun x => if hx : x = j then v else g ⟨x, hx⟩, ?_, ?_⟩
      · simp [S]
      · funext ⟨x, hx⟩
        simp [hx]
  rw [hcard]
  have hsub : Fintype.card {j' : Fin k // j' ≠ j} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  simp [R, ZMod.card, hsub]

/-- Fixed-query target-hit counting bound: for any fixed `f : Fin q → ZMod r`,
    at most `q * k * r ^ (k - 1)` target vectors `T : Fin k → ZMod r` collide with `f`. -/
theorem fixed_query_hit_card_le (r q k : ℕ) [NeZero r] (f : Fin q → ZMod r) :
    (Finset.univ.filter (fun T : Fin k → ZMod r => ∃ i : Fin q, ∃ j : Fin k, f i = T j)).card ≤
      q * k * r ^ (k - 1) := by
  have hsub :
      Finset.univ.filter (fun T : Fin k → ZMod r => ∃ i : Fin q, ∃ j : Fin k, f i = T j) ⊆
      (Finset.univ : Finset (Fin q × Fin k)).biUnion
        (fun p => Finset.univ.filter (fun T : Fin k → ZMod r => T p.2 = f p.1)) := by
    intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hT ⊢
    rcases hT with ⟨i, j, hij⟩
    exact ⟨(i, j), hij.symm⟩
  calc
    (Finset.univ.filter (fun T : Fin k → ZMod r => ∃ i : Fin q, ∃ j : Fin k, f i = T j)).card
      ≤ ((Finset.univ : Finset (Fin q × Fin k)).biUnion
          (fun p => Finset.univ.filter (fun T : Fin k → ZMod r => T p.2 = f p.1))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin q × Fin k)),
          (Finset.univ.filter (fun T : Fin k → ZMod r => T p.2 = f p.1)).card :=
        Finset.card_biUnion_le
    _ = ∑ _p ∈ (Finset.univ : Finset (Fin q × Fin k)), r ^ (k - 1) := by
        refine Finset.sum_congr rfl ?_
        intro p _
        exact card_fun_coord_eq r k p.2 (f p.1)
    _ = q * k * r ^ (k - 1) := by
        simp [mul_assoc]

/-- Fixed-query multi-target hit probability bound in `ℚ`: `P(hit) ≤ k * q / r`. -/
theorem fixed_query_hit_bound_rat (r q k : ℕ) [NeZero r] (f : Fin q → ZMod r) :
    ((Finset.univ.filter (fun T : Fin k → ZMod r =>
        ∃ i : Fin q, ∃ j : Fin k, f i = T j)).card : ℚ) / (r : ℚ) ^ k ≤
      (k * q : ℚ) / (r : ℚ) := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hcard := fixed_query_hit_card_le r q k f
    have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r))
    have hpow_pos : (0 : ℚ) < (r : ℚ) ^ k := pow_pos hr_pos k
    calc
      ((Finset.univ.filter (fun T : Fin k → ZMod r =>
          ∃ i : Fin q, ∃ j : Fin k, f i = T j)).card : ℚ) / (r : ℚ) ^ k
        ≤ ((q * k * r ^ (k - 1) : ℕ) : ℚ) / (r : ℚ) ^ k := by
          gcongr
      _ = (k * q : ℚ) / (r : ℚ) := by
          have hk1 : (r : ℚ) ^ k = (r : ℚ) ^ (k - 1) * (r : ℚ) := by
            conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hk), pow_succ]
          push_cast
          rw [hk1]
          have hne_r : (r : ℚ) ≠ 0 := ne_of_gt hr_pos
          have hne_p : (r : ℚ) ^ (k - 1) ≠ 0 := ne_of_gt (pow_pos hr_pos (k - 1))
          field_simp [hne_r, hne_p]

/-- Cardinality bound on `hitEvent`: at most `q * k * r ^ (q + k - 1)`. -/
theorem multiTarget_hit_card_le (r q k : ℕ) [NeZero r] (hk : 1 ≤ k) :
    (hitEvent r q k).card ≤ q * k * r ^ (q + k - 1) := by
  have hsub :
      hitEvent r q k ⊆
      (Finset.univ : Finset (Fin q × Fin k)).biUnion
        (fun p => Finset.univ.filter
          (fun ω : (Fin q → ZMod r) × (Fin k → ZMod r) => ω.2 p.2 = ω.1 p.1)) := by
    intro ω hω
    simp only [hitEvent, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hω ⊢
    rcases hω with ⟨i, j, hij⟩
    exact ⟨(i, j), hij.symm⟩
  have hfiber : ∀ p : Fin q × Fin k,
      (Finset.univ.filter
        (fun ω : (Fin q → ZMod r) × (Fin k → ZMod r) => ω.2 p.2 = ω.1 p.1)).card =
      r ^ (q + k - 1) := by
    intro p
    have hprod :
        Finset.univ.filter
          (fun ω : (Fin q → ZMod r) × (Fin k → ZMod r) => ω.2 p.2 = ω.1 p.1) =
        (Finset.univ : Finset (Fin q → ZMod r)).biUnion
          (fun f => (Finset.univ.filter (fun T : Fin k → ZMod r => T p.2 = f p.1)).image
            (fun T => (f, T))) := by
      ext ⟨f, T⟩
      simp [eq_comm]
    rw [hprod, Finset.card_biUnion]
    · have hsum_eq :
          ∑ f ∈ (Finset.univ : Finset (Fin q → ZMod r)),
            ((Finset.univ.filter (fun T : Fin k → ZMod r => T p.2 = f p.1)).image
              (fun T => (f, T))).card =
          ∑ _f ∈ (Finset.univ : Finset (Fin q → ZMod r)), r ^ (k - 1) := by
        refine Finset.sum_congr rfl ?_
        intro f _
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
        exact card_fun_coord_eq r k p.2 (f p.1)
      rw [hsum_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      simp [ZMod.card, ← pow_add, show q + (k - 1) = q + k - 1 by omega]
    · intro f₁ _ f₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro ω h₁ h₂
      simp only [Finset.mem_image] at h₁ h₂
      rcases h₁ with ⟨T₁, _, rfl⟩
      rcases h₂ with ⟨T₂, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  calc
    (hitEvent r q k).card
      ≤ ((Finset.univ : Finset (Fin q × Fin k)).biUnion
          (fun p => Finset.univ.filter
            (fun ω : (Fin q → ZMod r) × (Fin k → ZMod r) => ω.2 p.2 = ω.1 p.1))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin q × Fin k)),
          (Finset.univ.filter
            (fun ω : (Fin q → ZMod r) × (Fin k → ZMod r) => ω.2 p.2 = ω.1 p.1)).card :=
        Finset.card_biUnion_le
    _ = ∑ _p ∈ (Finset.univ : Finset (Fin q × Fin k)), r ^ (q + k - 1) := by
        refine Finset.sum_congr rfl ?_
        intro p _
        exact hfiber p
    _ = q * k * r ^ (q + k - 1) := by simp [mul_assoc]

/-- Cardinality bound on `collEvent`: at most `(q * (q - 1) / 2) * r ^ (q + k - 1)`. -/
theorem multiTarget_coll_card_le (r q k : ℕ) [NeZero r] :
    (collEvent r q k).card ≤ (q * (q - 1) / 2) * r ^ (q + k - 1) := by
  let pairs := Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2)
  have hsub :
      collEvent r q k ⊆
      pairs.biUnion
        (fun p => Finset.univ.filter
          (fun ω : (Fin q → ZMod r) × (Fin k → ZMod r) => ω.1 p.2 = ω.1 p.1)) := by
    intro ω hω
    simp only [collEvent, pairs, Finset.mem_filter, Finset.mem_univ, true_and,
               Finset.mem_biUnion] at hω ⊢
    rcases hω with ⟨i, j, hij, heq⟩
    exact ⟨(i, j), hij, heq.symm⟩
  have hfiber : ∀ p ∈ pairs,
      (Finset.univ.filter
        (fun ω : (Fin q → ZMod r) × (Fin k → ZMod r) => ω.1 p.2 = ω.1 p.1)).card =
      r ^ (q + k - 1) := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : p.2 ≠ p.1 := ne_of_gt hlt
    let S := Finset.univ.filter (fun f : Fin q → ZMod r => f p.2 = f p.1)
    have hS : S.card = r ^ (q - 1) := by
      let R := {i : Fin q // i ≠ p.2} → ZMod r
      have hcard_bij : S.card = (Finset.univ : Finset R).card := by
        refine Finset.card_bij
          (fun f _ => fun x : {i : Fin q // i ≠ p.2} => f x.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro f₁ h₁ f₂ h₂ heq
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          funext x
          by_cases hx : x = p.2
          · rw [hx, h₁, h₂]
            exact congrFun heq ⟨p.1, hne.symm⟩
          · exact congrFun heq ⟨x, hx⟩
        · intro g _
          refine ⟨fun x => if hx : x = p.2 then g ⟨p.1, hne.symm⟩ else g ⟨x, hx⟩, ?_, ?_⟩
          · simp [S, hne.symm]
          · funext ⟨x, hx⟩
            simp [hx]
      rw [hcard_bij, Finset.card_univ]
      have hsubc : Fintype.card {i : Fin q // i ≠ p.2} = q - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      simp [R, ZMod.card, hsubc]
    have hcard_eq :
        (Finset.univ.filter
          (fun ω : (Fin q → ZMod r) × (Fin k → ZMod r) => ω.1 p.2 = ω.1 p.1)).card =
        S.card * r ^ k := by
      have heq_set :
          Finset.univ.filter
            (fun ω : (Fin q → ZMod r) × (Fin k → ZMod r) => ω.1 p.2 = ω.1 p.1) =
          S ×ˢ (Finset.univ : Finset (Fin k → ZMod r)) := by
        ext ⟨f, T⟩
        simp [S]
      rw [heq_set, Finset.card_product]
      simp [ZMod.card]
    rw [hcard_eq]
    rw [show S.card = r ^ (q - 1) from hS, ← pow_add]
    have : q - 1 + k = q + k - 1 := by omega
    rw [this]
  calc
    (collEvent r q k).card
      ≤ (pairs.biUnion
          (fun p => Finset.univ.filter
            (fun ω : (Fin q → ZMod r) × (Fin k → ZMod r) => ω.1 p.2 = ω.1 p.1))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ pairs,
          (Finset.univ.filter
            (fun ω : (Fin q → ZMod r) × (Fin k → ZMod r) => ω.1 p.2 = ω.1 p.1)).card :=
        Finset.card_biUnion_le
    _ = ∑ _p ∈ pairs, r ^ (q + k - 1) := Finset.sum_congr rfl hfiber
    _ = pairs.card * r ^ (q + k - 1) := by simp
    _ = (q * (q - 1) / 2) * r ^ (q + k - 1) := by rw [card_strict_pairs q]

/-- Exact finite-space multi-target union bound in `ℚ`:
    for `q` queries and `k` independent targets in a group of prime order `r`,
    the combined probability of a target hit or self-collision is at most
    `k * q / r + q * (q - 1) / (2 * r)`. -/
theorem multiTarget_union_bound_rat (r q k : ℕ) [NeZero r] :
    ((multiTargetBadEvent r q k).card : ℚ) / (r : ℚ) ^ (q + k) ≤
      (k * q : ℚ) / (r : ℚ) + (q * (q - 1) : ℚ) / (2 * (r : ℚ)) := by
  by_cases hk : k = 0
  · subst hk
    have hhit_empty : hitEvent r q 0 = ∅ := by
      ext ω
      simp [hitEvent]
    have hbad_eq : multiTargetBadEvent r q 0 = collEvent r q 0 := by
      simp [multiTargetBadEvent, hhit_empty]
    rw [hbad_eq]
    by_cases hq : q = 0
    · subst hq
      have hcoll_empty : collEvent r 0 0 = ∅ := by
        ext ω
        simp [collEvent]
      simp [hcoll_empty]
    · have hcard := multiTarget_coll_card_le r q 0
      have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r))
      have heven : 2 ∣ q * (q - 1) := Nat.even_mul_pred_self q |>.two_dvd
      have hdiv_cast : ((q * (q - 1) / 2 : ℕ) : ℚ) = (q * (q - 1) : ℚ) / 2 := by
        have h := Nat.cast_div heven (by norm_num : (2 : ℚ) ≠ 0)
        simpa [Nat.cast_mul, Nat.cast_sub (Nat.pos_of_ne_zero hq)] using h
      calc
        ((collEvent r q 0).card : ℚ) / (r : ℚ) ^ (q + 0)
          ≤ (((q * (q - 1) / 2) * r ^ (q + 0 - 1) : ℕ) : ℚ) / (r : ℚ) ^ (q + 0) := by
            gcongr
        _ = (q * (q - 1) : ℚ) / (2 * (r : ℚ)) := by
            have hpow : (r : ℚ) ^ q = (r : ℚ) ^ (q - 1) * (r : ℚ) := by
              conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hq), pow_succ]
            rw [Nat.cast_mul, hdiv_cast, Nat.cast_pow, add_zero, hpow]
            have hne_r : (r : ℚ) ≠ 0 := ne_of_gt hr_pos
            have hne_p : (r : ℚ) ^ (q - 1) ≠ 0 := ne_of_gt (pow_pos hr_pos (q - 1))
            field_simp [hne_r, hne_p]
        _ = (0 * q : ℚ) / (r : ℚ) + (q * (q - 1) : ℚ) / (2 * (r : ℚ)) := by simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hcard_union :
        (multiTargetBadEvent r q k).card ≤
          (q * k + q * (q - 1) / 2) * r ^ (q + k - 1) := by
      calc
        (multiTargetBadEvent r q k).card
          ≤ (hitEvent r q k).card + (collEvent r q k).card :=
            Finset.card_union_le _ _
        _ ≤ q * k * r ^ (q + k - 1) + (q * (q - 1) / 2) * r ^ (q + k - 1) :=
            Nat.add_le_add (multiTarget_hit_card_le r q k hk1) (multiTarget_coll_card_le r q k)
        _ = (q * k + q * (q - 1) / 2) * r ^ (q + k - 1) := by ring
    have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r))
    have hdiv_cast : ((q * (q - 1) / 2 : ℕ) : ℚ) = (q * (q - 1) : ℚ) / 2 := by
      have heven : 2 ∣ q * (q - 1) := Nat.even_mul_pred_self q |>.two_dvd
      have h := Nat.cast_div heven (by norm_num : (2 : ℚ) ≠ 0)
      cases q with
      | zero => simp
      | succ m => simpa [Nat.cast_mul] using h
    calc
      ((multiTargetBadEvent r q k).card : ℚ) / (r : ℚ) ^ (q + k)
        ≤ (((q * k + q * (q - 1) / 2) * r ^ (q + k - 1) : ℕ) : ℚ) / (r : ℚ) ^ (q + k) := by
          gcongr
      _ = (k * q : ℚ) / (r : ℚ) + (q * (q - 1) : ℚ) / (2 * (r : ℚ)) := by
          have hpow : (r : ℚ) ^ (q + k) = (r : ℚ) ^ (q + k - 1) * (r : ℚ) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q + k), pow_succ]
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hdiv_cast, Nat.cast_pow, hpow]
          have hne_r : (r : ℚ) ≠ 0 := ne_of_gt hr_pos
          have hne_p : (r : ℚ) ^ (q + k - 1) ≠ 0 := ne_of_gt (pow_pos hr_pos (q + k - 1))
          field_simp [hne_r, hne_p]

/-- Specialization to `k = 1` target recovers the classical quadratic bound `q * (q + 1) / (2 * r)`. -/
theorem single_target_bound_eq (r q : ℕ) :
    ((1 : ℕ) * q : ℚ) / (r : ℚ) + (q * (q - 1) : ℚ) / (2 * (r : ℚ)) =
      (q * (q + 1) : ℚ) / (2 * (r : ℚ)) := by
  by_cases hr : (r : ℚ) = 0
  · simp [hr]
  · field_simp [hr]
    ring

/-- Quadratic query lower bound from the union bound: reaching bound `≥ 1 / 2` forces
    `r ≤ 2 * k * q + q * (q - 1)` (hence `Ω(√r)` when `k = 1` and `Ω(r / k)` when `q ≤ k`). -/
theorem multiTarget_query_lower_bound_rat (r q k : ℕ) [NeZero r]
    (hhalf : (1 : ℚ) / 2 ≤ (k * q : ℚ) / (r : ℚ) + (q * (q - 1) : ℚ) / (2 * (r : ℚ))) :
    (r : ℚ) ≤ 2 * (k : ℚ) * (q : ℚ) + (q : ℚ) * ((q : ℚ) - 1) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r))
  have hmul : (1 / 2 : ℚ) * (2 * (r : ℚ)) ≤
      ((k * q : ℚ) / (r : ℚ) + (q * (q - 1) : ℚ) / (2 * (r : ℚ))) * (2 * (r : ℚ)) :=
    mul_le_mul_of_nonneg_right hhalf (by linarith)
  have hne : (r : ℚ) ≠ 0 := ne_of_gt hr_pos
  have hrhs :
      ((k * q : ℚ) / (r : ℚ) + (q * (q - 1) : ℚ) / (2 * (r : ℚ))) * (2 * (r : ℚ)) =
      2 * (k : ℚ) * (q : ℚ) + (q : ℚ) * ((q : ℚ) - 1) := by
    field_simp [hne]
  linarith

/-- Generic affine bridge (connecting to S-01763): a set of `q` query pairs `(aᵢ, bᵢ)` with
    nonzero `bᵢ` and `k` targets `nⱼ` induces at most `k * q + q * (q - 1) / 2` linear
    collision constraints in `ZMod r`, yielding the same rational bound divided by `r`. -/
theorem affine_multiTarget_union_card_rat (r q k : ℕ) [NeZero r]
    (queries : Fin q → DPTrail r) (targets : Fin k → ZMod r)
    (badSecrets : Finset (ZMod r))
    (hbad : badSecrets ⊆
      ((Finset.univ : Finset (Fin q × Fin k)).biUnion
        (fun p => Finset.univ.filter (fun x : ZMod r =>
          (queries p.1).a + (queries p.1).b * targets p.2 = x))) ∪
      ((Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2)).biUnion
        (fun p => Finset.univ.filter (fun x : ZMod r =>
          (queries p.2).a - (queries p.1).a = x)))) :
    (badSecrets.card : ℚ) / (r : ℚ) ≤
      (k * q : ℚ) / (r : ℚ) + (q * (q - 1) : ℚ) / (2 * (r : ℚ)) := by
  have hcard1 :
      ((Finset.univ : Finset (Fin q × Fin k)).biUnion
        (fun p => Finset.univ.filter (fun x : ZMod r =>
          (queries p.1).a + (queries p.1).b * targets p.2 = x))).card ≤ q * k := by
    calc
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin q × Fin k)),
            (Finset.univ.filter (fun x : ZMod r =>
              (queries p.1).a + (queries p.1).b * targets p.2 = x)).card :=
          Finset.card_biUnion_le
      _ = ∑ _p ∈ (Finset.univ : Finset (Fin q × Fin k)), 1 := by
          refine Finset.sum_congr rfl ?_
          intro p _
          have hsing : Finset.univ.filter (fun x : ZMod r =>
              (queries p.1).a + (queries p.1).b * targets p.2 = x) =
              {(queries p.1).a + (queries p.1).b * targets p.2} := by
            ext x; simp [eq_comm]
          rw [hsing, Finset.card_singleton]
      _ = q * k := by simp
  have hcard2 :
      ((Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2)).biUnion
        (fun p => Finset.univ.filter (fun x : ZMod r =>
          (queries p.2).a - (queries p.1).a = x))).card ≤ q * (q - 1) / 2 := by
    calc
      _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2),
            (Finset.univ.filter (fun x : ZMod r =>
              (queries p.2).a - (queries p.1).a = x)).card :=
          Finset.card_biUnion_le
      _ = ∑ _p ∈ Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2), 1 := by
          refine Finset.sum_congr rfl ?_
          intro p _
          have hsing : Finset.univ.filter (fun x : ZMod r =>
              (queries p.2).a - (queries p.1).a = x) =
              {(queries p.2).a - (queries p.1).a} := by
            ext x; simp [eq_comm]
          rw [hsing, Finset.card_singleton]
      _ = q * (q - 1) / 2 := by simp [card_strict_pairs q]
  have hle_nat : badSecrets.card ≤ q * k + q * (q - 1) / 2 :=
    (Finset.card_le_card hbad).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hcard1 hcard2))
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r))
  have hdiv_cast : ((q * (q - 1) / 2 : ℕ) : ℚ) = (q * (q - 1) : ℚ) / 2 := by
    have heven : 2 ∣ q * (q - 1) := Nat.even_mul_pred_self q |>.two_dvd
    have h := Nat.cast_div heven (by norm_num : (2 : ℚ) ≠ 0)
    cases q with
    | zero => simp
    | succ m => simpa [Nat.cast_mul] using h
  calc
    (badSecrets.card : ℚ) / (r : ℚ)
      ≤ ((q * k + q * (q - 1) / 2 : ℕ) : ℚ) / (r : ℚ) := by gcongr
    _ = (k * q : ℚ) / (r : ℚ) + (q * (q - 1) : ℚ) / (2 * (r : ℚ)) := by
        rw [Nat.cast_add, Nat.cast_mul, hdiv_cast]
        have hne : (r : ℚ) ≠ 0 := ne_of_gt hr_pos
        field_simp [hne]

end MultiTargetUnionBound

/-! ## Part 3: Parallel work conservation, DP overhead, and `k`-target `√(k * r)` scaling -/

section ParallelWorkAndScaling

/-- Wall time per processor in van Oorschot-Wiener parallel DP search:
    `T_wall = W_coll / m + 1 / θ`. -/
noncomputable def wallTime (W_coll m θ : ℝ) : ℝ := W_coll / m + 1 / θ

/-- Total group operations across all `m` processors: `W_total = m * T_wall`. -/
noncomputable def totalWork (W_coll m θ : ℝ) : ℝ := m * wallTime W_coll m θ

/-- Exact rational work conservation: `m * (W_coll / m + 1 / θ) = W_coll + m / θ`. -/
theorem work_conservation_rat (W_coll m θ : ℚ) (hm : m ≠ 0) :
    m * (W_coll / m + 1 / θ) = W_coll + m / θ := by
  field_simp [hm]

/-- Exact real work conservation: `W_total = W_coll + m / θ`. -/
theorem work_conservation_real (W_coll m θ : ℝ) (hm : m ≠ 0) :
    totalWork W_coll m θ = W_coll + m / θ := by
  unfold totalWork wallTime
  field_simp [hm]

/-- Parallel DP search never performs less total work than the collision work `W_coll`. -/
theorem totalWork_ge_coll (W_coll m θ : ℝ) (hm : 0 < m) (hθ : 0 < θ) :
    W_coll ≤ totalWork W_coll m θ := by
  rw [work_conservation_real W_coll m θ (ne_of_gt hm)]
  have hpos : 0 ≤ m / θ := div_nonneg (le_of_lt hm) (le_of_lt hθ)
  linarith

/-- Overhead threshold equivalence: `m / θ ≤ ε * W_coll ↔ m ≤ ε * θ * W_coll`. -/
theorem dp_overhead_le_eps_iff (W_coll m θ ε : ℝ) (hθ : 0 < θ) :
    m / θ ≤ ε * W_coll ↔ m ≤ ε * θ * W_coll := by
  rw [div_le_iff₀ hθ]
  ring_nf

/-- Linear `m`-fold wall-time speedup (up to factor `1 + ε`) when DP rate `θ` satisfies
    `m / θ ≤ ε * W_coll`. -/
theorem wallTime_linear_speedup (W_coll m θ ε : ℝ) (hm : 0 < m) (_hθ : 0 < θ)
    (hov : m / θ ≤ ε * W_coll) :
    wallTime W_coll m θ ≤ (1 + ε) * (W_coll / m) ∧
    totalWork W_coll m θ ≤ (1 + ε) * W_coll := by
  have hwt : totalWork W_coll m θ ≤ (1 + ε) * W_coll := by
    rw [work_conservation_real W_coll m θ (ne_of_gt hm)]
    linarith
  refine ⟨?_, hwt⟩
  have hdiv : wallTime W_coll m θ = totalWork W_coll m θ / m := by
    unfold totalWork
    field_simp [ne_of_gt hm]
  rw [hdiv]
  have hstep : totalWork W_coll m θ / m ≤ ((1 + ε) * W_coll) / m :=
    div_le_div_of_nonneg_right hwt (le_of_lt hm)
  linarith [show ((1 + ε) * W_coll) / m = (1 + ε) * (W_coll / m) by ring]

/-- Parallelism cannot reduce total work below `Ω(√r)`. -/
theorem totalWork_omega_sqrt (W_coll m θ c r : ℝ) (hm : 0 < m) (hθ : 0 < θ)
    (hcoll : c * Real.sqrt r ≤ W_coll) :
    c * Real.sqrt r ≤ totalWork W_coll m θ :=
  hcoll.trans (totalWork_ge_coll W_coll m θ hm hθ)

/-- Per-target work identity: `c * √(r / k) = c * √r / √k`. -/
theorem per_target_sqrt_eq (c r k : ℝ) (hr : 0 ≤ r) (_hk : 0 ≤ k) :
    c * Real.sqrt (r / k) = c * Real.sqrt r / Real.sqrt k := by
  rw [Real.sqrt_div hr k]
  ring

/-- Batch `k`-target total work identity: `k * (c * √(r / k)) = c * √(k * r)`. -/
theorem batch_k_target_total_eq (c r k : ℝ) (hr : 0 ≤ r) (hk : 0 < k) :
    k * (c * Real.sqrt (r / k)) = c * Real.sqrt (k * r) := by
  rw [Real.sqrt_div hr k, Real.sqrt_mul (le_of_lt hk) r]
  have hne : Real.sqrt k ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk)
  field_simp [hne]
  rw [Real.sq_sqrt (le_of_lt hk)]
  ring

/-- Exact `√k`-fold reduction ratio compared to `k` independent single-target runs. -/
theorem k_target_saving_ratio (c r k : ℝ) (hc : c ≠ 0) (hr : 0 < r) (hk : 0 < k) :
    (c * Real.sqrt (k * r)) / (k * (c * Real.sqrt r)) = 1 / Real.sqrt k := by
  rw [Real.sqrt_mul (le_of_lt hk) r]
  have hsr : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
  have hsk : Real.sqrt k ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk)
  field_simp [hc, hsr, hsk]
  exact Real.sq_sqrt (le_of_lt hk)

/-- Sharp upper harmonic envelope: `∑_{j=1}^k 1 / √j ≤ 2 * √k - 1` for all `k ≥ 1`. -/
theorem harmonic_inv_sqrt_upper (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt (k : ℝ) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero =>
    norm_num
  | succ m ih =>
    have ih' := ih (by omega)
    have hsplit : Finset.Icc 1 (1 + (m + 1)) =
        insert (1 + (m + 1)) (Finset.Icc 1 (1 + m)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : 1 + (m + 1) ∉ Finset.Icc 1 (1 + m) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem]
    set a : ℝ := Real.sqrt ((1 + m : ℕ) : ℝ)
    set b : ℝ := Real.sqrt ((1 + (m + 1) : ℕ) : ℝ)
    have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 + m ≤ 1 + (m + 1)))
    have hdiff_sq : b ^ 2 - a ^ 2 = 1 := by
      dsimp [a, b]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast
      ring
    have hstep : 1 / b ≤ 2 * (b - a) := by
      rw [div_le_iff₀ hb_pos]
      have hfactor : 2 * (b - a) * b ≥ (b - a) * (b + a) := by
        nlinarith
      linarith
    linarith

/-- Sharp lower harmonic envelope: `2 * (√(k + 1) - 1) ≤ ∑_{j=1}^k 1 / √j` for all `k`. -/
theorem harmonic_inv_sqrt_lower_sharp (k : ℕ) :
    2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - 1) ≤
      ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / Real.sqrt (j : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem]
    set a : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ)
    set b : ℝ := Real.sqrt ((k + 2 : ℕ) : ℝ)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k + 1 ≤ k + 2))
    have hdiff_sq : b ^ 2 - a ^ 2 = 1 := by
      dsimp [a, b]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast
      ring
    have hstep : 2 * (b - a) ≤ 1 / a := by
      rw [le_div_iff₀ ha_pos]
      have hfactor : 2 * (b - a) * a ≤ (b - a) * (b + a) := by
        nlinarith
      linarith
    linarith

/-- Clean lower envelope: `√k ≤ ∑_{j=1}^k 1 / √j` for all `k`. -/
theorem harmonic_inv_sqrt_lower (k : ℕ) :
    Real.sqrt (k : ℝ) ≤ ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / Real.sqrt (j : ℝ) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hsum_le : ∑ _j ∈ Finset.Icc 1 k, (1 : ℝ) / Real.sqrt (k : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / Real.sqrt (j : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have _hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      have hjs_pos : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hle : Real.sqrt (j : ℝ) ≤ Real.sqrt (k : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hjk)
      exact one_div_le_one_div_of_le hjs_pos hle
    have hcard : (Finset.Icc 1 k).card = k := by simp
    have hne : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hlhs : ∑ _j ∈ Finset.Icc 1 k, (1 : ℝ) / Real.sqrt (k : ℝ) = Real.sqrt (k : ℝ) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      field_simp [hne]
      exact (Real.sq_sqrt (by positivity)).symm
    linarith

/-- Exact `Θ(√(k * r))` sequential all-`k`-targets work envelope:
    `c * √(k * r) ≤ ∑_{j=1}^k c * √(r / j) ≤ 2 * c * √(k * r)`. -/
theorem seq_multiTarget_theta_sqrt_kr (c r : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (k : ℕ) (hk : 1 ≤ k) :
    c * Real.sqrt ((k : ℝ) * r) ≤
      ∑ j ∈ Finset.Icc 1 k, c * Real.sqrt (r / (j : ℝ)) ∧
    ∑ j ∈ Finset.Icc 1 k, c * Real.sqrt (r / (j : ℝ)) ≤
      2 * c * Real.sqrt ((k : ℝ) * r) := by
  have hrew : ∑ j ∈ Finset.Icc 1 k, c * Real.sqrt (r / (j : ℝ)) =
      (c * Real.sqrt r) * ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / Real.sqrt (j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Real.sqrt_div hr (j : ℝ)]
    ring
  have hcoef : 0 ≤ c * Real.sqrt r := mul_nonneg hc (Real.sqrt_nonneg r)
  have hkr : Real.sqrt ((k : ℝ) * r) = Real.sqrt (k : ℝ) * Real.sqrt r :=
    Real.sqrt_mul (by positivity) r
  rw [hrew, hkr]
  constructor
  · have hlo := mul_le_mul_of_nonneg_left (harmonic_inv_sqrt_lower k) hcoef
    linarith
  · have hhi : ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      linarith [harmonic_inv_sqrt_upper k hk]
    have hhi' := mul_le_mul_of_nonneg_left hhi hcoef
    linarith

/-- Cauchy-Schwarz envelope relating the `∑ 1 / √j` work factor to the harmonic number `H_k`. -/
theorem harmonic_inv_sqrt_cauchy_schwarz (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / Real.sqrt (j : ℝ)) ^ 2 ≤
      (k : ℝ) * ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.Icc 1 k) (fun _ : ℕ => (1 : ℝ)) (fun j : ℕ => (1 : ℝ) / Real.sqrt (j : ℝ))
  have hlhs : ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) * ((1 : ℝ) / Real.sqrt (j : ℝ)) =
      ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / Real.sqrt (j : ℝ) := by
    simp
  have hrhs1 : ∑ _j ∈ Finset.Icc 1 k, (1 : ℝ) ^ 2 = (k : ℝ) := by
    simp
  have hrhs2 : ∑ j ∈ Finset.Icc 1 k, ((1 : ℝ) / Real.sqrt (j : ℝ)) ^ 2 =
      ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

/-- Cauchy-Schwarz work-allocation lower bound: for any work split `w₁, …, w_k` with
    `∑ wᵢ = W`, the quadratic collision-probability proxy `∑ wᵢ² / r` is minimized by
    uniform allocation `wᵢ = W / k`, satisfying `W² / (k * r) ≤ ∑ wᵢ² / r`. -/
theorem work_allocation_cauchy_schwarz (k : ℕ) (r : ℝ) (hr : 0 < r) (w : Fin k → ℝ) :
    (∑ i : Fin k, w i) ^ 2 / ((k : ℝ) * r) ≤ ∑ i : Fin k, (w i) ^ 2 / r := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin k)) (fun _ : Fin k => (1 : ℝ)) w
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
               nsmul_eq_mul, mul_one] at hcs
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [div_le_iff₀ (mul_pos hk_pos hr)]
    have hsum : (∑ i : Fin k, (w i) ^ 2 / r) * ((k : ℝ) * r) =
        (k : ℝ) * ∑ i : Fin k, (w i) ^ 2 := by
      rw [← Finset.sum_div]
      have hr_ne : r ≠ 0 := ne_of_gt hr
      field_simp [hr_ne]
    rw [hsum]
    exact hcs

/-- Parallel multi-target DP work conservation (resetting tables across `k` sequential target
    phases): total work equals `(∑_{j=1}^k c * √(r / j)) + m * k / θ`, bounded in
    `[c * √(k * r), 2 * c * √(k * r) + m * k / θ]`. -/
theorem parallel_multiTarget_work_conservation (c r m θ : ℝ)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hm : 0 < m) (hθ : 0 < θ) (k : ℕ) (hk : 1 ≤ k) :
    let W_seq := ∑ j ∈ Finset.Icc 1 k, c * Real.sqrt (r / (j : ℝ))
    let W_tot := m * (W_seq / m + (k : ℝ) / θ)
    W_tot = W_seq + m * (k : ℝ) / θ ∧
    c * Real.sqrt ((k : ℝ) * r) ≤ W_tot ∧
    W_tot ≤ 2 * c * Real.sqrt ((k : ℝ) * r) + m * (k : ℝ) / θ := by
  intro W_seq W_tot
  have hcons : W_tot = W_seq + m * (k : ℝ) / θ := by
    dsimp [W_tot]
    have hm_ne : m ≠ 0 := ne_of_gt hm
    field_simp [hm_ne]
  have ⟨hlo, hhi⟩ := seq_multiTarget_theta_sqrt_kr c r hc hr k hk
  have hdp_nonneg : 0 ≤ m * (k : ℝ) / θ :=
    div_nonneg (mul_nonneg (le_of_lt hm) (by positivity)) (le_of_lt hθ)
  refine ⟨hcons, ?_, ?_⟩ <;> linarith

end ParallelWorkAndScaling

end VanOorschotWiener

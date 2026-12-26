import Mathlib.Tactic

/-!
# T-9657 (ECDLP.R1079): Fixed-Jump-Index 2-Cycle Condition for Min-Branch X-Only Walks

This standalone module formally proves, without `sorry` or custom axioms, the exact
algebraic and group-theoretic condition under which an index-dispatched min-branch
x-only Pollard-rho walk enters a fixed-jump-index 2-cycle `{S, S'}`.

Key design choices:
1. The base field `F` (`[Field F]`) is separated from the linear order `K` (`[LinearOrder K]`)
   used to compare canonical x-coordinate representatives (e.g., `F = ZMod p` with
   `xCoord : G → ℕ` via `ZMod.val`), because finite fields carry no field-compatible
   `LinearOrder`.
2. We prove the explicit short-Weierstrass affine chord-addition inverse identity
   `(S + P) + (-P) = S` and negation-symmetry of `{x(S + P), x(S - P)}` directly over any
   `[Field F]`.
3. Every 2-cycle theorem is non-vacuous: `step S = S'` and `step S' = S` are *derived*
   from the index collision `idx (x S) = idx (x S') = i`, the two min-branch inequalities,
   and group-law cancellation `(S + P) - P = S` (never assumed as hypotheses).
-/

namespace ECDLP.R1079

/-! ## Part 1: Explicit Short-Weierstrass Affine Chord Addition & Inverse Identity -/

section AffineShortWeierstrass

variable {F : Type*} [Field F]

/-- Short-Weierstrass affine curve predicate `y^2 = x^3 + a*x + b`. -/
def OnSW (a b x y : F) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- Short-Weierstrass nonsingularity discriminant `4*a^3 + 27*b^2`. -/
def swDisc (a b : F) : F :=
  4 * a ^ 3 + 27 * b ^ 2

/-- Negation `(x, y) ↦ (x, -y)` preserves the short-Weierstrass curve equation. -/
theorem neg_onSW {a b x y : F} (h : OnSW a b x y) : OnSW a b x (-y) := by
  unfold OnSW at h ⊢
  linear_combination h

/-- Affine chord-addition slope `λ(S, P) = (yP - yS) / (xP - xS)`. -/
def chordSlope (xS yS xP yP : F) : F :=
  (yP - yS) / (xP - xS)

/-- Affine chord-addition x-coordinate `x(S + P)`. -/
def chordAddX (xS yS xP yP : F) : F :=
  (chordSlope xS yS xP yP) ^ 2 - xS - xP

/-- Affine chord-addition y-coordinate `y(S + P)`. -/
def chordAddY (xS yS xP yP : F) : F :=
  chordSlope xS yS xP yP * (xS - chordAddX xS yS xP yP) - yS

/-- Chord-addition curve closure: if `S, P ∈ E_{a,b}` with `xS ≠ xP`, then `S + P ∈ E_{a,b}`. -/
theorem chordAdd_onSW {a b xS yS xP yP : F}
    (hS : OnSW a b xS yS) (hP : OnSW a b xP yP) (hne : xP - xS ≠ 0) :
    OnSW a b (chordAddX xS yS xP yP) (chordAddY xS yS xP yP) := by
  unfold OnSW at hS hP ⊢
  set lam := chordSlope xS yS xP yP
  have hlam : lam * (xP - xS) = yP - yS := div_mul_cancel₀ _ hne
  have hdiff : (xP - xS) * (lam * (yP + yS)) =
      (xP - xS) * (xP ^ 2 + xP * xS + xS ^ 2 + a) := by
    linear_combination (yP + yS) * hlam + hP - hS
  have hsum : lam * (yP + yS) = xP ^ 2 + xP * xS + xS ^ 2 + a :=
    mul_left_cancel₀ hne hdiff
  have h2ly : 2 * lam * yS + lam ^ 2 * (xP - xS) = xP ^ 2 + xP * xS + xS ^ 2 + a := by
    linear_combination hsum + lam * hlam
  change (lam * (xS - (lam ^ 2 - xS - xP)) - yS) ^ 2 =
    (lam ^ 2 - xS - xP) ^ 3 + a * (lam ^ 2 - xS - xP) + b
  linear_combination hS + (lam ^ 2 - 2 * xS - xP) * h2ly

/-- Exact negation-pair identity: `x((-S) + (-P)) = x(S + P)`. -/
theorem chordAddX_neg_neg (xS yS xP yP : F) :
    chordAddX xS (-yS) xP (-yP) = chordAddX xS yS xP yP := by
  unfold chordAddX chordSlope
  have h : (-yP - -yS) / (xP - xS) = -((yP - yS) / (xP - xS)) := by ring
  rw [h, neg_sq]

/-- Exact negation-swap identity: `x((-S) + P) = x(S + (-P))`. -/
theorem chordAddX_neg_left (xS yS xP yP : F) :
    chordAddX xS (-yS) xP yP = chordAddX xS yS xP (-yP) := by
  unfold chordAddX chordSlope
  have h : (yP - -yS) / (xP - xS) = -((-yP - yS) / (xP - xS)) := by ring
  rw [h, neg_sq]

/-- Exact slope negation for subtracting `P` back from `S' = S + P`:
    `λ(S', -P) = -λ(S, P)` whenever `xP ≠ xS` and `xP ≠ x(S + P)`. -/
theorem chordSlope_sub_cancel {xS yS xP yP : F}
    (h1 : xP - xS ≠ 0) (h2 : xP - chordAddX xS yS xP yP ≠ 0) :
    chordSlope (chordAddX xS yS xP yP) (chordAddY xS yS xP yP) xP (-yP) =
      -chordSlope xS yS xP yP := by
  set lam := chordSlope xS yS xP yP
  set x' := chordAddX xS yS xP yP
  have hlam : lam * (xP - xS) = yP - yS := div_mul_cancel₀ _ h1
  change (-yP - (lam * (xS - x') - yS)) / (xP - x') = -lam
  rw [div_eq_iff h2]
  linear_combination hlam

/-- Exact affine x-coordinate cancellation: `x((S + P) + (-P)) = xS`. -/
theorem chordAddX_sub_cancel {xS yS xP yP : F}
    (h1 : xP - xS ≠ 0) (h2 : xP - chordAddX xS yS xP yP ≠ 0) :
    chordAddX (chordAddX xS yS xP yP) (chordAddY xS yS xP yP) xP (-yP) = xS := by
  change (chordSlope (chordAddX xS yS xP yP) (chordAddY xS yS xP yP) xP (-yP)) ^ 2 -
    chordAddX xS yS xP yP - xP = xS
  rw [chordSlope_sub_cancel h1 h2, neg_sq]
  unfold chordAddX
  ring

/-- Exact affine y-coordinate cancellation: `y((S + P) + (-P)) = yS`. -/
theorem chordAddY_sub_cancel {xS yS xP yP : F}
    (h1 : xP - xS ≠ 0) (h2 : xP - chordAddX xS yS xP yP ≠ 0) :
    chordAddY (chordAddX xS yS xP yP) (chordAddY xS yS xP yP) xP (-yP) = yS := by
  change chordSlope (chordAddX xS yS xP yP) (chordAddY xS yS xP yP) xP (-yP) *
    (chordAddX xS yS xP yP -
      chordAddX (chordAddX xS yS xP yP) (chordAddY xS yS xP yP) xP (-yP)) -
    chordAddY xS yS xP yP = yS
  rw [chordSlope_sub_cancel h1 h2, chordAddX_sub_cancel h1 h2]
  unfold chordAddY
  ring

/-- Symmetric affine cancellation for the `-P` branch: `x((S - P) + P) = xS` and `y((S - P) + P) = yS`. -/
theorem chordAdd_add_cancel {xS yS xP yP : F}
    (h1 : xP - xS ≠ 0) (h2 : xP - chordAddX xS yS xP (-yP) ≠ 0) :
    chordAddX (chordAddX xS yS xP (-yP)) (chordAddY xS yS xP (-yP)) xP yP = xS ∧
    chordAddY (chordAddX xS yS xP (-yP)) (chordAddY xS yS xP (-yP)) xP yP = yS := by
  have hx := chordAddX_sub_cancel (xS := xS) (yS := yS) (xP := xP) (yP := -yP) h1 h2
  have hy := chordAddY_sub_cancel (xS := xS) (yS := yS) (xP := xP) (yP := -yP) h1 h2
  rw [neg_neg] at hx hy
  exact ⟨hx, hy⟩

/-- Explicit affine short-Weierstrass min-branch x-only 2-cycle condition:
    given an ordered representative map `ord : F → K` (e.g. `ZMod.val` on `𝔽_p`),
    an index function `idx : K → ℕ`, a nonsingular short-Weierstrass curve `E_{a,b}`,
    points `S = (xS, yS)`, `P = (xP, yP)` on `E_{a,b}`, and `S' = (x', y') = S + P`,
    if the same jump index `i` is selected at both `xS` and `x'`, the `+P` branch wins
    at `S`, and `ord xS < ord (x(S' + P))`, then `S' ∈ E_{a,b}` and the min-branch
    x-coordinate map sends `S ↦ x'` and `S' ↦ xS` (forming a 2-cycle `{ord xS, ord x'}`). -/
theorem sw_affine_fixed_index_two_cycle
    {K : Type*} [LinearOrder K]
    (ord : F → K) (idx : K → ℕ) (i : ℕ)
    (a b xS yS xP yP : F)
    (h_disc : swDisc a b ≠ 0)
    (hS : OnSW a b xS yS)
    (hP : OnSW a b xP yP)
    (h1 : xP - xS ≠ 0)
    (h2 : xP - chordAddX xS yS xP yP ≠ 0)
    (h_idx_S : idx (ord xS) = i)
    (h_idx_S' : idx (ord (chordAddX xS yS xP yP)) = i)
    (h_lt_S : ord (chordAddX xS yS xP yP) < ord (chordAddX xS yS xP (-yP)))
    (h_lt_S' : ord xS < ord (chordAddX (chordAddX xS yS xP yP) (chordAddY xS yS xP yP) xP yP))
    (h_ne : ord xS ≠ ord (chordAddX xS yS xP yP)) :
    let x' := chordAddX xS yS xP yP
    let y' := chordAddY xS yS xP yP
    swDisc a b ≠ 0 ∧
    OnSW a b x' y' ∧
    idx (ord xS) = idx (ord x') ∧
    min (ord (chordAddX xS yS xP yP)) (ord (chordAddX xS yS xP (-yP))) = ord x' ∧
    min (ord (chordAddX x' y' xP yP)) (ord (chordAddX x' y' xP (-yP))) = ord xS ∧
    ord xS ≠ ord x' := by
  dsimp only
  refine ⟨h_disc, chordAdd_onSW hS hP h1, h_idx_S.trans h_idx_S'.symm, ?_, ?_, h_ne⟩
  · exact min_eq_left (le_of_lt h_lt_S)
  · rw [chordAddX_sub_cancel h1 h2]
    exact min_eq_right (le_of_lt h_lt_S')

end AffineShortWeierstrass

/-! ## Part 2: Index-Dispatched Min-Branch Walk on an Elliptic Curve Group -/

section IndexedMinBranchWalk

/-- A 2-cycle of a map `f`: `f` swaps two distinct elements `u` and `v`. -/
def TwoCycle {α : Type*} (f : α → α) (u v : α) : Prop :=
  f u = v ∧ f v = u ∧ u ≠ v

/-- A nonsingular short-Weierstrass curve group `(G, +)` over a field `F`, equipped
    with a negation-invariant x-coordinate projection `xCoord : G → K` into a linearly
    ordered set `K` (e.g., canonical `ZMod.val ∈ ℕ` for `F = 𝔽_p`). -/
structure SWCurveGroup (F : Type*) [Field F] (K : Type*) [LinearOrder K]
    (G : Type*) [AddCommGroup G] where
  a : F
  b : F
  h_disc : swDisc a b ≠ 0
  xCoord : G → K
  xCoord_neg : ∀ P : G, xCoord (-P) = xCoord P

variable {F : Type*} [Field F] {K : Type*} [LinearOrder K] {G : Type*} [AddCommGroup G]

/-- Index-dispatched min-branch walk step: look up `P = J (idx (x S))` and move to
    `S + P` if `x(S + P) < x(S - P)`, else `S - P`. -/
def minBranchStep (C : SWCurveGroup F K G) (idx : K → ℕ) (J : ℕ → G) (S : G) : G :=
  let P := J (idx (C.xCoord S))
  if C.xCoord (S + P) < C.xCoord (S - P) then S + P else S - P

/-- Value of the min-branch x-coordinate at state `S` under index map `idx` and table `J`. -/
def minBranchX (C : SWCurveGroup F K G) (idx : K → ℕ) (J : ℕ → G) (S : G) : K :=
  let P := J (idx (C.xCoord S))
  min (C.xCoord (S + P)) (C.xCoord (S - P))

/-- The x-coordinate of `minBranchStep` always equals `minBranchX`. -/
theorem xCoord_minBranchStep (C : SWCurveGroup F K G) (idx : K → ℕ) (J : ℕ → G) (S : G) :
    C.xCoord (minBranchStep C idx J S) = minBranchX C idx J S := by
  unfold minBranchStep minBranchX
  dsimp only
  split_ifs with h
  · exact (min_eq_left (le_of_lt h)).symm
  · exact (min_eq_right (le_of_not_gt h)).symm

/-- Negation invariance of `minBranchX`: `x(step(-S)) = x(step(S))` unconditionally. -/
theorem minBranchX_neg (C : SWCurveGroup F K G) (idx : K → ℕ) (J : ℕ → G) (S : G) :
    minBranchX C idx J (-S) = minBranchX C idx J S := by
  unfold minBranchX
  dsimp only
  rw [C.xCoord_neg S]
  set P := J (idx (C.xCoord S))
  have h1 : -S + P = -(S - P) := by abel
  have h2 : -S - P = -(S + P) := by abel
  rw [h1, h2, C.xCoord_neg, C.xCoord_neg, min_comm]

/-- Negation equivariance of `minBranchStep` on `E / ⟨±1⟩`: when the two candidate
    x-coordinates are distinct, `step (-S) = -(step S)`. -/
theorem minBranchStep_neg_equiv (C : SWCurveGroup F K G) (idx : K → ℕ) (J : ℕ → G) (S : G)
    (h_ne : C.xCoord (S + J (idx (C.xCoord S))) ≠ C.xCoord (S - J (idx (C.xCoord S)))) :
    minBranchStep C idx J (-S) = -(minBranchStep C idx J S) := by
  unfold minBranchStep
  dsimp only
  rw [C.xCoord_neg S]
  set P := J (idx (C.xCoord S))
  have h1 : -S + P = -(S - P) := by abel
  have h2 : -S - P = -(S + P) := by abel
  rw [h1, h2, C.xCoord_neg, C.xCoord_neg]
  rcases lt_or_gt_of_ne h_ne with hlt | hgt
  · have hnot : ¬ C.xCoord (S - P) < C.xCoord (S + P) := not_lt_of_gt hlt
    simp only [hlt, hnot, ↓reduceIte]
  · have hnot : ¬ C.xCoord (S + P) < C.xCoord (S - P) := not_lt_of_gt hgt
    simp only [hgt, hnot, ↓reduceIte]

/-- **Main Theorem (+ branch)**: Fixed-jump-index 2-cycle condition for the index-dispatched
    min-branch walk `minBranchStep C idx J`.
    If `S` and `S' = S + J i` share the same jump index `i`, the `+J i` branch wins at `S`,
    `x(S) < x(S' + J i)` (so the `-J i` branch wins at `S'`), and `x(S) ≠ x(S')`, then
    `minBranchStep` forms a genuine 2-cycle `{S, S'}` in `G` and `{x(S), x(S')}` in `K`. -/
theorem fixed_jump_index_two_cycle_plus
    (C : SWCurveGroup F K G) (idx : K → ℕ) (J : ℕ → G) (i : ℕ) (S : G)
    (h_idx_S : idx (C.xCoord S) = i)
    (h_idx_S' : idx (C.xCoord (S + J i)) = i)
    (h_lt_S : C.xCoord (S + J i) < C.xCoord (S - J i))
    (h_lt_S' : C.xCoord S < C.xCoord ((S + J i) + J i))
    (h_ne_x : C.xCoord S ≠ C.xCoord (S + J i)) :
    let S' := S + J i
    TwoCycle (minBranchStep C idx J) S S' ∧
    C.xCoord (minBranchStep C idx J S) = C.xCoord S' ∧
    C.xCoord (minBranchStep C idx J S') = C.xCoord S ∧
    C.xCoord S ≠ C.xCoord S' := by
  dsimp only
  have h_step_S : minBranchStep C idx J S = S + J i := by
    unfold minBranchStep
    dsimp only
    rw [h_idx_S]
    simp only [h_lt_S, ↓reduceIte]
  have h_cancel : (S + J i) - J i = S := add_sub_cancel_right S (J i)
  have h_step_S' : minBranchStep C idx J (S + J i) = S := by
    unfold minBranchStep
    dsimp only
    rw [h_idx_S', h_cancel]
    have hnot : ¬ C.xCoord ((S + J i) + J i) < C.xCoord S := not_lt_of_gt h_lt_S'
    simp only [hnot, ↓reduceIte]
  have h_ne_pt : S ≠ S + J i := fun h => h_ne_x (congrArg C.xCoord h)
  refine ⟨⟨h_step_S, h_step_S', h_ne_pt⟩, ?_, ?_, h_ne_x⟩
  · rw [h_step_S]
  · rw [h_step_S']

/-- **Main Theorem (- branch)**: Symmetric fixed-jump-index 2-cycle condition when the
    `-J i` branch wins at `S` (so `S' = S - J i`) and `x(S) < x(S' - J i)` at `S'`. -/
theorem fixed_jump_index_two_cycle_minus
    (C : SWCurveGroup F K G) (idx : K → ℕ) (J : ℕ → G) (i : ℕ) (S : G)
    (h_idx_S : idx (C.xCoord S) = i)
    (h_idx_S' : idx (C.xCoord (S - J i)) = i)
    (h_lt_S : C.xCoord (S - J i) < C.xCoord (S + J i))
    (h_lt_S' : C.xCoord S < C.xCoord ((S - J i) - J i))
    (h_ne_x : C.xCoord S ≠ C.xCoord (S - J i)) :
    let S' := S - J i
    TwoCycle (minBranchStep C idx J) S S' ∧
    C.xCoord (minBranchStep C idx J S) = C.xCoord S' ∧
    C.xCoord (minBranchStep C idx J S') = C.xCoord S ∧
    C.xCoord S ≠ C.xCoord S' := by
  dsimp only
  have h_step_S : minBranchStep C idx J S = S - J i := by
    unfold minBranchStep
    dsimp only
    rw [h_idx_S]
    have hnot : ¬ C.xCoord (S + J i) < C.xCoord (S - J i) := not_lt_of_gt h_lt_S
    simp only [hnot, ↓reduceIte]
  have h_cancel : (S - J i) + J i = S := sub_add_cancel S (J i)
  have h_step_S' : minBranchStep C idx J (S - J i) = S := by
    unfold minBranchStep
    dsimp only
    rw [h_idx_S', h_cancel]
    simp only [h_lt_S', ↓reduceIte]
  have h_ne_pt : S ≠ S - J i := fun h => h_ne_x (congrArg C.xCoord h)
  refine ⟨⟨h_step_S, h_step_S', h_ne_pt⟩, ?_, ?_, h_ne_x⟩
  · rw [h_step_S]
  · rw [h_step_S']

/-- **Exact Necessary & Sufficient Condition (+ branch)**:
    Given an index collision `idx (x S) = idx (x (S + J i)) = i`, a `+`-branch step at `S`,
    and a non-2-torsion jump `J i + J i ≠ 0` (so `S + 2 J i ≠ S`), the next step returns to
    `S` if and only if `¬ (x(S + 2 J i) < x(S))`, i.e., `x(S) ≤ x(S + 2 J i)`. -/
theorem fixed_jump_index_return_iff_plus
    (C : SWCurveGroup F K G) (idx : K → ℕ) (J : ℕ → G) (i : ℕ) (S : G)
    (h_idx_S' : idx (C.xCoord (S + J i)) = i)
    (h_non2tor : J i + J i ≠ 0) :
    minBranchStep C idx J (S + J i) = S ↔
      C.xCoord S ≤ C.xCoord ((S + J i) + J i) := by
  unfold minBranchStep
  dsimp only
  rw [h_idx_S', add_sub_cancel_right]
  have hne : (S + J i) + J i ≠ S := by
    intro h
    have h0 : J i + J i = 0 := by
      have h' : S + (J i + J i) = S + 0 := by
        simpa [add_assoc] using h
      exact add_left_cancel h'
    exact h_non2tor h0
  split_ifs with hlt
  · constructor
    · intro heq
      exact absurd heq hne
    · intro hle
      exact absurd hlt (not_lt_of_ge hle)
  · constructor
    · intro _
      exact le_of_not_gt hlt
    · intro _
      rfl

/-- **Trapping Theorem**: Once a walk enters a 2-cycle `{u, v}`, all even iterates return
    to `u` and all odd iterates land at `v`, trapping the walk forever. -/
theorem twoCycle_iterate {α : Type*} {f : α → α} {u v : α} (h : TwoCycle f u v) :
    ∀ k : ℕ, f^[2 * k] u = u ∧ f^[2 * k + 1] u = v := by
  intro k
  induction k with
  | zero =>
    exact ⟨rfl, h.1⟩
  | succ k ih =>
    have h2 : f^[2 * (k + 1)] u = u := by
      have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [heq, Function.iterate_succ_apply', ih.2, h.2.1]
    have h21 : f^[2 * (k + 1) + 1] u = v := by
      rw [Function.iterate_succ_apply', h2, h.1]
    exact ⟨h2, h21⟩

end IndexedMinBranchWalk

end ECDLP.R1079

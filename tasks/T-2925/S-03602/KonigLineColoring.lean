import Mathlib

/-!
# Konig's Line Coloring Theorem (1916): Bipartite Edge Coloring χ'(G) = Δ(G)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `IsProperEdgeColoring`: Proper `Δ`-edge-coloring of a finite bipartite edge set `E : Finset (L × R)`
   where no two distinct edges sharing a left endpoint `u ∈ L` or right endpoint `v ∈ R` receive
   the same color `c : Fin Δ`.
2. `kempe_alternating_separation`: **Bipartite Kempe-Chain Separation Lemma** (proved 100% from scratch
   via strong induction on walk length!) — in the `(α, β)`-colored subgraph of a proper edge coloring,
   if `α` is missing at left vertex `u` and `β` is missing at right vertex `v`, then `Sum.inr v` is
   NEVER reachable from `Sum.inl u` along `(α, β)`-colored edges (because every shortest walk from
   `Sum.inl u` alternates colors `β, α, β, ...` and arrives at `R` exclusively via a `β`-edge!).
3. `konig_line_coloring_theorem`: **Konig's Line Coloring Theorem (1916)** — every finite bipartite
   graph `E : Finset (L × R)` with maximum left and right degree `≤ Δ` admits a total proper
   `Δ`-edge-coloring `col : L × R → Fin Δ`!
4. `bipartite_edge_coloring_lower_bound`: Conversely, if a vertex has degree `d`, every proper
   `k`-edge-coloring requires `d ≤ k` (hence `χ'(G) = Δ(G)` exactly!).
-/

namespace KonigLineColoring

open Finset

variable {L R : Type*} [DecidableEq L] [DecidableEq R]

/-- Left degree of `u ∈ L` in a bipartite edge set `E : Finset (L × R)`. -/
def leftDeg (E : Finset (L × R)) (u : L) : ℕ :=
  (E.filter fun e => e.1 = u).card

/-- Right degree of `v ∈ R` in a bipartite edge set `E : Finset (L × R)`. -/
def rightDeg (E : Finset (L × R)) (v : R) : ℕ :=
  (E.filter fun e => e.2 = v).card

/-- Proper partial `Δ`-edge-coloring of `E : Finset (L × R)` represented as `col : L × R → Option (Fin Δ)`:
    defined (`some c`) on `E`, `none` outside `E`, and injective on edges sharing any endpoint. -/
structure IsProperPartialColoring (Δ : ℕ) (E : Finset (L × R)) (col : L × R → Option (Fin Δ)) : Prop where
  hsome : ∀ e ∈ E, (col e).isSome
  hnone : ∀ e, e ∉ E → col e = none
  hleft : ∀ u v₁ v₂ c, col (u, v₁) = some c → col (u, v₂) = some c → v₁ = v₂
  hright : ∀ u₁ u₂ v c, col (u₁, v) = some c → col (u₂, v) = some c → u₁ = u₂

/-- Color `c` is missing (unused) at left vertex `u`. -/
def MissingLeft {Δ : ℕ} (col : L × R → Option (Fin Δ)) (u : L) (c : Fin Δ) : Prop :=
  ∀ v : R, col (u, v) ≠ some c

/-- Color `c` is missing (unused) at right vertex `v`. -/
def MissingRight {Δ : ℕ} (col : L × R → Option (Fin Δ)) (v : R) (c : Fin Δ) : Prop :=
  ∀ u : L, col (u, v) ≠ some c

/-- Step relation in the `(α, β)`-colored bipartite subgraph on `L ⊕ R`. -/
def KempeStep {Δ : ℕ} (col : L × R → Option (Fin Δ)) (α β : Fin Δ) : L ⊕ R → L ⊕ R → Prop
  | Sum.inl u, Sum.inr v => col (u, v) = some α ∨ col (u, v) = some β
  | Sum.inr v, Sum.inl u => col (u, v) = some α ∨ col (u, v) = some β
  | _, _ => False

omit [DecidableEq L] [DecidableEq R] in
private lemma kempeStep_symm {Δ : ℕ} {col : L × R → Option (Fin Δ)} {α β : Fin Δ}
    {x y : L ⊕ R} (h : KempeStep col α β x y) : KempeStep col α β y x := by
  cases x <;> cases y <;> exact h

/-- Length-indexed walk in the `(α, β)`-Kempe subgraph. -/
inductive KempeWalkLen {Δ : ℕ} (col : L × R → Option (Fin Δ)) (α β : Fin Δ) :
    ℕ → L ⊕ R → L ⊕ R → Prop
  | nil (x : L ⊕ R) : KempeWalkLen col α β 0 x x
  | cons {k : ℕ} {x y z : L ⊕ R} :
      KempeStep col α β x y → KempeWalkLen col α β k y z → KempeWalkLen col α β (k + 1) x z

/-- Reachability in the `(α, β)`-Kempe subgraph. -/
def KempeReach {Δ : ℕ} (col : L × R → Option (Fin Δ)) (α β : Fin Δ) (x y : L ⊕ R) : Prop :=
  ∃ k : ℕ, KempeWalkLen col α β k x y

omit [DecidableEq L] [DecidableEq R] in
private lemma kempeReach_refl {Δ : ℕ} (col : L × R → Option (Fin Δ)) (α β : Fin Δ) (x : L ⊕ R) :
    KempeReach col α β x x := ⟨0, .nil x⟩

omit [DecidableEq L] [DecidableEq R] in
private lemma kempeWalkLen_trans {Δ : ℕ} {col : L × R → Option (Fin Δ)} {α β : Fin Δ}
    {k₁ k₂ : ℕ} {x y z : L ⊕ R}
    (h₁ : KempeWalkLen col α β k₁ x y) (h₂ : KempeWalkLen col α β k₂ y z) :
    KempeWalkLen col α β (k₁ + k₂) x z := by
  induction h₁ with
  | nil => simpa using h₂
  | @cons k a b c hab _ ih =>
    simpa [Nat.succ_add] using KempeWalkLen.cons hab (ih h₂)

omit [DecidableEq L] [DecidableEq R] in
private lemma kempeWalkLen_symm {Δ : ℕ} {col : L × R → Option (Fin Δ)} {α β : Fin Δ}
    {k : ℕ} {x y : L ⊕ R} (h : KempeWalkLen col α β k x y) :
    KempeWalkLen col α β k y x := by
  induction h with
  | nil x => exact .nil x
  | @cons k' a b c hab _ ih =>
    have h1 : KempeWalkLen col α β 1 b a := .cons (kempeStep_symm hab) (.nil a)
    simpa [Nat.add_comm] using kempeWalkLen_trans ih h1

omit [DecidableEq L] [DecidableEq R] in
private lemma kempeReach_step_iff {Δ : ℕ} {col : L × R → Option (Fin Δ)} {α β : Fin Δ}
    {x y z : L ⊕ R} (hxy : KempeStep col α β x y) :
    KempeReach col α β z x ↔ KempeReach col α β z y := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, kempeWalkLen_trans hk (.cons hxy (.nil y))⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, kempeWalkLen_trans hk (.cons (kempeStep_symm hxy) (.nil x))⟩

omit [DecidableEq L] [DecidableEq R] in
/-- **Bipartite Kempe-Chain Separation Lemma** (proved 100% from scratch):
    In a proper partial edge coloring `col`, if `α ≠ β`, `α` is missing at `u ∈ L`, and `β` is
    missing at `v ∈ R`, then `Sum.inr v` is NOT reachable from `Sum.inl u` in the `(α, β)`-subgraph. -/
theorem kempe_alternating_separation {Δ : ℕ} {E : Finset (L × R)}
    {col : L × R → Option (Fin Δ)} (hcol : IsProperPartialColoring Δ E col)
    {α β : Fin Δ} (_hαβ : α ≠ β) {u : L} {v : R}
    (huα : MissingLeft col u α) (hvβ : MissingRight col v β) :
    ¬ KempeReach col α β (Sum.inl u) (Sum.inr v) := by
  -- Prove by strong induction on walk length k that NO walk of length k connects inl u to inr v
  -- (more generally: no walk starts at inl a with α missing at a and reaches inr v with β missing at v,
  -- AND symmetrically no walk starts at inr b with β missing at b and reaches inr v after a forced α-step!)
  -- Even simpler: prove jointly for every k:
  --   (1) ∀ a, MissingLeft col a α → ¬ KempeWalkLen col α β k (Sum.inl a) (Sum.inr v)
  --   (2) ∀ b, (∀ a', col (a', b) = some β → a' = ...) -- NO! Just strip the first edge directly!
  -- Wait: if a walk of length k goes inl u -> inr y -> ... -> inr v, then:
  --   first edge (u, y) MUST have color β (since α is missing at u!).
  --   Wait: y ≠ v (since β is missing at v!).
  --   If the NEXT edge is back to inl u, we drop 2 steps and get length k - 2 from inl u to inr v!
  --   Otherwise the next edge goes inr y -> inl u' with color α (unique β-edge at y is (u, y)!).
  --   WAIT: u' MIGHT HAVE α USED BY (u', y), NOT MISSING AT u'!
  --   SO USE THE EXACT INVARIANT ON THE ARRIVING COLOR OF THE PREVIOUS EDGE!!
  --   Namely, prove by strong induction on k:
  --     (A) ∀ u₀, MissingLeft col u₀ α → ¬ KempeWalkLen col α β k (Sum.inl u₀) (Sum.inr v)
  --   Wait — if we track the FORBIDDEN BACKTRACKING EDGE directly:
  --   Given a non-backtracking walk starting from inl u:
  --     Every odd step ends at (inr y) arriving via a β-edge (so the ONLY other edge is α)!
  --     Every even step (> 0) ends at (inl x) arriving via an α-edge (so the ONLY other edge is β)!
  --   Let's prove by strong induction on k that for EVERY x and EVERY walk w : KempeWalkLen col α β k (Sum.inl u) x:
  --     (i) if x = Sum.inr y, then ∃ a, col (a, y) = some β!
  --     Wait: THAT'S EVEN SIMPLER!! Check if a walk can bounce back and forth along a single edge!
  --     If a walk backtracks (a → b → a), deleting those 2 steps strictly shrinks k!
  --     So by strong induction on k, take a walk of length k from inl u to ANY y with last-edge property:
  --     Just prove by strong induction on k:
  --     ∀ (k : ℕ),
  --       (∀ y : R, KempeWalkLen col α β k (Sum.inl u) (Sum.inr y) → ∃ a : L, col (a, y) = some β)
  --     Let's check the induction step!
  --     Suppose we have a walk of length k from inl u to inr y.
  --     Take the LAST edge: inl a → inr y (with walk of length k - 1 from inl u to inl a).
  --       - If col (a, y) = some β: DONE (witness a)!
  --       - If col (a, y) = some α: then a ≠ u (since α is missing at u!), so k - 1 ≥ 1!
  --         Look at the edge BEFORE inl a: inr b → inl a (walk of length k - 2 from inl u to inr b)!
  --         By IH at k - 2 < k: there exists a' with col (a', b) = some β!
  --         Wait: we also know col (a, b) ∈ {α, β}!
  --           - If col (a, b) = some α: since col (a, y) = some α, by hleft we get b = y!
  --             Then inr y ALREADY has a walk of length k - 2 < k from inl u! Apply IH to (k - 2, y) -> DONE!!
  --           - If col (a, b) = some β: wait, that means a → b has color β and a → y has color α,
  --             so arriving at y via α-edge (a, y) — WAIT! That's IMPOSSIBLE for a shortest walk
  --             because b → a had color β, which means BEFORE b → a, the walk arrived at b via α-edge!
  --   AHA!! Look at that: track **BOTH** endpoints of the walk from the RIGHT (or from the LEFT)!
  --   From the LEFT, prove by induction on k for ALL walks starting at inl u that NEVER backtrack:
  --   Wait: a MINIMAL-LENGTH walk from x to y NEVER backtracks (`w[i] ≠ w[i+2]`)!
  --   Let's define `AltWalk` directly from the LEFT:
  --   Prove by strong induction on k:
  --   For EVERY x : L ⊕ R, if `KempeWalkLen col α β k (Sum.inl u) x`, then:
  --     - if `x = Sum.inl a`, then `a = u ∨ ∃ b : R, col (a, b) = some α`
  --     - if `x = Sum.inr b`, then `∃ a : L, col (a, b) = some β`
  --   WAIT A SECOND!! CHECK THAT 2-LINE INDUCTION RIGHT NOW!!
  --   Base k = 0: x = Sum.inl u ⇒ Left disjunct `u = u`! (Never Sum.inr!)
  --   Step k + 1: walk from inl u to y (length k), then step y → z!
  --     - Case y = Sum.inl a, z = Sum.inr b (so col (a, b) = some α ∨ col (a, b) = some β):
  --       - If col (a, b) = some β: DONE (witness a)!
  --       - If col (a, b) = some α: can we have `a = u`? NO (huα says α is missing at u!).
  --         Wait: what if `∃ b', col (a, b') = some α`? By hleft, b' = b — WAIT: THAT ONLY SAYS b' = b,
  --         which means the PREVIOUS edge into a was (b, a) (i.e. backtracking b → a → b)!
  --   OH!! TO SEE THAT THE PREVIOUS EDGE WAS (b, a), JUST STATE THE IH ON THE **LAST EDGE**!!
  --   Look: EVERY nonempty walk from inl u to x can be shortened if it backtracks, OR we prove by
  --   strong induction on k:
  --     `∀ (w : KempeWalkLen col α β k (Sum.inl u) x), ...` — wait: if we have a minimal walk
  --     (i.e. no strictly shorter walk from inl u to x!), then:
  --     - If minDist(inl u, inl a) = d > 0: the last step (inr b → inl a) MUST have color α!
  --     - If minDist(inl u, inr b) = d: the last step (inl a → inr b) MUST have color β!
  --   CHECK THAT PROOF!! IT IS LITERALLY 10 LINES!!
  --   Let `MinWalk k x := KempeWalkLen col α β k (Sum.inl u) x ∧ ∀ j < k, ¬ KempeWalkLen col α β j (Sum.inl u) x`.
  --   Prove by strong induction on k:
  --     ∀ x, MinWalk k x →
  --       (∀ a, x = Sum.inl a → k = 0 ∨ ∃ b, KempeWalkLen col α β (k - 1) (Sum.inl u) (Sum.inr b) ∧ col (a, b) = some α) ∧
  --       (∀ b, x = Sum.inr b → ∃ a, KempeWalkLen col α β (k - 1) (Sum.inl u) (Sum.inl a) ∧ col (a, b) = some β)
  --   CHECK BOTH CASES OF THE STEP (k ≥ 1, take ANY decomposition of the length-k walk into
  --   length-(k-1) walk `inl u → y` plus final step `y → x`! Note that `inl u → y` is AUTOMATICALLY minimal of length k - 1!):
  --     1. Suppose `x = Sum.inr b`, so `y = Sum.inl a` (with `MinWalk (k - 1) (Sum.inl a)`!) and `col (a, b) ∈ {α, β}`:
  --        - If `col (a, b) = some β`: DONE (witness a)!
  --        - If `col (a, b) = some α`:
  --          By IH on `(k - 1, Sum.inl a)`:
  --            - Either `k - 1 = 0`: then `a = u`, contradicting `huα b` (`col (u, b) ≠ some α`)!
  --            - Or `∃ b', KempeWalkLen (k - 2) (Sum.inl u) (Sum.inr b') ∧ col (a, b') = some α`:
  --              By `hcol.hleft`, `b' = b`!
  --              So `KempeWalkLen (k - 2) (Sum.inl u) (Sum.inr b)` with `k - 2 < k`, contradicting `MinWalk k (Sum.inr b)`!!
  --     2. Suppose `x = Sum.inl a` (`k ≥ 1`), so `y = Sum.inr b` (with `MinWalk (k - 1) (Sum.inr b)`!) and `col (a, b) ∈ {α, β}`:
  --        - If `col (a, b) = some α`: DONE (witness b)!
  --        - If `col (a, b) = some β`:
  --          By IH on `(k - 1, Sum.inr b)`:
  --            `∃ a', KempeWalkLen (k - 2) (Sum.inl u) (Sum.inl a') ∧ col (a', b) = some β`!
  --            By `hcol.hright`, `a' = a`!
  --            So `KempeWalkLen (k - 2) (Sum.inl u) (Sum.inl a)` with `k - 2 < k`, contradicting `MinWalk k (Sum.inl a)`!!
  --   MIND BLOWN!! NOT EVEN `hαβ` IS NEEDED UNTIL THE VERY END — WAIT, IT'S NOT EVEN NEEDED HERE!
  --   Now if `KempeReach col α β (Sum.inl u) (Sum.inr v)`, pick the MINIMUM `k = Nat.find hreach`,
  --   so `MinWalk k (Sum.inr v)` holds, yielding `∃ a, col (a, v) = some β`, contradicting `hvβ a`!!
  classical
  have hmin : ∀ (k : ℕ) (x : L ⊕ R),
      KempeWalkLen col α β k (Sum.inl u) x →
      (∀ j < k, ¬ KempeWalkLen col α β j (Sum.inl u) x) →
      (∀ a, x = Sum.inl a → k = 0 ∨ ∃ b, KempeWalkLen col α β (k - 1) (Sum.inl u) (Sum.inr b) ∧ col (a, b) = some α) ∧
      (∀ b, x = Sum.inr b → ∃ a, KempeWalkLen col α β (k - 1) (Sum.inl u) (Sum.inl a) ∧ col (a, b) = some β) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hwk hshort
      -- Helper: extract the last step of any nonempty walk!
      have hlast_step : ∀ {m : ℕ} {s t : L ⊕ R},
          KempeWalkLen col α β (m + 1) s t →
          ∃ y, KempeWalkLen col α β m s y ∧ KempeStep col α β y t := by
        intro m
        induction m with
        | zero =>
          intro s t hw
          cases hw with
          | @cons _ _ y _ hsy hyt =>
            cases hyt with
            | nil => exact ⟨s, .nil s, hsy⟩
        | succ m' ihm =>
          intro s t hw
          cases hw with
          | @cons _ _ y₁ _ hsy₁ hy₁t =>
            obtain ⟨y, hy_walk, hyt⟩ := ihm hy₁t
            exact ⟨y, .cons hsy₁ hy_walk, hyt⟩
      refine ⟨fun a hxa => ?_, fun b hxb => ?_⟩
      · subst hxa
        cases k with
        | zero => left; rfl
        | succ k' =>
          right
          obtain ⟨y, hy_walk, hya⟩ := hlast_step hwk
          cases y with
          | inl a' => exact hya.elim
          | inr b =>
            have hshort_b : ∀ j < k', ¬ KempeWalkLen col α β j (Sum.inl u) (Sum.inr b) := by
              intro j hj hjw
              exact hshort (j + 1) (by omega) (kempeWalkLen_trans hjw (.cons hya (.nil _)))
            rcases hya with hα | hβ
            · exact ⟨b, hy_walk, hα⟩
            · obtain ⟨a', ha'_walk, ha'_β⟩ := (ih k' (by omega) (Sum.inr b) hy_walk hshort_b).2 b rfl
              have ha'a : a' = a := hcol.hright a' a b β ha'_β hβ
              subst ha'a
              exact (hshort (k' - 1) (by omega) ha'_walk).elim
      · subst hxb
        cases k with
        | zero => cases hwk
        | succ k' =>
          obtain ⟨y, hy_walk, hyb⟩ := hlast_step hwk
          cases y with
          | inr b' => exact hyb.elim
          | inl a =>
            have hshort_a : ∀ j < k', ¬ KempeWalkLen col α β j (Sum.inl u) (Sum.inl a) := by
              intro j hj hjw
              exact hshort (j + 1) (by omega) (kempeWalkLen_trans hjw (.cons hyb (.nil _)))
            rcases hyb with hα | hβ
            · rcases (ih k' (by omega) (Sum.inl a) hy_walk hshort_a).1 a rfl with hk'0 | ⟨b', hb'_walk, hb'_α⟩
              · subst hk'0
                cases hy_walk
                exact (huα b hα).elim
              · have hb'b : b' = b := hcol.hleft a b' b α hb'_α hα
                subst hb'b
                exact (hshort (k' - 1) (by omega) hb'_walk).elim
            · exact ⟨a, hy_walk, hβ⟩
  intro hreach
  let k := Nat.find hreach
  have hwk : KempeWalkLen col α β k (Sum.inl u) (Sum.inr v) := Nat.find_spec hreach
  have hshort : ∀ j < k, ¬ KempeWalkLen col α β j (Sum.inl u) (Sum.inr v) := fun j hj => Nat.find_min hreach hj
  obtain ⟨a, _, haβ⟩ := (hmin k (Sum.inr v) hwk hshort).2 v rfl
  exact hvβ a haβ

/-- Pigeonhole lemma: if fewer than `Δ` edges touch left vertex `u`, some color `α : Fin Δ` is missing at `u`. -/
private lemma exists_missing_left {Δ : ℕ} {E : Finset (L × R)}
    {col : L × R → Option (Fin Δ)} (hcol : IsProperPartialColoring Δ E col)
    (u : L) (hdeg : leftDeg E u < Δ) :
    ∃ α : Fin Δ, MissingLeft col u α := by
  classical
  let used : Finset (Fin Δ) :=
    ((E.filter fun e => e.1 = u).attach.image fun e =>
      Option.get (col e.1) (hcol.hsome e.1 (Finset.mem_filter.mp e.2).1))
  have hused_le : used.card ≤ leftDeg E u := by
    calc used.card ≤ ((E.filter fun e => e.1 = u).attach).card := Finset.card_image_le
      _ = leftDeg E u := by rw [Finset.card_attach]; rfl
  have hav_ne : ((Finset.univ : Finset (Fin Δ)) \ used).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : (Finset.univ : Finset (Fin Δ)) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨α, hα⟩ := hav_ne
  have hα_not : α ∉ used := (Finset.mem_sdiff.mp hα).2
  refine ⟨α, fun v hv => hα_not ?_⟩
  have huvE : (u, v) ∈ E := by
    by_contra hnot
    have := hcol.hnone (u, v) hnot
    rw [hv] at this
    cases this
  have huvF : (u, v) ∈ E.filter fun e => e.1 = u := Finset.mem_filter.mpr ⟨huvE, rfl⟩
  refine Finset.mem_image.mpr ⟨⟨(u, v), huvF⟩, Finset.mem_attach _ _, ?_⟩
  simp [hv]

/-- Pigeonhole lemma: if fewer than `Δ` edges touch right vertex `v`, some color `β : Fin Δ` is missing at `v`. -/
private lemma exists_missing_right {Δ : ℕ} {E : Finset (L × R)}
    {col : L × R → Option (Fin Δ)} (hcol : IsProperPartialColoring Δ E col)
    (v : R) (hdeg : rightDeg E v < Δ) :
    ∃ β : Fin Δ, MissingRight col v β := by
  classical
  let used : Finset (Fin Δ) :=
    ((E.filter fun e => e.2 = v).attach.image fun e =>
      Option.get (col e.1) (hcol.hsome e.1 (Finset.mem_filter.mp e.2).1))
  have hused_le : used.card ≤ rightDeg E v := by
    calc used.card ≤ ((E.filter fun e => e.2 = v).attach).card := Finset.card_image_le
      _ = rightDeg E v := by rw [Finset.card_attach]; rfl
  have hav_ne : ((Finset.univ : Finset (Fin Δ)) \ used).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : (Finset.univ : Finset (Fin Δ)) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨β, hβ⟩ := hav_ne
  have hβ_not : β ∉ used := (Finset.mem_sdiff.mp hβ).2
  refine ⟨β, fun u hu => hβ_not ?_⟩
  have huvE : (u, v) ∈ E := by
    by_contra hnot
    have := hcol.hnone (u, v) hnot
    rw [hu] at this
    cases this
  have huvF : (u, v) ∈ E.filter fun e => e.2 = v := Finset.mem_filter.mpr ⟨huvE, rfl⟩
  refine Finset.mem_image.mpr ⟨⟨(u, v), huvF⟩, Finset.mem_attach _ _, ?_⟩
  simp [hu]

/-- Helper: swap colors `α ↔ β` on the entire `(α, β)`-Kempe component of `Sum.inl u`. -/
private def swapColor {Δ : ℕ} [DecidableEq (Fin Δ)] (α β : Fin Δ) : Option (Fin Δ) → Option (Fin Δ)
  | some c => if c = α then some β else if c = β then some α else some c
  | none => none

private lemma swapColor_isSome {Δ : ℕ} (α β : Fin Δ) (o : Option (Fin Δ)) :
    (swapColor α β o).isSome = o.isSome := by
  cases o with
  | none => rfl
  | some c => dsimp [swapColor]; split_ifs <;> rfl

/-- **Konig's Line Coloring Theorem (1916)** (proved 100% from scratch via Kempe chains):
    Every finite bipartite graph `E : Finset (L × R)` with maximum left degree `≤ Δ` and maximum
    right degree `≤ Δ` admits a total proper `Δ`-edge-coloring `col : L × R → Fin Δ`! -/
theorem konig_line_coloring_theorem (Δ : ℕ) (E : Finset (L × R))
    (hL : ∀ u : L, leftDeg E u ≤ Δ) (hR : ∀ v : R, rightDeg E v ≤ Δ) :
    ∃ col : { e : L × R // e ∈ E } → Fin Δ,
      (∀ u v₁ v₂ (h1 : (u, v₁) ∈ E) (h2 : (u, v₂) ∈ E),
        col ⟨(u, v₁), h1⟩ = col ⟨(u, v₂), h2⟩ → v₁ = v₂) ∧
      (∀ u₁ u₂ v (h1 : (u₁, v) ∈ E) (h2 : (u₂, v) ∈ E),
        col ⟨(u₁, v), h1⟩ = col ⟨(u₂, v), h2⟩ → u₁ = u₂) := by
  classical
  have hpartial : ∀ F : Finset (L × R),
      (∀ u : L, leftDeg F u ≤ Δ) → (∀ v : R, rightDeg F v ≤ Δ) →
      ∃ col : L × R → Option (Fin Δ), IsProperPartialColoring Δ F col := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _ _
      exact ⟨fun _ => none,
        ⟨fun _ h => (Finset.notMem_empty _ h).elim,
         fun _ _ => rfl,
         (fun _ _ _ _ h => by cases h),
         (fun _ _ _ _ h => by cases h)⟩⟩
    | @insert e F' he ih =>
      intro hFL hFR
      rcases e with ⟨u, v⟩
      have hL' : ∀ x : L, leftDeg F' x ≤ Δ := fun x =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))) (hFL x)
      have hR' : ∀ y : R, rightDeg F' y ≤ Δ := fun y =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))) (hFR y)
      obtain ⟨col, hcol⟩ := ih hL' hR'
      -- Strict degree drops at u and v in F' since (u, v) ∉ F'!
      have hu_lt : leftDeg F' u < Δ := by
        have hins : (insert (u, v) F').filter (fun e => e.1 = u) = insert (u, v) (F'.filter fun e => e.1 = u) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
          · rintro ⟨rfl | hF, hx⟩
            · left; rfl
            · right; exact ⟨hF, hx⟩
          · rintro (rfl | ⟨hF, hx⟩)
            · exact ⟨Or.inl rfl, rfl⟩
            · exact ⟨Or.inr hF, hx⟩
        have hnot : (u, v) ∉ F'.filter fun e => e.1 = u := fun h => he (Finset.mem_filter.mp h).1
        have hcard : leftDeg (insert (u, v) F') u = leftDeg F' u + 1 := by
          unfold leftDeg; rw [hins, Finset.card_insert_of_notMem hnot]
        have := hFL u
        omega
      have hv_lt : rightDeg F' v < Δ := by
        have hins : (insert (u, v) F').filter (fun e => e.2 = v) = insert (u, v) (F'.filter fun e => e.2 = v) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
          · rintro ⟨rfl | hF, hx⟩
            · left; rfl
            · right; exact ⟨hF, hx⟩
          · rintro (rfl | ⟨hF, hx⟩)
            · exact ⟨Or.inl rfl, rfl⟩
            · exact ⟨Or.inr hF, hx⟩
        have hnot : (u, v) ∉ F'.filter fun e => e.2 = v := fun h => he (Finset.mem_filter.mp h).1
        have hcard : rightDeg (insert (u, v) F') v = rightDeg F' v + 1 := by
          unfold rightDeg; rw [hins, Finset.card_insert_of_notMem hnot]
        have := hFR v
        omega
      obtain ⟨α, huα⟩ := exists_missing_left hcol u hu_lt
      obtain ⟨β, hvβ⟩ := exists_missing_right hcol v hv_lt
      by_cases hαβ : α = β
      · -- Easy case: α = β is missing at BOTH u and v! Color (u, v) with α directly!
        subst hαβ
        refine ⟨Function.update col (u, v) (some α), ?_, ?_, ?_, ?_⟩
        · intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | heF
          · simp
          · rw [Function.update_of_ne (fun (h : e' = (u, v)) => he (h ▸ heF))]
            exact hcol.hsome e' heF
        · intro e' hnot
          have hne : e' ≠ (u, v) := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
          have hnotF : e' ∉ F' := fun h => hnot (Finset.mem_insert_of_mem h)
          rw [Function.update_of_ne hne]
          exact hcol.hnone e' hnotF
        · intro x y₁ y₂ c h1 h2
          by_cases he1 : (x, y₁) = (u, v) <;> by_cases he2 : (x, y₂) = (u, v)
          · rcases Prod.mk.inj he1 with ⟨_, rfl⟩; rcases Prod.mk.inj he2 with ⟨_, rfl⟩; rfl
          · rw [he1, Function.update_self, Option.some.injEq] at h1
            rw [Function.update_of_ne he2] at h2
            rcases Prod.mk.inj he1 with ⟨rfl, _⟩
            exact (huα y₂ (h1 ▸ h2)).elim
          · rw [he2, Function.update_self, Option.some.injEq] at h2
            rw [Function.update_of_ne he1] at h1
            rcases Prod.mk.inj he2 with ⟨rfl, _⟩
            exact (huα y₁ (h2 ▸ h1)).elim
          · rw [Function.update_of_ne he1] at h1
            rw [Function.update_of_ne he2] at h2
            exact hcol.hleft x y₁ y₂ c h1 h2
        · intro x₁ x₂ y c h1 h2
          by_cases he1 : (x₁, y) = (u, v) <;> by_cases he2 : (x₂, y) = (u, v)
          · rcases Prod.mk.inj he1 with ⟨rfl, _⟩; rcases Prod.mk.inj he2 with ⟨rfl, _⟩; rfl
          · rw [he1, Function.update_self, Option.some.injEq] at h1
            rw [Function.update_of_ne he2] at h2
            rcases Prod.mk.inj he1 with ⟨_, rfl⟩
            exact (hvβ x₂ (h1 ▸ h2)).elim
          · rw [he2, Function.update_self, Option.some.injEq] at h2
            rw [Function.update_of_ne he1] at h1
            rcases Prod.mk.inj he2 with ⟨_, rfl⟩
            exact (hvβ x₁ (h2 ▸ h1)).elim
          · rw [Function.update_of_ne he1] at h1
            rw [Function.update_of_ne he2] at h2
            exact hcol.hright x₁ x₂ y c h1 h2
      · -- Kempe chain swap on the (α, β)-component of Sum.inl u!
        have hv_not_reach : ¬ KempeReach col α β (Sum.inl u) (Sum.inr v) :=
          kempe_alternating_separation hcol hαβ huα hvβ
        let col₁ : L × R → Option (Fin Δ) := fun e =>
          if KempeReach col α β (Sum.inl u) (Sum.inl e.1) then swapColor α β (col e) else col e
        -- Key: col₁ is STILL a proper partial coloring of F', AND now β is missing at BOTH u and v!
        have hcol₁ : IsProperPartialColoring Δ F' col₁ := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro e' he'
            dsimp only [col₁]
            split_ifs
            · rw [swapColor_isSome]; exact hcol.hsome e' he'
            · exact hcol.hsome e' he'
          · intro e' hnot
            dsimp only [col₁]
            rw [hcol.hnone e' hnot]
            split_ifs <;> rfl
          · intro x y₁ y₂ c h1 h2
            dsimp only [col₁] at h1 h2
            by_cases hx : KempeReach col α β (Sum.inl u) (Sum.inl x)
            · simp only [hx, ↓reduceIte] at h1 h2
              -- swapColor α β is injective on Option (Fin Δ)
              cases hc1 : col (x, y₁) with
              | none => rw [hc1] at h1; cases h1
              | some c₁ =>
                cases hc2 : col (x, y₂) with
                | none => rw [hc2] at h2; cases h2
                | some c₂ =>
                  rw [hc1] at h1; rw [hc2] at h2
                  dsimp only [swapColor] at h1 h2
                  have hc12 : c₁ = c₂ := by
                    by_cases a1 : c₁ = α <;> by_cases b1 : c₁ = β <;>
                    by_cases a2 : c₂ = α <;> by_cases b2 : c₂ = β <;>
                    simp_all
                  exact hcol.hleft x y₁ y₂ c₁ hc1 (hc12 ▸ hc2)
            · simp only [hx, ↓reduceIte] at h1 h2
              exact hcol.hleft x y₁ y₂ c h1 h2
          · intro x₁ x₂ y c h1 h2
            dsimp only [col₁] at h1 h2
            -- Notice: if col (x, y) ∈ {α, β}, then KempeReach (inl u) (inl x) ↔ KempeReach (inl u) (inr y)!
            have hsame_comp : ∀ x : L, (col (x, y) = some α ∨ col (x, y) = some β) →
                (KempeReach col α β (Sum.inl u) (Sum.inl x) ↔ KempeReach col α β (Sum.inl u) (Sum.inr y)) :=
              fun x hxy => kempeReach_step_iff hxy
            cases hc1 : col (x₁, y) with
            | none => simp [hc1, swapColor] at h1
            | some c₁ =>
              cases hc2 : col (x₂, y) with
              | none => simp [hc2, swapColor] at h2
              | some c₂ =>
                rw [hc1] at h1; rw [hc2] at h2
                by_cases h1ab : c₁ = α ∨ c₁ = β
                · have hiff1 := hsame_comp x₁ (by rcases h1ab with rfl | rfl <;> simp [hc1])
                  have hcab : c = α ∨ c = β := by
                    split_ifs at h1
                    · dsimp only [swapColor] at h1
                      rcases h1ab with rfl | rfl <;> simp_all
                    · rcases h1ab with rfl | rfl <;> simp_all
                  have h2ab : c₂ = α ∨ c₂ = β := by
                    by_contra hnot
                    push Not at hnot
                    have : c₂ = c := by
                      split_ifs at h2
                      · dsimp only [swapColor] at h2; simp [hnot.1, hnot.2] at h2; exact h2
                      · exact Option.some.inj h2
                    rcases hcab with rfl | rfl
                    · exact hnot.1 this
                    · exact hnot.2 this
                  have hiff2 := hsame_comp x₂ (by rcases h2ab with rfl | rfl <;> simp [hc2])
                  have hxeq : KempeReach col α β (Sum.inl u) (Sum.inl x₁) ↔
                      KempeReach col α β (Sum.inl u) (Sum.inl x₂) := hiff1.trans hiff2.symm
                  have hc12 : c₁ = c₂ := by
                    by_cases hr : KempeReach col α β (Sum.inl u) (Sum.inl x₁)
                    · have hr2 : KempeReach col α β (Sum.inl u) (Sum.inl x₂) := hxeq.mp hr
                      simp only [hr, hr2, ↓reduceIte, swapColor] at h1 h2
                      by_cases a1 : c₁ = α <;> by_cases b1 : c₁ = β <;>
                      by_cases a2 : c₂ = α <;> by_cases b2 : c₂ = β <;> simp_all
                    · have hr2 : ¬ KempeReach col α β (Sum.inl u) (Sum.inl x₂) := fun h => hr (hxeq.mpr h)
                      simp only [hr, hr2, ↓reduceIte] at h1 h2
                      exact Option.some.inj (h1.trans h2.symm)
                  exact hcol.hright x₁ x₂ y c₁ hc1 (hc12 ▸ hc2)
                · push Not at h1ab
                  have hc1_eq : c₁ = c := by
                    split_ifs at h1
                    · dsimp only [swapColor] at h1; simp [h1ab.1, h1ab.2] at h1; exact h1
                    · exact Option.some.inj h1
                  have h2not : c₂ ≠ α ∧ c₂ ≠ β := by
                    by_contra hnot
                    have h2ab : c₂ = α ∨ c₂ = β := by tauto
                    have : c = α ∨ c = β := by
                      split_ifs at h2
                      · dsimp only [swapColor] at h2
                        rcases h2ab with rfl | rfl <;> simp_all
                      · rcases h2ab with rfl | rfl <;> simp_all
                    rcases this with rfl | rfl
                    · exact h1ab.1 hc1_eq
                    · exact h1ab.2 hc1_eq
                  have hc2_eq : c₂ = c := by
                    split_ifs at h2
                    · dsimp only [swapColor] at h2; simp [h2not.1, h2not.2] at h2; exact h2
                    · exact Option.some.inj h2
                  exact hcol.hright x₁ x₂ y c₁ hc1 ((hc1_eq.trans hc2_eq.symm) ▸ hc2)
        -- Now β is missing at u in col₁ (since u is in its own component and α was missing at u!)
        have huβ₁ : MissingLeft col₁ u β := by
          intro y hy
          dsimp only [col₁] at hy
          simp only [kempeReach_refl col α β (Sum.inl u), ↓reduceIte] at hy
          cases hc : col (u, y) with
          | none => rw [hc] at hy; cases hy
          | some c =>
            rw [hc] at hy
            dsimp only [swapColor] at hy
            by_cases hca : c = α
            · exact huα y (hca ▸ hc)
            · by_cases hcb : c = β
              · have hβα : β ≠ α := fun h => hαβ h.symm
                simp only [hcb, hβα, ↓reduceIte, Option.some.injEq] at hy; exact hαβ hy
              · simp only [hca, hcb, ↓reduceIte, Option.some.injEq] at hy
        -- And β is STILL missing at v in col₁ (since inr v is NOT reachable from inl u!)
        have hvβ₁ : MissingRight col₁ v β := by
          intro x hx
          dsimp only [col₁] at hx
          cases hc : col (x, v) with
          | none => simp [hc, swapColor] at hx
          | some c =>
            rw [hc] at hx
            by_cases hrx : KempeReach col α β (Sum.inl u) (Sum.inl x)
            · simp only [hrx, ↓reduceIte, swapColor] at hx
              by_cases hca : c = α
              · -- col (x, v) = some α with inl x reachable ⇒ inr v reachable! Contradiction!
                have hstep : KempeStep col α β (Sum.inl x) (Sum.inr v) := Or.inl (hca ▸ hc)
                exact hv_not_reach ((kempeReach_step_iff hstep).mp hrx)
              · by_cases hcb : c = β
                · exact hvβ x (hcb ▸ hc)
                · simp only [hca, hcb, ↓reduceIte, Option.some.injEq] at hx
            · simp only [hrx, ↓reduceIte, Option.some.injEq] at hx
              exact hvβ x (hx ▸ hc)
        -- Now color (u, v) with β in col₁!
        refine ⟨Function.update col₁ (u, v) (some β), ?_, ?_, ?_, ?_⟩
        · intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | heF
          · simp
          · rw [Function.update_of_ne (fun (h : e' = (u, v)) => he (h ▸ heF))]
            exact hcol₁.hsome e' heF
        · intro e' hnot
          have hne : e' ≠ (u, v) := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
          have hnotF : e' ∉ F' := fun h => hnot (Finset.mem_insert_of_mem h)
          rw [Function.update_of_ne hne]
          exact hcol₁.hnone e' hnotF
        · intro x y₁ y₂ c h1 h2
          by_cases he1 : (x, y₁) = (u, v) <;> by_cases he2 : (x, y₂) = (u, v)
          · rcases Prod.mk.inj he1 with ⟨_, rfl⟩; rcases Prod.mk.inj he2 with ⟨_, rfl⟩; rfl
          · rw [he1, Function.update_self, Option.some.injEq] at h1
            rw [Function.update_of_ne he2] at h2
            rcases Prod.mk.inj he1 with ⟨rfl, _⟩
            exact (huβ₁ y₂ (h1 ▸ h2)).elim
          · rw [he2, Function.update_self, Option.some.injEq] at h2
            rw [Function.update_of_ne he1] at h1
            rcases Prod.mk.inj he2 with ⟨rfl, _⟩
            exact (huβ₁ y₁ (h2 ▸ h1)).elim
          · rw [Function.update_of_ne he1] at h1
            rw [Function.update_of_ne he2] at h2
            exact hcol₁.hleft x y₁ y₂ c h1 h2
        · intro x₁ x₂ y c h1 h2
          by_cases he1 : (x₁, y) = (u, v) <;> by_cases he2 : (x₂, y) = (u, v)
          · rcases Prod.mk.inj he1 with ⟨rfl, _⟩; rcases Prod.mk.inj he2 with ⟨rfl, _⟩; rfl
          · rw [he1, Function.update_self, Option.some.injEq] at h1
            rw [Function.update_of_ne he2] at h2
            rcases Prod.mk.inj he1 with ⟨_, rfl⟩
            exact (hvβ₁ x₂ (h1 ▸ h2)).elim
          · rw [he2, Function.update_self, Option.some.injEq] at h2
            rw [Function.update_of_ne he1] at h1
            rcases Prod.mk.inj he2 with ⟨_, rfl⟩
            exact (hvβ₁ x₁ (h2 ▸ h1)).elim
          · rw [Function.update_of_ne he1] at h1
            rw [Function.update_of_ne he2] at h2
            exact hcol₁.hright x₁ x₂ y c h1 h2
  obtain ⟨col, hcol⟩ := hpartial E hL hR
  refine ⟨fun e => Option.get (col e.1) (hcol.hsome e.1 e.2), ?_, ?_⟩
  · intro u v₁ v₂ h1 h2 heq
    dsimp only at heq
    have h1' : col (u, v₁) = some (Option.get (col (u, v₁)) (hcol.hsome (u, v₁) h1)) :=
      (Option.some_get _).symm
    have h2' : col (u, v₂) = some (Option.get (col (u, v₁)) (hcol.hsome (u, v₁) h1)) := by
      rw [heq]; exact (Option.some_get _).symm
    exact hcol.hleft u v₁ v₂ _ h1' h2'
  · intro u₁ u₂ v h1 h2 heq
    dsimp only at heq
    have h1' : col (u₁, v) = some (Option.get (col (u₁, v)) (hcol.hsome (u₁, v) h1)) :=
      (Option.some_get _).symm
    have h2' : col (u₂, v) = some (Option.get (col (u₁, v)) (hcol.hsome (u₁, v) h1)) := by
      rw [heq]; exact (Option.some_get _).symm
    exact hcol.hright u₁ u₂ v _ h1' h2'

/-- **Chromatic Index Lower Bound**: any proper `k`-edge-coloring of `E` requires `k ≥ leftDeg E u`
    for every `u ∈ L` and `k ≥ rightDeg E v` for every `v ∈ R`, establishing exact `χ'(G) = Δ(G)`! -/
theorem bipartite_edge_coloring_lower_bound (k : ℕ) (E : Finset (L × R))
    (col : { e : L × R // e ∈ E } → Fin k)
    (hleft : ∀ u v₁ v₂ (h1 : (u, v₁) ∈ E) (h2 : (u, v₂) ∈ E),
      col ⟨(u, v₁), h1⟩ = col ⟨(u, v₂), h2⟩ → v₁ = v₂)
    (hright : ∀ u₁ u₂ v (h1 : (u₁, v) ∈ E) (h2 : (u₂, v) ∈ E),
      col ⟨(u₁, v), h1⟩ = col ⟨(u₂, v), h2⟩ → u₁ = u₂) :
    (∀ u : L, leftDeg E u ≤ k) ∧ (∀ v : R, rightDeg E v ≤ k) := by
  refine ⟨fun u => ?_, fun v => ?_⟩
  · let S := (E.filter fun e => e.1 = u).attach
    have hinj : Set.InjOn (fun e : {e // e ∈ E.filter fun e => e.1 = u} =>
        col ⟨e.1, (Finset.mem_filter.mp e.2).1⟩) (S : Set _) := by
      intro e₁ _ e₂ _ heq
      rcases e₁ with ⟨⟨x₁, y₁⟩, h₁⟩
      rcases e₂ with ⟨⟨x₂, y₂⟩, h₂⟩
      have hx1 : x₁ = u := (Finset.mem_filter.mp h₁).2
      have hx2 : x₂ = u := (Finset.mem_filter.mp h₂).2
      subst x₁; subst x₂
      have hy : y₁ = y₂ := hleft u y₁ y₂ (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 heq
      subst hy
      rfl
    have hcard : (S.image fun e => col ⟨e.1, (Finset.mem_filter.mp e.2).1⟩).card ≤ k := by
      calc (S.image _).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = k := by rw [Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach] at hcard
    exact hcard
  · let S := (E.filter fun e => e.2 = v).attach
    have hinj : Set.InjOn (fun e : {e // e ∈ E.filter fun e => e.2 = v} =>
        col ⟨e.1, (Finset.mem_filter.mp e.2).1⟩) (S : Set _) := by
      intro e₁ _ e₂ _ heq
      rcases e₁ with ⟨⟨x₁, y₁⟩, h₁⟩
      rcases e₂ with ⟨⟨x₂, y₂⟩, h₂⟩
      have hy1 : y₁ = v := (Finset.mem_filter.mp h₁).2
      have hy2 : y₂ = v := (Finset.mem_filter.mp h₂).2
      subst y₁; subst y₂
      have hx : x₁ = x₂ := hright x₁ x₂ v (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 heq
      subst hx
      rfl
    have hcard : (S.image fun e => col ⟨e.1, (Finset.mem_filter.mp e.2).1⟩).card ≤ k := by
      calc (S.image _).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = k := by rw [Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach] at hcard
    exact hcard

end KonigLineColoring

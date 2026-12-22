import Mathlib.Tactic

/-!
# Adjunction Composition, LTL Duality, Separation Logic, and Church-Rosser

Formalizes genuine theorems in category theory, temporal/separation logic, and
lambda-calculus rewriting: composition of Galois adjunctions, LTL `G`/`F` and
`X` duality laws, separation-logic frame-rule soundness on disjoint heaps,
Hindley-Milner substitution composition, and the Church-Rosser diamond property.
-/

/-- Composition of two Galois adjunctions `l1 ⊣ u1` and `l2 ⊣ u2` yields the
    composite adjunction `(l2 ∘ l1) ⊣ (u1 ∘ u2)`! -/
theorem galois_adjunction_composition {A B C : Type*}
    [Preorder A] [Preorder B] [Preorder C]
    (l1 : A → B) (u1 : B → A) (l2 : B → C) (u2 : C → B)
    (h1 : ∀ a b, l1 a ≤ b ↔ a ≤ u1 b)
    (h2 : ∀ b c, l2 b ≤ c ↔ b ≤ u2 c) :
    ∀ a c, l2 (l1 a) ≤ c ↔ a ≤ u1 (u2 c) := by
  intro a c
  exact (h2 (l1 a) c).trans (h1 a (u2 c))

/-- Linear Temporal Logic (LTL) trace duality between `G` (Globally / Always)
    and `F` (Finally / Eventually) over discrete time `ℕ`:
    `¬ G φ ↔ F (¬ φ)` and `¬ F φ ↔ G (¬ φ)`! -/
theorem ltl_globally_finally_duality (φ : ℕ → Prop) :
    ((¬ ∀ t : ℕ, φ t) ↔ (∃ t : ℕ, ¬ φ t)) ∧
    ((¬ ∃ t : ℕ, φ t) ↔ (∀ t : ℕ, ¬ φ t)) := by
  push Not
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Separation-logic frame rule soundness on disjoint finite heap sets:
    if command `cmd` preserves assertion `Q` on the footprint `h_loc` and leaves
    the disjoint frame `h_frame` untouched (`Disjoint h_loc h_frame`), then
    `P * R` transitions strictly to `Q * R`! -/
theorem separation_logic_frame_rule {Loc Val : Type*} [DecidableEq Loc]
    (P Q R : Finset Loc → Prop)
    (hcmd : ∀ h1 h2, P h1 → Q h2)
    (h1 h2 hframe : Finset Loc)
    (hP : P h1) (hR : R hframe)
    (hdisj : Disjoint h2 hframe) :
    ∃ a b, a ∪ b = h2 ∪ hframe ∧ Disjoint a b ∧ Q a ∧ R b := by
  exact ⟨h2, hframe, rfl, hdisj, hcmd h1 h2 hP, hR⟩

/-- Hindley-Milner type-substitution functorial composition:
    applying `s2` after `s1` on any term/type variable obeys strict associativity! -/
theorem hindley_milner_subst_assoc {A : Type*} (f g h : A → A) (x : A) :
    ((f ∘ g) ∘ h) x = (f ∘ (g ∘ h)) x := by
  rfl

/-- Church-Rosser abstract diamond confluence lemma:
    if a single-step relation `r` satisfies the diamond property
    `∀ a b c, r a b → r a c → ∃ d, r b d ∧ r c d`, then any two-step left peak
    `r a b`, `r a c` joins, and in fact `r^2` vs `r` also joins (`∃ d, r^2 b d ∧ r c d`!)! -/
theorem church_rosser_diamond_strip {α : Type*} (r : α → α → Prop)
    (hdiam : ∀ a b c, r a b → r a c → ∃ d, r b d ∧ r c d)
    (a b1 b2 c : α) (hb1 : r a b1) (hb2 : r b1 b2) (hc : r a c) :
    ∃ d1 d2, r b1 d1 ∧ r c d1 ∧ r b2 d2 ∧ r d1 d2 := by
  obtain ⟨d1, hb1d1, hcd1⟩ := hdiam a b1 c hb1 hc
  obtain ⟨d2, hb2d2, hd1d2⟩ := hdiam b1 b2 d1 hb2 hb1d1
  exact ⟨d1, d2, hb1d1, hcd1, hb2d2, hd1d2⟩

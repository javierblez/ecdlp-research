import Mathlib.Tactic

/-!
# T-10357: negation-map hit implies a 2-cycle and absorbing post-entry hits

Abstract finite-group walk with negation-map canonicalization.  Let `G` be an
additive commutative group, `h : G → Fin L` a partition index invariant under
negation (`h (-x) = h x`), `R : Fin L → G` the step elements, and
`canon : G → G` a representative map satisfying
`canon (-x) = canon x` and `canon (canon x) = canon x`.

The walk map is `f x = canon (x + R (h x))`.  A hit at a state `x` means
that for `z = x + R (h x)`,
`canon z = -z` and `h z = h x`.

The main theorem shows that for a canonical state `x` (`canon x = x`), a hit
at `x` implies `f (f x) = x` and that `f x` is again a hit.  Consequently
every iterate `f^[n] x` from a hit node is a hit node, so after 2-cycle entry
the in-walk hit rate is exactly 1.  This is the formal absorbing-state
identity behind the naive in-walk 2-cycle counting artifact.
-/

namespace ECDLP.R10357

variable {G : Type*} [AddCommGroup G] {L : ℕ}

/-- Raw next group element before canonicalization. -/
def raw (h : G → Fin L) (R : Fin L → G) (x : G) : G :=
  x + R (h x)

/-- Negation-map canonicalized walk map. -/
def walk (h : G → Fin L) (R : Fin L → G) (canon : G → G) (x : G) : G :=
  canon (raw h R x)

/-- A hit at `x`: the raw next node lies on the negated side of the
canonical representative and keeps the same partition index as `x`. -/
def Hit (h : G → Fin L) (R : Fin L → G) (canon : G → G) (x : G) : Prop :=
  canon (raw h R x) = -raw h R x ∧ h (raw h R x) = h x

/-- Iterates of the walk starting at `x`. -/
def iterWalk (h : G → Fin L) (R : Fin L → G) (canon : G → G)
    (x : G) : ℕ → G
  | 0 => x
  | n + 1 => walk h R canon (iterWalk h R canon x n)

@[simp] lemma iterWalk_zero (h : G → Fin L) (R : Fin L → G)
    (canon : G → G) (x : G) :
    iterWalk h R canon x 0 = x := rfl

@[simp] lemma iterWalk_succ (h : G → Fin L) (R : Fin L → G)
    (canon : G → G) (x : G) (n : ℕ) :
    iterWalk h R canon x (n + 1) = walk h R canon (iterWalk h R canon x n) := rfl

/-- Every output of the walk is canonical. -/
lemma walk_canonical (h : G → Fin L) (R : Fin L → G) (canon : G → G)
    (canon_idem : ∀ y : G, canon (canon y) = canon y) (x : G) :
    canon (walk h R canon x) = walk h R canon x := by
  simpa [walk] using canon_idem (raw h R x)

/-- Under negation invariance of `h` and representative invariance of `canon`,
a hit at a canonical state is absorbed into a 2-cycle and propagates. -/
theorem hit_step (h : G → Fin L) (R : Fin L → G) (canon : G → G)
    (h_neg : ∀ y : G, h (-y) = h y)
    (canon_neg : ∀ y : G, canon (-y) = canon y)
    (canon_idem : ∀ y : G, canon (canon y) = canon y)
    (x : G) (hx : canon x = x)
    (hhit : Hit h R canon x) :
    walk h R canon (walk h R canon x) = x ∧
      Hit h R canon (walk h R canon x) := by
  rcases hhit with ⟨hz_canon, hz_h⟩
  set z : G := raw h R x
  have hfx : walk h R canon x = -z := by
    simp [walk, z, hz_canon]
  have hz : z = x + R (h x) := by
    simp [z, raw]
  have hh_fx : h (walk h R canon x) = h x := by
    rw [hfx, h_neg]
    exact hz_h
  have hraw_fx : raw h R (walk h R canon x) = -x := by
    rw [raw, hh_fx, hfx, hz]
    abel
  have hfx_canon : canon (walk h R canon x) = walk h R canon x :=
    walk_canonical h R canon canon_idem x
  have hffx : walk h R canon (walk h R canon x) = x := by
    rw [walk, hraw_fx, canon_neg, hx]
  constructor
  · exact hffx
  · constructor
    · rw [hraw_fx, canon_neg, hx]
      simp
    · rw [hraw_fx, h_neg]
      exact hh_fx.symm

/-- Every iterate from a canonical hit node is a hit node. -/
theorem hit_iterate (h : G → Fin L) (R : Fin L → G) (canon : G → G)
    (h_neg : ∀ y : G, h (-y) = h y)
    (canon_neg : ∀ y : G, canon (-y) = canon y)
    (canon_idem : ∀ y : G, canon (canon y) = canon y)
    (x : G) (hx : canon x = x)
    (hhit : Hit h R canon x) :
    ∀ n : ℕ, Hit h R canon (iterWalk h R canon x n) := by
  intro n
  induction n with
  | zero =>
      simpa using hhit
  | succ n ih =>
      have hcn : canon (iterWalk h R canon x n) = iterWalk h R canon x n := by
        clear ih
        cases n with
        | zero => simpa using hx
        | succ m =>
            simpa [iterWalk] using
              walk_canonical h R canon canon_idem (iterWalk h R canon x m)
      rw [iterWalk_succ]
      exact (hit_step h R canon h_neg canon_neg canon_idem
        (iterWalk h R canon x n) hcn ih).2

/-- The walk is exactly 2-periodic from any canonical hit node. -/
theorem hit_two_periodic (h : G → Fin L) (R : Fin L → G) (canon : G → G)
    (h_neg : ∀ y : G, h (-y) = h y)
    (canon_neg : ∀ y : G, canon (-y) = canon y)
    (canon_idem : ∀ y : G, canon (canon y) = canon y)
    (x : G) (hx : canon x = x)
    (hhit : Hit h R canon x) :
    ∀ n : ℕ, iterWalk h R canon x (n + 2) = iterWalk h R canon x n := by
  intro n
  have h2 : walk h R canon (walk h R canon x) = x :=
    (hit_step h R canon h_neg canon_neg canon_idem x hx hhit).1
  induction n with
  | zero =>
      simpa [iterWalk] using h2
  | succ n ih =>
      have h1 : iterWalk h R canon x (n + 1 + 2) =
          walk h R canon (iterWalk h R canon x (n + 2)) := by
        rw [show n + 1 + 2 = (n + 2) + 1 by omega, iterWalk_succ]
      rw [h1, ih, iterWalk_succ]

/-- Set of post-entry hit indices in a window of length `T`. -/
noncomputable def postEntryHits (h : G → Fin L) (R : Fin L → G)
    (canon : G → G) (x : G) (T : ℕ) : Finset (Fin T) := by
  classical
  exact Finset.univ.filter fun i : Fin T =>
    Hit h R canon (iterWalk h R canon x i.val)

/-- Post-entry hit count over any full window of length `T` is exactly `T`:
the in-walk hit rate after entry is 1. -/
theorem post_entry_hit_rate_one (h : G → Fin L) (R : Fin L → G) (canon : G → G)
    (h_neg : ∀ y : G, h (-y) = h y)
    (canon_neg : ∀ y : G, canon (-y) = canon y)
    (canon_idem : ∀ y : G, canon (canon y) = canon y)
    (x : G) (hx : canon x = x)
    (hhit : Hit h R canon x) (T : ℕ) :
    (postEntryHits h R canon x T).card = T := by
  have hmem : ∀ i : Fin T, i ∈ postEntryHits h R canon x T := by
    intro i
    classical
    simp only [postEntryHits, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hit_iterate h R canon h_neg canon_neg canon_idem x hx hhit i.val
  have hset : postEntryHits h R canon x T = Finset.univ :=
    Finset.eq_univ_of_forall hmem
  rw [hset, Finset.card_univ, Fintype.card_fin]

end ECDLP.R10357

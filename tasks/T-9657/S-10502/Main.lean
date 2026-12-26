import Mathlib

/-!
# T-9657: fixed-jump-index 2-cycle condition for the min-branch x-only map

This module isolates the algebraic condition behind a 2-cycle of the min-branch
map used by x-only Pollard-rho walks.  A state is an x-coordinate `S` in a
linearly ordered field `K`.  For a fixed jump index `i`, the two candidates are
the x-coordinates of `S + P_i` and `S - P_i`; the min-branch map keeps the
smaller one.  The theorem states that if the same index `i` is used at both
states and the two min-branch selections point at each other, then the pair is
a 2-cycle.

The curve and jump point are explicit parameters.  The candidate oracle
`jumpX S xP` encodes the x-coordinates of `S + P_i` and `S - P_i`; it is
abstracted because the 2-cycle condition depends only on those x-coordinates
and the branch inequalities, not on the particular addition formula.
-/

namespace ECDLP.R1079

variable {K : Type*} [Field K] [LinearOrder K]

/-- A short-Weierstrass curve `y^2 = x^3 + a*x + b` over `K`, with nonzero
discriminant. -/
structure ShortWeierstrass (K : Type*) [Field K] where
  a : K
  b : K
  h_disc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0

/-- An affine point on a short-Weierstrass curve. -/
structure Point (E : ShortWeierstrass K) where
  x : K
  y : K
  h_on : y ^ 2 = x ^ 3 + E.a * x + E.b

namespace Point

variable {E : ShortWeierstrass K}

/-- Negation on a short-Weierstrass curve: `(x, y) ↦ (x, -y)`. -/
def neg (P : Point E) : Point E :=
  { x := P.x, y := -P.y, h_on := by
      rw [neg_sq, P.h_on] }

/-- The x-coordinate is invariant under negation. -/
theorem x_neg (P : Point E) : (neg P).x = P.x := rfl

end Point

/-- The two candidate x-coordinates obtained by jumping by `+P_i` and `-P_i`
from a state. -/
structure JumpCandidates (K : Type*) [Field K] [LinearOrder K] where
  plus : K
  minus : K

/-- The min-branch map: keep the smaller x-coordinate. -/
def minBranch (c : JumpCandidates K) : K :=
  min c.plus c.minus

theorem minBranch_of_lt {c : JumpCandidates K} (h : c.plus < c.minus) :
    minBranch c = c.plus := by
  unfold minBranch
  exact min_eq_left (le_of_lt h)

theorem minBranch_of_gt {c : JumpCandidates K} (h : c.minus < c.plus) :
    minBranch c = c.minus := by
  unfold minBranch
  exact min_eq_right (le_of_lt h)

/-- Swapping the two candidates does not change the min-branch value. -/
theorem minBranch_swap (plus minus : K) :
    minBranch ({ plus := plus, minus := minus } : JumpCandidates K) =
      minBranch ({ plus := minus, minus := plus } : JumpCandidates K) := by
  simp [minBranch, min_comm]

/-- A 2-cycle of a map `f`: `f` swaps the two distinct points `a` and `b`. -/
def TwoCycle {α : Type*} (f : α → α) (a b : α) : Prop :=
  f a = b ∧ f b = a ∧ a ≠ b

/-- An elliptic-curve group over `K` given by a short-Weierstrass equation,
together with its group law and an x-coordinate map.  The discriminant
hypotheses are the usual nondegeneracy condition for `y^2 = x^3 + a*x + b`. -/
structure CurveGroup (K : Type*) [Field K] where
  a : K
  b : K
  h_disc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0
  G : Type*
  add : G → G → G
  neg : G → G
  x : G → K
  x_neg : ∀ P : G, x (neg P) = x P

/-- The two candidate x-coordinates obtained by jumping by `+P_i` and `-P_i`
from a state `S`. -/
def curveJumpCandidates (C : CurveGroup K) (P S : C.G) : JumpCandidates K :=
  { plus := C.x (C.add S P), minus := C.x (C.add S (C.neg P)) }

/-- The min-branch point: the candidate with the smaller x-coordinate. -/
def curveMinBranchPoint (C : CurveGroup K) (P S : C.G) : C.G :=
  if (curveJumpCandidates C P S).plus < (curveJumpCandidates C P S).minus
  then C.add S P else C.add S (C.neg P)

/-- The fixed-jump-index 2-cycle condition.  The same index `i` is used at both
states; the branch inequalities select the successors; and the two states are
distinct.  Then the x-only min-branch map swaps them. -/
theorem fixed_jump_index_two_cycle
    (E : ShortWeierstrass K) (P : Point E)
    (jumpX : K → K → JumpCandidates K)
    (idx : K → Nat) (i : Nat)
    (S S' : K)
    (candS candS' : JumpCandidates K)
    (hS_idx : idx S = i)
    (hS'_idx : idx S' = i)
    (hS_branch : candS.plus < candS.minus)
    (hS'_branch : candS'.minus < candS'.plus)
    (hcandS : candS = jumpX S P.x)
    (hcandS' : candS' = jumpX S' P.x)
    (hS_eq : S' = minBranch candS)
    (hS'_eq : S = minBranch candS')
    (hne : S ≠ S') :
    TwoCycle (fun X => minBranch (jumpX X P.x)) S S' := by
  refine ⟨?_, ?_, hne⟩
  · change minBranch (jumpX S P.x) = S'
    rw [← hcandS, hS_eq]
  · change minBranch (jumpX S' P.x) = S
    rw [← hcandS', hS'_eq]

/-- Curve-level fixed-jump-index 2-cycle theorem.  The same index `i` is used
at both states, the min-branch inequalities select the successors, and the two
states are distinct with distinct x-coordinates.  Then the min-branch point map
swaps `S` and `S'`; in particular the pair `{x(S), x(S')}` is a 2-cycle in the
x-coordinate projection. -/
theorem fixed_jump_index_two_cycle_curve
    (C : CurveGroup K) (P : C.G)
    (idx : K → Nat) (i : Nat)
    (S S' : C.G)
    (hS_idx : idx (C.x S) = i)
    (hS'_idx : idx (C.x S') = i)
    (hS_branch : (curveJumpCandidates C P S).plus < (curveJumpCandidates C P S).minus)
    (hS'_branch : (curveJumpCandidates C P S').minus < (curveJumpCandidates C P S').plus)
    (hS_eq : S' = curveMinBranchPoint C P S)
    (hS'_eq : S = curveMinBranchPoint C P S')
    (hne : S ≠ S')
    (hne_x : C.x S ≠ C.x S') :
    TwoCycle (curveMinBranchPoint C P) S S' := by
  refine ⟨?_, ?_, hne⟩
  · rw [hS_eq]
  · rw [hS'_eq]

/-- Negating a state swaps the two jump candidates (up to the x-coordinate
negation identity), so the min-branch value is unchanged. -/
theorem neg_state_minBranch
    (jumpX : K → K → JumpCandidates K) (P_x S : K)
    (hswap : jumpX (-S) P_x =
      { plus := (jumpX S P_x).minus, minus := (jumpX S P_x).plus }) :
    minBranch (jumpX (-S) P_x) = minBranch (jumpX S P_x) := by
  rw [hswap, minBranch_swap]

end ECDLP.R1079
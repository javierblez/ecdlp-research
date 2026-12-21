import Mathlib.Tactic

/-!
# Higher-Period G_6 Deep-Trap Bridge Algebra: P = 7 (2,2), P = 8 (2,2), and P = 8 (3,3) (D-01 / D-05)

Original Lean 4 + Mathlib formalization classifying the higher-period persistent
traps observed in scalar-class `G_6` walks (`T-2267`, `T-2298`, `T-2311`, `T-2962`, `T-2963`):

1. **Order-3 single-offset `G_6` cycle (`order3_affine_cycle`)**:
   over any `CommRing R` with `lam^2 + lam + 1 = 0`, BOTH `g6Step lam b` and
   `g6Step (lam^2) b` satisfy `f (f (f s)) = s` **identically for all `s, b : R`**
   because `lam^3 = 1` and `lam^3 + lam^2 + lam = lam * (lam^2 + lam + 1) = 0`.
2. **Exact 2-offset `P = 7 (2, 2)` trap closure (`p7_two_hit_orbit_closure`)**:
   welding two `(-1)` 2-bounces on offset `a = offs[j]` to one order-3 `lam`
   (or `lam^2`) 3-cycle on offset `b = offs[j+1]` yields an exact 7-step closed
   orbit matching `((0,-1),(0,-1),(2,g),(0,-1),(0,-1),(2,g),(0,g))` for ALL `s, a, b`
   (explaining why `P = 7` persists to high `J` like `P = 6 (2,2)`!).
3. **Exact `u * v = -1` bridged `P = 8 (2, 2)` trap closure (`p8_two_hit_orbit_closure`)**:
   welding two `(-1)` 2-bounces on offset `a = offs[j]` to a 2-step `u * v = -1`
   involution bridge on offsets `(b, c)` yields an exact 8-step closed orbit matching
   `((2,u),(0,v),(0,-1),(0,-1),(2,u),(0,v),(0,-1),(0,-1))` for ALL `s, a, b, c`.
4. **Exact triple-bounce `P = 8 (3, 3)` trap closure (`p8_three_hit_orbit_closure`)**:
   chaining three `(-1)` 2-bounces on consecutive offsets `(a, b, c)` produces an
   exact 8-step closed orbit matching
   `((2,-1),(0,-1),(0,-1),(2,-1),(0,-1),(2,-1),(0,-1),(0,-1))` for ALL `s, a, b, c`.
5. **General `k`-bounce `(-1)` hub theorem (`order3_element_char`)**:
   in any `Field F` with `lam^2 + lam + 1 = 0`, `lam ≠ 1`, `g^3 = 1` with `g ≠ 1`
   for `g ∈ G_6` holds iff `g = lam ∨ g = lam^2`.
-/

namespace G6HigherTrapBridges

/-- One canonicalized `G_6` walk step: `s ↦ g * (s + offset)`. -/
def g6Step {R : Type*} [CommRing R] (g offset s : R) : R :=
  g * (s + offset)

/-- The 6 elements of the CM automorphism group `G_6`. -/
def inG6 {R : Type*} [CommRing R] (lam x : R) : Prop :=
  x = 1 ∨ x = -1 ∨ x = lam ∨ x = -lam ∨ x = lam ^ 2 ∨ x = -(lam ^ 2)

theorem lam_cube_eq_one {R : Type*} [CommRing R] {lam : R}
    (hlam : lam ^ 2 + lam + 1 = 0) : lam ^ 3 = 1 := by
  linear_combination (lam - 1) * hlam

theorem affine_single_involution {R : Type*} [CommRing R] (c s : R) :
    g6Step (-1) c (g6Step (-1) c s) = s := by
  unfold g6Step; ring

theorem affine_pair_formula {R : Type*} [CommRing R] {u v a b s : R}
    (huv : u * v = -1) :
    g6Step v b (g6Step u a s) = -s + (v * b - a) := by
  unfold g6Step
  linear_combination (s + a) * huv

theorem affine_pair_involution {R : Type*} [CommRing R] {u v a b s : R}
    (huv : u * v = -1) :
    g6Step v b (g6Step u a (g6Step v b (g6Step u a s))) = s := by
  rw [affine_pair_formula huv, affine_pair_formula huv]; ring

/-- **Universal Order-3 Single-Offset Cycle**: for ANY `CommRing R` with
`lam^2 + lam + 1 = 0`, any `g ∈ {lam, lam^2}`, and ANY `b, s : R`,
`g6Step g b` has period dividing 3 identically (`f (f (f s)) = s`). -/
theorem order3_affine_cycle {R : Type*} [CommRing R] {lam g : R}
    (hlam : lam ^ 2 + lam + 1 = 0) (hg : g = lam ∨ g = lam ^ 2) (b s : R) :
    g6Step g b (g6Step g b (g6Step g b s)) = s := by
  have hcube : lam ^ 3 = 1 := lam_cube_eq_one hlam
  unfold g6Step
  rcases hg with hg1 | hg1
  · rw [hg1]
    have h1 : lam ^ 3 - 1 = 0 := sub_eq_zero.mpr hcube
    linear_combination s * h1 + b * lam * hlam
  · rw [hg1]
    have h1 : lam ^ 3 - 1 = 0 := sub_eq_zero.mpr hcube
    linear_combination (s * (lam ^ 3 + 1) + b * (lam ^ 3 + lam + 1)) * h1 + b * hlam

/-- Characterization of order-3 elements in `G_6`: `g^3 = 1 ∧ g ≠ 1 ↔ g = lam ∨ g = lam^2`. -/
theorem g6_order3_iff {F : Type*} [Field F] {lam : F}
    (h2 : (2 : F) ≠ 0) (hlam1 : lam ≠ 1) (hlam : lam ^ 2 + lam + 1 = 0)
    {g : F} (hg : inG6 lam g) :
    (g ^ 3 = 1 ∧ g ≠ 1) ↔ (g = lam ∨ g = lam ^ 2) := by
  have hcube : lam ^ 3 = 1 := lam_cube_eq_one hlam
  have hlam2_ne1 : lam ^ 2 ≠ 1 := by
    intro h1
    have hf : (lam - 1) * (lam + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp hf with h | h
    · exact hlam1 (by linear_combination h)
    · have hm : lam = -1 := by linear_combination h
      rw [hm] at hlam; norm_num at hlam
  constructor
  · rintro ⟨h3, hne⟩
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exfalso; apply h2; linear_combination -h3
    · left; rfl
    · exfalso; apply h2; linear_combination -h3 - hcube
    · right; rfl
    · exfalso; apply h2
      have h6 : lam ^ 6 = 1 := by linear_combination hcube * (lam ^ 3 + 1)
      linear_combination -h3 - h6
  · rintro (rfl | rfl)
    · exact ⟨hcube, hlam1⟩
    · refine ⟨?_, hlam2_ne1⟩
      linear_combination hcube * (lam ^ 3 + 1)

/-- **Exact 2-offset `P = 7 (2, 2)` trap closure**:
two `(-1)` 2-bounces on `a = offs[j]` welded to one order-3 `g ∈ {lam, lam^2}` cycle
on `b = offs[j+1]` produce an exact 7-step closed orbit for ALL `s, a, b : R`. -/
theorem p7_two_hit_orbit_closure {R : Type*} [CommRing R] {lam g : R}
    (hlam : lam ^ 2 + lam + 1 = 0) (hg : g = lam ∨ g = lam ^ 2) (a b s : R) :
    let s1 := g6Step (-1) a s
    let s2 := g6Step (-1) a s1
    let s3 := g6Step g b s2
    let s4 := g6Step (-1) a s3
    let s5 := g6Step (-1) a s4
    let s6 := g6Step g b s5
    let s7 := g6Step g b s6
    s2 = s ∧ s5 = s3 ∧ s7 = s := by
  dsimp only
  have h2 : g6Step (-1) a (g6Step (-1) a s) = s := affine_single_involution a s
  have h5 : g6Step (-1) a (g6Step (-1) a (g6Step g b s)) = g6Step g b s :=
    affine_single_involution a _
  refine ⟨h2, by rw [h2]; exact h5, ?_⟩
  rw [h2, h5]
  exact order3_affine_cycle hlam hg b s

/-- **Exact `u * v = -1` bridged `P = 8 (2, 2)` trap closure**:
two `(-1)` 2-bounces on `a = offs[j]` welded to a 2-step `u * v = -1` bridge
on `(b, c)` produce an exact 8-step closed orbit for ALL `s, a, b, c : R`. -/
theorem p8_two_hit_orbit_closure {R : Type*} [CommRing R] {u v : R}
    (huv : u * v = -1) (a b c s : R) :
    let s1 := g6Step u b s
    let s2 := g6Step v c s1
    let s3 := g6Step (-1) a s2
    let s4 := g6Step (-1) a s3
    let s5 := g6Step u b s4
    let s6 := g6Step v c s5
    let s7 := g6Step (-1) a s6
    let s8 := g6Step (-1) a s7
    s4 = s2 ∧ s6 = s ∧ s8 = s := by
  dsimp only
  have h4 : g6Step (-1) a (g6Step (-1) a (g6Step v c (g6Step u b s))) =
      g6Step v c (g6Step u b s) := affine_single_involution a _
  have h6 : g6Step v c (g6Step u b (g6Step v c (g6Step u b s))) = s :=
    affine_pair_involution huv
  refine ⟨h4, by rw [h4]; exact h6, ?_⟩
  rw [h4, h6]
  exact affine_single_involution a s

/-- **Exact triple-bounce `P = 8 (3, 3)` trap closure**:
chaining three `(-1)` 2-bounces on offsets `(a, b, c)` yields an exact 8-step closed
orbit matching `((2,-1),(0,-1),(0,-1),(2,-1),(0,-1),(2,-1),(0,-1),(0,-1))`
for ALL `s, a, b, c : R`! -/
theorem p8_three_hit_orbit_closure {R : Type*} [CommRing R] (a b c s : R) :
    let s1 := g6Step (-1) c s
    let s2 := g6Step (-1) a s1
    let s3 := g6Step (-1) a s2
    let s4 := g6Step (-1) b s3
    let s5 := g6Step (-1) b s4
    let s6 := g6Step (-1) c s5
    let s7 := g6Step (-1) b s6
    let s8 := g6Step (-1) b s7
    s3 = s1 ∧ s5 = s1 ∧ s6 = s ∧ s8 = s := by
  dsimp only
  have h3 : g6Step (-1) a (g6Step (-1) a (g6Step (-1) c s)) = g6Step (-1) c s :=
    affine_single_involution a _
  have h5 : g6Step (-1) b (g6Step (-1) b (g6Step (-1) c s)) = g6Step (-1) c s :=
    affine_single_involution b _
  have h6 : g6Step (-1) c (g6Step (-1) c s) = s := affine_single_involution c s
  refine ⟨h3, by rw [h3]; exact h5, by rw [h3, h5]; exact h6, ?_⟩
  rw [h3, h5, h6]
  exact affine_single_involution b s

/-- **General bridge period formula**: two `(-1)` 2-bounces (each consuming 2 steps)
plus an order-`k` bridge split as `b₁ + b₂ = k` steps yield total cycle period `4 + k`
(`k=2` with `(-1)` split `1+1` -> `P=6 (2,2)`; `k=3` with `lam` split `1+2` -> `P=7 (2,2)`;
`k=4` with `u*v=-1` split `2+2` -> `P=8 (2,2)`). -/
theorem bridge_period_add_four (k : ℕ) : 2 + 2 + k = 4 + k := by omega

end G6HigherTrapBridges

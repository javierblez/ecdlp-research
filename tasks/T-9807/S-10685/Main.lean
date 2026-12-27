import Mathlib

/-!
# T-9807: Lambda-collision resolution barrier (deterministic covering-BSGS model)

The task statement's probabilistic "expected work" semantics are not defined
(no distribution, success event, or variant definition is given). We formalize
the precise deterministic counting model that the barrier rests on.

* a BSGS variant is specified by `m` column queries and `g` row queries;
* its `m*g` pair values must cover `r` distinct group elements, which is
  necessary because the pair map is a surjection onto the `r`-element set;
* work is `m + g`;
* the collision-resolution budget bounds the number of column queries `m ≤ B`;
* the sub-threshold regime is `10*B < r`, i.e. `B < r/10`.

Under these hypotheses the work satisfies `m + g ≥ 2*sqrt(r) ≥ (17/20)*sqrt(r)`.
-/

namespace LambdaCollisionBarrier

/-- AM-GM for nonnegative reals: `4*x*y ≤ (x+y)^2`. -/
theorem four_mul_le_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4 * x * y ≤ (x + y)^2 := by
  nlinarith [sq_nonneg (x - y)]

/-- If the `m*g` pair values surject onto the `r` group elements, then
`m*g ≥ r`: this is the covering necessity for a lambda-collision variant. -/
theorem coverage_of_surjective {m g r : ℕ} (f : Fin m × Fin g → Fin r)
    (hf : Function.Surjective f) : (m:ℝ) * (g:ℝ) ≥ (r:ℝ) := by
  have hcard : Fintype.card (Fin r) ≤ Fintype.card (Fin m × Fin g) :=
    Fintype.card_le_of_surjective f hf
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  exact_mod_cast hcard

/-- Deterministic covering-BSGS work barrier: `m + g ≥ 2*sqrt(r)`. -/
theorem work_two_sqrt {m g r : ℕ} (hcover : (m:ℝ) * (g:ℝ) ≥ (r:ℝ)) :
    (2:ℝ) * Real.sqrt (r:ℝ) ≤ (m:ℝ) + (g:ℝ) := by
  have hprod : 0 ≤ (m:ℝ) * (g:ℝ) := by positivity
  have hsum : 0 ≤ (m:ℝ) + (g:ℝ) := by positivity
  have hAMGM : 4 * (m:ℝ) * (g:ℝ) ≤ ((m:ℝ) + (g:ℝ))^2 :=
    four_mul_le_sq (x := (m:ℝ)) (y := (g:ℝ)) (by positivity) (by positivity)
  have hfour : 4 * (r:ℝ) ≤ ((m:ℝ) + (g:ℝ))^2 := by
    nlinarith [hAMGM, hcover]
  have hsq : (2:ℝ) * Real.sqrt (r:ℝ) ≤ (m:ℝ) + (g:ℝ) := by
    have hsq' : ((2:ℝ) * Real.sqrt (r:ℝ))^2 ≤ ((m:ℝ) + (g:ℝ))^2 := by
      calc
        ((2:ℝ) * Real.sqrt (r:ℝ))^2 = 4 * (r:ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (r:ℝ))]
          norm_num
        _ ≤ ((m:ℝ) + (g:ℝ))^2 := hfour
    have hs := (sq_le_sq.mp hsq')
    have h1 : |(2:ℝ) * Real.sqrt (r:ℝ)| = (2:ℝ) * Real.sqrt (r:ℝ) :=
      abs_of_nonneg (by positivity)
    have h2 : |(m:ℝ) + (g:ℝ)| = (m:ℝ) + (g:ℝ) := abs_of_nonneg hsum
    simpa [h1, h2] using hs
  exact hsq

/-- Any constant `c` with `17/20 < c ≤ 2` satisfies the same barrier,
which is the exact `c > 0.85` form of the task statement (up to the
deterministic model). -/
theorem barrier_any_constant {m g r : ℕ} {c : ℝ}
    (hcover : (m:ℝ) * (g:ℝ) ≥ (r:ℝ))
    (hc : (17/20 : ℝ) < c) (hc2 : c ≤ 2) :
    c * Real.sqrt (r:ℝ) ≤ (m:ℝ) + (g:ℝ) := by
  have h2 := work_two_sqrt (m := m) (g := g) (r := r) hcover
  have hc_le : c * Real.sqrt (r:ℝ) ≤ 2 * Real.sqrt (r:ℝ) :=
    mul_le_mul_of_nonneg_right hc2 (Real.sqrt_nonneg _)
  nlinarith

/-- A lambda-collision BSGS variant is modeled by a covering scheme:
`m` column queries and `g` row queries, `m*g ≥ r` coverage, work `m+g`,
budget `m ≤ B`, and sub-threshold regime `10*B < r`. -/
structure CoveringScheme where
  r : ℕ
  B : ℕ
  m : ℕ
  g : ℕ
  hm_pos : 0 < m
  hg_pos : 0 < g
  hmb : m ≤ B
  h10B : 10 * B < r
  hcover : (m:ℝ) * (g:ℝ) ≥ (r:ℝ)

namespace CoveringScheme

variable (S : CoveringScheme)

/-- Budget below one tenth of the group order forces the row count above ten. -/
theorem budget_forces_g_gt_ten : (10:ℝ) < (S.g:ℝ) := by
  have hmpos : 0 < (S.m:ℝ) := by exact_mod_cast S.hm_pos
  have hbpos : 0 < (S.B:ℝ) := by
    have : (S.m:ℝ) ≤ (S.B:ℝ) := by exact_mod_cast S.hmb
    linarith
  have hgr : (S.r:ℝ) / (S.m:ℝ) ≤ (S.g:ℝ) := by
    rw [div_le_iff₀ hmpos]
    simpa [mul_comm] using S.hcover
  have hBr : (S.r:ℝ) / (S.B:ℝ) ≤ (S.r:ℝ) / (S.m:ℝ) := by
    have hle : (S.m:ℝ) ≤ (S.B:ℝ) := by exact_mod_cast S.hmb
    have hrnonneg : 0 ≤ (S.r:ℝ) := by positivity
    field_simp [hbpos.ne', hmpos.ne']
    nlinarith
  have h10r : 10 < (S.r:ℝ) / (S.B:ℝ) := by
    rw [lt_div_iff₀ hbpos]
    exact_mod_cast S.h10B
  exact lt_of_lt_of_le h10r (le_trans hBr hgr)

/-- The barrier theorem for a covering scheme: work `m+g` is at least
`0.85*sqrt(r)`, in fact at least `2*sqrt(r)`. -/
theorem barrier : (17/20 : ℝ) * Real.sqrt (S.r:ℝ) ≤ (S.m:ℝ) + (S.g:ℝ) := by
  have h2 : (2:ℝ) ≥ (17/20 : ℝ) := by norm_num
  have hwork := work_two_sqrt (m := S.m) (g := S.g) (r := S.r) S.hcover
  nlinarith

end CoveringScheme

/-- A concrete lambda-collision variant: a surjective pair grid from
`Fin m × Fin g` onto `Fin r`, with a column budget and the sub-threshold regime. -/
structure LambdaVariant where
  r : ℕ
  B : ℕ
  m : ℕ
  g : ℕ
  pairMap : Fin m × Fin g → Fin r
  hsurj : Function.Surjective pairMap
  hm_pos : 0 < m
  hg_pos : 0 < g
  hmb : m ≤ B
  h10B : 10 * B < r

namespace LambdaVariant

variable (V : LambdaVariant)

/-- The pair grid covers the group: `m*g ≥ r`. -/
theorem coverage : (V.m:ℝ) * (V.g:ℝ) ≥ (V.r:ℝ) :=
  coverage_of_surjective V.pairMap V.hsurj

/-- The same budget implication for a concrete variant. -/
theorem budget_forces_g_gt_ten : (10:ℝ) < (V.g:ℝ) := by
  have hmpos : 0 < (V.m:ℝ) := by exact_mod_cast V.hm_pos
  have hbpos : 0 < (V.B:ℝ) := by
    have : (V.m:ℝ) ≤ (V.B:ℝ) := by exact_mod_cast V.hmb
    linarith
  have hgr : (V.r:ℝ) / (V.m:ℝ) ≤ (V.g:ℝ) := by
    rw [div_le_iff₀ hmpos]
    simpa [mul_comm] using coverage V
  have hBr : (V.r:ℝ) / (V.B:ℝ) ≤ (V.r:ℝ) / (V.m:ℝ) := by
    have hle : (V.m:ℝ) ≤ (V.B:ℝ) := by exact_mod_cast V.hmb
    have hrnonneg : 0 ≤ (V.r:ℝ) := by positivity
    field_simp [hbpos.ne', hmpos.ne']
    nlinarith
  have h10r : 10 < (V.r:ℝ) / (V.B:ℝ) := by
    rw [lt_div_iff₀ hbpos]
    exact_mod_cast V.h10B
  exact lt_of_lt_of_le h10r (le_trans hBr hgr)

/-- The barrier theorem for a concrete variant. -/
theorem barrier : (17/20 : ℝ) * Real.sqrt (V.r:ℝ) ≤ (V.m:ℝ) + (V.g:ℝ) := by
  have h2 : (2:ℝ) ≥ (17/20 : ℝ) := by norm_num
  have hwork := work_two_sqrt (m := V.m) (g := V.g) (r := V.r) (coverage V)
  nlinarith

end LambdaVariant

example : (17/20 : ℝ) * Real.sqrt (121:ℝ) ≤ (10:ℝ) + (13:ℝ) := by
  have h := work_two_sqrt (m := 10) (g := 13) (r := 121) (by norm_num)
  norm_num at h ⊢

end LambdaCollisionBarrier

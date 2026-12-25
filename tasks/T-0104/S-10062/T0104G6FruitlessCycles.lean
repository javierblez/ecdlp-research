import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ECDLP.T0104G6FruitlessCycles

section CommRingCycleAlgebra

variable {R : Type*} [CommRing R]

/-- One step of a constant-branch `G_6`-folded Pollard rho walk in scalar/coefficient space:
`T(μ, m, x) = μ * (x + m)`, where `μ ∈ G_6 = {±1, ±λ, ±λ^2}` is the orbit-canonicalizing
automorphism eigenvalue and `m` is the branch increment (or linear coefficient increment). -/
def affineStep (μ m x : R) : R :=
  μ * (x + m)

/-- Closed form for 2 iterates of `affineStep μ m`. -/
theorem affineStep_two (μ m x : R) :
    affineStep μ m (affineStep μ m x) = μ ^ 2 * x + (μ ^ 2 + μ) * m := by
  unfold affineStep
  ring

/-- Closed form for 3 iterates of `affineStep μ m`. -/
theorem affineStep_three (μ m x : R) :
    affineStep μ m (affineStep μ m (affineStep μ m x)) =
      μ ^ 3 * x + (μ ^ 3 + μ ^ 2 + μ) * m := by
  unfold affineStep
  ring

/-- Closed form for 6 iterates of `affineStep μ m`. -/
theorem affineStep_six (μ m x : R) :
    affineStep μ m
      (affineStep μ m
        (affineStep μ m
          (affineStep μ m
            (affineStep μ m (affineStep μ m x))))) =
      μ ^ 6 * x + (μ ^ 6 + μ ^ 5 + μ ^ 4 + μ ^ 3 + μ ^ 2 + μ) * m := by
  unfold affineStep
  ring

/-- From `λ^2 + λ + 1 = 0`, we have `λ^3 = 1`. -/
theorem lam_cube_eq_one {lam : R} (hlam : lam ^ 2 + lam + 1 = 0) :
    lam ^ 3 = 1 := by
  linear_combination (lam - 1) * hlam

/-- Universal 2-cycle for the negation automorphism `μ = -1`:
holds identically for EVERY state `x` and EVERY branch increment `m`. -/
theorem neg_one_universal_2cycle (m x : R) :
    affineStep (-1 : R) m (affineStep (-1 : R) m x) = x := by
  unfold affineStep
  ring

/-- Universal 3-cycle for the order-3 CM endomorphism `μ = λ`:
holds identically for EVERY state `x` and EVERY branch increment `m`. -/
theorem lam_universal_3cycle {lam : R} (hlam : lam ^ 2 + lam + 1 = 0) (m x : R) :
    affineStep lam m (affineStep lam m (affineStep lam m x)) = x := by
  rw [affineStep_three]
  linear_combination ((lam - 1) * x + lam * m) * hlam

/-- Universal 3-cycle for the inverse order-3 CM endomorphism `μ = λ^2`:
holds identically for EVERY state `x` and EVERY branch increment `m`. -/
theorem lam_sq_universal_3cycle {lam : R} (hlam : lam ^ 2 + lam + 1 = 0) (m x : R) :
    affineStep (lam ^ 2) m (affineStep (lam ^ 2) m (affineStep (lam ^ 2) m x)) = x := by
  rw [affineStep_three]
  linear_combination
    ((lam ^ 4 - lam ^ 3 + lam - 1) * x + (lam ^ 4 - lam ^ 3 + lam ^ 2) * m) * hlam

/-- Universal 6-cycle for the order-6 CM automorphism `μ = -λ`:
holds identically for EVERY state `x` and EVERY branch increment `m`. -/
theorem neg_lam_universal_6cycle {lam : R} (hlam : lam ^ 2 + lam + 1 = 0) (m x : R) :
    affineStep (-lam) m
      (affineStep (-lam) m
        (affineStep (-lam) m
          (affineStep (-lam) m
            (affineStep (-lam) m (affineStep (-lam) m x))))) = x := by
  rw [affineStep_six]
  linear_combination
    ((lam ^ 4 - lam ^ 3 + lam - 1) * x + (lam ^ 4 - 2 * lam ^ 3 + 2 * lam ^ 2 - lam) * m) * hlam

/-- Universal 6-cycle for the order-6 CM automorphism `μ = -λ^2`:
holds identically for EVERY state `x` and EVERY branch increment `m`. -/
theorem neg_lam_sq_universal_6cycle {lam : R} (hlam : lam ^ 2 + lam + 1 = 0) (m x : R) :
    affineStep (-(lam ^ 2)) m
      (affineStep (-(lam ^ 2)) m
        (affineStep (-(lam ^ 2)) m
          (affineStep (-(lam ^ 2)) m
            (affineStep (-(lam ^ 2)) m (affineStep (-(lam ^ 2)) m x))))) = x := by
  rw [affineStep_six]
  have h1 : lam ^ 3 = 1 := lam_cube_eq_one hlam
  have h6 : (-(lam ^ 2)) ^ 6 = 1 := by
    calc
      (-(lam ^ 2)) ^ 6 = (lam ^ 3) ^ 4 := by ring
      _ = 1 ^ 4 := by rw [h1]
      _ = 1 := by ring
  have hsum :
      (-(lam ^ 2)) ^ 6 + (-(lam ^ 2)) ^ 5 + (-(lam ^ 2)) ^ 4 +
        (-(lam ^ 2)) ^ 3 + (-(lam ^ 2)) ^ 2 + (-(lam ^ 2)) = 0 := by
    calc
      (-(lam ^ 2)) ^ 6 + (-(lam ^ 2)) ^ 5 + (-(lam ^ 2)) ^ 4 +
          (-(lam ^ 2)) ^ 3 + (-(lam ^ 2)) ^ 2 + (-(lam ^ 2))
        = (lam ^ 3) ^ 4 - (lam ^ 3) ^ 3 * lam + (lam ^ 3) ^ 2 * lam ^ 2 -
          (lam ^ 3) ^ 2 + (lam ^ 3) * lam - lam ^ 2 := by ring
      _ = 1 ^ 4 - 1 ^ 3 * lam + 1 ^ 2 * lam ^ 2 - 1 ^ 2 + 1 * lam - lam ^ 2 := by rw [h1]
      _ = 0 := by ring
  rw [hsum, h6]
  ring

/-- Zero-information extraction theorem: if a `G_6`-class collision has proportional
linear coefficients `(a', b') = ε • (a, b)` (in particular `a' = a, b' = b` from any
universal 2-, 3-, or 6-cycle), then the extraction equation `(a' - ε*a) + (b' - ε*b)*n = 0`
vanishes identically for ALL candidate discrete logs `n : R`. -/
theorem fruitless_collision_zero_info {eps a b a' b' : R}
    (ha : a' = eps * a) (hb : b' = eps * b) (n : R) :
    (a' - eps * a) + (b' - eps * b) * n = 0 := by
  rw [ha, hb]
  ring

/-- Exact Eisenstein norm identities for pairwise differences between distinct `G_6` units:
- adjacent `60°` differences have norm `1` (`(1 + λ)(1 + λ^2) = 1`),
- `120°` differences have norm `3` (`(1 - λ)(1 - λ^2) = 3`),
- opposite `180°` differences have norm `4` (`2 * 2 = 4`). -/
theorem g6_adjacent_diff_unit {lam : R} (hlam : lam ^ 2 + lam + 1 = 0) :
    (1 + lam) * (1 + lam ^ 2) = 1 := by
  linear_combination lam * hlam

theorem g6_order3_diff_norm_three {lam : R} (hlam : lam ^ 2 + lam + 1 = 0) :
    (1 - lam) * (1 - lam ^ 2) = 3 := by
  linear_combination (lam - 2) * hlam

end CommRingCycleAlgebra

section FieldHolonomyAndEscape

variable {K : Type*} [Field K]

/-- General `L`-step holonomy extraction theorem over any field `K`:
if `(a', b') = (U*a + da, U*b + db)` and the `G_6`-orbit closes with factor `eps`
(`a' + b'*n = eps*(a + b*n)`), then whenever `(U - eps)*b + db ≠ 0` the discrete log `n`
is uniquely recovered. -/
theorem holonomy_collision_unique_dlog
    {U eps a b da db a' b' n : K}
    (ha' : a' = U * a + da)
    (hb' : b' = U * b + db)
    (hcoll : a' + b' * n = eps * (a + b * n))
    (hden : (U - eps) * b + db ≠ 0) :
    n = -((U - eps) * a + da) / ((U - eps) * b + db) := by
  have hlin : ((U - eps) * b + db) * n = -((U - eps) * a + da) := by
    rw [ha', hb'] at hcoll
    linear_combination hcoll
  exact (eq_div_iff hden).2 (by simpa [mul_comm] using hlin)

end FieldHolonomyAndEscape

section PrimeOrderZModBarriers

/-- In `ZMod r` for any prime `r > 3`, all pairwise differences among `G_6 = {±1, ±λ, ±λ^2}`
are nonzero (hence invertible in the field `ZMod r`), because their norms divide `1`, `3`, or `4`. -/
theorem zmod_g6_distinct_and_invertible_diffs
    {r : ℕ} [Fact (Nat.Prime r)] (hr3 : 3 < r) {lam : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) :
    (2 : ZMod r) ≠ 0 ∧ (1 - lam) ≠ 0 ∧ (1 - lam ^ 2) ≠ 0 ∧
      (1 + lam) ≠ 0 ∧ (1 + lam ^ 2) ≠ 0 ∧ (lam - lam ^ 2) ≠ 0 := by
  have hp : Nat.Prime r := Fact.out
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h
    have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).1 (by simpa using h)
    have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h3ne : (3 : ZMod r) ≠ 0 := by
    intro h
    have hdvd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).1 (by simpa using h)
    have hle : r ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h1ne : (1 : ZMod r) ≠ 0 := one_ne_zero
  have hnorm3 : (1 - lam) * (1 - lam ^ 2) = 3 := g6_order3_diff_norm_three hlam
  have hnorm1 : (1 + lam) * (1 + lam ^ 2) = 1 := g6_adjacent_diff_unit hlam
  have h1mlam : (1 - lam) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hnorm3
    exact h3ne hnorm3.symm
  have h1mlam2 : (1 - lam ^ 2) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hnorm3
    exact h3ne hnorm3.symm
  have h1plam : (1 + lam) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hnorm1
    exact h1ne hnorm1.symm
  have h1plam2 : (1 + lam ^ 2) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hnorm1
    exact h1ne hnorm1.symm
  have hlamne : lam ≠ 0 := by
    intro h
    have hc : lam ^ 3 = 1 := lam_cube_eq_one hlam
    rw [h] at hc
    exact h1ne (by simpa using hc.symm)
  have hll2 : (lam - lam ^ 2) ≠ 0 := by
    have hfac : lam - lam ^ 2 = lam * (1 - lam) := by ring
    rw [hfac]
    exact mul_ne_zero hlamne h1mlam
  exact ⟨h2ne, h1mlam, h1mlam2, h1plam, h1plam2, hll2⟩

/-- One step of a `G_6`-folded doubling escape step `x ↦ μ * (2 * x)`. -/
def dblStep {R : Type*} [CommRing R] (μ x : R) : R :=
  μ * (2 * x)

/-- Doubling-step escape theorem over `ZMod r` for any prime `r > 7`:
a pure `G_6`-folded doubling step `x ↦ μ * (2 * x)` admits NO non-trivial short cycles
of orders `2`, `3`, or `6` (matching the three non-trivial orders in `G_6`), because
`2^2 - 1 = 3`, `2^3 - 1 = 7`, and `2^6 - 1 = 63 = 3^2 * 7` are all invertible mod `r`. -/
theorem doubling_escape_no_2_3_6_cycles
    {r : ℕ} [Fact (Nat.Prime r)] (hr7 : 7 < r) (μ x : ZMod r) :
    (μ ^ 2 = 1 → dblStep μ (dblStep μ x) = x → x = 0) ∧
    (μ ^ 3 = 1 → dblStep μ (dblStep μ (dblStep μ x)) = x → x = 0) ∧
    (μ ^ 6 = 1 →
      dblStep μ (dblStep μ (dblStep μ (dblStep μ (dblStep μ (dblStep μ x))))) = x → x = 0) := by
  have hp : Nat.Prime r := Fact.out
  have h3ne : (3 : ZMod r) ≠ 0 := by
    intro h
    have hdvd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).1 (by simpa using h)
    have hle : r ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h7ne : (7 : ZMod r) ≠ 0 := by
    intro h
    have hdvd : r ∣ 7 := (ZMod.natCast_eq_zero_iff 7 r).1 (by simpa using h)
    have hle : r ≤ 7 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h63ne : (63 : ZMod r) ≠ 0 := by
    have h63 : (63 : ZMod r) = 3 * 3 * 7 := by norm_num
    rw [h63]
    exact mul_ne_zero (mul_ne_zero h3ne h3ne) h7ne
  refine ⟨?_, ?_, ?_⟩
  · intro hμ hcyc
    have hmul : (3 : ZMod r) * x = 0 := by
      unfold dblStep at hcyc
      have h1 : 4 * μ ^ 2 * x = x := by
        linear_combination hcyc
      rw [hμ] at h1
      linear_combination h1
    exact (mul_eq_zero.mp hmul).resolve_left h3ne
  · intro hμ hcyc
    have hmul : (7 : ZMod r) * x = 0 := by
      unfold dblStep at hcyc
      have h1 : 8 * μ ^ 3 * x = x := by
        linear_combination hcyc
      rw [hμ] at h1
      linear_combination h1
    exact (mul_eq_zero.mp hmul).resolve_left h7ne
  · intro hμ hcyc
    have hmul : (63 : ZMod r) * x = 0 := by
      unfold dblStep at hcyc
      have h1 : 64 * μ ^ 6 * x = x := by
        linear_combination hcyc
      rw [hμ] at h1
      linear_combination h1
    exact (mul_eq_zero.mp hmul).resolve_left h63ne

end PrimeOrderZModBarriers

end ECDLP.T0104G6FruitlessCycles

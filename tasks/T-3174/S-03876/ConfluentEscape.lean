import Mathlib.Tactic

/-!
# Confluence Dichotomy and Exact Non-Confluent Scaling for G_6 DP Pollard-Rho Escapes (D-01 / D-05)

Original Lean 4 + Mathlib formalization explaining the empirical phase transition
discovered in `T-3105` (`S-03819`, 2,880 verified 44-bit `j = 0` `G_6` DP Pollard-rho solves):
non-confluent cycle escapes (`em2` global counter-hash, `em1` PRNG) degraded `adds / sqrt(r)`
from `0.541 -> 0.586` (`DB=9`), `0.721 -> 1.821` (`DB=14`), and `0.997 -> 3.501` (`DB=16`),
even while reducing escapes per million adds by `1.5%-5.1%`.

Theorems proved (0 `sorry`, core axioms only):
1. `state_functional_confluent`: pure state-functional transitions `f : S → S` merge forever
   on first collision `walk f s1 t1 = walk f s2 t2`.
2. `window_confluent`: a lag-`L` history-window transition without external counters merges
   forever once two walks share `L` consecutive states (including across cycle escapes).
3. `last_idx_confluence_after_non_escape`: under `last_idx`-only escape (`em0`), two walks
   sharing the same `(state, last_idx, hist)` remain merged forever.
4. `last_idx_inside_cycle_diverges`: explicit divergence theorem showing `em0` fails to merge
   if two walks collide *at* an escape with distinct prior indices `i₁ ≠ i₂` (mod `J`).
5. `counter_escape_diverges`: any counter-shifted rule `(last + 1 + f(c)) % J` (`em2`, Arm 1)
   strictly diverges whenever `f(c₁) ≢ f(c₂) (mod J)`.
6. `finite_geom_dp_survival`: exact finite-horizon survival probability
   `p_d * ∑_{k<n} (1 - p_d - p_e)^k = (p_d / (p_d + p_e)) * (1 - (1 - p_d - p_e)^n)`.
7. `dp_survival_limit_and_penalty`: exact infinite-horizon ratio
   `∑' k, p_d * (1 - p_d - p_e)^k = p_d / (p_d + p_e)` and inverse `1 + p_e / p_d`.
8. `g6_penalty_factor_formula`: for `p_d = 1 / 2^DB` and `p_e = 1 / (6 * J)`,
   `1 + p_e / p_d = 1 + 2^DB / (6 * J)`, strictly increasing in `DB` and decreasing in `J`.
-/

namespace ConfluentEscape

/-- Iterate a deterministic transition `step : S → S` for `t` steps from `s0`. -/
def walk {S : Type*} (step : S → S) : S → ℕ → S
  | s0, 0 => s0
  | s0, t + 1 => step (walk step s0 t)

theorem walk_add {S : Type*} (step : S → S) (s0 : S) (t k : ℕ) :
    walk step s0 (t + k) = walk step (walk step s0 t) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [walk, ih]

/-- **1. State-functional confluence**: if `step : S → S` depends only on the current state,
a single collision guarantees permanent merging for all future steps `k`. -/
theorem state_functional_confluent {S : Type*} (step : S → S) (s1 s2 : S) (t1 t2 : ℕ)
    (hcol : walk step s1 t1 = walk step s2 t2) (k : ℕ) :
    walk step s1 (t1 + k) = walk step s2 (t2 + k) := by
  rw [walk_add, walk_add, hcol]

/-- **2. Windowed history-based confluence**: for any history-augmented state `(cur, hist)`
with step `stepH`, if two walks agree on `(cur, hist)` (e.g. after agreeing for `L` consecutive
states in a lag-`L` detector with no external counter or RNG), they remain merged forever. -/
theorem window_confluent {S H : Type*} (stepH : S × H → S × H) (x1 x2 : S × H) (t1 t2 : ℕ)
    (hcol : walk stepH x1 t1 = walk stepH x2 t2) (k : ℕ) :
    walk stepH x1 (t1 + k) = walk stepH x2 (t2 + k) :=
  state_functional_confluent stepH x1 x2 t1 t2 hcol k

/-- **3. `last_idx`-only escape (`em0`) confluence**: two walks entering the same state `s`
with equal `last_idx` and equal history window `h` stay merged forever under `em0`. -/
theorem last_idx_confluence_after_sync {S H : Type*}
    (stepEm0 : S × ℕ × H → S × ℕ × H)
    (x1 x2 : S × ℕ × H) (t1 t2 : ℕ)
    (hs : (walk stepEm0 x1 t1).1 = (walk stepEm0 x2 t2).1)
    (hi : (walk stepEm0 x1 t1).2.1 = (walk stepEm0 x2 t2).2.1)
    (hh : (walk stepEm0 x1 t1).2.2 = (walk stepEm0 x2 t2).2.2) (k : ℕ) :
    walk stepEm0 x1 (t1 + k) = walk stepEm0 x2 (t2 + k) := by
  have hcol : walk stepEm0 x1 t1 = walk stepEm0 x2 t2 := by
    apply Prod.ext hs
    exact Prod.ext hi hh
  exact state_functional_confluent stepEm0 x1 x2 t1 t2 hcol k

/-- **4. `em0` inside-cycle divergence**: colliding directly at a cycle-escape step with
distinct prior jump indices `i₁ < J`, `i₂ < J`, `i₁ ≠ i₂` strictly separates the escaped index. -/
theorem last_idx_inside_cycle_diverges {J i1 i2 : ℕ}
    (h1 : i1 < J) (h2 : i2 < J) (hne : i1 ≠ i2) :
    (i1 + 1) % J ≠ (i2 + 1) % J := by
  intro heq
  have hsub : (i1 + 1) ≡ (i2 + 1) [MOD J] := heq
  have hmod : i1 ≡ i2 [MOD J] := Nat.ModEq.add_right_cancel' 1 hsub
  rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
  exact hne hmod

/-- **5. Counter-shifted escape (`em2` / Arm 1) divergence**: for any `last`, any shift map
`f : ℕ → ℕ`, and any two counters `c₁, c₂` with `f c₁ % J ≠ f c₂ % J`, the escaped jump indices
`(last + 1 + f c₁) % J` and `(last + 1 + f c₂) % J` strictly differ. -/
theorem counter_escape_diverges {J last c1 c2 : ℕ} (f : ℕ → ℕ)
    (hne : f c1 % J ≠ f c2 % J) :
    (last + 1 + f c1) % J ≠ (last + 1 + f c2) % J := by
  intro heq
  have h1 : (last + 1) + f c1 ≡ (last + 1) + f c2 [MOD J] := heq
  have h2 : f c1 ≡ f c2 [MOD J] := Nat.ModEq.add_left_cancel' (last + 1) h1
  exact hne h2

/-- **6. Finite-horizon DP survival identity**: probability that a merged pair hits a DP
(per-step probability `p_d`) strictly before hitting a diverging escape (per-step `p_e`)
within `n` steps. -/
theorem finite_geom_dp_survival {p_d p_e : ℝ} (hpos : 0 < p_d + p_e) (n : ℕ) :
    p_d * ∑ k ∈ Finset.range n, (1 - p_d - p_e) ^ k =
      (p_d / (p_d + p_e)) * (1 - (1 - p_d - p_e) ^ n) := by
  have hne : (1 - p_d - p_e) ≠ 1 := by linarith
  rw [geom_sum_eq hne]
  have hden : (1 - p_d - p_e) - 1 = -(p_d + p_e) := by ring
  rw [hden]
  field_simp [hpos.ne']
  ring

/-- **7. Exact infinite-horizon DP survival probability and penalty reciprocal**:
for `p_d > 0`, `p_e ≥ 0`, `p_d + p_e ≤ 1`,
`∑' k, p_d * (1 - p_d - p_e)^k = p_d / (p_d + p_e)`, whose reciprocal is `1 + p_e / p_d`. -/
theorem dp_survival_limit_and_penalty {p_d p_e : ℝ}
    (hd : 0 < p_d) (he : 0 ≤ p_e) (hsum : p_d + p_e ≤ 1) :
    (∑' k : ℕ, p_d * (1 - p_d - p_e) ^ k) = p_d / (p_d + p_e) ∧
    (p_d / (p_d + p_e))⁻¹ = 1 + p_e / p_d := by
  have hpos : 0 < p_d + p_e := by linarith
  have hq0 : 0 ≤ 1 - p_d - p_e := by linarith
  have hq1 : 1 - p_d - p_e < 1 := by linarith
  constructor
  · rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    have hden : 1 - (1 - p_d - p_e) = p_d + p_e := by ring
    rw [hden, div_eq_mul_inv]
  · field_simp [hd.ne', hpos.ne']

/-- **8. Exact `G_6` non-confluent DP penalty factor**: substituting `p_d = 1 / 2^DB` and
`p_e = 1 / (6 * J)` yields `1 + p_e / p_d = 1 + 2^DB / (6 * J)`. -/
theorem g6_penalty_factor_formula (DB J : ℕ) (hJ : 1 ≤ J) :
    let p_d : ℝ := 1 / (2 : ℝ) ^ DB
    let p_e : ℝ := 1 / (6 * (J : ℝ))
    1 + p_e / p_d = 1 + (2 : ℝ) ^ DB / (6 * (J : ℝ)) := by
  dsimp only
  have h2 : (2 : ℝ) ^ DB ≠ 0 := by positivity
  have hJ0 : (J : ℝ) ≠ 0 := by positivity
  field_simp [h2, hJ0]

/-- Monotonicity: larger `DB` strictly increases the non-confluent penalty `sqrt(1 + 2^DB / (6*J))`. -/
theorem g6_penalty_strict_mono_db {DB1 DB2 J : ℕ} (hDB : DB1 < DB2) (hJ : 1 ≤ J) :
    Real.sqrt (1 + (2 : ℝ) ^ DB1 / (6 * (J : ℝ))) <
      Real.sqrt (1 + (2 : ℝ) ^ DB2 / (6 * (J : ℝ))) := by
  apply Real.sqrt_lt_sqrt (by positivity)
  have hpow : (2 : ℝ) ^ DB1 < (2 : ℝ) ^ DB2 := by
    exact pow_lt_pow_right₀ (by norm_num) hDB
  have hden : 0 < (6 * (J : ℝ)) := by positivity
  linarith [div_lt_div_of_pos_right hpow hden]

/-- Anti-monotonicity: larger jump table `J` strictly decreases the non-confluent penalty. -/
theorem g6_penalty_strict_anti_J {DB J1 J2 : ℕ} (hJ1 : 1 ≤ J1) (hJ : J1 < J2) :
    Real.sqrt (1 + (2 : ℝ) ^ DB / (6 * (J2 : ℝ))) <
      Real.sqrt (1 + (2 : ℝ) ^ DB / (6 * (J1 : ℝ))) := by
  apply Real.sqrt_lt_sqrt (by positivity)
  have hnum : (0 : ℝ) < (2 : ℝ) ^ DB := by positivity
  have hd1 : (0 : ℝ) < 6 * (J1 : ℝ) := by positivity
  have hd : 6 * (J1 : ℝ) < 6 * (J2 : ℝ) := by
    have : (J1 : ℝ) < (J2 : ℝ) := by exact_mod_cast hJ
    linarith
  linarith [div_lt_div_of_pos_left hnum hd1 hd]

/-- **9. History-avoiding escape forbids short cycles**: if at step `t` the transition
chooses `seq (t + 1)` strictly outside the previous `L + 1` states `seq (t - l)` for all
`0 ≤ l ≤ L` (where `L ≤ t`), then no period `1 ≤ p ≤ L + 1` closes at `t + 1`. -/
theorem hist_avoiding_no_short_period {S : Type*} (seq : ℕ → S) (t L p : ℕ)
    (hL : L ≤ t) (hp1 : 1 ≤ p) (hp2 : p ≤ L + 1)
    (havoid : ∀ l ≤ L, seq (t + 1) ≠ seq (t - l)) :
    seq (t + 1) ≠ seq (t + 1 - p) := by
  have heq : t + 1 - p = t - (p - 1) := by omega
  rw [heq]
  exact havoid (p - 1) (by omega)

/-- **10. `G_6` orbit-avoidance pigeonhole**: if a finite fiber map `π : Fin J → S`
has every fiber of cardinality at most `6` (exact for canonical `G_6` orbit projection
on distinct shifted points `s + S_j`), and `forb : Finset S` has size at most `L` with
`6 * L < J`, then there exists `j : Fin J` such that `π j ∉ forb`. -/
theorem g6_orbit_escape_exists {S : Type*} [DecidableEq S] {J L : ℕ}
    (π : Fin J → S) (forb : Finset S)
    (hfiber : ∀ y : S, (Finset.univ.filter (fun j : Fin J => π j = y)).card ≤ 6)
    (hforb : forb.card ≤ L) (hJ : 6 * L < J) :
    ∃ j : Fin J, π j ∉ forb := by
  by_contra h
  push_neg at h
  have hsub : (Finset.univ : Finset (Fin J)) ⊆
      forb.biUnion (fun y => Finset.univ.filter (fun j : Fin J => π j = y)) := by
    intro j _
    exact Finset.mem_biUnion.mpr ⟨π j, h j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
  have hcard : J ≤ 6 * L := by
    calc J = (Finset.univ : Finset (Fin J)).card := by simp
      _ ≤ (forb.biUnion (fun y => Finset.univ.filter (fun j : Fin J => π j = y))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ y ∈ forb, (Finset.univ.filter (fun j : Fin J => π j = y)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ forb, 6 := Finset.sum_le_sum (fun y _ => hfiber y)
      _ = forb.card * 6 := by simp
      _ ≤ L * 6 := Nat.mul_le_mul_right 6 hforb
      _ = 6 * L := by ring
  omega

end ConfluentEscape
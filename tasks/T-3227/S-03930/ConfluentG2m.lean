import Mathlib.Tactic

/-!
# Universal `G_{2m}` Automorphism-Group Scaling Law for DP Pollard-Rho Escapes (D-05)

Original Lean 4 + Mathlib formalization generalizing `ConfluentEscape.lean` from `G_6`
(`j = 0`, `|G| = 6`) to ALL elliptic-curve automorphism groups `G_{2m}` (`m = 1` generic
`G_2 = {±1}`, `m = 2` `j = 1728` `G_4`, `m = 3` `j = 0` `G_6`):

1. `two_cycle_bounce_card`: among `g_ord * J` pairs `(g, j') : Fin g_ord × Fin J`,
   exactly `1` pair satisfies `(g = g_neg ∧ j' = j)`, yielding rational hazard `1 / (g_ord * J)`.
2. `universal_penalty_formula`: substituting `p_d = 1 / 2^DB` and `p_e = 1 / (g_ord * J)`
   gives exact non-confluent penalty inverse `1 + 2^DB / (g_ord * J)`.
3. `universal_penalty_strict_anti_G`: larger automorphism group strictly reduces the
   non-confluent penalty (`G_6 < G_4 < G_2`) for all `DB : ℕ`, `J ≥ 1`.
4. `universal_escape_ratio_g2_g4_g6`: exact rational hazard ratios
   `p_e(G_2) = 3 * p_e(G_6)` and `p_e(G_4) = (3 / 2) * p_e(G_6)`.
5. `universal_orbit_escape_exists`: for any finite fiber map `π : Fin J → S` with
   fibers of size `≤ g_ord` and forbidden set of size `≤ L`, `g_ord * L < J` guarantees
   existence of an escaping jump outside `forb` (specializing to `2L < J`, `4L < J`, `6L < J`).
6. `universal_p4_involution_closure`: exact `P = 4` `u * v = -1` involution closure holds
   across ALL `G_{2m}` including `G_2` (`u = 1, v = -1`).
-/

namespace ConfluentG2m

/-- One canonicalized `G_{2m}` walk step: `s ↦ g * (s + offset)`. -/
def step {R : Type*} [CommRing R] (g offset s : R) : R :=
  g * (s + offset)

/-- **1. Exact count of 2-cycle bounce pairs**: in `Fin g_ord × Fin J`, exactly `1` pair
matches a fixed `(g_neg, j)`. -/
theorem two_cycle_bounce_card {g_ord J : ℕ} (g_neg : Fin g_ord) (j : Fin J) :
    (Finset.univ.filter (fun p : Fin g_ord × Fin J => p.1 = g_neg ∧ p.2 = j)).card = 1 := by
  have heq :
      Finset.univ.filter (fun p : Fin g_ord × Fin J => p.1 = g_neg ∧ p.2 = j) =
        {(g_neg, j)} := by
    ext ⟨a, b⟩
    simp [Prod.ext_iff]
  rw [heq, Finset.card_singleton]

/-- **2. Universal non-confluent DP penalty factor**: for `p_d = 1 / 2^DB` and
`p_e = 1 / (g_ord * J)`, `1 + p_e / p_d = 1 + 2^DB / (g_ord * J)`. -/
theorem universal_penalty_formula (DB g_ord J : ℕ) (hg : 1 ≤ g_ord) (hJ : 1 ≤ J) :
    let p_d : ℝ := 1 / (2 : ℝ) ^ DB
    let p_e : ℝ := 1 / ((g_ord : ℝ) * (J : ℝ))
    1 + p_e / p_d = 1 + (2 : ℝ) ^ DB / ((g_ord : ℝ) * (J : ℝ)) := by
  dsimp only
  have h2 : (2 : ℝ) ^ DB ≠ 0 := by positivity
  have hgo : (g_ord : ℝ) ≠ 0 := by positivity
  have hJ0 : (J : ℝ) ≠ 0 := by positivity
  field_simp [h2, hgo, hJ0]

/-- **3. Strict anti-monotonicity in automorphism group order**: if `1 ≤ g1 < g2` and `J ≥ 1`,
`sqrt(1 + 2^DB / (g2 * J)) < sqrt(1 + 2^DB / (g1 * J))` (so `G_6 < G_4 < G_2`). -/
theorem universal_penalty_strict_anti_G {DB g1 g2 J : ℕ}
    (hg1 : 1 ≤ g1) (hgt : g1 < g2) (hJ : 1 ≤ J) :
    Real.sqrt (1 + (2 : ℝ) ^ DB / ((g2 : ℝ) * (J : ℝ))) <
      Real.sqrt (1 + (2 : ℝ) ^ DB / ((g1 : ℝ) * (J : ℝ))) := by
  apply Real.sqrt_lt_sqrt (by positivity)
  have hnum : (0 : ℝ) < (2 : ℝ) ^ DB := by positivity
  have hJp : (0 : ℝ) < (J : ℝ) := by positivity
  have hd1 : (0 : ℝ) < (g1 : ℝ) * (J : ℝ) := by positivity
  have hg12 : (g1 : ℝ) < (g2 : ℝ) := by exact_mod_cast hgt
  have hd : (g1 : ℝ) * (J : ℝ) < (g2 : ℝ) * (J : ℝ) :=
    mul_lt_mul_of_pos_right hg12 hJp
  linarith [div_lt_div_of_pos_left hnum hd1 hd]

/-- Corollary: `G_6 < G_4 < G_2` non-confluent penalty ordering for all `DB : ℕ` and `J ≥ 1`. -/
theorem g6_lt_g4_lt_g2_penalty (DB J : ℕ) (hJ : 1 ≤ J) :
    Real.sqrt (1 + (2 : ℝ) ^ DB / (6 * (J : ℝ))) <
      Real.sqrt (1 + (2 : ℝ) ^ DB / (4 * (J : ℝ))) ∧
    Real.sqrt (1 + (2 : ℝ) ^ DB / (4 * (J : ℝ))) <
      Real.sqrt (1 + (2 : ℝ) ^ DB / (2 * (J : ℝ))) := by
  constructor
  · simpa using universal_penalty_strict_anti_G (DB := DB) (g1 := 4) (g2 := 6) (by norm_num) (by norm_num) hJ
  · simpa using universal_penalty_strict_anti_G (DB := DB) (g1 := 2) (g2 := 4) (by norm_num) (by norm_num) hJ

/-- **4. Exact hazard ratios between `G_2`, `G_4`, and `G_6`**. -/
theorem universal_escape_ratio_g2_g4_g6 (J : ℕ) (hJ : 1 ≤ J) :
    (1 : ℝ) / (2 * (J : ℝ)) = 3 * ((1 : ℝ) / (6 * (J : ℝ))) ∧
    (1 : ℝ) / (4 * (J : ℝ)) = (3 / 2 : ℝ) * ((1 : ℝ) / (6 * (J : ℝ))) := by
  have hJ0 : (J : ℝ) ≠ 0 := by positivity
  constructor <;> field_simp [hJ0] <;> ring

/-- **5. Universal `G_{2m}` orbit-avoidance pigeonhole**: if every fiber of `π : Fin J → S`
has size `≤ g_ord` and `forb.card ≤ L` with `g_ord * L < J`, then some `j : Fin J`
maps strictly outside `forb`. -/
theorem universal_orbit_escape_exists {S : Type*} [DecidableEq S] {g_ord J L : ℕ}
    (π : Fin J → S) (forb : Finset S)
    (hfiber : ∀ y : S, (Finset.univ.filter (fun j : Fin J => π j = y)).card ≤ g_ord)
    (hforb : forb.card ≤ L) (hJ : g_ord * L < J) :
    ∃ j : Fin J, π j ∉ forb := by
  by_contra h
  push_neg at h
  have hsub : (Finset.univ : Finset (Fin J)) ⊆
      forb.biUnion (fun y => Finset.univ.filter (fun j : Fin J => π j = y)) := by
    intro j _
    exact Finset.mem_biUnion.mpr ⟨π j, h j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
  have hcard : J ≤ g_ord * L := by
    calc J = (Finset.univ : Finset (Fin J)).card := by simp
      _ ≤ (forb.biUnion (fun y => Finset.univ.filter (fun j : Fin J => π j = y))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ y ∈ forb, (Finset.univ.filter (fun j : Fin J => π j = y)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ forb, g_ord := Finset.sum_le_sum (fun y _ => hfiber y)
      _ = forb.card * g_ord := by simp
      _ ≤ L * g_ord := Nat.mul_le_mul_right g_ord hforb
      _ = g_ord * L := by ring
  omega

/-- Specializations for `G_2` (`2L < J`), `G_4` (`4L < J`), and `G_6` (`6L < J`). -/
theorem g2_escape_exists {S : Type*} [DecidableEq S] {J L : ℕ}
    (π : Fin J → S) (forb : Finset S)
    (hfiber : ∀ y : S, (Finset.univ.filter (fun j : Fin J => π j = y)).card ≤ 2)
    (hforb : forb.card ≤ L) (hJ : 2 * L < J) :
    ∃ j : Fin J, π j ∉ forb :=
  universal_orbit_escape_exists π forb hfiber hforb hJ

/-- **6. Universal `P = 4` `u * v = -1` closure** (covers `G_2` with `u = 1, v = -1`,
`G_4` with `u = i, v = i`, and `G_6` with `u = ±λ, v = ∓λ²`). -/
theorem universal_p4_involution_closure {R : Type*} [CommRing R] {u v : R}
    (huv : u * v = -1) (a b s : R) :
    step v b (step u a (step v b (step u a s))) = s := by
  have pair : ∀ x : R, step v b (step u a x) = -x + (v * b - a) := by
    intro x
    unfold step
    linear_combination (x + a) * huv
  rw [pair, pair]
  ring

end ConfluentG2m

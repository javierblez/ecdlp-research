import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace ECDLP.R959

section GLVUnitsAndOrbits

variable {r : ℕ}

/-- The ordered list of the six GLV automorphism scalars `{1, -1, lam, -lam, lam^2, -lam^2}` in `ZMod r`. -/
def g6List (lam : ZMod r) : List (ZMod r) :=
  [1, -1, lam, -lam, lam ^ 2, -(lam ^ 2)]

/-- The finite set of the six GLV automorphism scalars in `ZMod r`. -/
def g6Finset (lam : ZMod r) : Finset (ZMod r) :=
  {1, -1, lam, -lam, lam ^ 2, -(lam ^ 2)}

/-- The multiplicative orbit `{u * x | u ∈ G_6}` of a scalar `x : ZMod r`. -/
def g6Orbit (lam x : ZMod r) : Finset (ZMod r) :=
  (g6Finset lam).image (fun u => u * x)

/-- For prime `r > 3`, `1 ≠ 0` in `ZMod r`. -/
theorem one_ne_zero_zmod (hr : Nat.Prime r) (_hr3 : 3 < r) : (1 : ZMod r) ≠ 0 := by
  have : Fact (Nat.Prime r) := ⟨hr⟩
  exact one_ne_zero

/-- For prime `r > 3`, `2 ≠ 0` in `ZMod r`. -/
theorem two_ne_zero_zmod (_hr : Nat.Prime r) (hr3 : 3 < r) : (2 : ZMod r) ≠ 0 := by
  intro h
  have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
  have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- For prime `r > 3`, `3 ≠ 0` in `ZMod r`. -/
theorem three_ne_zero_zmod (_hr : Nat.Prime r) (hr3 : 3 < r) : (3 : ZMod r) ≠ 0 := by
  intro h
  have hdvd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using h)
  have hle : r ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Basic cyclotomic cube identity `lam^3 = 1` from `lam^2 + lam + 1 = 0`. -/
theorem lam_cube_eq_one {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    lam ^ 3 = 1 := by
  linear_combination (lam - 1) * hlam

/-- `1 + lam + lam^2 = 0` (commuted sum form). -/
theorem one_add_lam_add_lam_sq {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    1 + lam + lam ^ 2 = 0 := by
  linear_combination hlam

/-- `lam` is a unit in `ZMod r` with inverse `lam^2`. -/
theorem isUnit_lam {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    IsUnit lam := by
  refine isUnit_iff_exists_inv.mpr ⟨lam ^ 2, ?_⟩
  linear_combination (lam - 1) * hlam

/-- `lam ≠ 1` follows automatically from `lam^2 + lam + 1 = 0` and prime `r > 3`. -/
theorem lam_ne_one (hr : Nat.Prime r) (hr3 : 3 < r) {lam : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) : lam ≠ 1 := by
  intro h
  apply three_ne_zero_zmod hr hr3
  rw [h] at hlam
  linear_combination hlam

/-- `lam^2 ≠ 1` in `ZMod r` for prime `r > 3`. -/
theorem lam_sq_ne_one (hr : Nat.Prime r) (hr3 : 3 < r) {lam : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) : lam ^ 2 ≠ 1 := by
  intro h
  apply lam_ne_one hr hr3 hlam
  have h3 := lam_cube_eq_one hlam
  linear_combination h3 - lam * h

/-- `lam^2 ≠ lam` in `ZMod r` for prime `r > 3`. -/
theorem lam_sq_ne_lam (hr : Nat.Prime r) (hr3 : 3 < r) {lam : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) : lam ^ 2 ≠ lam := by
  intro h
  apply lam_ne_one hr hr3 hlam
  have h3 := lam_cube_eq_one hlam
  linear_combination lam ^ 2 * h - (lam - 1) * h3

/-- `lam` has exact multiplicative order `3` in `ZMod r`. -/
theorem orderOf_lam (hr : Nat.Prime r) (hr3 : 3 < r) {lam : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) : orderOf lam = 3 := by
  have h3 : lam ^ 3 = 1 := lam_cube_eq_one hlam
  have hdvd : orderOf lam ∣ 3 := orderOf_dvd_of_pow_eq_one h3
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3eq
  · exfalso
    have hlam1 : lam = 1 := orderOf_eq_one_iff.mp h1
    exact lam_ne_one hr hr3 hlam hlam1
  · exact h3eq

/-- Auxiliary non-equality: `lam ≠ -1` in `ZMod r` for prime `r > 3`. -/
theorem lam_ne_neg_one (hr : Nat.Prime r) (hr3 : 3 < r) {lam : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) : lam ≠ -1 := by
  intro h
  apply one_ne_zero_zmod hr hr3
  rw [h] at hlam
  linear_combination hlam

/-- Auxiliary non-equality: `lam^2 ≠ -1` in `ZMod r` for prime `r > 3`. -/
theorem lam_sq_ne_neg_one (hr : Nat.Prime r) (hr3 : 3 < r) {lam : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) : lam ^ 2 ≠ -1 := by
  intro h
  apply lam_ne_neg_one hr hr3 hlam
  have h3 := lam_cube_eq_one hlam
  linear_combination -h3 + lam * h

/-- All 15 pairwise distinctness relations among `{1, -1, lam, -lam, lam^2, -lam^2}` in `ZMod r`. -/
theorem g6_pairwise_distinct (hr : Nat.Prime r) (hr3 : 3 < r) {lam : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) :
    (1 : ZMod r) ≠ -1 ∧
    (1 : ZMod r) ≠ lam ∧
    (1 : ZMod r) ≠ -lam ∧
    (1 : ZMod r) ≠ lam ^ 2 ∧
    (1 : ZMod r) ≠ -(lam ^ 2) ∧
    (-1 : ZMod r) ≠ lam ∧
    (-1 : ZMod r) ≠ -lam ∧
    (-1 : ZMod r) ≠ lam ^ 2 ∧
    (-1 : ZMod r) ≠ -(lam ^ 2) ∧
    lam ≠ -lam ∧
    lam ≠ lam ^ 2 ∧
    lam ≠ -(lam ^ 2) ∧
    -lam ≠ lam ^ 2 ∧
    -lam ≠ -(lam ^ 2) ∧
    lam ^ 2 ≠ -(lam ^ 2) := by
  have h2 : (2 : ZMod r) ≠ 0 := two_ne_zero_zmod hr hr3
  have h3 : lam ^ 3 = 1 := lam_cube_eq_one hlam
  have hl1 : lam ≠ 1 := lam_ne_one hr hr3 hlam
  have hl21 : lam ^ 2 ≠ 1 := lam_sq_ne_one hr hr3 hlam
  have hl2l : lam ^ 2 ≠ lam := lam_sq_ne_lam hr hr3 hlam
  have hlm1 : lam ≠ -1 := lam_ne_neg_one hr hr3 hlam
  have hl2m1 : lam ^ 2 ≠ -1 := lam_sq_ne_neg_one hr hr3 hlam
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; apply h2; linear_combination h
  · exact hl1.symm
  · intro h; apply hlm1; linear_combination h
  · exact hl21.symm
  · intro h; apply hl2m1; linear_combination h
  · exact hlm1.symm
  · intro h; apply hl1; linear_combination h
  · exact hl2m1.symm
  · intro h; apply hl21; linear_combination h
  · intro h; apply h2; linear_combination lam ^ 2 * h - 2 * h3
  · exact hl2l.symm
  · intro h; apply hlm1; linear_combination lam ^ 2 * h - (lam + 1) * h3
  · intro h; apply hlm1; linear_combination -lam ^ 2 * h - (lam + 1) * h3
  · intro h; apply hl2l; linear_combination h
  · intro h; apply h2; linear_combination lam * h - 2 * h3

/-- The ordered list `[1, -1, lam, -lam, lam^2, -lam^2]` has no duplicates. -/
theorem g6List_nodup (hr : Nat.Prime r) (hr3 : 3 < r) {lam : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) : (g6List lam).Nodup := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    g6_pairwise_distinct hr hr3 hlam
  simp [g6List, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- The six-element GLV scalar set has cardinality exactly `6`. -/
theorem g6Finset_card (hr : Nat.Prime r) (hr3 : 3 < r) {lam : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) : (g6Finset lam).card = 6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    g6_pairwise_distinct hr hr3 hlam
  simp [g6Finset, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- Every element of `g6Finset lam` is a unit satisfying `u^6 = 1`. -/
theorem g6_mem_isUnit_and_pow_six {lam u : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) (hu : u ∈ g6Finset lam) :
    IsUnit u ∧ u ^ 6 = 1 := by
  have h3 : lam ^ 3 = 1 := lam_cube_eq_one hlam
  simp only [g6Finset, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with hu | hu | hu | hu | hu | hu <;> rw [hu]
  · exact ⟨isUnit_one, by ring⟩
  · exact ⟨isUnit_one.neg, by ring⟩
  · exact ⟨isUnit_lam hlam, by linear_combination (lam ^ 3 + 1) * h3⟩
  · exact ⟨(isUnit_lam hlam).neg, by linear_combination (lam ^ 3 + 1) * h3⟩
  · exact ⟨(isUnit_lam hlam).pow 2, by
      linear_combination (lam ^ 9 + lam ^ 6 + lam ^ 3 + 1) * h3⟩
  · exact ⟨((isUnit_lam hlam).pow 2).neg, by
      linear_combination (lam ^ 9 + lam ^ 6 + lam ^ 3 + 1) * h3⟩

/-- `g6Finset lam` is closed under multiplication. -/
theorem g6Finset_mul_mem {lam u v : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0)
    (hu : u ∈ g6Finset lam) (hv : v ∈ g6Finset lam) :
    u * v ∈ g6Finset lam := by
  have h3 : lam ^ 3 = 1 := lam_cube_eq_one hlam
  have h12 : lam * lam ^ 2 = 1 := by linear_combination h3
  have h21 : lam ^ 2 * lam = 1 := by linear_combination h3
  have h22 : lam ^ 2 * lam ^ 2 = lam := by linear_combination lam * h3
  have h22' : (lam ^ 2) ^ 2 = lam := by linear_combination lam * h3
  simp only [g6Finset, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
  rcases hu with hu | hu | hu | hu | hu | hu <;>
  rcases hv with hv | hv | hv | hv | hv | hv <;>
  rw [hu, hv] <;>
  simp [neg_mul, mul_neg, neg_neg, h12, h21, h22, h22', ← sq]

/-- `g6Finset lam` is closed under negation. -/
theorem g6Finset_neg_mem {lam u : ZMod r} (hu : u ∈ g6Finset lam) :
    -u ∈ g6Finset lam := by
  simp only [g6Finset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
  rcases hu with hu | hu | hu | hu | hu | hu <;> rw [hu] <;> simp

/-- `-lam` is a primitive 6th root of unity in `ZMod r`, generating `G_6` with `orderOf (-lam) = 6`. -/
theorem orderOf_neg_lam (hr : Nat.Prime r) (hr3 : 3 < r) {lam : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) : orderOf (-lam) = 6 := by
  have h3 : lam ^ 3 = 1 := lam_cube_eq_one hlam
  have h6 : (-lam) ^ 6 = 1 := by linear_combination (lam ^ 3 + 1) * h3
  have hdvd : orderOf (-lam) ∣ 6 := orderOf_dvd_of_pow_eq_one h6
  have hpos : 0 < orderOf (-lam) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, h6⟩)
  have hle : orderOf (-lam) ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  obtain ⟨h1, _, h3', h4', _, _, _, _, _, _, _, _, _, _, _⟩ := g6_pairwise_distinct hr hr3 hlam
  have hne1 : (-lam) ^ 1 ≠ 1 := by
    rw [pow_one]
    exact h3'.symm
  have hne2 : (-lam) ^ 2 ≠ 1 := by
    have heq : (-lam) ^ 2 = lam ^ 2 := by ring
    rw [heq]
    exact h4'.symm
  have hne3 : (-lam) ^ 3 ≠ 1 := by
    have heq : (-lam) ^ 3 = -1 := by linear_combination -h3
    rw [heq]
    exact h1.symm
  interval_cases h : orderOf (-lam)
  · exfalso; exact hne1 (by rw [← h]; exact pow_orderOf_eq_one (-lam))
  · exfalso; exact hne2 (by rw [← h]; exact pow_orderOf_eq_one (-lam))
  · exfalso; exact hne3 (by rw [← h]; exact pow_orderOf_eq_one (-lam))
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · rfl

/-- For every non-identity unit `u ∈ g6Finset lam`, `u - 1 ≠ 0` and `u - 1` is invertible (`IsUnit (u - 1)`). -/
theorem g6_sub_one_isUnit (hr : Nat.Prime r) (_hr3 : 3 < r) {lam u : ZMod r}
    (_hlam : lam ^ 2 + lam + 1 = 0) (_hu : u ∈ g6Finset lam) (hu1 : u ≠ 1) :
    IsUnit (u - 1) := by
  have : Fact (Nat.Prime r) := ⟨hr⟩
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hu1)

/-- Explicit algebraic witness identities showing why `u - 1` divides `1`, `-2`, or `-3` for every nontrivial `u ∈ G_6`. -/
theorem g6_sub_one_explicit_witnesses {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    ((-1 : ZMod r) - 1) = -2 ∧
    (lam - 1) * (lam + 2) = -3 ∧
    (-lam - 1) * lam = 1 ∧
    (lam ^ 2 - 1) * (lam ^ 2 + 2) = -3 ∧
    (-(lam ^ 2) - 1) * lam ^ 2 = 1 := by
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩
  · linear_combination hlam
  · linear_combination -hlam
  · linear_combination (lam ^ 2 - lam + 1) * hlam
  · linear_combination -(lam ^ 2 - lam + 1) * hlam

/-- Fixed-point freeness: for `u ∈ G_6` and `x ≠ 0` in `ZMod r`, `u * x = x ↔ u = 1`. -/
theorem g6_fixed_point_free (hr : Nat.Prime r) (hr3 : 3 < r) {lam u x : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) (hu : u ∈ g6Finset lam) (hx : x ≠ 0) :
    u * x = x ↔ u = 1 := by
  constructor
  · intro hux
    by_contra hu1
    have hunit : IsUnit (u - 1) := g6_sub_one_isUnit hr hr3 hlam hu hu1
    have hzero : (u - 1) * x = 0 := by linear_combination hux
    rcases hunit.exists_left_inv with ⟨v, hv⟩
    apply hx
    calc
      x = 1 * x := (one_mul x).symm
      _ = (v * (u - 1)) * x := by rw [hv]
      _ = v * ((u - 1) * x) := by rw [mul_assoc]
      _ = v * 0 := by rw [hzero]
      _ = 0 := mul_zero v
  · intro h
    rw [h, one_mul]

/-- The multiplication map `u ↦ u * x` is injective on `g6Finset lam` for every `x ≠ 0`. -/
theorem g6_mul_injOn (hr : Nat.Prime r) (_hr3 : 3 < r) {lam x : ZMod r}
    (_hlam : lam ^ 2 + lam + 1 = 0) (hx : x ≠ 0) :
    Set.InjOn (fun u : ZMod r => u * x) (g6Finset lam : Set (ZMod r)) := by
  intro u _ v _ huv
  have : Fact (Nat.Prime r) := ⟨hr⟩
  have hsub : (u - v) * x = 0 := by linear_combination huv
  have huv0 : u - v = 0 := (mul_eq_zero.mp hsub).resolve_right hx
  exact sub_eq_zero.mp huv0

/-- Every orbit `{u * x | u ∈ G_6}` away from `0` in `ZMod r` has cardinality exactly `6`. -/
theorem g6Orbit_card_eq_six (hr : Nat.Prime r) (hr3 : 3 < r) {lam x : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) (hx : x ≠ 0) :
    (g6Orbit lam x).card = 6 := by
  unfold g6Orbit
  rw [Finset.card_image_of_injOn (g6_mul_injOn hr hr3 hlam hx)]
  exact g6Finset_card hr hr3 hlam

/-- The trivial orbit of `0` has cardinality `1`. -/
theorem g6Orbit_zero_card (lam : ZMod r) : (g6Orbit lam 0).card = 1 := by
  have heq : g6Orbit lam 0 = {0} := by
    ext z
    simp [g6Orbit, g6Finset]
  rw [heq]
  simp

/-- Existence of `lam` with `lam^2 + lam + 1 = 0` in `ZMod r` (prime `r > 3`) forces `6 ∣ (r - 1)`. -/
theorem six_dvd_pred_r (hr : Nat.Prime r) (hr3 : 3 < r) {lam : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) : 6 ∣ (r - 1) := by
  have : Fact (Nat.Prime r) := ⟨hr⟩
  have hunit : IsUnit (-lam) := (isUnit_lam hlam).neg
  let g : (ZMod r)ˣ := hunit.unit
  have hgval : (g : ZMod r) = -lam := by simp [g]
  have hord : orderOf g = 6 := by
    have hmap : orderOf (g : ZMod r) = orderOf g := orderOf_units
    rw [← hmap, hgval]
    exact orderOf_neg_lam hr hr3 hlam
  have hdvd : orderOf g ∣ Fintype.card (ZMod r)ˣ := orderOf_dvd_card
  rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hr] at hdvd
  exact hdvd

/--
`ECDLP.R959.H1`: Main bundled theorem package for T-9065.
Over `ZMod r` with `r` prime, `r > 3`, `lam^2 + lam + 1 = 0`, and `lam ≠ 1`:
1. `lam` is a unit of exact multiplicative order `3`, with `lam^2 ≠ lam`, `lam^2 ≠ 1`, `1 + lam + lam^2 = 0`;
2. the six units `1, -1, lam, -lam, lam^2, -lam^2` are pairwise distinct (`(g6Finset lam).card = 6`, all units);
3. for every non-identity `u ∈ g6Finset lam`, `u - 1` is invertible in `ZMod r`, and every nonzero scalar `x : ZMod r` has `G_6`-orbit cardinality `(g6Orbit lam x).card = 6` (with `6 ∣ r - 1`).
-/
theorem H1 (hr : Nat.Prime r) (hr3 : 3 < r) {lam : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) (_hlam_ne_one : lam ≠ 1) :
    (IsUnit lam ∧ orderOf lam = 3 ∧ lam ^ 2 ≠ lam ∧ lam ^ 2 ≠ 1 ∧ 1 + lam + lam ^ 2 = 0) ∧
    ((g6List lam).Nodup ∧ (g6Finset lam).card = 6 ∧
      (∀ u ∈ g6Finset lam, IsUnit u ∧ u ^ 6 = 1)) ∧
    ((∀ u ∈ g6Finset lam, u ≠ 1 → IsUnit (u - 1)) ∧
      (∀ x : ZMod r, x ≠ 0 → (g6Orbit lam x).card = 6) ∧
      6 ∣ (r - 1)) := by
  refine ⟨⟨isUnit_lam hlam, orderOf_lam hr hr3 hlam, lam_sq_ne_lam hr hr3 hlam,
      lam_sq_ne_one hr hr3 hlam, one_add_lam_add_lam_sq hlam⟩,
    ⟨g6List_nodup hr hr3 hlam, g6Finset_card hr hr3 hlam,
      fun u hu => g6_mem_isUnit_and_pow_six hlam hu⟩,
    ⟨fun u hu hu1 => g6_sub_one_isUnit hr hr3 hlam hu hu1,
      fun x hx => g6Orbit_card_eq_six hr hr3 hlam hx,
      six_dvd_pred_r hr hr3 hlam⟩⟩

end GLVUnitsAndOrbits

end ECDLP.R959

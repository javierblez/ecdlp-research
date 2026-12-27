import Mathlib.Tactic

/-!
# T-9901 (Wave R1087 Step 1): General Quadratic Twist over Fields of `char ≠ 2`

Machine-checks the general short-Weierstrass elliptic curve `E : y^2 = x^3 + a*x + b`
and its quadratic twist `E^d : d * y^2 = x^3 + a*x + b` (plus the rescaled short-Weierstrass
form `E^(d) : Y^2 = X^3 + (a*d^2)*X + (b*d^3)`) over fields with `(2 : K) ≠ 0` and `d ≠ 0`:

1. **`F_{p^2}`-isomorphism (`twistToSW`, `swToTwist`):** curve soundness in both directions
   and exact left/right inverse laws when `s^2 = d` and `d ≠ 0`.
2. **Short-Weierstrass scaling isomorphism (`scaleToSWTwist`, `scaleFromSWTwist`):**
   exact equivalence `(x, y) ↦ (d*x, d^2*y)` between `d*y^2 = x^3 + a*x + b` and
   `Y^2 = X^3 + a*d^2*X + b*d^3`, with inverses.
3. **Nonsingularity & `j`-invariant preservation:**
   `discSW (a*d^2) (b*d^3) = d^6 * discSW a b`, nonsingularity iff `4*a^3 + 27*b^2 ≠ 0`,
   exact `j`-invariant invariance, and affine singular-point discriminant vanishing for both models.
4. **2-torsion behavior:**
   Exact coincidence of affine 2-torsion `(x, 0)` on `E` and `E^d`, fixed-point characterization
   `(x, y) = (x, -y) ↔ y = 0` under `(2 : K) ≠ 0`, and fixation by `twistToSW`.
5. **Exact order complement `#E(F_p) + #E^d(F_p) = 2*p + 2`:**
   Proved first for every finite field `F` with `(2 : F) ≠ 0` and nonsquare `d : F`,
   and specialized to `ZMod p` for every prime `p > 3` and nonsquare `d : ZMod p`.
-/

namespace ECDLP.R1087

/-- Short-Weierstrass curve `E : y^2 = x^3 + a*x + b`. -/
def OnSW {K : Type*} [Field K] (a b x y : K) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- Quadratic twist `E^d : d * y^2 = x^3 + a*x + b`. -/
def OnTwist {K : Type*} [Field K] (a b d x y : K) : Prop :=
  d * y ^ 2 = x ^ 3 + a * x + b

/-- Rescaled short-Weierstrass twist `E^(d) : Y^2 = X^3 + (a*d^2)*X + (b*d^3)`. -/
def OnSWTwist {K : Type*} [Field K] (a b d X Y : K) : Prop :=
  OnSW (a * d ^ 2) (b * d ^ 3) X Y

/-- Discriminant quantity `4*a^3 + 27*b^2` (nonzero iff `E` is nonsingular when `char ≠ 2, 3`). -/
def discSW {K : Type*} [CommRing K] (a b : K) : K :=
  4 * a ^ 3 + 27 * b ^ 2

/-- `j`-invariant `1728 * 4 * a^3 / (4*a^3 + 27*b^2)`. -/
def jInvSW {K : Type*} [Field K] (a b : K) : K :=
  (1728 * 4 * a ^ 3) / discSW a b

-- ============================================================================
-- Section 1: F_{p^2}-Isomorphism (x, y) <-> (x, y * s) where s^2 = d
-- ============================================================================

/-- Forward `F_{p^2}`-isomorphism `E^d → E`, `(x, y) ↦ (x, y * s)` with `s^2 = d`. -/
def twistToSW {L : Type*} [Field L] (s x y : L) : L × L :=
  (x, y * s)

/-- Inverse `F_{p^2}`-isomorphism `E → E^d`, `(x, y) ↦ (x, y / s)` with `s^2 = d`. -/
def swToTwist {L : Type*} [Field L] (s x y : L) : L × L :=
  (x, y / s)

theorem sq_ne_zero_of_ne_zero {L : Type*} [Field L] {s d : L}
    (hs : s ^ 2 = d) (hd : d ≠ 0) : s ≠ 0 := by
  intro h0
  apply hd
  rw [← hs, h0]
  ring

/-- Forward curve soundness: `(x, y) ∈ E^d → (x, y * s) ∈ E`. -/
theorem twistToSW_sound {L : Type*} [Field L] (a b d s x y : L)
    (hs : s ^ 2 = d) (hP : OnTwist a b d x y) :
    OnSW a b (twistToSW s x y).1 (twistToSW s x y).2 := by
  unfold OnSW twistToSW
  unfold OnTwist at hP
  dsimp only
  calc (y * s) ^ 2 = s ^ 2 * y ^ 2 := by ring
    _ = d * y ^ 2 := by rw [hs]
    _ = x ^ 3 + a * x + b := hP

/-- Inverse curve soundness: `(x, y) ∈ E → (x, y / s) ∈ E^d`. -/
theorem swToTwist_sound {L : Type*} [Field L] (a b d s x y : L)
    (hs : s ^ 2 = d) (hd : d ≠ 0) (hP : OnSW a b x y) :
    OnTwist a b d (swToTwist s x y).1 (swToTwist s x y).2 := by
  have hs0 : s ≠ 0 := sq_ne_zero_of_ne_zero hs hd
  unfold OnTwist swToTwist
  unfold OnSW at hP
  dsimp only
  rw [← hs]
  have hcancel : s ^ 2 * (y / s) ^ 2 = y ^ 2 := by
    field_simp [hs0]
  rw [hcancel, hP]

/-- Left inverse: `swToTwist s (twistToSW s x y) = (x, y)`. -/
theorem swToTwist_twistToSW {L : Type*} [Field L] (d s x y : L)
    (hs : s ^ 2 = d) (hd : d ≠ 0) :
    swToTwist s (twistToSW s x y).1 (twistToSW s x y).2 = (x, y) := by
  have hs0 : s ≠ 0 := sq_ne_zero_of_ne_zero hs hd
  unfold swToTwist twistToSW
  dsimp only
  exact Prod.ext rfl (mul_div_cancel_right₀ y hs0)

/-- Right inverse: `twistToSW s (swToTwist s x y) = (x, y)`. -/
theorem twistToSW_swToTwist {L : Type*} [Field L] (d s x y : L)
    (hs : s ^ 2 = d) (hd : d ≠ 0) :
    twistToSW s (swToTwist s x y).1 (swToTwist s x y).2 = (x, y) := by
  have hs0 : s ≠ 0 := sq_ne_zero_of_ne_zero hs hd
  unfold twistToSW swToTwist
  dsimp only
  exact Prod.ext rfl (div_mul_cancel₀ y hs0)

-- ============================================================================
-- Section 2: Short-Weierstrass Scaling Isomorphism E^d <-> E^(d)
-- ============================================================================

/-- Forward scaling map `E^d → E^(d)`, `(x, y) ↦ (d*x, d^2*y)`. -/
def scaleToSWTwist {K : Type*} [Field K] (d x y : K) : K × K :=
  (d * x, d ^ 2 * y)

/-- Inverse scaling map `E^(d) → E^d`, `(X, Y) ↦ (X/d, Y/d^2)`. -/
def scaleFromSWTwist {K : Type*} [Field K] (d X Y : K) : K × K :=
  (X / d, Y / d ^ 2)

theorem scaleToSWTwist_sound {K : Type*} [Field K] (a b d x y : K)
    (hP : OnTwist a b d x y) :
    OnSWTwist a b d (scaleToSWTwist d x y).1 (scaleToSWTwist d x y).2 := by
  unfold OnSWTwist OnSW scaleToSWTwist
  unfold OnTwist at hP
  dsimp only
  linear_combination d ^ 3 * hP

theorem scaleFromSWTwist_sound {K : Type*} [Field K] (a b d X Y : K)
    (hd : d ≠ 0) (hP : OnSWTwist a b d X Y) :
    OnTwist a b d (scaleFromSWTwist d X Y).1 (scaleFromSWTwist d X Y).2 := by
  unfold OnTwist scaleFromSWTwist
  unfold OnSWTwist OnSW at hP
  dsimp only
  have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd
  have hscaled : d ^ 3 * (d * (Y / d ^ 2) ^ 2) = d ^ 3 * ((X / d) ^ 3 + a * (X / d) + b) := by
    have hl : d ^ 3 * (d * (Y / d ^ 2) ^ 2) = Y ^ 2 := by
      field_simp [hd]
    have hr : d ^ 3 * ((X / d) ^ 3 + a * (X / d) + b) = X ^ 3 + a * d ^ 2 * X + b * d ^ 3 := by
      field_simp [hd]
    rw [hl, hr, hP]
  exact mul_left_cancel₀ hd3 hscaled

theorem scaleFrom_scaleTo {K : Type*} [Field K] (d x y : K) (hd : d ≠ 0) :
    scaleFromSWTwist d (scaleToSWTwist d x y).1 (scaleToSWTwist d x y).2 = (x, y) := by
  unfold scaleFromSWTwist scaleToSWTwist
  dsimp only
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  exact Prod.ext (mul_div_cancel_left₀ x hd) (mul_div_cancel_left₀ y hd2)

theorem scaleTo_scaleFrom {K : Type*} [Field K] (d X Y : K) (hd : d ≠ 0) :
    scaleToSWTwist d (scaleFromSWTwist d X Y).1 (scaleFromSWTwist d X Y).2 = (X, Y) := by
  unfold scaleToSWTwist scaleFromSWTwist
  dsimp only
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  exact Prod.ext (mul_div_cancel₀ X hd) (mul_div_cancel₀ Y hd2)

-- ============================================================================
-- Section 3: Nonsingularity Equivalence & j-Invariant Invariance
-- ============================================================================

/-- Discriminant scaling identity: `discSW (a*d^2) (b*d^3) = d^6 * discSW a b`. -/
theorem discSW_twist_scale {K : Type*} [CommRing K] (a b d : K) :
    discSW (a * d ^ 2) (b * d ^ 3) = d ^ 6 * discSW a b := by
  unfold discSW
  ring

/-- Nonsingularity equivalence between `E` and `E^(d)` whenever `d ≠ 0`. -/
theorem nonsingular_twist_iff {K : Type*} [Field K] (a b d : K) (hd : d ≠ 0) :
    discSW (a * d ^ 2) (b * d ^ 3) ≠ 0 ↔ discSW a b ≠ 0 := by
  rw [discSW_twist_scale]
  have hd6 : d ^ 6 ≠ 0 := pow_ne_zero 6 hd
  constructor
  · intro h h0
    apply h
    rw [h0, mul_zero]
  · intro h
    exact mul_ne_zero hd6 h

/-- Exact `j`-invariant preservation under quadratic twisting (`d ≠ 0`). -/
theorem jInvSW_twist_eq {K : Type*} [Field K] (a b d : K)
    (hd : d ≠ 0) (hdisc : discSW a b ≠ 0) :
    jInvSW (a * d ^ 2) (b * d ^ 3) = jInvSW a b := by
  unfold jInvSW
  rw [discSW_twist_scale]
  have hd6 : d ^ 6 ≠ 0 := pow_ne_zero 6 hd
  field_simp [hd6, hdisc]

/-- Affine singularity implies `4*a^3 + 27*b^2 = 0` on `E` (when `char ≠ 2`). -/
theorem singular_sw_disc_zero {K : Type*} [Field K] (a b x y : K)
    (h2 : (2 : K) ≠ 0)
    (hon : OnSW a b x y)
    (hdy : 2 * y = 0)
    (hdx : 3 * x ^ 2 + a = 0) :
    discSW a b = 0 := by
  have hy0 : y = 0 := (mul_eq_zero.mp hdy).resolve_left h2
  unfold OnSW at hon
  rw [hy0] at hon
  have ha : a = -3 * x ^ 2 := by linear_combination hdx
  have hb : b = 2 * x ^ 3 := by linear_combination -hon - x * hdx
  unfold discSW
  rw [ha, hb]
  ring

/-- Affine singularity implies `4*a^3 + 27*b^2 = 0` on `E^d` (when `char ≠ 2` and `d ≠ 0`). -/
theorem singular_twist_disc_zero {K : Type*} [Field K] (a b d x y : K)
    (h2 : (2 : K) ≠ 0) (hd : d ≠ 0)
    (hon : OnTwist a b d x y)
    (hdy : 2 * d * y = 0)
    (hdx : 3 * x ^ 2 + a = 0) :
    discSW a b = 0 := by
  have h2d : 2 * d ≠ 0 := mul_ne_zero h2 hd
  have hy0 : y = 0 := (mul_eq_zero.mp hdy).resolve_left h2d
  unfold OnTwist at hon
  rw [hy0] at hon
  have ha : a = -3 * x ^ 2 := by linear_combination hdx
  have hb : b = 2 * x ^ 3 := by linear_combination -hon - x * hdx
  unfold discSW
  rw [ha, hb]
  ring

-- ============================================================================
-- Section 4: 2-Torsion Behavior
-- ============================================================================

/-- Under `char ≠ 2`, negation `(x, y) ↦ (x, -y)` fixes `(x, y)` iff `y = 0`. -/
theorem neg_fixed_iff_y_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (x y : K) :
    ((x, -y) : K × K) = (x, y) ↔ y = 0 := by
  constructor
  · intro h
    have hy : -y = y := congrArg Prod.snd h
    have h2y : 2 * y = 0 := by linear_combination -hy
    exact (mul_eq_zero.mp h2y).resolve_left h2
  · intro hy
    rw [hy, neg_zero]

/-- Exact 2-torsion coincidence: `(x, 0) ∈ E^d ↔ (x, 0) ∈ E` (independent of `d`). -/
theorem two_torsion_twist_iff {K : Type*} [Field K] (a b d x : K) :
    OnTwist a b d x 0 ↔ OnSW a b x 0 := by
  unfold OnTwist OnSW
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero]

/-- The `F_{p^2}`-isomorphism fixes every affine 2-torsion point `(x, 0)`. -/
theorem twistToSW_fixes_two_torsion {L : Type*} [Field L] (s x : L) :
    twistToSW s x 0 = (x, 0) := by
  unfold twistToSW
  simp

-- ============================================================================
-- Section 5: Exact Order Complement #E(F) + #E^d(F) = 2*|F| + 2 (and ZMod p)
-- ============================================================================

/-- Affine point set of `E : y^2 = x^3 + a*x + b` over a finite field `F`. -/
def affSW {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a b : F) : Finset (F × F) :=
  Finset.univ.filter (fun P : F × F => P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b)

/-- Affine point set of `E^d : d*y^2 = x^3 + a*x + b` over a finite field `F`. -/
def affTwist {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a b d : F) : Finset (F × F) :=
  Finset.univ.filter (fun P : F × F => d * P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b)

/-- Projective point count `#E(F) = |affSW| + 1` (including the unique point at infinity `O`). -/
def cardSW {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a b : F) : ℕ :=
  (affSW a b).card + 1

/-- Projective point count `#E^d(F) = |affTwist| + 1`. -/
def cardTwist {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a b d : F) : ℕ :=
  (affTwist a b d).card + 1

private theorem ne_neg_of_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {r : F} (hr : r ≠ 0) :
    r ≠ -r := by
  intro h
  have h2r : 2 * r = 0 := by linear_combination h
  exact hr ((mul_eq_zero.mp h2r).resolve_left h2)

private theorem card_sq_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    (Finset.univ.filter (fun y : F => y ^ 2 = 0)).card = 1 := by
  have hset : Finset.univ.filter (fun y : F => y ^ 2 = 0) = ({0} : Finset F) := by
    ext y
    simp
  rw [hset, Finset.card_singleton]

private theorem card_sq_eq_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {r : F} (hr : r ≠ 0) :
    (Finset.univ.filter (fun y : F => y ^ 2 = r ^ 2)).card = 2 := by
  have hset : Finset.univ.filter (fun y : F => y ^ 2 = r ^ 2) = ({r, -r} : Finset F) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact sq_eq_sq_iff_eq_or_eq_neg
  rw [hset, Finset.card_pair (ne_neg_of_ne_zero h2 hr)]

private theorem not_isSquare_ne_zero {F : Type*} [Field F] {d : F} (hd : ¬ IsSquare d) :
    d ≠ 0 := by
  intro h0
  apply hd
  exact ⟨0, by rw [h0, mul_zero]⟩

/-- In any finite field `F` with `char ≠ 2`, if `d` and `f` are both nonsquares then
`∃ r : F, r ≠ 0 ∧ d * r^2 = f` (i.e. `f / d` is a nonzero square). -/
theorem exists_twist_root_of_not_isSquare {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {d f : F} (hd : ¬ IsSquare d) (hf : ¬ IsSquare f) :
    ∃ r : F, r ≠ 0 ∧ d * r ^ 2 = f := by
  have hd0 : d ≠ 0 := not_isSquare_ne_zero hd
  have hf0 : f ≠ 0 := not_isSquare_ne_zero hf
  let U : Finset F := Finset.univ.erase 0
  let S : Finset F := U.image (fun x : F => x ^ 2)
  have hSU : S ⊆ U := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxU, rfl⟩
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hxU).1
    exact Finset.mem_erase.mpr ⟨pow_ne_zero 2 hx0, Finset.mem_univ _⟩
  -- Every y in S has exactly 2 square roots in U
  have hfib : ∀ y ∈ S, (U.filter (fun x => x ^ 2 = y)).card = 2 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨r, hrU, rfl⟩
    have hr0 : r ≠ 0 := (Finset.mem_erase.mp hrU).1
    have hset : U.filter (fun x => x ^ 2 = r ^ 2) = ({r, -r} : Finset F) := by
      ext x
      simp only [Finset.mem_filter, U, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨_, hsq⟩
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      · intro h
        rcases h with rfl | rfl
        · exact ⟨hr0, rfl⟩
        · exact ⟨neg_ne_zero.mpr hr0, by ring⟩
    rw [hset, Finset.card_pair (ne_neg_of_ne_zero h2 hr0)]
  -- Therefore 2 * S.card = U.card
  have h2S : 2 * S.card = U.card := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun x : F => x ^ 2)
      (s := U) (t := S) (fun x hx => Finset.mem_image_of_mem _ hx)
    rw [hpart]
    have hsum : ∑ y ∈ S, (U.filter (fun x => x ^ 2 = y)).card = ∑ _y ∈ S, 2 :=
      Finset.sum_congr rfl hfib
    rw [hsum, Finset.sum_const, smul_eq_mul]
    ring
  -- d * S is a disjoint copy of S inside U
  let dS : Finset F := S.image (fun y : F => d * y)
  have hdSU : dS ⊆ U := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hyS, rfl⟩
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp (hSU hyS)).1
    exact Finset.mem_erase.mpr ⟨mul_ne_zero hd0 hy0, Finset.mem_univ _⟩
  have hdisj : Disjoint S dS := by
    rw [Finset.disjoint_left]
    intro z hzS hzdS
    rcases Finset.mem_image.mp hzS with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hzdS with ⟨y, hyS, hzy⟩
    rcases Finset.mem_image.mp hyS with ⟨v, hvU, rfl⟩
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hvU).1
    apply hd
    refine ⟨u / v, ?_⟩
    field_simp [hv0]
    exact hzy
  have hdScard : dS.card = S.card :=
    Finset.card_image_of_injective S (mul_right_injective₀ hd0)
  have hunion : S ∪ dS = U := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hSU hdSU)
    rw [Finset.card_union_of_disjoint hdisj, hdScard]
    omega
  have hfU : f ∈ U := Finset.mem_erase.mpr ⟨hf0, Finset.mem_univ _⟩
  have hfnotS : f ∉ S := by
    intro hfS
    rcases Finset.mem_image.mp hfS with ⟨r, _, rfl⟩
    exact hf ⟨r, by ring⟩
  have hfdS : f ∈ dS := by
    have : f ∈ S ∪ dS := by rw [hunion]; exact hfU
    exact (Finset.mem_union.mp this).resolve_left hfnotS
  rcases Finset.mem_image.mp hfdS with ⟨y, hyS, hdy⟩
  rcases Finset.mem_image.mp hyS with ⟨r, hrU, rfl⟩
  exact ⟨r, (Finset.mem_erase.mp hrU).1, hdy⟩

/-- Pointwise fiber complement: for every `f : F`, `|{y | y^2 = f}| + |{y | d*y^2 = f}| = 2`
whenever `(2 : F) ≠ 0` and `¬ IsSquare d`. -/
theorem fiber_card_add_twist {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {d : F} (hd : ¬ IsSquare d) (f : F) :
    (Finset.univ.filter (fun y : F => y ^ 2 = f)).card +
    (Finset.univ.filter (fun y : F => d * y ^ 2 = f)).card = 2 := by
  have hd0 : d ≠ 0 := not_isSquare_ne_zero hd
  by_cases hf0 : f = 0
  · subst hf0
    have h1 : (Finset.univ.filter (fun y : F => y ^ 2 = 0)).card = 1 := card_sq_eq_zero
    have h2' : Finset.univ.filter (fun y : F => d * y ^ 2 = 0) = ({0} : Finset F) := by
      ext y
      simp [hd0]
    rw [h1, h2', Finset.card_singleton]
  · by_cases hfsq : IsSquare f
    · rcases hfsq with ⟨r, hr⟩
      have hr' : f = r ^ 2 := by rw [hr]; ring
      have hr0 : r ≠ 0 := by
        intro h0
        apply hf0
        rw [hr', h0]
        ring
      have h1 : (Finset.univ.filter (fun y : F => y ^ 2 = f)).card = 2 := by
        rw [hr']
        exact card_sq_eq_sq h2 hr0
      have h2empty : Finset.univ.filter (fun y : F => d * y ^ 2 = f) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hdy
        have hy0 : y ≠ 0 := by
          intro hyz
          apply hf0
          rw [← hdy, hyz]
          ring
        apply hd
        refine ⟨r / y, ?_⟩
        field_simp [hy0]
        exact hdy.trans hr'
      rw [h1, h2empty, Finset.card_empty]
    · have h1empty : Finset.univ.filter (fun y : F => y ^ 2 = f) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy
        exact hfsq ⟨y, by rw [← hy]; ring⟩
      rcases exists_twist_root_of_not_isSquare h2 hd hfsq with ⟨r, hr0, hdr⟩
      have h2set : Finset.univ.filter (fun y : F => d * y ^ 2 = f) = ({r, -r} : Finset F) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hdy
          have hsq : y ^ 2 = r ^ 2 := mul_left_cancel₀ hd0 (hdy.trans hdr.symm)
          exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
        · intro h
          rcases h with rfl | rfl
          · exact hdr
          · calc d * (-r) ^ 2 = d * r ^ 2 := by ring
              _ = f := hdr
      rw [h1empty, Finset.card_empty, h2set, Finset.card_pair (ne_neg_of_ne_zero h2 hr0)]

private theorem card_filter_prod {F : Type*} [Fintype F] [DecidableEq F] (P : F → F → Prop)
    [DecidablePred (fun xy : F × F => P xy.1 xy.2)] [∀ x, DecidablePred (P x)] :
    (Finset.univ.filter (fun xy : F × F => P xy.1 xy.2)).card =
      ∑ x : F, (Finset.univ.filter (fun y : F => P x y)).card := by
  have hpart := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    (s := Finset.univ.filter (fun xy : F × F => P xy.1 xy.2))
    (t := (Finset.univ : Finset F))
    (fun _ _ => Finset.mem_univ _)
  rw [hpart]
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.card_bij (fun xy _ => xy.2) ?_ ?_ ?_
  · intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
    rcases hxy with ⟨hP, rfl⟩
    exact hP
  · intro xy1 h1 xy2 h2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Prod.ext (h1.2.trans h2.2.symm) heq
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨(x, y), ?_, rfl⟩
    simp [hy]

/-- **General Finite-Field Order Complement Theorem:**
For any finite field `F` with `(2 : F) ≠ 0` and nonsquare `d : F`,
`#E(F) + #E^d(F) = 2 * |F| + 2`. -/
theorem cardSW_add_cardTwist {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (a b : F) {d : F} (hd : ¬ IsSquare d) :
    cardSW a b + cardTwist a b d = 2 * Fintype.card F + 2 := by
  unfold cardSW cardTwist affSW affTwist
  have hE : (Finset.univ.filter (fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b)).card =
      ∑ x : F, (Finset.univ.filter (fun y : F => y ^ 2 = x ^ 3 + a * x + b)).card :=
    card_filter_prod (fun x y => y ^ 2 = x ^ 3 + a * x + b)
  have hT : (Finset.univ.filter (fun xy : F × F => d * xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b)).card =
      ∑ x : F, (Finset.univ.filter (fun y : F => d * y ^ 2 = x ^ 3 + a * x + b)).card :=
    card_filter_prod (fun x y => d * y ^ 2 = x ^ 3 + a * x + b)
  rw [hE, hT]
  have haff : (∑ x : F, (Finset.univ.filter (fun y : F => y ^ 2 = x ^ 3 + a * x + b)).card) +
      (∑ x : F, (Finset.univ.filter (fun y : F => d * y ^ 2 = x ^ 3 + a * x + b)).card) =
      2 * Fintype.card F := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ x ∈ (Finset.univ : Finset F),
        (Finset.univ.filter (fun y : F => y ^ 2 = x ^ 3 + a * x + b)).card +
        (Finset.univ.filter (fun y : F => d * y ^ 2 = x ^ 3 + a * x + b)).card = 2 :=
      fun x _ => fiber_card_add_twist h2 hd (x ^ 3 + a * x + b)
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  omega

/-- **Prime-Field Order Complement Theorem (`p > 3`):**
For every prime `p > 3` and nonsquare `d : ZMod p`,
`#E(F_p) + #E^d(F_p) = 2 * p + 2`. -/
theorem cardSW_add_cardTwist_zmod {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (a b : ZMod p) {d : ZMod p} (hd : ¬ IsSquare d) :
    cardSW a b + cardTwist a b d = 2 * p + 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h := cardSW_add_cardTwist h2 a b hd
  rwa [ZMod.card p] at h

end ECDLP.R1087

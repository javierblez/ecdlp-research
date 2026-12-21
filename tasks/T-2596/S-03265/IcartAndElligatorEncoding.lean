import Mathlib

/-!
# Icart (CRYPTO 2009) Cube-Root Encoding, Elligator-2 (CCS 2013) Indistinguishable
# Curve Encoding, and Fouque-Tibouchi j = 0 Preimage & Collision Bounds

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Icart (CRYPTO 2009) Deterministic Cube-Root Encoding (`q ≡ 2 mod 3`)**:
   - Exact cube-root bijection `cbrt k x = x ^ (2*k + 1)` over any finite field of cardinality `3*k + 2`.
   - General short-Weierstrass algebraic curve proof `icart_general_on_curve` (`y^2 = x^3 + a*x + b`).
   - Total `j = 0` specialization `icart_j0_total_on_curve` (`y^2 = x^3 + b`, valid for ALL `u ∈ F`
     including `u = 0`), plus exact negation anti-symmetry `icart_j0_negation_antisym` (`f(-u) = -f(u)`).
   - Monic degree-4 preimage bound (`≤ 4` general) and monic degree-3 `j = 0` preimage bound (`≤ 3`).
2. **Elligator-2 (Bernstein-Hamburg-Krasnova-Lange, CCS 2013)**:
   - Finite-field product of two non-squares is a square (`finiteField_mul_isSquare_of_not_isSquare`).
   - Exact algebraic curve identity `rhs(-v - A) = u_ns * r^2 * rhs(v)` and totality theorem
     `elligator2_always_hits_curve` over every finite field with non-square `u_ns`.
   - Even symmetry `r ↦ -r`, exact two-case inversion equivalences, and `≤ 2` preimage bound.
3. **Fouque-Tibouchi Fiber-Counting, Collision-Entropy, & `j = 0` `G_6`-Orbit Expansion**:
   - General fiber-multiplicity image lower bound `|F| ≤ c * |Im(f)|` and collision bound
     `∑ |fiber|^2 ≤ c * |F|`, specialized to `|F| ≤ 3 * |Im(icartJ0)|`.
   - Complete 6-element `G_6` CM automorphism orbit invariance on `y^2 = x^3 + b`.
-/

namespace IcartElligator

open Polynomial
open scoped BigOperators

/-! ## Section 1: Icart (CRYPTO 2009) Cube-Root Encoding -/

/-- Exact cube root in any finite field of order `q = 3*k + 2`: `cbrt k x = x ^ (2*k + 1)`. -/
def cbrt {F : Type*} [Field F] (k : ℕ) (x : F) : F :=
  x ^ (2 * k + 1)

/-- Right inverse of cubing in any finite field `F` with `|F| = 3*k + 2`. -/
theorem icart_cbrt_cube {F : Type*} [Field F] [Fintype F] (k : ℕ)
    (hcard : Fintype.card F = 3 * k + 2) (x : F) :
    (cbrt k x) ^ 3 = x := by
  unfold cbrt
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [← pow_mul]
    have hexp : (2 * k + 1) * 3 = (Fintype.card F - 1) * 2 + 1 := by omega
    rw [hexp, pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one x hx, one_pow, one_mul, pow_one]

/-- Left inverse of cubing in any finite field `F` with `|F| = 3*k + 2`. -/
theorem icart_cube_cbrt {F : Type*} [Field F] [Fintype F] (k : ℕ)
    (hcard : Fintype.card F = 3 * k + 2) (x : F) :
    cbrt k (x ^ 3) = x := by
  unfold cbrt
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [← pow_mul]
    have hexp : 3 * (2 * k + 1) = (Fintype.card F - 1) * 2 + 1 := by omega
    rw [hexp, pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one x hx, one_pow, one_mul, pow_one]

/-- General Icart intermediate value `v(a, u) = (3*a - u^4) / (6*u)`. -/
noncomputable def icartV {F : Type*} [Field F] (a u : F) : F :=
  (3 * a - u ^ 4) / (6 * u)

/-- **Icart (CRYPTO 2009) General Short-Weierstrass Curve Identity**:
    for any field `F` with `2 ≠ 0, 3 ≠ 0`, any `u ≠ 0`, and any `t` with
    `t^3 = v^2 - b - u^6 / 27`, `(x, y) = (t + u^2 / 3, u*x + v)` lies on `y^2 = x^3 + a*x + b`. -/
theorem icart_general_on_curve {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a b u t : F) (hu : u ≠ 0)
    (ht : t ^ 3 = (icartV a u) ^ 2 - b - u ^ 6 / 27) :
    let v := icartV a u
    let x := t + u ^ 2 / 3
    let y := u * x + v
    y ^ 2 = x ^ 3 + a * x + b := by
  intro v x y
  have h6 : (6 : F) ≠ 0 := by
    have h6eq : (6 : F) = 2 * 3 := by norm_num
    rw [h6eq]
    exact mul_ne_zero h2 h3
  have h27 : (27 : F) ≠ 0 := by
    have h27eq : (27 : F) = 3 * 3 * 3 := by norm_num
    rw [h27eq]
    exact mul_ne_zero (mul_ne_zero h3 h3) h3
  have h6u : 6 * u ≠ 0 := mul_ne_zero h6 hu
  have hv : 2 * u * v + u ^ 4 / 3 - a = 0 := by
    change 2 * u * ((3 * a - u ^ 4) / (6 * u)) + u ^ 4 / 3 - a = 0
    field_simp [h3, h6u]
    ring
  have h27t : 27 * t ^ 3 = 27 * v ^ 2 - 27 * b - u ^ 6 := by
    have := congrArg (fun z : F => 27 * z) ht
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ h27] at this
    exact this
  have h3v : 6 * u * v + u ^ 4 - 3 * a = 0 := by
    have := congrArg (fun z : F => 3 * z) hv
    rw [mul_zero, mul_sub, mul_add, mul_div_cancel₀ _ h3] at this
    linear_combination this
  have hgoal : 27 * (y ^ 2 - (x ^ 3 + a * x + b)) = 0 := by
    dsimp only [y, x]
    have hmul : 27 * ((u * (t + u ^ 2 / 3) + v) ^ 2 - ((t + u ^ 2 / 3) ^ 3 + a * (t + u ^ 2 / 3) + b)) =
        -(27 * t ^ 3 - (27 * v ^ 2 - 27 * b - u ^ 6)) +
          (9 * t + 3 * u ^ 2) * (6 * u * v + u ^ 4 - 3 * a) := by
      field_simp [h3]
      ring
    rw [hmul, h27t, h3v]
    ring
  have hdiff : y ^ 2 - (x ^ 3 + a * x + b) = 0 := (mul_eq_zero.mp hgoal).resolve_left h27
  exact sub_eq_zero.mp hdiff

/-- Total `j = 0` Icart map (`a = 0`, `y^2 = x^3 + b`) over `F` with `|F| = 3*k + 2`:
    valid for EVERY `u ∈ F` including `u = 0` (no branch or exception at `u = 0`!). -/
noncomputable def icartJ0Map {F : Type*} [Field F] (k : ℕ) (b u : F) : F × F :=
  let t := cbrt k (-u ^ 6 / 108 - b)
  let x := t + u ^ 2 / 3
  let y := u * x - u ^ 3 / 6
  (x, y)

/-- **Total `j = 0` Icart Encoding Exactness**:
    over any finite field `F` with `|F| = 3*k + 2` and `char F ≠ 2, 3`, `icartJ0Map k b u` lands
    on `y^2 = x^3 + b` for EVERY `u ∈ F` (including `u = 0`). -/
theorem icart_j0_total_on_curve {F : Type*} [Field F] [Fintype F] (k : ℕ)
    (hcard : Fintype.card F = 3 * k + 2) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (b u : F) :
    (icartJ0Map k b u).2 ^ 2 = (icartJ0Map k b u).1 ^ 3 + b := by
  unfold icartJ0Map
  dsimp only
  set t : F := cbrt k (-u ^ 6 / 108 - b)
  have ht : t ^ 3 = -u ^ 6 / 108 - b := icart_cbrt_cube k hcard (-u ^ 6 / 108 - b)
  have h6 : (6 : F) ≠ 0 := by
    have : (6 : F) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have h108 : (108 : F) ≠ 0 := by
    have : (108 : F) = 2 * 2 * 3 * 3 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h3) h3) h3
  have h108t : 108 * t ^ 3 = -u ^ 6 - 108 * b := by
    have := congrArg (fun z : F => 108 * z) ht
    rw [mul_sub, mul_div_cancel₀ _ h108] at this
    exact this
  have hgoal : 108 * ((u * (t + u ^ 2 / 3) - u ^ 3 / 6) ^ 2 - ((t + u ^ 2 / 3) ^ 3 + b)) = 0 := by
    have hmul : 108 * ((u * (t + u ^ 2 / 3) - u ^ 3 / 6) ^ 2 - ((t + u ^ 2 / 3) ^ 3 + b)) =
        -(108 * t ^ 3 - (-u ^ 6 - 108 * b)) := by
      field_simp [h3, h6]
      ring
    rw [hmul, h108t]
    ring
  have hdiff := (mul_eq_zero.mp hgoal).resolve_left h108
  exact sub_eq_zero.mp hdiff

/-- **Icart `j = 0` Negation Anti-Symmetry**: `icartJ0Map k b (-u) = (x(u), -y(u))`. -/
theorem icart_j0_negation_antisym {F : Type*} [Field F] (k : ℕ) (b u : F) :
    icartJ0Map k b (-u) = ((icartJ0Map k b u).1, -(icartJ0Map k b u).2) := by
  unfold icartJ0Map
  ext <;> dsimp only <;> ring

/-- General Icart degree-4 preimage polynomial `U^4 - 6*x*U^2 + 6*y*U - 3*a`. -/
noncomputable def icartGenPreimagePoly {F : Type*} [CommRing F] (a x y : F) : Polynomial F :=
  X ^ 4 - C (6 * x) * X ^ 2 + C (6 * y) * X - C (3 * a)

private lemma icartGenPreimagePoly_coeff4 {F : Type*} [CommRing F] (a x y : F) :
    (icartGenPreimagePoly a x y).coeff 4 = 1 := by
  unfold icartGenPreimagePoly
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

private lemma icartGenPreimagePoly_natDegree_le {F : Type*} [CommRing F] (a x y : F) :
    (icartGenPreimagePoly a x y).natDegree ≤ 4 := by
  unfold icartGenPreimagePoly
  refine le_trans (natDegree_sub_le _ _) (max_le ?_ (by rw [natDegree_C]; omega))
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (natDegree_sub_le _ _) (max_le (natDegree_X_pow_le 4) ?_)
    exact le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_X_pow_le 2) (by omega))
  · exact le_trans (natDegree_C_mul_le _ _) (le_trans natDegree_X_le (by omega))

/-- **General Icart Preimage Bound (`≤ 4`)**:
    for any target `(x, y)` on `y^2 = x^3 + a*x + b`, at most `4` nonzero `u ∈ F` satisfy
    `y = u * x + icartV a u`. -/
theorem icart_general_preimage_card_le_four {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a x y : F) :
    (Finset.univ.filter (fun u : F => u ≠ 0 ∧ y = u * x + icartV a u)).card ≤ 4 := by
  have hne : icartGenPreimagePoly a x y ≠ 0 := by
    intro h0
    have hc := icartGenPreimagePoly_coeff4 a x y
    rw [h0, coeff_zero] at hc
    exact zero_ne_one hc
  have h6 : (6 : F) ≠ 0 := by
    have : (6 : F) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have hsub : Finset.univ.filter (fun u : F => u ≠ 0 ∧ y = u * x + icartV a u) ⊆
      (icartGenPreimagePoly a x y).roots.toFinset := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨hu0, hy⟩
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot]
    unfold icartGenPreimagePoly
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    have h6u : 6 * u ≠ 0 := mul_ne_zero h6 hu0
    have hmul := congrArg (fun z : F => 6 * u * z) hy
    unfold icartV at hmul
    rw [mul_add, mul_div_cancel₀ _ h6u] at hmul
    linear_combination hmul
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (Multiset.toFinset_card_le _)
      (le_trans (card_roots' _) (icartGenPreimagePoly_natDegree_le a x y)))

/-- `j = 0` Icart monic cubic preimage polynomial `U^3 - 6*x*U + 6*y`. -/
noncomputable def icartJ0PreimagePoly {F : Type*} [CommRing F] (x y : F) : Polynomial F :=
  X ^ 3 - C (6 * x) * X + C (6 * y)

private lemma icartJ0PreimagePoly_coeff3 {F : Type*} [CommRing F] (x y : F) :
    (icartJ0PreimagePoly x y).coeff 3 = 1 := by
  unfold icartJ0PreimagePoly
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

private lemma icartJ0PreimagePoly_natDegree_le {F : Type*} [CommRing F] (x y : F) :
    (icartJ0PreimagePoly x y).natDegree ≤ 3 := by
  unfold icartJ0PreimagePoly
  refine le_trans (natDegree_add_le _ _) (max_le ?_ (by rw [natDegree_C]; omega))
  refine le_trans (natDegree_sub_le _ _) (max_le (natDegree_X_pow_le 3) ?_)
  exact le_trans (natDegree_C_mul_le _ _) (le_trans natDegree_X_le (by omega))

/-- **`j = 0` Icart Sharp Preimage Bound (`≤ 3`)**:
    every target point `(x, y)` has at most `3` preimages under `icartJ0Map k b`. -/
theorem icart_j0_preimage_card_le_three {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (k : ℕ) (b x y : F) :
    (Finset.univ.filter (fun u : F => icartJ0Map k b u = (x, y))).card ≤ 3 := by
  have hne : icartJ0PreimagePoly x y ≠ 0 := by
    intro h0
    have hc := icartJ0PreimagePoly_coeff3 x y
    rw [h0, coeff_zero] at hc
    exact zero_ne_one hc
  have h6 : (6 : F) ≠ 0 := by
    have : (6 : F) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have hsub : Finset.univ.filter (fun u : F => icartJ0Map k b u = (x, y)) ⊆
      (icartJ0PreimagePoly x y).roots.toFinset := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot]
    unfold icartJ0PreimagePoly
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    have hx : (icartJ0Map k b u).1 = x := congrArg Prod.fst hu
    have hy : (icartJ0Map k b u).2 = y := congrArg Prod.snd hu
    have hrel : y = u * x - u ^ 3 / 6 := by
      rw [← hy, ← hx]
      rfl
    have h6y := congrArg (fun z : F => 6 * z) hrel
    rw [mul_sub, mul_div_cancel₀ _ h6] at h6y
    linear_combination h6y
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (Multiset.toFinset_card_le _)
      (le_trans (card_roots' _) (icartJ0PreimagePoly_natDegree_le x y)))

/-! ## Section 2: Elligator-2 (CCS 2013) Indistinguishable Curve Encoding -/

/-- Over ANY finite field `F`, the product of two non-squares is a square. -/
theorem finiteField_mul_isSquare_of_not_isSquare {F : Type*} [Field F] [Fintype F]
    {a b : F} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    IsSquare (a * b) := by
  have ha0 : a ≠ 0 := fun h => ha ⟨0, by simp [h]⟩
  have hb0 : b ≠ 0 := fun h => hb ⟨0, by simp [h]⟩
  rcases IsCyclic.exists_generator (α := Fˣ) with ⟨g, hg⟩
  rcases hg (Units.mk0 a ha0) with ⟨ka, hka⟩
  rcases hg (Units.mk0 b hb0) with ⟨kb, hkb⟩
  dsimp only at hka hkb
  have hka_odd : ¬ Even ka := by
    rintro ⟨m, hm⟩
    apply ha
    refine ⟨((g ^ m : Fˣ) : F), ?_⟩
    have h1 : (g ^ ka : Fˣ) = g ^ m * g ^ m := by rw [hm, zpow_add]
    have h2 : a = ((g ^ ka : Fˣ) : F) := by
      have := congrArg (fun u : Fˣ => (u : F)) hka
      simpa using this.symm
    rw [h2, h1, Units.val_mul]
  have hkb_odd : ¬ Even kb := by
    rintro ⟨m, hm⟩
    apply hb
    refine ⟨((g ^ m : Fˣ) : F), ?_⟩
    have h1 : (g ^ kb : Fˣ) = g ^ m * g ^ m := by rw [hm, zpow_add]
    have h2 : b = ((g ^ kb : Fˣ) : F) := by
      have := congrArg (fun u : Fˣ => (u : F)) hkb
      simpa using this.symm
    rw [h2, h1, Units.val_mul]
  have hsum_even : Even (ka + kb) := by
    rw [Int.even_iff] at hka_odd hkb_odd ⊢
    omega
  rcases hsum_even with ⟨m, hm⟩
  refine ⟨((g ^ m : Fˣ) : F), ?_⟩
  have h1 : (g ^ (ka + kb) : Fˣ) = g ^ m * g ^ m := by rw [hm, zpow_add]
  have ha_eq : a = ((g ^ ka : Fˣ) : F) := by
    have := congrArg (fun u : Fˣ => (u : F)) hka
    simpa using this.symm
  have hb_eq : b = ((g ^ kb : Fˣ) : F) := by
    have := congrArg (fun u : Fˣ => (u : F)) hkb
    simpa using this.symm
  rw [ha_eq, hb_eq, ← Units.val_mul, ← zpow_add, h1, Units.val_mul]

/-- Elligator-2 Montgomery-form curve RHS `g(x) = x^3 + A*x^2 + B*x`. -/
def ell2Rhs {F : Type*} [CommRing F] (A B x : F) : F :=
  x ^ 3 + A * x ^ 2 + B * x

/-- Elligator-2 primary candidate `v = -A / (1 + u_ns * r^2)`. -/
noncomputable def ell2V {F : Type*} [Field F] (A u_ns r : F) : F :=
  -A / (1 + u_ns * r ^ 2)

/-- Elligator-2 secondary candidate `x' = -v - A`. -/
noncomputable def ell2X2 {F : Type*} [Field F] (A u_ns r : F) : F :=
  -ell2V A u_ns r - A

/-- **Elligator-2 Exact Algebraic Transfer Identity**:
    `x' = u_ns * r^2 * v` and `g(x') = u_ns * r^2 * g(v)`. -/
theorem elligator2_algebraic_identity {F : Type*} [Field F] (A B u_ns r : F)
    (hden : 1 + u_ns * r ^ 2 ≠ 0) :
    ell2X2 A u_ns r = u_ns * r ^ 2 * ell2V A u_ns r ∧
    ell2Rhs A B (ell2X2 A u_ns r) = u_ns * r ^ 2 * ell2Rhs A B (ell2V A u_ns r) := by
  have hx2 : ell2X2 A u_ns r = u_ns * r ^ 2 * ell2V A u_ns r := by
    unfold ell2X2 ell2V
    field_simp [hden]
    ring
  refine ⟨hx2, ?_⟩
  have hquad : (ell2X2 A u_ns r) ^ 2 + A * (ell2X2 A u_ns r) + B =
      (ell2V A u_ns r) ^ 2 + A * (ell2V A u_ns r) + B := by
    unfold ell2X2
    ring
  unfold ell2Rhs
  calc (ell2X2 A u_ns r) ^ 3 + A * (ell2X2 A u_ns r) ^ 2 + B * (ell2X2 A u_ns r)
      = ell2X2 A u_ns r * ((ell2X2 A u_ns r) ^ 2 + A * (ell2X2 A u_ns r) + B) := by ring
    _ = (u_ns * r ^ 2 * ell2V A u_ns r) * ((ell2V A u_ns r) ^ 2 + A * (ell2V A u_ns r) + B) := by
          rw [hquad, hx2]
    _ = u_ns * r ^ 2 * ((ell2V A u_ns r) ^ 3 + A * (ell2V A u_ns r) ^ 2 + B * (ell2V A u_ns r)) := by
          ring

/-- **Elligator-2 (CCS 2013) Totality Over Any Finite Field**:
    if `u_ns` is a non-square in finite field `F` and `1 + u_ns * r^2 ≠ 0`, then AT LEAST ONE
    of `ell2V A u_ns r` or `ell2X2 A u_ns r` yields a valid `y`-coordinate (`IsSquare (ell2Rhs ...)`). -/
theorem elligator2_always_hits_curve {F : Type*} [Field F] [Fintype F]
    (A B u_ns r : F) (hns : ¬ IsSquare u_ns) (hden : 1 + u_ns * r ^ 2 ≠ 0) :
    IsSquare (ell2Rhs A B (ell2V A u_ns r)) ∨ IsSquare (ell2Rhs A B (ell2X2 A u_ns r)) := by
  by_cases hv : IsSquare (ell2Rhs A B (ell2V A u_ns r))
  · exact Or.inl hv
  · right
    rw [(elligator2_algebraic_identity A B u_ns r hden).2]
    have hprod : IsSquare (u_ns * ell2Rhs A B (ell2V A u_ns r)) :=
      finiteField_mul_isSquare_of_not_isSquare hns hv
    rcases hprod with ⟨s, hs⟩
    refine ⟨r * s, ?_⟩
    calc u_ns * r ^ 2 * ell2Rhs A B (ell2V A u_ns r)
        = r ^ 2 * (u_ns * ell2Rhs A B (ell2V A u_ns r)) := by ring
      _ = r ^ 2 * (s * s) := by rw [hs]
      _ = r * s * (r * s) := by ring

/-- **Elligator-2 Even Symmetry**: `r` and `-r` map to the identical candidates `v` and `x'`. -/
theorem elligator2_even_symmetry {F : Type*} [Field F] (A u_ns r : F) :
    ell2V A u_ns (-r) = ell2V A u_ns r ∧ ell2X2 A u_ns (-r) = ell2X2 A u_ns r := by
  unfold ell2X2 ell2V
  constructor <;> ring

/-- **Elligator-2 Exact Case-1 Inversion**: `ell2V A u_ns r = x ↔ r^2 = -(x + A) / (u_ns * x)`. -/
theorem elligator2_case1_invert_iff {F : Type*} [Field F] (A u_ns r x : F)
    (hx : x ≠ 0) (hu : u_ns ≠ 0) (hden : 1 + u_ns * r ^ 2 ≠ 0) :
    ell2V A u_ns r = x ↔ r ^ 2 = -(x + A) / (u_ns * x) := by
  unfold ell2V
  have hux : u_ns * x ≠ 0 := mul_ne_zero hu hx
  constructor
  · intro h
    have h1 : -A = x * (1 + u_ns * r ^ 2) := (div_eq_iff hden).mp h
    rw [eq_div_iff hux]
    linear_combination -h1
  · intro h
    have h1 : r ^ 2 * (u_ns * x) = -(x + A) := (eq_div_iff hux).mp h
    rw [div_eq_iff hden]
    linear_combination -h1

/-- **Elligator-2 Exact Case-2 Inversion**: `ell2X2 A u_ns r = x ↔ r^2 = -x / (u_ns * (x + A))`. -/
theorem elligator2_case2_invert_iff {F : Type*} [Field F] (A u_ns r x : F)
    (hxA : x + A ≠ 0) (hu : u_ns ≠ 0) (hden : 1 + u_ns * r ^ 2 ≠ 0) :
    ell2X2 A u_ns r = x ↔ r ^ 2 = -x / (u_ns * (x + A)) := by
  have hx2 := (elligator2_algebraic_identity A 0 u_ns r hden).1
  unfold ell2V at hx2
  have huxA : u_ns * (x + A) ≠ 0 := mul_ne_zero hu hxA
  constructor
  · intro h
    rw [hx2, ← mul_div_assoc] at h
    have h1 : u_ns * r ^ 2 * (-A) = x * (1 + u_ns * r ^ 2) := (div_eq_iff hden).mp h
    rw [eq_div_iff huxA]
    linear_combination -h1
  · intro h
    have h1 : r ^ 2 * (u_ns * (x + A)) = -x := (eq_div_iff huxA).mp h
    rw [hx2, ← mul_div_assoc, div_eq_iff hden]
    linear_combination -h1

/-- **Elligator-2 At-Most-2 Preimage Bound**: every fixed `r^2 = c` has at most `2` roots `±r`. -/
theorem elligator2_r_sq_fiber_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F] (c : F) :
    (Finset.univ.filter (fun r : F => r ^ 2 = c)).card ≤ 2 := by
  let P : Polynomial F := X ^ 2 - C c
  have hne : P ≠ 0 := by
    intro h0
    have hc : P.coeff 2 = 1 := by simp [P, coeff_X_pow]
    rw [h0, coeff_zero] at hc
    exact zero_ne_one hc
  have hdeg : P.natDegree ≤ 2 :=
    le_trans (natDegree_sub_le _ _) (max_le (natDegree_X_pow_le 2) (by simp))
  have hsub : Finset.univ.filter (fun r : F => r ^ 2 = c) ⊆ P.roots.toFinset := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot]
    simp [P, hr]
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) hdeg))

/-! ## Section 3: Fouque-Tibouchi Fiber-Multiplicity, Collision, & j = 0 G_6 Orbit Bounds -/

/-- **General Fiber-Multiplicity Image Lower Bound**:
    if every fiber of `f : α → β` has cardinality `≤ c`, then `|α| ≤ c * |Im(f)|`. -/
theorem encoding_image_card_lower_bound {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (c : ℕ) (hfib : ∀ y : β, (Finset.univ.filter (fun x : α => f x = y)).card ≤ c) :
    Fintype.card α ≤ c * (Finset.univ.image f).card := by
  have hpart : Fintype.card α =
      ∑ y ∈ Finset.univ.image f, (Finset.univ.filter (fun x : α => f x = y)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_image_of_mem f (Finset.mem_univ x))
  rw [hpart]
  calc ∑ y ∈ Finset.univ.image f, (Finset.univ.filter (fun x : α => f x = y)).card
      ≤ ∑ _y ∈ Finset.univ.image f, c := Finset.sum_le_sum (fun y _ => hfib y)
    _ = (Finset.univ.image f).card * c := by simp
    _ = c * (Finset.univ.image f).card := mul_comm _ _

/-- **General Collision-Entropy Fiber-Square Bound**:
    if every fiber has cardinality `≤ c`, then `∑_{y ∈ Im(f)} |f⁻¹(y)|^2 ≤ c * |α|`, bounding
    pair-collision probability by `c / |α|`. -/
theorem encoding_collision_sum_bound {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (c : ℕ) (hfib : ∀ y : β, (Finset.univ.filter (fun x : α => f x = y)).card ≤ c) :
    ∑ y ∈ Finset.univ.image f, (Finset.univ.filter (fun x : α => f x = y)).card ^ 2 ≤
      c * Fintype.card α := by
  have hpart : Fintype.card α =
      ∑ y ∈ Finset.univ.image f, (Finset.univ.filter (fun x : α => f x = y)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_image_of_mem f (Finset.mem_univ x))
  rw [hpart, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have h := hfib y
  rw [sq]
  exact Nat.mul_le_mul_right _ h

/-- **`j = 0` Icart Coverage Guarantee (`|Im(icartJ0)| ≥ |F| / 3`)**:
    combines `icart_j0_preimage_card_le_three` with `encoding_image_card_lower_bound`. -/
theorem icart_j0_image_card_ge_third {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (k : ℕ) (b : F) :
    Fintype.card F ≤ 3 * (Finset.univ.image (icartJ0Map k b)).card := by
  apply encoding_image_card_lower_bound (icartJ0Map k b) 3
  intro pt
  exact icart_j0_preimage_card_le_three h2 h3 k b pt.1 pt.2

/-- **`j = 0` Complete `G_6` CM Automorphism Orbit Invariance**:
    if `(x, y)` lies on `y^2 = x^3 + b` and `ω^2 + ω + 1 = 0`, then all `6` orbit images
    `(ω^i * x, ±y)` (`i ∈ {0, 1, 2}`) lie on `y^2 = x^3 + b`. -/
theorem j0_g6_orbit_preserves_curve {F : Type*} [CommRing F] (b ω x y : F)
    (hω : ω ^ 2 + ω + 1 = 0) (hE : y ^ 2 = x ^ 3 + b) :
    (y ^ 2 = (ω * x) ^ 3 + b) ∧
    (y ^ 2 = (ω ^ 2 * x) ^ 3 + b) ∧
    ((-y) ^ 2 = x ^ 3 + b) ∧
    ((-y) ^ 2 = (ω * x) ^ 3 + b) ∧
    ((-y) ^ 2 = (ω ^ 2 * x) ^ 3 + b) := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc y ^ 2 = x ^ 3 + b := hE
      _ = 1 * x ^ 3 + b := by ring
      _ = ω ^ 3 * x ^ 3 + b := by rw [hω3]
      _ = (ω * x) ^ 3 + b := by ring
  · calc y ^ 2 = x ^ 3 + b := hE
      _ = 1 ^ 2 * x ^ 3 + b := by ring
      _ = (ω ^ 3) ^ 2 * x ^ 3 + b := by rw [hω3]
      _ = (ω ^ 2 * x) ^ 3 + b := by ring
  · calc (-y) ^ 2 = y ^ 2 := by ring
      _ = x ^ 3 + b := hE
  · calc (-y) ^ 2 = y ^ 2 := by ring
      _ = x ^ 3 + b := hE
      _ = 1 * x ^ 3 + b := by ring
      _ = ω ^ 3 * x ^ 3 + b := by rw [hω3]
      _ = (ω * x) ^ 3 + b := by ring
  · calc (-y) ^ 2 = y ^ 2 := by ring
      _ = x ^ 3 + b := hE
      _ = 1 ^ 2 * x ^ 3 + b := by ring
      _ = (ω ^ 3) ^ 2 * x ^ 3 + b := by rw [hω3]
      _ = (ω ^ 2 * x) ^ 3 + b := by ring

end IcartElligator

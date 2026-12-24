import Mathlib

/-!
# T-7766 (D-08): Northcott Finiteness on Mathlib `WeierstrassCurve.Affine.Point` over `ℚ`,
Canonical Height Kernel = Torsion, and the Mordell-Weil Descent Theorem

Standalone Lean 4 + Mathlib formalization of Silverman Ch. VIII Theorem 9.3(d)–(e) and
Proposition 3.1 directly on Mathlib `WeierstrassCurve.Affine.Point` over `ℚ`:

1. **Northcott Finiteness**:
   - `rat_height_ball_finite`: For every `B : ℝ`, `{x : ℚ | log (max |x.num| x.den) ≤ B}` is finite.
   - `y_fiber_finite`: For each `x : ℚ`, at most 2 affine points on `y^2 = x^3 + a*x + b` have
     first coordinate `x`.
   - `northcott_weierstrass_point`: For every `a b : ℤ` and `B : ℝ`,
     `Set.Finite {P : (shortAffine a b).Point | naiveHeight P ≤ B}`.
2. **Canonical Height Kernel & Torsion Finiteness**:
   - `canonicalHeight_eq_zero_iff_torsion`: For any `AddCommGroup A` with a Northcott height `h`
     and quadratic height `h_hat` within bounded distance of `h`,
     `h_hat P = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • P = 0`.
   - `torsion_finite`: `{P : A | ∃ n : ℕ, 0 < n ∧ n • P = 0}` is finite.
   - Direct instantiations on Mathlib `(shortAffine a b).Point` over `ℚ`.
3. **Mordell-Weil Descent Theorem (Silverman Ch. VIII Prop 3.1)**:
   - `mordell_weil_descent` & `mordell_weil_fg`: If `A` is an `AddCommGroup` with a Northcott
     height `h`, a finite `Finset S` covering `A / 2A`, per-coset shift bounds
     `h (P - Q) ≤ 2 * h P + C_Q`, and doubling lower bound `4 * h P - C1 ≤ h (2 • P)`, then
     there exists a finite set `T` (`S` union a finite height ball) with
     `AddSubgroup.closure T = ⊤` and `AddGroup.FG A`.
-/

namespace NorthcottMordellWeil

open WeierstrassCurve

/-- Short Weierstrass affine curve `y^2 = x^3 + a*x + b` over `ℚ` with integer coefficients. -/
def shortAffine (a b : ℤ) : WeierstrassCurve.Affine ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := (a : ℚ)
  a₆ := (b : ℚ)

/-- Naive logarithmic Weil height `h(x) = log (max |p| q)` of a rational number `x = p / q`. -/
noncomputable def ratNaiveHeight (x : ℚ) : ℝ :=
  Real.log ((max x.num.natAbs x.den : ℕ) : ℝ)

/-- Naive height on Mathlib `WeierstrassCurve.Affine.Point` over `ℚ`: `0` at infinity and
`ratNaiveHeight x` at affine `(x, y)`. -/
noncomputable def naiveHeight {a b : ℤ} : (shortAffine a b).Point → ℝ
  | .zero => 0
  | .some x _ _ => ratNaiveHeight x

lemma rat_max_pos (x : ℚ) : (1 : ℝ) ≤ ((max x.num.natAbs x.den : ℕ) : ℝ) := by
  have hden : 1 ≤ x.den := Nat.succ_le_of_lt x.pos
  have hmax : 1 ≤ max x.num.natAbs x.den := le_trans hden (le_max_right _ _)
  exact_mod_cast hmax

theorem ratNaiveHeight_nonneg (x : ℚ) : 0 ≤ ratNaiveHeight x :=
  Real.log_nonneg (rat_max_pos x)

theorem naiveHeight_nonneg {a b : ℤ} (P : (shortAffine a b).Point) : 0 ≤ naiveHeight P := by
  cases P with
  | zero => exact le_rfl
  | some x y h => exact ratNaiveHeight_nonneg x

/-! ### Part 1: Northcott Finiteness on `ℚ` and on Mathlib `WeierstrassCurve.Affine.Point` -/

/-- **Northcott finiteness for `ℚ`**: every naive height ball `{x : ℚ | ratNaiveHeight x ≤ B}`
is finite. -/
theorem rat_height_ball_finite (B : ℝ) :
    Set.Finite {x : ℚ | ratNaiveHeight x ≤ B} := by
  let M : ℕ := Nat.ceil (Real.exp B)
  let box : Set (ℤ × ℕ) :=
    ((Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ (Finset.Icc 0 M) : Finset (ℤ × ℕ))
  have hbox_fin : box.Finite := Finset.finite_toSet _
  let φ : ℚ → ℤ × ℕ := fun x => (x.num, x.den)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hnum : x.num = y.num := congrArg Prod.fst hxy
    have hden : x.den = y.den := congrArg Prod.snd hxy
    exact Rat.ext hnum hden
  have himg : φ '' {x : ℚ | ratNaiveHeight x ≤ B} ⊆ box := by
    rintro _ ⟨x, hx, rfl⟩
    have hpos : (0 : ℝ) < ((max x.num.natAbs x.den : ℕ) : ℝ) :=
      lt_of_lt_of_le zero_lt_one (rat_max_pos x)
    have hexp : ((max x.num.natAbs x.den : ℕ) : ℝ) ≤ Real.exp B := by
      have := Real.exp_le_exp.mpr hx
      rwa [ratNaiveHeight, Real.exp_log hpos] at this
    have hle_M_real : ((max x.num.natAbs x.den : ℕ) : ℝ) ≤ (M : ℝ) :=
      le_trans hexp (Nat.le_ceil _)
    have hle_M : max x.num.natAbs x.den ≤ M := by exact_mod_cast hle_M_real
    have hnum_abs : x.num.natAbs ≤ M := le_trans (le_max_left _ _) hle_M
    have hden_le : x.den ≤ M := le_trans (le_max_right _ _) hle_M
    have hnum_Icc : -(M : ℤ) ≤ x.num ∧ x.num ≤ (M : ℤ) := by
      have habs : |x.num| ≤ (M : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hnum_abs
      exact abs_le.mp habs
    simp only [box, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, φ]
    exact ⟨hnum_Icc, ⟨Nat.zero_le _, hden_le⟩⟩
  exact Set.Finite.of_finite_image (hbox_fin.subset himg) hφ_inj.injOn

/-- Curve equation on `shortAffine a b`: every nonsingular affine point satisfies
`y^2 = x^3 + a*x + b`. -/
lemma shortAffine_equation {a b : ℤ} {x y : ℚ}
    (h : (shortAffine a b).Nonsingular x y) :
    y ^ 2 = x ^ 3 + (a : ℚ) * x + (b : ℚ) := by
  have heq : (shortAffine a b).Equation x y := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [shortAffine] at heq
  linear_combination heq

/-- **Two-point `y`-fiber finiteness**: for any fixed `x : ℚ`, the set of affine points on
`shortAffine a b` with first coordinate `x` is finite (cardinality at most 2). -/
theorem y_fiber_finite (a b : ℤ) (x : ℚ) :
    Set.Finite {P : (shortAffine a b).Point | ∃ y h, P = Affine.Point.some x y h} := by
  let F : Set (shortAffine a b).Point := {P | ∃ y h, P = Affine.Point.some x y h}
  by_cases hne : F.Nonempty
  · obtain ⟨P₀, y₀, h₀, rfl⟩ := hne
    have hy₀ : y₀ ^ 2 = x ^ 3 + (a : ℚ) * x + (b : ℚ) := shortAffine_equation h₀
    let S₁ : Set (shortAffine a b).Point := {P | ∃ h, P = Affine.Point.some x y₀ h}
    let S₂ : Set (shortAffine a b).Point := {P | ∃ h, P = Affine.Point.some x (-y₀) h}
    have hsub1 : S₁.Subsingleton := by
      rintro _ ⟨h1, rfl⟩ _ ⟨h2, rfl⟩
      rfl
    have hsub2 : S₂.Subsingleton := by
      rintro _ ⟨h1, rfl⟩ _ ⟨h2, rfl⟩
      rfl
    have hFsub : F ⊆ S₁ ∪ S₂ := by
      rintro _ ⟨y, h, rfl⟩
      have hy : y ^ 2 = y₀ ^ 2 := by
        rw [shortAffine_equation h, hy₀]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with rfl | rfl
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
    exact (hsub1.finite.union hsub2.finite).subset hFsub
  · change F.Finite
    rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- **Northcott finiteness on Mathlib `WeierstrassCurve.Affine.Point` over `ℚ`**:
for every short Weierstrass curve `y^2 = x^3 + a*x + b` (`a, b : ℤ`) and every bound `B : ℝ`,
the set `{P : (shortAffine a b).Point | naiveHeight P ≤ B}` is finite. -/
theorem northcott_weierstrass_point (a b : ℤ) (B : ℝ) :
    Set.Finite {P : (shortAffine a b).Point | naiveHeight P ≤ B} := by
  let X : Set ℚ := {x : ℚ | ratNaiveHeight x ≤ B}
  have hX : X.Finite := rat_height_ball_finite B
  let U : Set (shortAffine a b).Point :=
    ({0} : Set (shortAffine a b).Point) ∪
      ⋃ x ∈ X, {P : (shortAffine a b).Point | ∃ y h, P = Affine.Point.some x y h}
  have hU : U.Finite :=
    (Set.finite_singleton 0).union (hX.biUnion (fun x _ => y_fiber_finite a b x))
  refine hU.subset ?_
  intro P hP
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    right
    refine Set.mem_biUnion (show x ∈ X from hP) ?_
    exact ⟨y, h, rfl⟩

/-! ### Part 2: Canonical Height Kernel = Torsion & Finiteness of `E(ℚ)_tors` -/

/-- **Bounded canonical-height balls are finite** whenever `h` satisfies Northcott finiteness
and `|h_hat P - h P| ≤ C`. -/
theorem canonicalHeight_ball_finite {A : Type*} [AddCommGroup A]
    (h h_hat : A → ℝ) (h_north : ∀ B : ℝ, Set.Finite {P : A | h P ≤ B})
    {C : ℝ} (h_diff : ∀ P : A, |h_hat P - h P| ≤ C) (B : ℝ) :
    Set.Finite {P : A | h_hat P ≤ B} := by
  refine (h_north (B + C)).subset ?_
  intro P hP
  change h_hat P ≤ B at hP
  have hbd := abs_le.mp (h_diff P)
  change h P ≤ B + C
  linarith [hP, hbd.1]

/-- **Silverman Ch. VIII Thm 9.3(d)**: For any `AddCommGroup A` with a Northcott height `h`
and quadratic canonical height `h_hat` within bounded distance of `h`,
`h_hat P = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • P = 0`. -/
theorem canonicalHeight_eq_zero_iff_torsion {A : Type*} [AddCommGroup A]
    (h h_hat : A → ℝ) (h_north : ∀ B : ℝ, Set.Finite {P : A | h P ≤ B})
    (h_quad : ∀ (m : ℕ) (P : A), h_hat (m • P) = (m : ℝ) ^ 2 * h_hat P)
    {C : ℝ} (h_diff : ∀ P : A, |h_hat P - h P| ≤ C) (P : A) :
    h_hat P = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • P = 0 := by
  have h0 : h_hat 0 = 0 := by
    have := h_quad 0 P
    simpa using this
  constructor
  · intro hP0
    let S : Set A := {Q : A | h_hat Q ≤ 0}
    have hS_fin : S.Finite := canonicalHeight_ball_finite h h_hat h_north h_diff 0
    have : Finite S := hS_fin.to_subtype
    let f : ℕ → S := fun m => ⟨m • P, by
      show h_hat (m • P) ≤ 0
      rw [h_quad m P, hP0, mul_zero]⟩
    obtain ⟨m₁, m₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hsmul : m₁ • P = m₂ • P := congrArg Subtype.val heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨m₂ - m₁, Nat.sub_pos_of_lt hlt, ?_⟩
      have hadd : (m₂ - m₁) • P + m₁ • P = m₂ • P := by
        rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hlt)]
      rw [hsmul] at hadd
      exact add_eq_right.mp hadd
    · refine ⟨m₁ - m₂, Nat.sub_pos_of_lt hgt, ?_⟩
      have hadd : (m₁ - m₂) • P + m₂ • P = m₁ • P := by
        rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hgt)]
      rw [← hsmul] at hadd
      exact add_eq_right.mp hadd
  · rintro ⟨n, hn, htor⟩
    have h1 : (n : ℝ) ^ 2 * h_hat P = 0 := by
      rw [← h_quad n P, htor, h0]
    have hn0 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
    exact (mul_eq_zero.mp h1).resolve_left hn0

/-- **Silverman Ch. VIII Thm 9.3(e) (Torsion finiteness)**: the torsion subset
`{P : A | ∃ n : ℕ, 0 < n ∧ n • P = 0}` is finite. -/
theorem torsion_finite {A : Type*} [AddCommGroup A]
    (h h_hat : A → ℝ) (h_north : ∀ B : ℝ, Set.Finite {P : A | h P ≤ B})
    (h_quad : ∀ (m : ℕ) (P : A), h_hat (m • P) = (m : ℝ) ^ 2 * h_hat P)
    {C : ℝ} (h_diff : ∀ P : A, |h_hat P - h P| ≤ C) :
    Set.Finite {P : A | ∃ n : ℕ, 0 < n ∧ n • P = 0} := by
  refine (canonicalHeight_ball_finite h h_hat h_north h_diff 0).subset ?_
  intro P hP
  have h0 := (canonicalHeight_eq_zero_iff_torsion h h_hat h_north h_quad h_diff P).mpr hP
  show h_hat P ≤ 0
  linarith

/-- Direct Mathlib `WeierstrassCurve.Affine.Point` instantiation of `h_hat P = 0 ↔ P` torsion
and finiteness of `E(ℚ)_tors`. -/
theorem weierstrass_canonicalHeight_kernel_and_torsion_finite (a b : ℤ)
    (h_hat : (shortAffine a b).Point → ℝ)
    (h_quad : ∀ (m : ℕ) (P : (shortAffine a b).Point), h_hat (m • P) = (m : ℝ) ^ 2 * h_hat P)
    {C : ℝ} (h_diff : ∀ P : (shortAffine a b).Point, |h_hat P - naiveHeight P| ≤ C) :
    (∀ P : (shortAffine a b).Point, h_hat P = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • P = 0) ∧
    Set.Finite {P : (shortAffine a b).Point | ∃ n : ℕ, 0 < n ∧ n • P = 0} :=
  ⟨fun P =>
      canonicalHeight_eq_zero_iff_torsion naiveHeight h_hat
        (northcott_weierstrass_point a b) h_quad h_diff P,
    torsion_finite naiveHeight h_hat (northcott_weierstrass_point a b) h_quad h_diff⟩

/-! ### Part 3: The Mordell-Weil Descent Theorem (Silverman Ch. VIII Proposition 3.1) -/

/-- Helper: obtain a uniform shift constant `C2` over a finite `Finset S` from per-element
shift bounds `∀ Q ∈ S, ∃ C_Q, ∀ P, h (P - Q) ≤ 2 * h P + C_Q`. -/
lemma exists_uniform_shift_const {A : Type*} [AddCommGroup A] (h : A → ℝ) (S : Finset A)
    (h_shift : ∀ Q ∈ S, ∃ C_Q : ℝ, ∀ P : A, h (P - Q) ≤ 2 * h P + C_Q) :
    ∃ C2 : ℝ, ∀ Q ∈ S, ∀ P : A, h (P - Q) ≤ 2 * h P + C2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, fun _ hQ => False.elim (Finset.notMem_empty _ hQ)⟩
  | @insert Q₀ S' hQ₀ ih =>
    obtain ⟨C₀, hC₀⟩ := h_shift Q₀ (Finset.mem_insert_self Q₀ S')
    obtain ⟨C', hC'⟩ := ih (fun Q hQ => h_shift Q (Finset.mem_insert_of_mem hQ))
    refine ⟨max C₀ C', ?_⟩
    intro Q hQ P
    rcases Finset.mem_insert.mp hQ with rfl | hQS'
    · exact le_trans (hC₀ P) (by linarith [le_max_left C₀ C'])
    · exact le_trans (hC' Q hQS' P) (by linarith [le_max_right C₀ C'])

/-- **Silverman Ch. VIII Proposition 3.1 (Mordell-Weil Descent Theorem)**:
Let `A` be an `AddCommGroup` equipped with a height `h : A → ℝ` and a finite set `S : Finset A`
of `A / 2A` coset representatives satisfying:
1. Northcott finiteness: `∀ B, Set.Finite {P : A | h P ≤ B}`,
2. Weak Mordell-Weil coset coverage: `∀ P : A, ∃ Q ∈ S, ∃ R : A, P - Q = 2 • R`,
3. Per-coset shift bound: `∀ Q ∈ S, ∃ C_Q, ∀ P : A, h (P - Q) ≤ 2 * h P + C_Q`,
4. Doubling lower bound: `∃ C1, ∀ P : A, 4 * h P - C1 ≤ h (2 • P)`.

Then there exists a finite generator set `T : Set A` (explicitly `S` union a finite height ball)
such that `AddSubgroup.closure T = ⊤`. -/
theorem mordell_weil_descent {A : Type*} [AddCommGroup A] (h : A → ℝ) (S : Finset A)
    (h_north : ∀ B : ℝ, Set.Finite {P : A | h P ≤ B})
    (h_coset : ∀ P : A, ∃ Q ∈ S, ∃ R : A, P - Q = 2 • R)
    (h_shift : ∀ Q ∈ S, ∃ C_Q : ℝ, ∀ P : A, h (P - Q) ≤ 2 * h P + C_Q)
    (h_double : ∃ C1 : ℝ, ∀ P : A, 4 * h P - C1 ≤ h (2 • P)) :
    ∃ T : Set A, T.Finite ∧ AddSubgroup.closure T = ⊤ := by
  obtain ⟨C1, hC1⟩ := h_double
  obtain ⟨C2, hC2⟩ := exists_uniform_shift_const h S h_shift
  let B : ℝ := max 0 ((C1 + C2) / 2) + 1
  let T : Set A := (S : Set A) ∪ {P : A | h P ≤ B}
  have hT_fin : T.Finite := (Finset.finite_toSet S).union (h_north B)
  -- Key descent step: any P with h P > B writes as P = Q + 2 • R with Q ∈ S and h R ≤ h P - 1/2
  have hstep : ∀ n : ℕ, ∀ P : A, h P ≤ B + (n : ℝ) / 2 → P ∈ AddSubgroup.closure T := by
    intro n
    induction n with
    | zero =>
      intro P hP
      have hPB : h P ≤ B := by simpa using hP
      exact AddSubgroup.subset_closure (Or.inr hPB)
    | succ k ih =>
      intro P hP
      by_cases hle : h P ≤ B
      · exact AddSubgroup.subset_closure (Or.inr hle)
      · push Not at hle
        obtain ⟨Q, hQS, R, hPR⟩ := h_coset P
        have hR_bound : h R ≤ h P - 1 / 2 := by
          have hd : 4 * h R - C1 ≤ h (2 • R) := hC1 R
          have hs : h (P - Q) ≤ 2 * h P + C2 := hC2 Q hQS P
          rw [hPR] at hs
          have hBge : (C1 + C2) / 2 + 1 ≤ B := by
            dsimp [B]
            linarith [le_max_right (0 : ℝ) ((C1 + C2) / 2)]
          linarith
        have hR_le : h R ≤ B + (k : ℝ) / 2 := by
          have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [hcast] at hP
          linarith
        have hR_mem : R ∈ AddSubgroup.closure T := ih R hR_le
        have hQ_mem : Q ∈ AddSubgroup.closure T :=
          AddSubgroup.subset_closure (Or.inl (Finset.mem_coe.mpr hQS))
        have hP_eq : P = Q + 2 • R := by
          calc
            P = Q + (P - Q) := by abel
            _ = Q + 2 • R := by rw [hPR]
        rw [hP_eq]
        exact AddSubgroup.add_mem _ hQ_mem (AddSubgroup.nsmul_mem _ hR_mem 2)
  refine ⟨T, hT_fin, ?_⟩
  rw [eq_top_iff]
  intro P _
  let n : ℕ := Nat.ceil (2 * (h P - B))
  have hn : 2 * (h P - B) ≤ (n : ℝ) := Nat.le_ceil _
  exact hstep n P (by linarith)

/-- Corollary: under the hypotheses of Silverman Ch. VIII Prop 3.1, the group `A` is finitely
generated (`AddGroup.FG A`). -/
theorem mordell_weil_fg {A : Type*} [AddCommGroup A] (h : A → ℝ) (S : Finset A)
    (h_north : ∀ B : ℝ, Set.Finite {P : A | h P ≤ B})
    (h_coset : ∀ P : A, ∃ Q ∈ S, ∃ R : A, P - Q = 2 • R)
    (h_shift : ∀ Q ∈ S, ∃ C_Q : ℝ, ∀ P : A, h (P - Q) ≤ 2 * h P + C_Q)
    (h_double : ∃ C1 : ℝ, ∀ P : A, 4 * h P - C1 ≤ h (2 • P)) :
    AddGroup.FG A := by
  obtain ⟨T, hT_fin, hT_top⟩ := mordell_weil_descent h S h_north h_coset h_shift h_double
  exact AddGroup.fg_iff.mpr ⟨T, hT_top, hT_fin⟩

/-- **Packaged T-7766 main theorem**: combines Northcott finiteness on Mathlib
`WeierstrassCurve.Affine.Point` over `ℚ`, canonical height kernel = torsion & finiteness of
`E(ℚ)_tors`, and the Silverman Ch. VIII Prop 3.1 Mordell-Weil descent theorem (instantiated
directly on `(shortAffine a b).Point`!). -/
theorem main (a b : ℤ) (h_hat : (shortAffine a b).Point → ℝ)
    (h_quad : ∀ (m : ℕ) (P : (shortAffine a b).Point), h_hat (m • P) = (m : ℝ) ^ 2 * h_hat P)
    {C : ℝ} (h_diff : ∀ P : (shortAffine a b).Point, |h_hat P - naiveHeight P| ≤ C) :
    (∀ B : ℝ, Set.Finite {P : (shortAffine a b).Point | naiveHeight P ≤ B}) ∧
    (∀ P : (shortAffine a b).Point, h_hat P = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • P = 0) ∧
    Set.Finite {P : (shortAffine a b).Point | ∃ n : ℕ, 0 < n ∧ n • P = 0} ∧
    (∀ (S : Finset (shortAffine a b).Point),
      (∀ P : (shortAffine a b).Point, ∃ Q ∈ S, ∃ R, P - Q = 2 • R) →
      (∀ Q ∈ S, ∃ C_Q : ℝ, ∀ P : (shortAffine a b).Point, naiveHeight (P - Q) ≤ 2 * naiveHeight P + C_Q) →
      (∃ C1 : ℝ, ∀ P : (shortAffine a b).Point, 4 * naiveHeight P - C1 ≤ naiveHeight (2 • P)) →
      AddGroup.FG (shortAffine a b).Point) := by
  refine ⟨northcott_weierstrass_point a b, ?_, ?_, ?_⟩
  · exact (weierstrass_canonicalHeight_kernel_and_torsion_finite a b h_hat h_quad h_diff).1
  · exact (weierstrass_canonicalHeight_kernel_and_torsion_finite a b h_hat h_quad h_diff).2
  · intro S hcoset hshift hdouble
    exact mordell_weil_fg naiveHeight S (northcott_weierstrass_point a b) hcoset hshift hdouble

end NorthcottMordellWeil

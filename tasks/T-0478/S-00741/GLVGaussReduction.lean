namespace GLVGaussReduction

/-- A 2D integer vector `(a, b) ∈ ℤ²`. -/
structure Vec2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

/-- Integer absolute value `|x|`. -/
def iabs (x : Int) : Int :=
  if 0 ≤ x then x else -x

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs; split <;> omega

theorem iabs_bounds (x : Int) : -iabs x ≤ x ∧ x ≤ iabs x := by
  unfold iabs; split <;> omega

theorem iabs_le_iff (x B : Int) : iabs x ≤ B ↔ (-B ≤ x ∧ x ≤ B) := by
  unfold iabs; split <;> omega

theorem iabs_eq_natAbs (x : Int) : iabs x = Int.ofNat x.natAbs := by
  cases x with
  | ofNat n =>
    unfold iabs
    split
    · rfl
    · rename_i h; exact absurd (Int.natCast_nonneg n) h
  | negSucc n =>
    unfold iabs
    split
    · omega
    · rfl

/-- Squared Euclidean norm `‖v‖² = a² + b²`. -/
def normSq (v : Vec2) : Int :=
  v.a * v.a + v.b * v.b

/-- Euclidean inner product `⟨v₁, v₂⟩ = a₁ a₂ + b₁ b₂`. -/
def dot (v1 v2 : Vec2) : Int :=
  v1.a * v2.a + v1.b * v2.b

/-- 2×2 integer determinant `det(v₁, v₂) = a₁ b₂ - a₂ b₁`. -/
def det2 (v1 v2 : Vec2) : Int :=
  v1.a * v2.b - v2.a * v1.b

/-- Membership in the 2D GLV plus-kernel lattice `L = {(a, b) ∈ ℤ² : r ∣ (a + b · λ)}`. -/
def InGLVKernel (r lam : Int) (v : Vec2) : Prop :=
  r ∣ (v.a + v.b * lam)

/-- Exact integer Gauss-Lagrange reduction conditions:
    `‖v₁‖² ≤ ‖v₂‖²` and `2 |⟨v₁, v₂⟩| ≤ ‖v₁‖²`. -/
def IsGaussReduced (v1 v2 : Vec2) : Prop :=
  normSq v1 ≤ normSq v2 ∧ -(normSq v1) ≤ 2 * dot v1 v2 ∧ 2 * dot v1 v2 ≤ normSq v1

theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  rcases Int.le_total 0 t with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -t := by omega
    have hmul : 0 ≤ (-t) * (-t) := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at hmul

theorem normSq_nonneg (v : Vec2) : 0 ≤ normSq v := by
  unfold normSq
  have h1 := sq_nonneg v.a
  have h2 := sq_nonneg v.b
  omega

/-- Exact 2D Lagrange identity: `‖v₁‖² · ‖v₂‖² = ⟨v₁, v₂⟩² + det(v₁, v₂)²`. -/
theorem lagrange_identity (v1 v2 : Vec2) :
    normSq v1 * normSq v2 = dot v1 v2 * dot v1 v2 + det2 v1 v2 * det2 v1 v2 := by
  unfold normSq dot det2
  grind

/-- Theorem 1 (Full-kernel spanning):
    For any `r > 0`, `λ ∈ ℤ`, and two plus-kernel vectors `v₁, v₂ ∈ L` with `|det(v₁, v₂)| = r`
    (i.e. `det(v₁, v₂) = r ∨ det(v₁, v₂) = -r`), every vector `w ∈ L` is an integer linear
    combination `w = u₁ v₁ + u₂ v₂`. -/
theorem glv_kernel_spans
    (r lam : Int) (hr : 0 < r) (v1 v2 w : Vec2)
    (hv1 : InGLVKernel r lam v1) (hv2 : InGLVKernel r lam v2)
    (hdet : det2 v1 v2 = r ∨ det2 v1 v2 = -r)
    (hw : InGLVKernel r lam w) :
    ∃ u1 u2 : Int, w.a = u1 * v1.a + u2 * v2.a ∧ w.b = u1 * v1.b + u2 * v2.b := by
  rcases hv1 with ⟨k1, hk1⟩
  rcases hv2 with ⟨k2, hk2⟩
  rcases hw with ⟨kw, hkw⟩
  have hnum1 : w.a * v2.b - w.b * v2.a = r * (kw * v2.b - w.b * k2) := by
    have h1 : w.a = r * kw - w.b * lam := by omega
    have h2 : v2.a = r * k2 - v2.b * lam := by omega
    rw [h1, h2]
    grind
  have hnum2 : v1.a * w.b - v1.b * w.a = r * (k1 * w.b - v1.b * kw) := by
    have h1 : v1.a = r * k1 - v1.b * lam := by omega
    have h2 : w.a = r * kw - w.b * lam := by omega
    rw [h1, h2]
    grind
  have hcramerA : det2 v1 v2 * w.a =
      (w.a * v2.b - w.b * v2.a) * v1.a + (v1.a * w.b - v1.b * w.a) * v2.a := by
    unfold det2; grind
  have hcramerB : det2 v1 v2 * w.b =
      (w.a * v2.b - w.b * v2.a) * v1.b + (v1.a * w.b - v1.b * w.a) * v2.b := by
    unfold det2; grind
  have hrNe : r ≠ 0 := by omega
  rcases hdet with hpos | hneg
  · refine ⟨kw * v2.b - w.b * k2, k1 * w.b - v1.b * kw, ?_, ?_⟩
    · apply Int.eq_of_mul_eq_mul_left hrNe
      rw [← hpos, hcramerA, hnum1, hnum2]
      grind
    · apply Int.eq_of_mul_eq_mul_left hrNe
      rw [← hpos, hcramerB, hnum1, hnum2]
      grind
  · refine ⟨-(kw * v2.b - w.b * k2), -(k1 * w.b - v1.b * kw), ?_, ?_⟩
    · apply Int.eq_of_mul_eq_mul_left hrNe
      have htmp : (-r) * w.a = r * (-(kw * v2.b - w.b * k2) * v1.a + -(k1 * w.b - v1.b * kw) * v2.a) * (-1) := by
        rw [← hneg, hcramerA, hnum1, hnum2]
        grind
      grind
    · apply Int.eq_of_mul_eq_mul_left hrNe
      have htmp : (-r) * w.b = r * (-(kw * v2.b - w.b * k2) * v1.b + -(k1 * w.b - v1.b * kw) * v2.b) * (-1) := by
        rw [← hneg, hcramerB, hnum1, hnum2]
        grind
      grind

/-- Theorem 2 (Exact Gauss-Lagrange shortest-vector norm bound):
    If `(v₁, v₂)` is Gauss-reduced with `|det(v₁, v₂)| = r`, then
    `3 * (a₁² + b₁²)² ≤ 4 * r²`. -/
theorem gauss_lagrange_bound
    (r : Int) (v1 v2 : Vec2)
    (hgauss : IsGaussReduced v1 v2)
    (hdet : det2 v1 v2 = r ∨ det2 v1 v2 = -r) :
    3 * (normSq v1 * normSq v1) ≤ 4 * (r * r) := by
  rcases hgauss with ⟨hle, hdLow, hdHigh⟩
  have hn1 : 0 ≤ normSq v1 := normSq_nonneg v1
  have hlag := lagrange_identity v1 v2
  have hdetSq : det2 v1 v2 * det2 v1 v2 = r * r := by
    rcases hdet with hpos | hneg
    · rw [hpos]
    · rw [hneg, Int.neg_mul_neg]
  have hN12 : normSq v1 * normSq v1 ≤ normSq v1 * normSq v2 :=
    Int.mul_le_mul_of_nonneg_left hle hn1
  have hDsq : 4 * (dot v1 v2 * dot v1 v2) ≤ normSq v1 * normSq v1 := by
    have hdiff : normSq v1 * normSq v1 - 4 * (dot v1 v2 * dot v1 v2) =
        (normSq v1 - 2 * dot v1 v2) * (normSq v1 + 2 * dot v1 v2) := by
      grind
    have hge0 : 0 ≤ (normSq v1 - 2 * dot v1 v2) * (normSq v1 + 2 * dot v1 v2) :=
      Int.mul_nonneg (by omega) (by omega)
    omega
  rw [hdetSq] at hlag
  omega

/-- Exact integer half-up rounding `⌊(2·num + den) / (2·den)⌋` for `den > 0`. -/
def roundHalfUp (num den : Int) : Int :=
  (2 * num + den) / (2 * den)

/-- Exact rounding error bound: for `den > 0`, `|2 · (num - roundHalfUp(num, den) · den)| ≤ den`. -/
theorem roundHalfUp_error (num den : Int) (hden : 0 < den) :
    -den ≤ 2 * (num - roundHalfUp num den * den) ∧
      2 * (num - roundHalfUp num den * den) ≤ den := by
  unfold roundHalfUp
  have h2d : 0 < 2 * den := by omega
  have hdm : (2 * den) * ((2 * num + den) / (2 * den)) + (2 * num + den) % (2 * den) = 2 * num + den :=
    Int.mul_ediv_add_emod (2 * num + den) (2 * den)
  have hmodLo : 0 ≤ (2 * num + den) % (2 * den) := Int.emod_nonneg _ (by omega)
  have hmodHi : (2 * num + den) % (2 * den) < 2 * den := Int.emod_lt_of_pos _ h2d
  have hmul : 2 * ((2 * num + den) / (2 * den) * den) =
      2 * den * ((2 * num + den) / (2 * den)) := by
    grind
  omega

/-- GLV half-up rounding scalar decomposition `(k₁, k₂)` of `n` using basis `(v₁, v₂)`. -/
def glvDecompose (v1 v2 : Vec2) (n : Int) : Vec2 :=
  let d := det2 v1 v2
  let sgn : Int := if 0 < d then 1 else -1
  let den := sgn * d
  let c1 := roundHalfUp (sgn * n * v2.b) den
  let c2 := roundHalfUp (sgn * (-n * v1.b)) den
  ⟨n - c1 * v1.a - c2 * v2.a, -(c1 * v1.b + c2 * v2.b)⟩

/-- Helper lemma: if `|e| ≤ d` and `x` is any integer, then `|e * x| ≤ d * |x|`. -/
theorem mul_iabs_le_of_bounds (e d x : Int) (heLo : -d ≤ e) (heHi : e ≤ d) :
    -(d * iabs x) ≤ e * x ∧ e * x ≤ d * iabs x := by
  unfold iabs
  split
  · rename_i hxpos
    constructor
    · have h1 := Int.mul_le_mul_of_nonneg_right heLo hxpos
      simpa [Int.neg_mul] using h1
    · exact Int.mul_le_mul_of_nonneg_right heHi hxpos
  · rename_i hxneg
    have hnx : 0 ≤ -x := by omega
    constructor
    · have h1 := Int.mul_le_mul_of_nonneg_right heHi hnx
      have h2 : e * (-x) = -(e * x) := Int.mul_neg e x
      omega
    · have h1 := Int.mul_le_mul_of_nonneg_right heLo hnx
      have h2 : (-d) * (-x) = d * x := Int.neg_mul_neg d x
      have h3 : e * (-x) = -(e * x) := Int.mul_neg e x
      have h4 : d * (-x) = -(d * x) := Int.mul_neg d x
      omega

/-- Theorem 3a (Exact GLV decomposition congruence):
    For any `v₁, v₂ ∈ L`, the half-up rounding decomposition `(k₁, k₂) = glvDecompose v₁ v₂ n`
    satisfies `r ∣ (k₁ + k₂ · λ - n)`, i.e. `k₁ + k₂ · λ ≡ n (mod r)`. -/
theorem glvDecompose_congruence
    (r lam n : Int) (v1 v2 : Vec2)
    (hv1 : InGLVKernel r lam v1) (hv2 : InGLVKernel r lam v2) :
    let k := glvDecompose v1 v2 n
    r ∣ (k.a + k.b * lam - n) := by
  rcases hv1 with ⟨m1, hm1⟩
  rcases hv2 with ⟨m2, hm2⟩
  dsimp only [glvDecompose]
  let d := det2 v1 v2
  let sgn : Int := if 0 < d then 1 else -1
  let den := sgn * d
  let c1 := roundHalfUp (sgn * n * v2.b) den
  let c2 := roundHalfUp (sgn * (-n * v1.b)) den
  refine ⟨-(c1 * m1 + c2 * m2), ?_⟩
  have h1 : v1.a + v1.b * lam = r * m1 := hm1
  have h2 : v2.a + v2.b * lam = r * m2 := hm2
  grind

/-- Theorem 3b (Exact coordinate `L₁` and `L₂` bounds for half-up rounding GLV decomposition):
    When `|det(v₁, v₂)| = r > 0`, the decomposed scalar `(k₁, k₂) = glvDecompose v₁ v₂ n` satisfies:
    (1) `2 |k₁| ≤ |a₁| + |a₂|` and `2 |k₂| ≤ |b₁| + |b₂|`,
    (2) `4 (k₁² + k₂²) ≤ ‖v₁‖² + 2 |⟨v₁, v₂⟩| + ‖v₂‖²`. -/
theorem glvDecompose_bounds
    (r n : Int) (hr : 0 < r) (v1 v2 : Vec2)
    (hdet : det2 v1 v2 = r ∨ det2 v1 v2 = -r) :
    let k := glvDecompose v1 v2 n
    2 * iabs k.a ≤ iabs v1.a + iabs v2.a ∧
      2 * iabs k.b ≤ iabs v1.b + iabs v2.b ∧
      4 * normSq k ≤ normSq v1 + 2 * iabs (dot v1 v2) + normSq v2 := by
  dsimp only [glvDecompose]
  let d := det2 v1 v2
  let sgn : Int := if 0 < d then 1 else -1
  let den := sgn * d
  have hden_eq : den = r := by
    rcases hdet with hpos | hneg
    · have hgt : 0 < d := by rw [show d = r from hpos]; exact hr
      have hs : sgn = 1 := by dsimp only [sgn]; split <;> omega
      change sgn * d = r
      rw [hs, Int.one_mul]
      exact hpos
    · have hngt : ¬ (0 < d) := by
        change ¬ (0 < det2 v1 v2)
        rw [hneg]; omega
      have hs : sgn = -1 := by dsimp only [sgn]; split <;> omega
      change sgn * d = r
      rw [hs]
      change (-1) * det2 v1 v2 = r
      rw [hneg]; omega
  have hden_pos : 0 < den := by rw [hden_eq]; exact hr
  let c1 := roundHalfUp (sgn * n * v2.b) den
  let c2 := roundHalfUp (sgn * (-n * v1.b)) den
  let e1 := sgn * n * v2.b - c1 * den
  let e2 := sgn * (-n * v1.b) - c2 * den
  have he1 := roundHalfUp_error (sgn * n * v2.b) den hden_pos
  have he2 := roundHalfUp_error (sgn * (-n * v1.b)) den hden_pos
  have he1Lo : -den ≤ 2 * e1 := he1.1
  have he1Hi : 2 * e1 ≤ den := he1.2
  have he2Lo : -den ≤ 2 * e2 := he2.1
  have he2Hi : 2 * e2 ≤ den := he2.2
  have hk1_eq : den * (n - c1 * v1.a - c2 * v2.a) = e1 * v1.a + e2 * v2.a := by
    have hd_def : den = sgn * (v1.a * v2.b - v2.a * v1.b) := rfl
    change den * (n - c1 * v1.a - c2 * v2.a) =
      (sgn * n * v2.b - c1 * den) * v1.a + (sgn * (-n * v1.b) - c2 * den) * v2.a
    grind
  have hk2_eq : den * (-(c1 * v1.b + c2 * v2.b)) = e1 * v1.b + e2 * v2.b := by
    change den * (-(c1 * v1.b + c2 * v2.b)) =
      (sgn * n * v2.b - c1 * den) * v1.b + (sgn * (-n * v1.b) - c2 * den) * v2.b
    grind
  have hb1a := mul_iabs_le_of_bounds (2 * e1) den v1.a he1Lo he1Hi
  have hb2a := mul_iabs_le_of_bounds (2 * e2) den v2.a he2Lo he2Hi
  have hb1b := mul_iabs_le_of_bounds (2 * e1) den v1.b he1Lo he1Hi
  have hb2b := mul_iabs_le_of_bounds (2 * e2) den v2.b he2Lo he2Hi
  have h2k1_scaled :
      -(den * (iabs v1.a + iabs v2.a)) ≤ den * (2 * (n - c1 * v1.a - c2 * v2.a)) ∧
      den * (2 * (n - c1 * v1.a - c2 * v2.a)) ≤ den * (iabs v1.a + iabs v2.a) := by
    have heq : den * (2 * (n - c1 * v1.a - c2 * v2.a)) = 2 * e1 * v1.a + 2 * e2 * v2.a := by
      grind
    rw [heq]
    have hmul : den * (iabs v1.a + iabs v2.a) = den * iabs v1.a + den * iabs v2.a :=
      Int.mul_add _ _ _
    omega
  have h2k2_scaled :
      -(den * (iabs v1.b + iabs v2.b)) ≤ den * (2 * (-(c1 * v1.b + c2 * v2.b))) ∧
      den * (2 * (-(c1 * v1.b + c2 * v2.b))) ≤ den * (iabs v1.b + iabs v2.b) := by
    have heq : den * (2 * (-(c1 * v1.b + c2 * v2.b))) = 2 * e1 * v1.b + 2 * e2 * v2.b := by
      grind
    rw [heq]
    have hmul : den * (iabs v1.b + iabs v2.b) = den * iabs v1.b + den * iabs v2.b :=
      Int.mul_add _ _ _
    omega
  have cancel_le : ∀ x y : Int, den * x ≤ den * y → x ≤ y := by
    intro x y hxy
    by_cases hle : x ≤ y
    · exact hle
    · have h1 : 0 < den * (x - y) := Int.mul_pos hden_pos (by omega)
      have h2 : den * (x - y) = den * x - den * y := Int.mul_sub _ _ _
      omega
  have hL1a : 2 * iabs (n - c1 * v1.a - c2 * v2.a) ≤ iabs v1.a + iabs v2.a := by
    have hlo : -(iabs v1.a + iabs v2.a) ≤ 2 * (n - c1 * v1.a - c2 * v2.a) := by
      apply cancel_le
      have hneg : den * (-(iabs v1.a + iabs v2.a)) = -(den * (iabs v1.a + iabs v2.a)) :=
        Int.mul_neg _ _
      rw [hneg]
      exact h2k1_scaled.1
    have hhi : 2 * (n - c1 * v1.a - c2 * v2.a) ≤ iabs v1.a + iabs v2.a :=
      cancel_le _ _ h2k1_scaled.2
    have hba := iabs_bounds (n - c1 * v1.a - c2 * v2.a)
    have hiff := (iabs_le_iff (2 * (n - c1 * v1.a - c2 * v2.a)) (iabs v1.a + iabs v2.a)).mpr ⟨hlo, hhi⟩
    unfold iabs at hiff ⊢
    split at hiff <;> split <;> omega
  have hL1b : 2 * iabs (-(c1 * v1.b + c2 * v2.b)) ≤ iabs v1.b + iabs v2.b := by
    have hlo : -(iabs v1.b + iabs v2.b) ≤ 2 * (-(c1 * v1.b + c2 * v2.b)) := by
      apply cancel_le
      have hneg : den * (-(iabs v1.b + iabs v2.b)) = -(den * (iabs v1.b + iabs v2.b)) :=
        Int.mul_neg _ _
      rw [hneg]
      exact h2k2_scaled.1
    have hhi : 2 * (-(c1 * v1.b + c2 * v2.b)) ≤ iabs v1.b + iabs v2.b :=
      cancel_le _ _ h2k2_scaled.2
    have hiff := (iabs_le_iff (2 * (-(c1 * v1.b + c2 * v2.b))) (iabs v1.b + iabs v2.b)).mpr ⟨hlo, hhi⟩
    unfold iabs at hiff ⊢
    split at hiff <;> split <;> omega
  have hL2 : 4 * normSq ⟨n - c1 * v1.a - c2 * v2.a, -(c1 * v1.b + c2 * v2.b)⟩ ≤
      normSq v1 + 2 * iabs (dot v1 v2) + normSq v2 := by
    have hdenSq_pos : 0 < den * den := Int.mul_pos hden_pos hden_pos
    have hexpand :
        (den * den) * (4 * normSq ⟨n - c1 * v1.a - c2 * v2.a, -(c1 * v1.b + c2 * v2.b)⟩) =
          (2 * e1) * (2 * e1) * normSq v1 +
            2 * ((2 * e1) * (2 * e2) * dot v1 v2) +
            (2 * e2) * (2 * e2) * normSq v2 := by
      unfold normSq dot
      grind
    have he1sq : (2 * e1) * (2 * e1) ≤ den * den := by
      have h1 : 0 ≤ (den - 2 * e1) * (den + 2 * e1) := Int.mul_nonneg (by omega) (by omega)
      grind
    have he2sq : (2 * e2) * (2 * e2) ≤ den * den := by
      have h1 : 0 ≤ (den - 2 * e2) * (den + 2 * e2) := Int.mul_nonneg (by omega) (by omega)
      grind
    have ht1 : (2 * e1) * (2 * e1) * normSq v1 ≤ (den * den) * normSq v1 :=
      Int.mul_le_mul_of_nonneg_right he1sq (normSq_nonneg v1)
    have ht2 : (2 * e2) * (2 * e2) * normSq v2 ≤ (den * den) * normSq v2 :=
      Int.mul_le_mul_of_nonneg_right he2sq (normSq_nonneg v2)
    have he12_bounds : -(den * den) ≤ (2 * e1) * (2 * e2) ∧ (2 * e1) * (2 * e2) ≤ den * den := by
      have hb := mul_iabs_le_of_bounds (2 * e1) den (2 * e2) he1Lo he1Hi
      have habs : iabs (2 * e2) ≤ den := (iabs_le_iff (2 * e2) den).mpr ⟨he2Lo, he2Hi⟩
      have hmul : den * iabs (2 * e2) ≤ den * den :=
        Int.mul_le_mul_of_nonneg_left habs (by omega)
      omega
    have htCross : (2 * e1) * (2 * e2) * dot v1 v2 ≤ (den * den) * iabs (dot v1 v2) :=
      (mul_iabs_le_of_bounds ((2 * e1) * (2 * e2)) (den * den) (dot v1 v2) he12_bounds.1 he12_bounds.2).2
    have hscaled :
        (den * den) * (4 * normSq ⟨n - c1 * v1.a - c2 * v2.a, -(c1 * v1.b + c2 * v2.b)⟩) ≤
          (den * den) * (normSq v1 + 2 * iabs (dot v1 v2) + normSq v2) := by
      rw [hexpand]
      have hdist : (den * den) * (normSq v1 + 2 * iabs (dot v1 v2) + normSq v2) =
          (den * den) * normSq v1 + 2 * ((den * den) * iabs (dot v1 v2)) + (den * den) * normSq v2 := by
        grind
      omega
    have cancel_sq : ∀ x y : Int, (den * den) * x ≤ (den * den) * y → x ≤ y := by
      intro x y hxy
      by_cases hle : x ≤ y
      · exact hle
      · have h1 : 0 < (den * den) * (x - y) := Int.mul_pos hdenSq_pos (by omega)
        have h2 : (den * den) * (x - y) = (den * den) * x - (den * den) * y := Int.mul_sub _ _ _
        omega
    exact cancel_sq _ _ hscaled
  exact ⟨hL1a, hL1b, hL2⟩

/-- Corollary: for a Gauss-reduced basis `(v₁, v₂)` with `|det| = r > 0`,
    the half-up rounding decomposition satisfies `4 · ‖k‖² ≤ 2 · ‖v₁‖² + ‖v₂‖²`. -/
theorem glvDecompose_gauss_norm_bound
    (r n : Int) (hr : 0 < r) (v1 v2 : Vec2)
    (hgauss : IsGaussReduced v1 v2)
    (hdet : det2 v1 v2 = r ∨ det2 v1 v2 = -r) :
    4 * normSq (glvDecompose v1 v2 n) ≤ 2 * normSq v1 + normSq v2 := by
  have hL2 := (glvDecompose_bounds r n hr v1 v2 hdet).2.2
  rcases hgauss with ⟨_, hdLow, hdHigh⟩
  have h2abs : 2 * iabs (dot v1 v2) ≤ normSq v1 := by
    have hiff := (iabs_le_iff (2 * dot v1 v2) (normSq v1)).mpr ⟨hdLow, hdHigh⟩
    unfold iabs at hiff ⊢
    split at hiff <;> split <;> omega
  omega

end GLVGaussReduction

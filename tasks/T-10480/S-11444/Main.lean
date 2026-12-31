import Mathlib.Tactic

namespace ECDLP.R1009

-- T-10480: Sextic-Twist Primitive-Class Forcing and Free G₆ Action (ECDLP.R1009.H1)

def OnE {R : Type*} [CommRing R] (b x y : R) : Prop := y ^ 2 = x ^ 3 + b

def isSquare {R : Type*} [CommRing R] (b : R) : Prop := ∃ y₀, b = y₀ ^ 2

def isCube {R : Type*} [CommRing R] (b : R) : Prop := ∃ c, b = c ^ 3

def negP {R : Type*} [Neg R] (P : R × R) : R × R := (P.1, -P.2)

def phi {R : Type*} [CommRing R] (β : R) (P : R × R) : R × R := (β * P.1, P.2)

def phi2 {R : Type*} [CommRing R] (β : R) (P : R × R) : R × R := (β ^ 2 * P.1, P.2)

def negPhi {R : Type*} [CommRing R] [Neg R] (β : R) (P : R × R) : R × R := (β * P.1, -P.2)

def negPhi2 {R : Type*} [CommRing R] [Neg R] (β : R) (P : R × R) : R × R := (β ^ 2 * P.1, -P.2)

def double {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (b x y : K) (hy : y ≠ 0) : K × K :=
  ( ((3 : K) * x ^ 2 / (2 * y)) ^ 2 - 2 * x,
    ((3 : K) * x ^ 2 / (2 * y)) * (x - (((3 : K) * x ^ 2 / (2 * y)) ^ 2 - 2 * x)) - y )

def isNontrivialG6 {K : Type*} [CommRing K] [Neg K] (β : K)
    (g : K × K → K × K) : Prop :=
  g = phi β ∨ g = phi2 β ∨ g = (negP : K × K → K × K) ∨ g = negPhi β ∨ g = negPhi2 β

-- Part (1): if b = y₀² then (0, y₀) ∈ E_b (and y₀ ≠ 0 when b ≠ 0).

theorem onE_of_sq {K : Type*} [Field K] {b y₀ : K} (hb : b = y₀ ^ 2) : OnE b 0 y₀ := by
  rw [OnE]
  rw [hb]
  <;> ring

theorem sq_point_y_ne_zero {K : Type*} [Field K] {b y₀ : K} (hb : b = y₀ ^ 2)
    (hb_ne : b ≠ 0) : y₀ ≠ 0 := by
  intro hy₀
  rw [hy₀] at hb
  norm_num at hb ⊢
  <;> contradiction

-- b and y₀ are explicit to avoid implicit argument inference issues
theorem double_sq_point_eq_neg {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (b y₀ : K)
    (hb : b = y₀ ^ 2) (hb_ne : b ≠ 0) (hy₀ : y₀ ≠ 0) :
    double h2 b 0 y₀ hy₀ = negP (0, y₀) := by
  have h₄ : (2 * y₀ : K) ≠ 0 := by exact mul_ne_zero h2 hy₀
  dsimp [double, negP]
  <;>
  apply Prod.ext <;>
  (try
    {
      field_simp [h₄] <;>
      ring_nf <;>
      norm_num <;>
      linarith
    })

-- Part (2): if b = c³ then (-c, 0) ∈ E_b, and it is its own negative (2-torsion).

theorem onE_of_cube {K : Type*} [CommRing K] {b c : K} (hb : b = c ^ 3) : OnE b (-c) 0 := by
  rw [OnE]
  rw [hb]
  ring

theorem cube_point_own_negative {K : Type*} [Field K] {c : K} :
    negP ((-c : K), 0) = ((-c : K), 0) := by
  simp [negP]
  <;> ring

-- β ≠ 1 and β² ≠ 1 (requires char K ≠ 3).

theorem beta_ne_one {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {β : K}
    (hβ : β ^ 2 + β + 1 = 0) : β ≠ 1 := by
  intro hβ₁
  have h₂ : (3 : K) = 0 := by
    have h₄ : β = 1 := hβ₁
    rw [h₄] at hβ
    norm_num at hβ ⊢
    exact hβ
  exact h3 h₂

theorem beta_sq_ne_one {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {β : K}
    (hβ : β ^ 2 + β + 1 = 0) : β ^ 2 ≠ 1 := by
  intro h
  have h₁ : β ^ 2 = 1 := h
  -- From β² = 1 and β² + β + 1 = 0: 1 + β + 1 = 0, so 2 + β = 0, so β = -2
  have h₂ : (2 : K) + β = 0 := by
    have h₃ : (1 : K) + β + 1 = 0 := by
      calc
        (1 : K) + β + 1 = β ^ 2 + β + 1 := by rw [h₁]
        _ = 0 := hβ
    calc
      (2 : K) + β = 1 + 1 + β := by ring
      _ = 1 + β + 1 := by ring
      _ = 0 := h₃
  -- From 2 + β = 0, derive β = -2
  have h₃ : β = -2 := by
    have h₄ : β + 2 = 0 := by
      calc
        β + 2 = 2 + β := by ring
        _ = 0 := h₂
    have h₅ : β - (-2 : K) = 0 := by
      calc
        β - (-2 : K) = β + 2 := by ring
        _ = 0 := h₄
    apply eq_of_sub_eq_zero
    exact h₅
  -- Substitute β = -2 into β² + β + 1 = 0: (-2)² + (-2) + 1 = 4 - 2 + 1 = 3 = 0
  have h₄ : (3 : K) = 0 := by
    calc
      (3 : K) = (-2 : K) ^ 2 + (-2 : K) + 1 := by norm_num
      _ = β ^ 2 + β + 1 := by rw [h₃] <;> ring
      _ = 0 := hβ
  exact h3 h₄

-- Fixed points of nontrivial G₆ elements force x = 0 and/or y = 0.

theorem phi_fixes_imp_x_zero {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {β x y : K}
    (hβ : β ^ 2 + β + 1 = 0) (h : phi β (x, y) = (x, y)) : x = 0 := by
  have h₁ : (β * x, y) = (x, y) := by
    dsimp [phi] at h
    exact h
  have h₂ : β * x = x := by
    calc
      β * x = (β * x, y).1 := rfl
      _ = (x, y).1 := by rw [h₁]
      _ = x := rfl
  have h₃ : (β - 1) * x = 0 := by
    have h₄ : β * x - x = 0 := by rw [h₂] <;> ring
    have h₅ : (β - 1) * x = β * x - x := by ring
    calc
      (β - 1) * x = β * x - x := by rw [h₅]
      _ = 0 := by rw [h₄]
  have h₄ : β ≠ 1 := beta_ne_one h3 hβ
  have h₅ : (β - 1 : K) ≠ 0 := by
    intro h₅'
    apply h₄
    have h₅'' : β = 1 := by
      calc
        β = (β - 1) + 1 := by ring
        _ = 0 + 1 := by rw [h₅']
        _ = 1 := by norm_num
    exact h₅''
  have h₆ : x = 0 := by
    apply mul_left_cancel₀ h₅
    simp [h₃, mul_zero]
  exact h₆

theorem phi2_fixes_imp_x_zero {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {β x y : K}
    (hβ : β ^ 2 + β + 1 = 0) (h : phi2 β (x, y) = (x, y)) : x = 0 := by
  have h₁ : (β ^ 2 * x, y) = (x, y) := by
    dsimp [phi2] at h
    exact h
  have h₂ : β ^ 2 * x = x := by
    calc
      β ^ 2 * x = (β ^ 2 * x, y).1 := rfl
      _ = (x, y).1 := by rw [h₁]
      _ = x := rfl
  have h₃ : (β ^ 2 - 1) * x = 0 := by
    have h₄ : β ^ 2 * x - x = 0 := by rw [h₂] <;> ring
    have h₅ : (β ^ 2 - 1) * x = β ^ 2 * x - x := by ring
    calc
      (β ^ 2 - 1) * x = β ^ 2 * x - x := by rw [h₅]
      _ = 0 := by rw [h₄]
  have h₄ : β ^ 2 ≠ 1 := beta_sq_ne_one h3 hβ
  have h₅ : (β ^ 2 - 1 : K) ≠ 0 := by
    intro h₅'
    apply h₄
    have h₅'' : β ^ 2 = 1 := by
      calc
        β ^ 2 = (β ^ 2 - 1) + 1 := by ring
        _ = 0 + 1 := by rw [h₅']
        _ = 1 := by norm_num
    exact h₅''
  have h₆ : x = 0 := by
    apply mul_left_cancel₀ h₅
    simp [h₃, mul_zero]
  exact h₆

theorem negP_fixes_imp_y_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {x y : K}
    (h : negP (x, y) = (x, y)) : y = 0 := by
  have h₁ : (x, -y) = (x, y) := by
    dsimp [negP] at h
    exact h
  have h₂ : -y = y := by
    calc
      -y = (x, -y).2 := rfl
      _ = (x, y).2 := by rw [h₁]
      _ = y := rfl
  have h₃ : (2 : K) * y = 0 := by
    calc
      (2 : K) * y = y + y := by ring
      _ = y - (-y) := by ring
      _ = 0 := by rw [h₂] <;> ring
  have h₄ : y = 0 := by
    apply mul_left_cancel₀ h2
    simp [h₃, mul_zero]
  exact h₄

theorem negPhi_fixes_imp_x_y_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {β x y : K} (hβ : β ^ 2 + β + 1 = 0) (h : negPhi β (x, y) = (x, y)) : x = 0 ∧ y = 0 := by
  have h₁ : (β * x, -y) = (x, y) := by
    dsimp [negPhi] at h
    exact h
  have h₂ : β * x = x := by
    calc
      β * x = (β * x, -y).1 := rfl
      _ = (x, y).1 := by rw [h₁]
      _ = x := rfl
  have h₃ : -y = y := by
    calc
      -y = (β * x, -y).2 := rfl
      _ = (x, y).2 := by rw [h₁]
      _ = y := rfl
  have h₄ : x = 0 := by
    have h₅ : β ≠ 1 := beta_ne_one h3 hβ
    have h₆ : (β - 1 : K) ≠ 0 := by
      intro h₆'
      apply h₅
      have h₆'' : β = 1 := by
        calc
          β = (β - 1) + 1 := by ring
          _ = 0 + 1 := by rw [h₆']
          _ = 1 := by norm_num
      exact h₆''
    have h₇ : (β - 1) * x = 0 := by
      have h₈ : β * x - x = 0 := by rw [h₂] <;> ring
      have h₉ : (β - 1) * x = β * x - x := by ring
      calc
        (β - 1) * x = β * x - x := by rw [h₉]
        _ = 0 := by rw [h₈]
    have h₈ : x = 0 := by
      apply mul_left_cancel₀ h₆
      simp [h₇, mul_zero]
    exact h₈
  have h₅ : y = 0 := by
    have h₆ : (2 : K) * y = 0 := by
      calc
        (2 : K) * y = y + y := by ring
        _ = y - (-y) := by ring
        _ = 0 := by rw [h₃] <;> ring
    apply mul_left_cancel₀ h2
    simp [h₆, mul_zero]
  exact ⟨h₄, h₅⟩

theorem negPhi2_fixes_imp_x_y_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {β x y : K} (hβ : β ^ 2 + β + 1 = 0) (h : negPhi2 β (x, y) = (x, y)) : x = 0 ∧ y = 0 := by
  have h₁ : (β ^ 2 * x, -y) = (x, y) := by
    dsimp [negPhi2] at h
    exact h
  have h₂ : β ^ 2 * x = x := by
    calc
      β ^ 2 * x = (β ^ 2 * x, -y).1 := rfl
      _ = (x, y).1 := by rw [h₁]
      _ = x := rfl
  have h₃ : x = 0 := by
    have h₄ : β ^ 2 ≠ 1 := beta_sq_ne_one h3 hβ
    have h₅ : (β ^ 2 - 1 : K) ≠ 0 := by
      intro h₅'
      apply h₄
      have h₅'' : β ^ 2 = 1 := by
        calc
          β ^ 2 = (β ^ 2 - 1) + 1 := by ring
          _ = 0 + 1 := by rw [h₅']
          _ = 1 := by norm_num
      exact h₅''
    have h₆ : (β ^ 2 - 1) * x = 0 := by
      have h₇ : β ^ 2 * x - x = 0 := by rw [h₂] <;> ring
      have h₈ : (β ^ 2 - 1) * x = β ^ 2 * x - x := by ring
      calc
        (β ^ 2 - 1) * x = β ^ 2 * x - x := by rw [h₈]
        _ = 0 := by rw [h₇]
    have h₇ : x = 0 := by
      apply mul_left_cancel₀ h₅
      simp [h₆, mul_zero]
    exact h₇
  have h₄ : -y = y := by
    calc
      -y = (β ^ 2 * x, -y).2 := rfl
      _ = (x, y).2 := by rw [h₁]
      _ = y := rfl
  have h₅ : y = 0 := by
    have h₆ : (2 : K) * y = 0 := by
      calc
        (2 : K) * y = y + y := by ring
        _ = y - (-y) := by ring
        _ = 0 := by rw [h₄] <;> ring
    apply mul_left_cancel₀ h2
    simp [h₆, mul_zero]
  exact ⟨h₃, h₅⟩

-- Part (3): b neither square nor cube ⇒ every affine point has x ≠ 0 and y ≠ 0.

theorem x_ne_zero_of_not_square {K : Type*} [Field K] {b x y : K} (hP : OnE b x y)
    (hs : ¬ isSquare b) (hx : x = 0) : False := by
  have h : b = y ^ 2 := by
    rw [OnE] at hP
    rw [hx] at hP
    ring_nf at hP ⊢
    -- hP : y² = b, so b = y² by symmetry
    exact hP.symm
  -- b = y², so b is a square, contradicting hs
  have h₂ : isSquare b := by
    refine' ⟨y, _⟩
    exact h
  exact hs h₂

theorem y_ne_zero_of_not_cube {K : Type*} [Field K] {b x y : K} (hP : OnE b x y)
    (hc : ¬ isCube b) (hy : y = 0) : False := by
  have h : b = (-x) ^ 3 := by
    have h₁ : y ^ 2 = x ^ 3 + b := by
      dsimp [OnE] at hP
      exact hP
    rw [hy] at h₁
    norm_num at h₁
    -- h₁ : 0 = x ^ 3 + b
    have h₂ : b = -x ^ 3 := by
      have h₃ : x ^ 3 + b = 0 := by exact h₁.symm
      have h₄ : b = -x ^ 3 := by
        apply eq_of_sub_eq_zero
        calc
          b - -x ^ 3 = b + x ^ 3 := by ring
          _ = x ^ 3 + b := by ring
          _ = 0 := h₃
      exact h₄
    -- (-x)³ = -x³ by ring identity
    have h₃ : (-x : K) ^ 3 = -x ^ 3 := by ring
    calc
      b = -x ^ 3 := by rw [h₂]
      _ = (-x : K) ^ 3 := by exact h₃.symm
  -- b = (-x)³, so b is a cube, contradicting hc
  have h₂ : isCube b := by
    refine' ⟨-x, _⟩
    exact h
  exact hc h₂

theorem affine_coords_nonzero {K : Type*} [Field K] {b x y : K} (hP : OnE b x y)
    (hs : ¬ isSquare b) (hc : ¬ isCube b) : x ≠ 0 ∧ y ≠ 0 := by
  have h₁ : x ≠ 0 := by
    intro hx
    have h₂ : x = 0 := hx
    exact x_ne_zero_of_not_square hP hs h₂
  have h₂ : y ≠ 0 := by
    intro hy
    have h₃ : y = 0 := hy
    exact y_ne_zero_of_not_cube hP hc h₃
  exact ⟨h₁, h₂⟩

-- Part (4): free G₆-action on E_b(K) \ {𝒪}.

-- Inlined proof of g6_free to avoid implicit argument inference issues

-- Target contract `ECDLP.R1009.H1`.

def H1 (K : Type*) [Field K] : Prop :=
  ∀ (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (b β : K),
    (hβ : β ^ 2 + β + 1 = 0) → (hb_ne : b ≠ 0) →
    ( (∀ y₀, (hb_sq : b = y₀ ^ 2) → OnE b 0 y₀ ∧ y₀ ≠ 0 ∧
          double h2 b 0 y₀ (sq_point_y_ne_zero hb_sq hb_ne) = negP (0, y₀)) ∧      -- 3-torsion
      (∀ c, b = c ^ 3 → OnE b (-c) 0 ∧ negP ((-c : K), 0) = ((-c : K), 0)) ∧    -- 2-torsion
      (¬ isSquare b → ¬ isCube b → ∀ {x y}, OnE b x y → x ≠ 0 ∧ y ≠ 0) ∧        -- non-vanishing
      (¬ isSquare b → ¬ isCube b →                                                  -- free G₆-action
        ∀ {g : K × K → K × K} (hg : isNontrivialG6 β g) {x y},
          OnE b x y → g (x, y) ≠ (x, y)) )

theorem h1_proof {K : Type*} [Field K] : H1 K := by
  intro h2 h3 b β hβ hb_ne
  constructor
  · -- (1) square forcing ⇒ (0, y₀) ∈ E_b is rational 3-torsion (2·P = -P)
    intro y₀ hb_sq
    have hy₀ : y₀ ≠ 0 := sq_point_y_ne_zero hb_sq hb_ne
    have hP : OnE b 0 y₀ := onE_of_sq hb_sq
    have h₂ : double h2 b 0 y₀ hy₀ = negP (0, y₀) :=
      double_sq_point_eq_neg h2 b y₀ hb_sq hb_ne hy₀
    exact ⟨hP, hy₀, h₂⟩
  · constructor
    · -- (2) cube forcing ⇒ (-c, 0) ∈ E_b is rational 2-torsion (own negative)
      intro c hb_cube
      constructor
      · exact onE_of_cube hb_cube
      · -- negP ((-c : K), 0) = ((-c : K), 0)
        simp [negP]
        <;> ring
    · constructor
      · -- (3) non-vanishing affine coordinates
        intro hs hc x y hP
        exact affine_coords_nonzero hP hs hc
      · -- (4) free G₆-action (inlined g6_free proof)
        intro hs hc g hg x y hP
        have hxy : ∀ {x y}, OnE b x y → x ≠ 0 ∧ y ≠ 0 := by
          intro x y hP
          exact affine_coords_nonzero hP hs hc
        have h₁ : x ≠ 0 ∧ y ≠ 0 := hxy hP
        rcases hg with (hd₁ | hd₂ | hd₃ | hd₄ | hd₅)
        · -- g = φ
          intro hEq
          rw [hd₁] at hEq
          have h₂ : x = 0 := phi_fixes_imp_x_zero h3 hβ hEq
          exact h₁.1 h₂
        · -- g = φ²
          intro hEq
          rw [hd₂] at hEq
          have h₃ : x = 0 := phi2_fixes_imp_x_zero h3 hβ hEq
          exact h₁.1 h₃
        · -- g = -1 (negation)
          intro hEq
          rw [hd₃] at hEq
          have h₄ : y = 0 := negP_fixes_imp_y_zero h2 hEq
          exact h₁.2 h₄
        · -- g = -φ
          intro hEq
          rw [hd₄] at hEq
          have h₅ : x = 0 ∧ y = 0 := negPhi_fixes_imp_x_y_zero h2 h3 hβ hEq
          exact h₁.1 h₅.1
        · -- g = -φ²
          intro hEq
          rw [hd₅] at hEq
          have h₆ : x = 0 ∧ y = 0 := negPhi2_fixes_imp_x_y_zero h2 h3 hβ hEq
          exact h₁.1 h₆.1

end ECDLP.R1009

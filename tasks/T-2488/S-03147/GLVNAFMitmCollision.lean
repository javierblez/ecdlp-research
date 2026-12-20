import Mathlib

/-!
# T-2488 (R49.3): 2D GLV-NAF Meet-in-the-Middle Collision Recovery on j = 0 Curves in Lean 4

Standalone Lean 4 + Mathlib formalization over any prime-order elliptic-curve group
`[AddCommGroup G]` with generator `P : G` satisfying `r • P = 0`, `P ≠ 0` (prime `r`),
and `j = 0` CM endomorphism `φ : G →+ G` satisfying `φ P = [lam]P` with `lam^2 + lam + 1 = 0`:

1. **Prime-Order Group Core**: `ZMod r` scalar multiplication `ecMul`, algebraic laws,
   trivial kernel (`ecMul_eq_zero_iff`), and injectivity (`ecMul_injective`).
2. **Eisenstein `j = 0` GLV Endomorphism Core**:
   - `glv_lambda_cube_eq_one` (`lam^3 = 1`) and `glv_lambda_ne_zero` (`lam ≠ 0`),
   - `glv_phi_ecMul` (`φ ([a]P) = [a * lam]P`),
   - `glv_endo_char_poly` (`φ (φ P) + φ P + P = 0`) and `glv_endo_order_three` (`φ (φ (φ P)) = P`),
   - `glv_decomp_point` (`[k1]P + [k2](φ P) = [k1 + k2 * lam]P`).
3. **Non-Adjacent Form (NAF) Validity & Value Bounds**:
   - `isValidNAF`, `nafWeight`, `nafVal`, `nafScalar`,
   - `nafVal_abs_lt_two_pow`: every valid NAF of length `L` satisfies `|nafVal ds| < 2^L`.
4. **2D GLV-NAF MITM Collision Recovery, Completeness, `G6` Orbit Recovery & Work Calibration**:
   - `glv_mitm_collision_point`: `[k1]P = Q - [k2](φ P) → [k1 + k2 * lam]P = Q`,
   - `glv_mitm_collision_recovery`: `[k1]P = [k_true]P - [k2](φ P) → k1 + k2 * lam = k_true`,
   - `glv_mitm_completeness` & `glv_mitm_iff`: exact equivalence of MITM collision and GLV decomposition,
   - `glv_mitm_naf_collision_recovery`: full NAF-validated collision recovery from `(ds1, ds2)`,
   - `glv_mitm_g6_orbit_collision_recovery`: `G6` automorphism-canonicalized recovery for any `u ≠ 0`,
   - `glv_mitm_sqrt_card` (`Nat.sqrt (N * N) = N`) and `glv_mitm_total_ops_eq_two_sqrt`.

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace GLVNAFMitmCollision

-- ============================================================================
-- Section 1: Prime-Order Elliptic-Curve Group Core
-- ============================================================================

section GroupCore

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication `[a]Q := a.val • Q` by `a : ZMod r`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  simp [ecMul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  simp [ecMul, ZMod.val_one]

omit [Fact r.Prime] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  have hdiv := Nat.div_add_mod m r
  calc (m % r) • Q = (r * (m / r)) • Q + (m % r) • Q := by
        rw [mul_nsmul, hord, nsmul_zero, zero_add]
    _ = (r * (m / r) + m % r) • Q := (add_nsmul _ _ _).symm
    _ = m • Q := by rw [hdiv]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  simp only [ecMul, ZMod.val_add]
  rw [nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  simp only [ecMul, ZMod.val_mul]
  rw [nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

theorem ecMul_neg (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -ecMul a Q := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ecMul_add Q hord (-a) a, neg_add_cancel, ecMul_zero]

theorem ecMul_sub (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hord, ecMul_neg Q hord, ← sub_eq_add_neg]

theorem ecMul_eq_zero_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (a : ZMod r) :
    ecMul a P = 0 ↔ a = 0 := by
  constructor
  · intro ha
    by_contra hne
    have h1 : ecMul (1 : ZMod r) P = 0 := by
      rw [← inv_mul_cancel₀ hne, ecMul_mul P hord a⁻¹ a, ha]
      simp [ecMul]
    rw [ecMul_one] at h1
    exact hP h1
  · intro ha
    rw [ha, ecMul_zero]

theorem ecMul_injective (P : G) (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun a : ZMod r => ecMul a P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by
    rw [ecMul_sub P hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

end GroupCore

-- ============================================================================
-- Section 2: j = 0 Eisenstein GLV Endomorphism Core
-- ============================================================================

section GLVEndomorphism

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Eisenstein minimal polynomial `lam^2 + lam + 1 = 0` implies `lam^3 = 1`. -/
theorem glv_lambda_cube_eq_one (lam : ZMod r) (hpoly : lam ^ 2 + lam + 1 = 0) :
    lam ^ 3 = 1 := by
  linear_combination (lam - 1) * hpoly

/-- Any root of `lam^2 + lam + 1 = 0` in `ZMod r` is non-zero. -/
theorem glv_lambda_ne_zero (lam : ZMod r) (hpoly : lam ^ 2 + lam + 1 = 0) :
    lam ≠ 0 := by
  intro h0
  rw [h0] at hpoly
  simp at hpoly

/-- An additive endomorphism `φ : G →+ G` with `φ P = [lam]P` acts as `[a * lam]P` on `[a]P`. -/
theorem glv_phi_ecMul (P : G) (hordP : r • P = 0) (φ : G →+ G) (lam : ZMod r)
    (hφP : φ P = ecMul lam P) (a : ZMod r) :
    φ (ecMul a P) = ecMul (a * lam) P := by
  simp only [ecMul]
  rw [map_nsmul, hφP]
  exact (ecMul_mul P hordP a lam).symm

/-- Endomorphism characteristic equation on generator `P`: `φ(φ(P)) + φ(P) + P = 0`. -/
theorem glv_endo_char_poly (P : G) (hordP : r • P = 0) (φ : G →+ G) (lam : ZMod r)
    (hφP : φ P = ecMul lam P) (hpoly : lam ^ 2 + lam + 1 = 0) :
    φ (φ P) + φ P + P = 0 := by
  rw [hφP, glv_phi_ecMul P hordP φ lam hφP lam]
  have h1 : ecMul (lam * lam) P + ecMul lam P + P = ecMul (lam ^ 2 + lam + 1) P := by
    rw [ecMul_add P hordP, ecMul_add P hordP, ecMul_one, sq]
  rw [h1, hpoly, ecMul_zero]

/-- Endomorphism has order dividing 3 on `<P>`: `φ(φ(φ(P))) = P`. -/
theorem glv_endo_order_three (P : G) (hordP : r • P = 0) (φ : G →+ G) (lam : ZMod r)
    (hφP : φ P = ecMul lam P) (hpoly : lam ^ 2 + lam + 1 = 0) :
    φ (φ (φ P)) = P := by
  rw [hφP, glv_phi_ecMul P hordP φ lam hφP lam, glv_phi_ecMul P hordP φ lam hφP (lam * lam)]
  have hcube : lam * lam * lam = 1 := by
    calc lam * lam * lam = lam ^ 3 := by ring
      _ = 1 := glv_lambda_cube_eq_one lam hpoly
  rw [hcube, ecMul_one]

/-- **2D GLV Linear Combination Identity**:
    `[k1]P + [k2](φ P) = [k1 + k2 * lam]P`. -/
theorem glv_decomp_point (P : G) (hordP : r • P = 0) (φ : G →+ G) (lam : ZMod r)
    (hφP : φ P = ecMul lam P) (k1 k2 : ZMod r) :
    ecMul k1 P + ecMul k2 (φ P) = ecMul (k1 + k2 * lam) P := by
  rw [hφP, ← ecMul_mul P hordP k2 lam, ← ecMul_add P hordP k1 (k2 * lam)]

end GLVEndomorphism

-- ============================================================================
-- Section 3: Non-Adjacent Form (NAF) Validity, Weight & Magnitude Bound
-- ============================================================================

section NAFRepresentation

/-- A digit `d : ℤ` is a valid signed binary NAF digit iff `d ∈ {-1, 0, 1}`. -/
def isNAFDigit (d : ℤ) : Prop := d = -1 ∨ d = 0 ∨ d = 1

/-- Non-Adjacent Form validity on little-endian digit list `ds : List ℤ`:
    every digit lies in `{-1, 0, 1}` and no two consecutive digits are both non-zero. -/
def isValidNAF : List ℤ → Prop
  | [] => True
  | [d] => isNAFDigit d
  | d0 :: d1 :: rest =>
      isNAFDigit d0 ∧ (d0 = 0 ∨ d1 = 0) ∧ isValidNAF (d1 :: rest)

/-- Hamming weight of a NAF digit list (number of non-zero digits). -/
def nafWeight : List ℤ → ℕ
  | [] => 0
  | d :: rest => (if d = 0 then 0 else 1) + nafWeight rest

/-- Signed integer value `∑ d_i * 2^i` of a little-endian digit list. -/
def nafVal : List ℤ → ℤ
  | [] => 0
  | d :: rest => d + 2 * nafVal rest

/-- Modular scalar projection `nafScalar ds = (nafVal ds : ZMod r)`. -/
def nafScalar (r : ℕ) (ds : List ℤ) : ZMod r := (nafVal ds : ZMod r)

/-- Any valid NAF digit satisfies `|d| ≤ 1`. -/
theorem isNAFDigit_abs_le_one {d : ℤ} (hd : isNAFDigit d) : |d| ≤ 1 := by
  rcases hd with rfl | rfl | rfl <;> decide

/-- Tail of a valid NAF list is also a valid NAF list. -/
theorem isValidNAF_tail {d : ℤ} {rest : List ℤ} (h : isValidNAF (d :: rest)) :
    isValidNAF rest := by
  cases rest with
  | nil => trivial
  | cons d1 tl => exact h.2.2

/-- Head of a valid NAF list is a valid NAF digit. -/
theorem isValidNAF_head {d : ℤ} {rest : List ℤ} (h : isValidNAF (d :: rest)) :
    isNAFDigit d := by
  cases rest with
  | nil => exact h
  | cons d1 tl => exact h.1

/-- **NAF Magnitude Bound**: every valid NAF digit vector `ds` satisfies
    `|nafVal ds| < 2 ^ ds.length`. -/
theorem nafVal_abs_lt_two_pow (ds : List ℤ) (h : isValidNAF ds) :
    |nafVal ds| < (2 : ℤ) ^ ds.length := by
  induction ds with
  | nil => simp [nafVal]
  | cons d rest ih =>
    have hd : |d| ≤ 1 := isNAFDigit_abs_le_one (isValidNAF_head h)
    have hrest : |nafVal rest| < (2 : ℤ) ^ rest.length := ih (isValidNAF_tail h)
    simp only [nafVal, List.length_cons, pow_succ]
    have htri : |d + 2 * nafVal rest| ≤ |d| + |2 * nafVal rest| := abs_add_le d (2 * nafVal rest)
    have hmul : |2 * nafVal rest| = 2 * |nafVal rest| := by
      rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
    linarith

end NAFRepresentation

-- ============================================================================
-- Section 4: 2D GLV-NAF MITM Collision Recovery, Completeness & Work Calibration
-- ============================================================================

section GLVNAFMitm

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- **2D GLV MITM Collision Point Certificate**:
    If left table entry `[k1]P` collides with right probe `Q - [k2](φ P)`, then
    `[k1 + k2 * lam]P = Q`. -/
theorem glv_mitm_collision_point (P Q : G) (hordP : r • P = 0)
    (φ : G →+ G) (lam : ZMod r) (hφP : φ P = ecMul lam P)
    (k1 k2 : ZMod r) (hcoll : ecMul k1 P = Q - ecMul k2 (φ P)) :
    ecMul (k1 + k2 * lam) P = Q := by
  rw [← glv_decomp_point P hordP φ lam hφP k1 k2, hcoll, sub_add_cancel]

/-- **2D GLV MITM Exact Scalar Recovery**:
    Given target `Q = [k_true]P`, any MITM collision `[k1]P = Q - [k2](φ P)` recovers
    the exact secret discrete logarithm `k1 + k2 * lam = k_true` in `ZMod r`. -/
theorem glv_mitm_collision_recovery (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (φ : G →+ G) (lam : ZMod r) (hφP : φ P = ecMul lam P)
    (k_true k1 k2 : ZMod r)
    (hcoll : ecMul k1 P = ecMul k_true P - ecMul k2 (φ P)) :
    k1 + k2 * lam = k_true := by
  have hpt := glv_mitm_collision_point P (ecMul k_true P) hordP φ lam hφP k1 k2 hcoll
  exact ecMul_injective P hordP hP hpt

/-- **2D GLV MITM Completeness**:
    Whenever `Q = [k1 + k2 * lam]P`, the left table entry `[k1]P` and right probe
    `Q - [k2](φ P)` necessarily collide (with zero boundary coupling between `k1` and `k2`). -/
theorem glv_mitm_completeness (P Q : G) (hordP : r • P = 0)
    (φ : G →+ G) (lam : ZMod r) (hφP : φ P = ecMul lam P)
    (k1 k2 : ZMod r) (hQ : Q = ecMul (k1 + k2 * lam) P) :
    ecMul k1 P = Q - ecMul k2 (φ P) := by
  rw [hQ, ← glv_decomp_point P hordP φ lam hφP k1 k2, add_sub_cancel_right]

/-- **Exact Equivalence of MITM Collision and GLV Representation**. -/
theorem glv_mitm_iff (P Q : G) (hordP : r • P = 0)
    (φ : G →+ G) (lam : ZMod r) (hφP : φ P = ecMul lam P)
    (k1 k2 : ZMod r) :
    ecMul k1 P = Q - ecMul k2 (φ P) ↔ Q = ecMul (k1 + k2 * lam) P := by
  constructor
  · intro hcoll
    exact (glv_mitm_collision_point P Q hordP φ lam hφP k1 k2 hcoll).symm
  · exact glv_mitm_completeness P Q hordP φ lam hφP k1 k2

/-- **Full NAF-Validated 2D GLV-NAF MITM Collision Recovery**:
    From any valid NAF digit vectors `(ds1, ds2)` colliding at
    `[nafScalar r ds1]P = Q - [nafScalar r ds2](φ P)` with `Q = [k_true]P`,
    the recovered scalar `k = nafScalar r ds1 + nafScalar r ds2 * lam` satisfies
    `[k]P = Q`, `k = k_true`, and both integer components satisfy `|nafVal ds_i| < 2^ds_i.length`. -/
theorem glv_mitm_naf_collision_recovery (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (φ : G →+ G) (lam : ZMod r) (hφP : φ P = ecMul lam P)
    (k_true : ZMod r) (ds1 ds2 : List ℤ)
    (hnaf1 : isValidNAF ds1) (hnaf2 : isValidNAF ds2)
    (hcoll : ecMul (nafScalar r ds1) P = ecMul k_true P - ecMul (nafScalar r ds2) (φ P)) :
    ecMul (nafScalar r ds1 + nafScalar r ds2 * lam) P = ecMul k_true P ∧
    nafScalar r ds1 + nafScalar r ds2 * lam = k_true ∧
    |nafVal ds1| < (2 : ℤ) ^ ds1.length ∧
    |nafVal ds2| < (2 : ℤ) ^ ds2.length := by
  refine ⟨glv_mitm_collision_point P (ecMul k_true P) hordP φ lam hφP _ _ hcoll,
          glv_mitm_collision_recovery P hordP hP φ lam hφP k_true _ _ hcoll,
          nafVal_abs_lt_two_pow ds1 hnaf1,
          nafVal_abs_lt_two_pow ds2 hnaf2⟩

/-- **G6-Canonicalized 2D GLV-NAF MITM Orbit Recovery**:
    If left entry `[k1]P` collides with a `G6`-scaled right probe `[u]Q - [k2](φ P)` for any
    non-zero sixth root of unity `u : ZMod r` (`u ≠ 0`), then `k_true = u⁻¹ * (k1 + k2 * lam)`. -/
theorem glv_mitm_g6_orbit_collision_recovery (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (φ : G →+ G) (lam : ZMod r) (hφP : φ P = ecMul lam P)
    (k_true k1 k2 u : ZMod r) (hu : u ≠ 0)
    (hcoll : ecMul k1 P = ecMul u (ecMul k_true P) - ecMul k2 (φ P)) :
    ecMul (u⁻¹ * (k1 + k2 * lam)) P = ecMul k_true P ∧
    u⁻¹ * (k1 + k2 * lam) = k_true := by
  rw [← ecMul_mul P hordP u k_true] at hcoll
  have huk : k1 + k2 * lam = u * k_true :=
    glv_mitm_collision_recovery P hordP hP φ lam hφP (u * k_true) k1 k2 hcoll
  have hk : u⁻¹ * (k1 + k2 * lam) = k_true := by
    rw [huk, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
  exact ⟨by rw [hk], hk⟩

omit [Fact r.Prime] in
/-- **Exact Balanced 2D Product Square Root**:
    With decoupled equal halves `|S_left| = |S_right| = N`, `glvNafCard = N * N` satisfies
    `Nat.sqrt (N * N) = N` and total left + right table evaluations equal `2 * N = 2 * sqrt(glvNafCard)`. -/
theorem glv_mitm_total_ops_eq_two_sqrt (N : ℕ) :
    Nat.sqrt (N * N) = N ∧ N + N = 2 * Nat.sqrt (N * N) := by
  have hsq : Nat.sqrt (N * N) = N := Nat.sqrt_eq N
  exact ⟨hsq, by rw [hsq]; ring⟩

end GLVNAFMitm

end GLVNAFMitmCollision

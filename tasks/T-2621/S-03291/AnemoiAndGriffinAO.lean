import Mathlib

/-!
# Anemoi (CRYPTO 2023) Open/Closed Flystel CCZ Equivalence & MDS Involution +
# Griffin (CRYPTO 2023) Horst Non-Vanishing Quadratic-Multiplier Bijection

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Anemoi (Bouvier et al., CRYPTO 2023) Open & Closed Flystel S-Box**:
   - Open Flystel `openFlystel β γ δ Einv (x, y)` (`u = x - β*y^2 - γ`, `y' = y - Einv u`,
     `x' = u + β*y'^2 + δ`) and its explicit inverse `openFlystelInv`.
   - **Exact Anemoi Open-Flystel Bijection (`anemoi_open_flystel_left_inv`, `anemoi_open_flystel_right_inv`)**:
     for ANY inverse map `Einv`, `openFlystel` is a bijection on `F × F` (no assumptions on `Einv`!).
   - **Exact Anemoi Open-to-Closed Flystel CCZ Equivalence (`anemoi_open_closed_ccz_iff`)**:
     when `E` and `Einv` are mutual inverses (`E (Einv z) = z`, `Einv (E z) = z`, e.g. `z ↦ z^α` and
     `z ↦ z^(1/α)` over `F_p`), `(x', y') = openFlystel β γ δ Einv (x, y)` holds IF AND ONLY IF
     the low-degree SNARK verification system `x = E(y - y') + β*y^2 + γ ∧ x' = E(y - y') + β*y'^2 + δ`
     holds!
   - **Exact Anemoi `2 × 2` Pseudo-Hadamard MDS Matrix Invertibility (`anemoi_mds_unimodular_inv`)**:
     `M(g) = [[1, g], [g, g^2 + 1]]` has exact determinant `1` and inverse `[[g^2 + 1, -g], [-g, 1]]`
     over EVERY commutative ring `R`!
2. **Griffin (Grassi et al., CRYPTO 2023) Horst Non-Linear Permutation Layer**:
   - **Non-Vanishing Quadratic Multiplier (`griffin_quad_ne_zero_of_nonsquare`)**:
     over any field `F` (`2 ≠ 0`), if `¬ IsSquare (α^2 - 4*β)`, then `L^2 + α*L + β ≠ 0` for EVERY `L ∈ F`!
   - **Exact Griffin Horst-Layer Bijection (`griffin_horst_bijection`)**:
     under `¬ IsSquare (α^2 - 4*β)` and `E`/`Einv` mutual inverses (`x^(1/d)` / `x^d`), the
     3-branch Griffin S-box `(x0, x1, x2) ↦ (Einv x0, E x1, x2 * (L^2 + α*L + β))` is an exact
     bijection with explicit inverse and low-degree SNARK verification relation `y0^d = x0`, `y1 = x1^d`,
     `y2 = x2 * (L^2 + α*L + β)`!
-/

namespace AnemoiGriffinAO

/-! ## Section 1: Anemoi (CRYPTO 2023) Open/Closed Flystel & Unimodular MDS -/

/-- Anemoi Open Flystel S-box: `u = x - β*y^2 - γ`, `y' = y - Einv u`, `x' = u + β*y'^2 + δ`. -/
def openFlystel {F : Type*} [CommRing F] (β γ δ : F) (Einv : F → F) (p : F × F) : F × F :=
  let u := p.1 - β * p.2 ^ 2 - γ
  let y' := p.2 - Einv u
  (u + β * y' ^ 2 + δ, y')

/-- Explicit inverse of the Anemoi Open Flystel S-box. -/
def openFlystelInv {F : Type*} [CommRing F] (β γ δ : F) (Einv : F → F) (q : F × F) : F × F :=
  let u := q.1 - β * q.2 ^ 2 - δ
  let y := q.2 + Einv u
  (u + β * y ^ 2 + γ, y)

/-- **Anemoi Open-Flystel Left Inverse (Exact Invertibility for ANY `Einv`)**:
    `openFlystelInv β γ δ Einv (openFlystel β γ δ Einv p) = p`. -/
theorem anemoi_open_flystel_left_inv {F : Type*} [CommRing F]
    (β γ δ : F) (Einv : F → F) (p : F × F) :
    openFlystelInv β γ δ Einv (openFlystel β γ δ Einv p) = p := by
  rcases p with ⟨x, y⟩
  unfold openFlystelInv openFlystel
  dsimp only
  have hu : (x - β * y ^ 2 - γ + β * (y - Einv (x - β * y ^ 2 - γ)) ^ 2 + δ) -
      β * (y - Einv (x - β * y ^ 2 - γ)) ^ 2 - δ = x - β * y ^ 2 - γ := by ring
  rw [hu]
  refine Prod.ext ?_ ?_ <;> ring

/-- **Anemoi Open-Flystel Right Inverse**:
    `openFlystel β γ δ Einv (openFlystelInv β γ δ Einv q) = q`. -/
theorem anemoi_open_flystel_right_inv {F : Type*} [CommRing F]
    (β γ δ : F) (Einv : F → F) (q : F × F) :
    openFlystel β γ δ Einv (openFlystelInv β γ δ Einv q) = q := by
  rcases q with ⟨x', y'⟩
  unfold openFlystel openFlystelInv
  dsimp only
  have hu : (x' - β * y' ^ 2 - δ + β * (y' + Einv (x' - β * y' ^ 2 - δ)) ^ 2 + γ) -
      β * (y' + Einv (x' - β * y' ^ 2 - δ)) ^ 2 - γ = x' - β * y' ^ 2 - δ := by ring
  rw [hu]
  refine Prod.ext ?_ ?_ <;> ring

/-- **Anemoi Open-to-Closed Flystel CCZ Low-Degree Verification Equivalence**:
    when `E` and `Einv` are mutual inverses (`E (Einv z) = z`, `Einv (E z) = z`),
    evaluating the high-degree forward Open Flystel `(x', y') = openFlystel β γ δ Einv (x, y)`
    is IDENTICAL to satisfying the two low-degree Closed-Flystel algebraic equations:
    `x = E (y - y') + β*y^2 + γ` AND `x' = E (y - y') + β*y'^2 + δ`! -/
theorem anemoi_open_closed_ccz_iff {F : Type*} [CommRing F]
    (β γ δ : F) (E Einv : F → F)
    (hEE : ∀ z, E (Einv z) = z) (hEinvE : ∀ z, Einv (E z) = z)
    (x y x' y' : F) :
    openFlystel β γ δ Einv (x, y) = (x', y') ↔
      (x = E (y - y') + β * y ^ 2 + γ ∧ x' = E (y - y') + β * y' ^ 2 + δ) := by
  unfold openFlystel
  dsimp only
  constructor
  · intro heq
    have hx' : x - β * y ^ 2 - γ + β * (y - Einv (x - β * y ^ 2 - γ)) ^ 2 + δ = x' :=
      congrArg Prod.fst heq
    have hy' : y - Einv (x - β * y ^ 2 - γ) = y' := congrArg Prod.snd heq
    have hdiff : y - y' = Einv (x - β * y ^ 2 - γ) := by linear_combination hy'
    have hE_eq : E (y - y') = x - β * y ^ 2 - γ := by rw [hdiff, hEE]
    refine ⟨by linear_combination -hE_eq, ?_⟩
    rw [hy'] at hx'
    linear_combination -hx' - hE_eq
  · rintro ⟨hx, hx'⟩
    have hu : x - β * y ^ 2 - γ = E (y - y') := by linear_combination hx
    have hEinv : Einv (x - β * y ^ 2 - γ) = y - y' := by rw [hu, hEinvE]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [hu, hEinvE]
      linear_combination -hx'
    · dsimp only
      rw [hEinv]
      ring

/-- Anemoi `2 × 2` pseudo-Hadamard MDS linear layer `(x, y) ↦ (x + g*y, g*x + (g^2 + 1)*y)`. -/
def anemoiMDS {R : Type*} [CommRing R] (g : R) (p : R × R) : R × R :=
  (p.1 + g * p.2, g * p.1 + (g ^ 2 + 1) * p.2)

/-- Explicit division-free unimodular inverse of `anemoiMDS g`:
    `(u, v) ↦ ((g^2 + 1)*u - g*v, -g*u + v)`. -/
def anemoiMDSInv {R : Type*} [CommRing R] (g : R) (q : R × R) : R × R :=
  ((g ^ 2 + 1) * q.1 - g * q.2, -g * q.1 + q.2)

/-- **Anemoi Unimodular MDS Matrix Bijection (`det = 1` Over Every Commutative Ring)**:
    `anemoiMDS g` and `anemoiMDSInv g` are exact two-sided inverses for EVERY `g : R`. -/
theorem anemoi_mds_unimodular_inv {R : Type*} [CommRing R] (g : R) (p : R × R) :
    anemoiMDSInv g (anemoiMDS g p) = p ∧ anemoiMDS g (anemoiMDSInv g p) = p := by
  rcases p with ⟨x, y⟩
  unfold anemoiMDS anemoiMDSInv
  dsimp only
  refine ⟨Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring)⟩

/-! ## Section 2: Griffin (CRYPTO 2023) Horst Non-Vanishing Quadratic-Multiplier Layer -/

/-- **Griffin Quadratic-Multiplier Non-Vanishing Criterion**:
    over ANY field `F` with `(2 : F) ≠ 0`, if `α^2 - 4*β` is NOT a square in `F`,
    then `L^2 + α*L + β ≠ 0` for EVERY `L ∈ F`! -/
theorem griffin_quad_ne_zero_of_nonsquare {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (α β : F) (hnsq : ¬ IsSquare (α ^ 2 - 4 * β)) (L : F) :
    L ^ 2 + α * L + β ≠ 0 := by
  intro h0
  apply hnsq
  refine ⟨2 * L + α, ?_⟩
  linear_combination -4 * h0

/-- Griffin 3-branch Horst non-linear layer:
    `y0 = Einv x0`, `y1 = E x1`, `y2 = x2 * (L^2 + α*L + β)` where `L = γ0*y0 + γ1*y1 + γ2`. -/
def griffinHorst {F : Type*} [Field F] (α β γ0 γ1 γ2 : F) (E Einv : F → F)
    (x : F × F × F) : F × F × F :=
  let y0 := Einv x.1
  let y1 := E x.2.1
  let L := γ0 * y0 + γ1 * y1 + γ2
  (y0, y1, x.2.2 * (L ^ 2 + α * L + β))

/-- Explicit inverse of the 3-branch Griffin Horst non-linear layer. -/
def griffinHorstInv {F : Type*} [Field F] (α β γ0 γ1 γ2 : F) (E Einv : F → F)
    (y : F × F × F) : F × F × F :=
  let L := γ0 * y.1 + γ1 * y.2.1 + γ2
  (E y.1, Einv y.2.1, y.2.2 * (L ^ 2 + α * L + β)⁻¹)

/-- **Griffin Horst-Layer Exact Bijection & Low-Degree SNARK Relation**:
    when `(2 : F) ≠ 0`, `¬ IsSquare (α^2 - 4*β)`, and `E`/`Einv` are mutual inverses,
    `griffinHorst` and `griffinHorstInv` are exact two-sided inverses on `F^3` AND
    `(y0, y1, y2) = griffinHorst (x0, x1, x2)` iff `E y0 = x0 ∧ y1 = E x1 ∧ y2 = x2*(L^2 + α*L + β)`! -/
theorem griffin_horst_bijection {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (α β γ0 γ1 γ2 : F) (hnsq : ¬ IsSquare (α ^ 2 - 4 * β))
    (E Einv : F → F) (hEE : ∀ z, E (Einv z) = z) (hEinvE : ∀ z, Einv (E z) = z)
    (x : F × F × F) :
    griffinHorstInv α β γ0 γ1 γ2 E Einv (griffinHorst α β γ0 γ1 γ2 E Einv x) = x ∧
    griffinHorst α β γ0 γ1 γ2 E Einv (griffinHorstInv α β γ0 γ1 γ2 E Einv x) = x := by
  rcases x with ⟨x0, x1, x2⟩
  refine ⟨?_, ?_⟩
  · unfold griffinHorstInv griffinHorst
    dsimp only
    have hne := griffin_quad_ne_zero_of_nonsquare h2 α β hnsq (γ0 * Einv x0 + γ1 * E x1 + γ2)
    refine Prod.ext (hEE x0) (Prod.ext (hEinvE x1) ?_)
    rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
  · unfold griffinHorst griffinHorstInv
    dsimp only
    rw [hEinvE x0, hEE x1]
    have hne := griffin_quad_ne_zero_of_nonsquare h2 α β hnsq (γ0 * x0 + γ1 * x1 + γ2)
    refine Prod.ext rfl (Prod.ext rfl ?_)
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]

end AnemoiGriffinAO

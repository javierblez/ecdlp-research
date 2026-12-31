import Mathlib.Tactic

/-!
# T-10481 (Wave R1009 Step 2 on T-0104): Sextic-Power Rescaling Isomorphism

For the j = 0 family E_b : y^2 = x^3 + b over a field K, this file formalizes the
sextic-power rescaling map psi_u(x, y) = (u^2 x, u^3 y) from E_b to E_{u^6 b}.
It proves curve-equation preservation, commutation with negation, commutation with
the CM endomorphism phi(x, y) = (beta x, y) when beta^2 + beta + 1 = 0, and the
bijective inverse relation for u != 0. All proofs are constructive and use no
sorry, no custom axioms, and no native_decide.
-/

namespace ECDLP.R1009

/-- The j = 0 curve equation `y^2 = x^3 + b`. -/
def OnE {R : Type*} [CommRing R] (b x y : R) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- `x`-coordinate of sextic rescaling: `x ↦ u^2 x`. -/
def scaleX {R : Type*} [CommRing R] (u x : R) : R :=
  u ^ 2 * x

/-- `y`-coordinate of sextic rescaling: `y ↦ u^3 y`. -/
def scaleY {R : Type*} [CommRing R] (u y : R) : R :=
  u ^ 3 * y

/-- Affine sextic-power rescaling map `psi_u(x, y) = (u^2 x, u^3 y)`. -/
def psi {R : Type*} [CommRing R] (u : R) (P : R × R) : R × R :=
  (scaleX u P.1, scaleY u P.2)

/-- CM endomorphism `phi(x, y) = (beta x, y)`. -/
def phi {R : Type*} [CommRing R] (beta : R) (P : R × R) : R × R :=
  (beta * P.1, P.2)

/-- Group negation `-(x, y) = (x, -y)`. -/
def negP {R : Type*} [CommRing R] (P : R × R) : R × R :=
  (P.1, -P.2)

/-- Order-six automorphism `tau(x, y) = (beta x, -y) = -phi(x, y)`. -/
def tau {R : Type*} [CommRing R] (beta : R) (P : R × R) : R × R :=
  (beta * P.1, -P.2)

/-- Target contract `ECDLP.R1009.H2` over an arbitrary field `K`. -/
def H2 (K : Type*) [Field K] : Prop :=
  ∀ (b beta u x y : K),
    beta ^ 2 + beta + 1 = 0 →
    OnE b x y →
    OnE (u ^ 6 * b) (scaleX u x) (scaleY u y) ∧
      psi u (phi beta (x, y)) = phi beta (psi u (x, y)) ∧
      psi u (negP (x, y)) = negP (psi u (x, y))

/-- Curve-equation preservation: `E_b` maps into `E_{u^6 b}`. -/
theorem curve_preservation {R : Type*} [CommRing R] (b u x y : R)
    (hP : OnE b x y) : OnE (u ^ 6 * b) (scaleX u x) (scaleY u y) := by
  unfold OnE scaleX scaleY at *
  linear_combination u ^ 6 * hP

/-- Exact curve-equation identity `(u^3 y)^2 = (u^2 x)^3 + u^6 b`. -/
theorem curve_identity {R : Type*} [CommRing R] (b u x y : R)
    (hP : OnE b x y) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + u ^ 6 * b := by
  unfold OnE at hP
  linear_combination u ^ 6 * hP

/-- For `u != 0`, curve membership is equivalent before and after rescaling. -/
theorem curve_iff {K : Type*} [Field K] (b u x y : K) (hu : u ≠ 0) :
    OnE b x y ↔ OnE (u ^ 6 * b) (scaleX u x) (scaleY u y) := by
  constructor
  · exact curve_preservation b u x y
  · intro h
    unfold OnE scaleX scaleY at *
    have hu6 : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
    have h' : u ^ 6 * y ^ 2 = u ^ 6 * (x ^ 3 + b) := by
      calc
        u ^ 6 * y ^ 2 = (u ^ 3 * y) ^ 2 := by ring
        _ = (u ^ 2 * x) ^ 3 + u ^ 6 * b := h
        _ = u ^ 6 * (x ^ 3 + b) := by ring
    exact mul_left_cancel₀ hu6 h'

/-- `x`-coordinate commutation with `phi`: `psi_u(beta x) = beta psi_u(x)`. -/
theorem scaleX_phi {R : Type*} [CommRing R] (beta u x : R) :
    scaleX u (beta * x) = beta * scaleX u x := by
  unfold scaleX
  ring

/-- `y`-coordinate commutation with negation: `psi_u(-y) = -psi_u(y)`. -/
theorem scaleY_neg {R : Type*} [CommRing R] (u y : R) :
    scaleY u (-y) = -(scaleY u y) := by
  unfold scaleY
  ring

/-- Point-wise commutation `psi_u o phi_beta = phi_beta o psi_u`. -/
theorem psi_phi_comm {R : Type*} [CommRing R] (beta u : R) (P : R × R) :
    psi u (phi beta P) = phi beta (psi u P) := by
  rcases P with ⟨x, y⟩
  unfold psi phi scaleX scaleY
  ext <;> ring

/-- Point-wise commutation `psi_u o neg = neg o psi_u`. -/
theorem psi_neg_comm {R : Type*} [CommRing R] (u : R) (P : R × R) :
    psi u (negP P) = negP (psi u P) := by
  rcases P with ⟨x, y⟩
  unfold psi negP scaleX scaleY
  ext <;> ring

/-- Point-wise commutation with `tau(x, y) = (beta x, -y)`. -/
theorem psi_tau_comm {R : Type*} [CommRing R] (beta u : R) (P : R × R) :
    psi u (tau beta P) = tau beta (psi u P) := by
  rcases P with ⟨x, y⟩
  unfold psi tau scaleX scaleY
  ext <;> ring

/-- Commutation with every iterate of `tau`. -/
theorem psi_tau_iterate_comm {R : Type*} [CommRing R] (beta u : R) (n : ℕ)
    (P : R × R) :
    psi u ((tau beta)^[n] P) = (tau beta)^[n] (psi u P) := by
  induction n generalizing P with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [ih, psi_tau_comm]

/-- `phi` leaves `E_b` invariant when `beta^2 + beta + 1 = 0`. -/
theorem phi_preserves_curve {R : Type*} [CommRing R] (b beta x y : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) (hP : OnE b x y) :
    OnE b (beta * x) y := by
  unfold OnE at *
  linear_combination hP - x ^ 3 * (beta - 1) * hbeta

/-- The composite `psi_u o phi_beta` maps `E_b` into `E_{u^6 b}`. -/
theorem psi_phi_curve_preserves {R : Type*} [CommRing R] (b beta u x y : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) (hP : OnE b x y) :
    OnE (u ^ 6 * b) (scaleX u (beta * x)) (scaleY u y) :=
  curve_preservation b u (beta * x) y (phi_preserves_curve b beta x y hbeta hP)

/-- The target theorem `ECDLP.R1009.H2` for every field. -/
theorem h2_proof {K : Type*} [Field K] : H2 K := by
  intro b beta u x y _hbeta hP
  refine ⟨?_, ?_, ?_⟩
  · exact curve_preservation b u x y hP
  · exact psi_phi_comm beta u (x, y)
  · exact psi_neg_comm u (x, y)

/-- Left inverse of `psi_u` for `u != 0`. -/
theorem psi_inv_left {K : Type*} [Field K] (u x y : K) (hu : u ≠ 0) :
    psi u⁻¹ (psi u (x, y)) = (x, y) := by
  unfold psi scaleX scaleY
  ext <;> simp <;> field_simp [hu]

/-- Right inverse of `psi_u` for `u != 0`. -/
theorem psi_inv_right {K : Type*} [Field K] (u x y : K) (hu : u ≠ 0) :
    psi u (psi u⁻¹ (x, y)) = (x, y) := by
  unfold psi scaleX scaleY
  ext <;> simp <;> field_simp [hu]

/-- For `u != 0`, `psi_u` is an isomorphism between the two curve equations. -/
theorem psi_isomorphism {K : Type*} [Field K] (b beta u x y : K)
    (hu : u ≠ 0) (_hbeta : beta ^ 2 + beta + 1 = 0) :
    OnE b x y ↔ OnE (u ^ 6 * b) (scaleX u x) (scaleY u y) ∧
      psi u (phi beta (x, y)) = phi beta (psi u (x, y)) ∧
      psi u (negP (x, y)) = negP (psi u (x, y)) := by
  constructor
  · intro hP
    exact ⟨curve_iff b u x y hu |>.1 hP, psi_phi_comm beta u (x, y),
      psi_neg_comm u (x, y)⟩
  · intro h
    exact (curve_iff b u x y hu).2 h.1

end ECDLP.R1009

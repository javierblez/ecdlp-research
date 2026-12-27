import Mathlib.Tactic

/-!
# T-9726 (Wave R983 Step 2): Strict CM `φ`-Equivariance and Negation-Equivariance of `ψ_u`

In `namespace R983`, we define `OnE0`, `scaleX`, `scaleY`, and `H2` matching the R983
reduction on `T-0104`, and prove `theorem h2_proof {K : Type*} [Field K] : R983.H2 K`
for an arbitrary `[Field K]` (all characteristics, purely constructive `[propext, Quot.sound]`),
together with pair-level commutation of `ψ_u` with `φ`, `φ²`, negation, and all iterates of
the order-6 automorphism `τ(x, y) = (β * x, -y)`, curve-preservation compatibility under
`β^2 + β + 1 = 0`, and exact conjugation invariance `ψ_{u⁻¹} ∘ τ ∘ ψ_u = τ` for `u ≠ 0`.
-/

namespace R983

/-- `j = 0` curve predicate `E_b : y^2 = x^3 + b`. -/
def OnE0 {R : Type*} [CommRing R] (b x y : R) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- Sextic scaling `x`-map `x ↦ u^2 * x`. -/
def scaleX {R : Type*} [CommRing R] (u x : R) : R :=
  u ^ 2 * x

/-- Sextic scaling `y`-map `y ↦ u^3 * y`. -/
def scaleY {R : Type*} [CommRing R] (u y : R) : R :=
  u ^ 3 * y

/-- Target contract `R983.H2`: strict `φ`-equivariance on `x` and negation-equivariance on `y`. -/
def H2 (K : Type*) [Field K] : Prop :=
  ∀ (β u x y : K),
    scaleX u (β * x) = β * scaleX u x ∧
    scaleY u (-y) = -(scaleY u y)

/-- Affine sextic scaling isomorphism `ψ_u(x, y) = (u^2 * x, u^3 * y)`. -/
def psi {R : Type*} [CommRing R] (u : R) (P : R × R) : R × R :=
  (scaleX u P.1, scaleY u P.2)

/-- Affine CM endomorphism `φ(x, y) = (β * x, y)`. -/
def phi {R : Type*} [CommRing R] (β : R) (P : R × R) : R × R :=
  (β * P.1, P.2)

/-- Affine negation `-(x, y) = (x, -y)`. -/
def negP {R : Type*} [CommRing R] (P : R × R) : R × R :=
  (P.1, -P.2)

/-- Order-6 CM automorphism `τ(x, y) = (β * x, -y) = -φ(x, y)`. -/
def tau {R : Type*} [CommRing R] (β : R) (P : R × R) : R × R :=
  (β * P.1, -P.2)

/-- Strict `x`-coordinate `φ`-equivariance over any `[CommRing R]`. -/
theorem scaleX_phi_ring {R : Type*} [CommRing R] (β u x : R) :
    scaleX u (β * x) = β * scaleX u x := by
  unfold scaleX
  ring

/-- Strict `y`-coordinate negation-equivariance over any `[CommRing R]`. -/
theorem scaleY_neg_ring {R : Type*} [CommRing R] (u y : R) :
    scaleY u (-y) = -(scaleY u y) := by
  unfold scaleY
  ring

/-- Combined purely constructive `[CommRing R]` equivariance. -/
theorem h2_ring {R : Type*} [CommRing R] (β u x y : R) :
    scaleX u (β * x) = β * scaleX u x ∧
    scaleY u (-y) = -(scaleY u y) :=
  ⟨scaleX_phi_ring β u x, scaleY_neg_ring u y⟩

/-- Exact R983 Step 2 target theorem over any `[Field K]` (all characteristics, constructive). -/
theorem h2_proof {K : Type*} [Field K] : R983.H2 K := by
  intro β u x y
  exact h2_ring β u x y

/-- Pair-level commutation `ψ_u ∘ φ = φ ∘ ψ_u`. -/
theorem psi_phi_comm {R : Type*} [CommRing R] (β u : R) (P : R × R) :
    psi u (phi β P) = phi β (psi u P) := by
  rcases P with ⟨x, y⟩
  unfold psi phi scaleX scaleY
  ext <;> ring

/-- Pair-level commutation `ψ_u ∘ φ² = φ² ∘ ψ_u`. -/
theorem psi_phi2_comm {R : Type*} [CommRing R] (β u : R) (P : R × R) :
    psi u (phi β (phi β P)) = phi β (phi β (psi u P)) := by
  rw [psi_phi_comm, psi_phi_comm]

/-- Pair-level commutation `ψ_u ∘ neg = neg ∘ ψ_u`. -/
theorem psi_neg_comm {R : Type*} [CommRing R] (u : R) (P : R × R) :
    psi u (negP P) = negP (psi u P) := by
  rcases P with ⟨x, y⟩
  unfold psi negP scaleX scaleY
  ext <;> ring

/-- Pair-level commutation `ψ_u ∘ τ = τ ∘ ψ_u`. -/
theorem psi_tau_comm {R : Type*} [CommRing R] (β u : R) (P : R × R) :
    psi u (tau β P) = tau β (psi u P) := by
  rcases P with ⟨x, y⟩
  unfold psi tau scaleX scaleY
  ext <;> ring

/-- Commutation with every iterate `τ^[n]` of the order-6 automorphism group `G_6 = ⟨τ⟩`. -/
theorem psi_tau_iterate_comm {R : Type*} [CommRing R] (β u : R) (n : ℕ) (P : R × R) :
    psi u ((tau β)^[n] P) = (tau β)^[n] (psi u P) := by
  induction n generalizing P with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [ih, psi_tau_comm]

/-- Curve-preservation compatibility of `ψ_u ∘ φ` under `β^2 + β + 1 = 0`. -/
theorem phi_onE0_compat {R : Type*} [CommRing R] {b β u x y : R}
    (hβ : β ^ 2 + β + 1 = 0) (hP : OnE0 b x y) :
    OnE0 (u ^ 6 * b) (scaleX u (β * x)) (scaleY u y) := by
  unfold OnE0 scaleX scaleY at *
  linear_combination u ^ 6 * hP - u ^ 6 * x ^ 3 * (β - 1) * hβ

/-- Curve-preservation compatibility of `ψ_u ∘ τ` under `β^2 + β + 1 = 0`. -/
theorem tau_onE0_compat {R : Type*} [CommRing R] {b β u x y : R}
    (hβ : β ^ 2 + β + 1 = 0) (hP : OnE0 b x y) :
    OnE0 (u ^ 6 * b) (scaleX u (β * x)) (scaleY u (-y)) := by
  unfold OnE0 scaleX scaleY at *
  linear_combination u ^ 6 * hP - u ^ 6 * x ^ 3 * (β - 1) * hβ

/-- Exact conjugation invariance `ψ_{u⁻¹}(τ(ψ_u(P))) = τ(P)` for `u ≠ 0` over any `[Field K]`. -/
theorem psi_inv_tau_conj {K : Type*} [Field K] {β u : K} (hu : u ≠ 0) (P : K × K) :
    psi u⁻¹ (tau β (psi u P)) = tau β P := by
  rcases P with ⟨x, y⟩
  unfold psi tau scaleX scaleY
  ext <;> field_simp [hu]

end R983

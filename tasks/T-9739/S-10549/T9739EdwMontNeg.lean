import Mathlib.Tactic

/-!
# T-9739 (Wave R1082 Step 3): Exact Negation-Equivariance Between Twisted Edwards and Montgomery Models

Standalone zero-sorry Lean 4 formalization in `namespace R1082` proving `H3` over any
`{K : Type*} [Field K]` (unconditionally, all characteristics):
  `edwToMontV (-x) y = -(edwToMontV x y) ∧ montToEdwX u (-v) = -(montToEdwX u v)`,
together with pair-level commutation of `Φ` and `Ψ` with Edwards negation `(-x, y)` and
Montgomery negation `(u, -v)`, involutivity, curve-membership invariance, arbitrary-iterate
commutation (certifying quotient compatibility `E_{a,d}/{±1} ↔ M_{A,B}/{±1}`), and the
exact inversion identity `edwToMontU (-y) = (edwToMontU y)⁻¹`.
-/

namespace R1082

/-- Twisted Edwards curve predicate `E_{a,d} : a * x^2 + y^2 = 1 + d * x^2 * y^2`. -/
def OnEdw {K : Type*} [Field K] (a d x y : K) : Prop :=
  a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

/-- Montgomery curve predicate `M_{A,B} : B * v^2 = u^3 + A * u^2 + u`. -/
def OnMont {K : Type*} [Field K] (A B u v : K) : Prop :=
  B * v ^ 2 = u ^ 3 + A * u ^ 2 + u

/-- Forward map `u`-coordinate `u = (1 + y) / (1 - y)`. -/
def edwToMontU {K : Type*} [Field K] (y : K) : K :=
  (1 + y) / (1 - y)

/-- Forward map `v`-coordinate `v = (1 + y) / ((1 - y) * x)`. -/
def edwToMontV {K : Type*} [Field K] (x y : K) : K :=
  (1 + y) / ((1 - y) * x)

/-- Inverse map `x`-coordinate `x = u / v`. -/
def montToEdwX {K : Type*} [Field K] (u v : K) : K :=
  u / v

/-- Inverse map `y`-coordinate `y = (u - 1) / (u + 1)`. -/
def montToEdwY {K : Type*} [Field K] (u : K) : K :=
  (u - 1) / (u + 1)

/-- Target contract `R1082.H3`: exact forward and backward negation-equivariance. -/
def H3 (K : Type*) [Field K] : Prop :=
  ∀ (x y u v : K),
    edwToMontV (-x) y = -(edwToMontV x y) ∧
    montToEdwX u (-v) = -(montToEdwX u v)

/-- Twisted Edwards affine negation `(x, y) ↦ (-x, y)`. -/
def edwNeg {K : Type*} [Field K] (P : K × K) : K × K :=
  (-P.1, P.2)

/-- Montgomery affine negation `(u, v) ↦ (u, -v)`. -/
def montNeg {K : Type*} [Field K] (Q : K × K) : K × K :=
  (Q.1, -Q.2)

/-- Pair-level forward birational map `Φ(x, y) = (edwToMontU y, edwToMontV x y)`. -/
def edwToMont {K : Type*} [Field K] (P : K × K) : K × K :=
  (edwToMontU P.2, edwToMontV P.1 P.2)

/-- Pair-level inverse birational map `Ψ(u, v) = (montToEdwX u v, montToEdwY u)`. -/
def montToEdw {K : Type*} [Field K] (Q : K × K) : K × K :=
  (montToEdwX Q.1 Q.2, montToEdwY Q.1)

/-- Forward negation-equivariance `edwToMontV (-x) y = -(edwToMontV x y)`. -/
theorem edwToMontV_neg {K : Type*} [Field K] (x y : K) :
    edwToMontV (-x) y = -(edwToMontV x y) := by
  unfold edwToMontV
  have hden : (1 - y) * (-x) = -((1 - y) * x) := by ring
  rw [hden, div_neg]

/-- Backward negation-equivariance `montToEdwX u (-v) = -(montToEdwX u v)`. -/
theorem montToEdwX_neg {K : Type*} [Field K] (u v : K) :
    montToEdwX u (-v) = -(montToEdwX u v) := by
  unfold montToEdwX
  exact div_neg u

/-- Exact Wave R1082 Step 3 target theorem over any `[Field K]` (all characteristics). -/
theorem h3_proof {K : Type*} [Field K] : R1082.H3 K := by
  intro x y u v
  exact ⟨edwToMontV_neg x y, montToEdwX_neg u v⟩

/-- Pair-level forward commutation `Φ(-P) = -Φ(P)`. -/
theorem edwToMont_neg_pair {K : Type*} [Field K] (P : K × K) :
    edwToMont (edwNeg P) = montNeg (edwToMont P) := by
  rcases P with ⟨x, y⟩
  unfold edwToMont edwNeg montNeg
  ext
  · rfl
  · exact edwToMontV_neg x y

/-- Pair-level backward commutation `Ψ(-Q) = -Ψ(Q)`. -/
theorem montToEdw_neg_pair {K : Type*} [Field K] (Q : K × K) :
    montToEdw (montNeg Q) = edwNeg (montToEdw Q) := by
  rcases Q with ⟨u, v⟩
  unfold montToEdw montNeg edwNeg
  ext
  · exact montToEdwX_neg u v
  · rfl

/-- Involutivity of both affine negation maps. -/
theorem neg_involutions {K : Type*} [Field K] (P Q : K × K) :
    edwNeg (edwNeg P) = P ∧ montNeg (montNeg Q) = Q := by
  rcases P with ⟨x, y⟩
  rcases Q with ⟨u, v⟩
  unfold edwNeg montNeg
  exact ⟨by ext <;> ring, by ext <;> ring⟩

/-- Curve-membership invariance under Edwards and Montgomery negation. -/
theorem neg_preserves_curves {K : Type*} [Field K] (a d A B x y u v : K) :
    (OnEdw a d (-x) y ↔ OnEdw a d x y) ∧
    (OnMont A B u (-v) ↔ OnMont A B u v) := by
  unfold OnEdw OnMont
  have hx : (-x) ^ 2 = x ^ 2 := by ring
  have hv : (-v) ^ 2 = v ^ 2 := by ring
  rw [hx, hv]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Arbitrary-iterate forward commutation `Φ(edwNeg^[n] P) = montNeg^[n] (Φ P)`. -/
theorem edwToMont_neg_iterate {K : Type*} [Field K] (n : ℕ) (P : K × K) :
    edwToMont (edwNeg^[n] P) = montNeg^[n] (edwToMont P) := by
  induction n generalizing P with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [ih, edwToMont_neg_pair]

/-- Arbitrary-iterate backward commutation `Ψ(montNeg^[n] Q) = edwNeg^[n] (Ψ Q)`. -/
theorem montToEdw_neg_iterate {K : Type*} [Field K] (n : ℕ) (Q : K × K) :
    montToEdw (montNeg^[n] Q) = edwNeg^[n] (montToEdw Q) := by
  induction n generalizing Q with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [ih, montToEdw_neg_pair]

/-- Exact inversion law under `y ↦ -y`: `edwToMontU (-y) = (edwToMontU y)⁻¹`. -/
theorem edwToMontU_neg_y {K : Type*} [Field K] (y : K) :
    edwToMontU (-y) = (edwToMontU y)⁻¹ := by
  unfold edwToMontU
  have h1 : 1 + -y = 1 - y := by ring
  have h2 : 1 - -y = 1 + y := by ring
  rw [h1, h2, inv_div]

end R1082

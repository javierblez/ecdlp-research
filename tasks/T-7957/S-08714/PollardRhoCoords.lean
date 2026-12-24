import Mathlib

/-!
# T-7957: Projective 12M+2S Addition, Montgomery Batch Inversion, and Pollard-Rho Extraction

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only) covering:
1. Standard homogeneous projective Weierstrass curve `Y^2 * Z = X^3 + a * X * Z^2 + b * Z^3`:
   scale invariance, exact `12M + 2S` addition (`add-1998-cmo-2`) curve preservation over
   `[CommRing R]`, and exact affine chord-addition equivalence `(X3/Z3, Y3/Z3)` over `[Field F]`.
2. Projective / Jacobian non-canonical coordinate obstruction: for any `X ≠ 0` and nontrivial
   scale factor (`λ ≠ 1` in projective, `λ^2 ≠ 1` in Jacobian), the scaled `X`-coordinate differs
   from `X` despite representing the same affine point — explaining why unnormalized projective
   and Jacobian walks cannot merge on affine collisions without canonical affine coordinates.
3. Arbitrary-length Montgomery simultaneous inversion (`montgomeryBatchInv`) over any `List F`
   of nonzero field elements: proves exact equivalence with `l.map (·⁻¹)` using 1 field inversion.
4. Pollard-rho collision extraction in both `AddCommGroup` (exact order `r`) and `ZMod r`.
-/

namespace PollardRhoCoords

section Projective12M2S

variable {R : Type*} [CommRing R]

/-- Homogeneous projective Weierstrass curve equation `Y^2 * Z = X^3 + a * X * Z^2 + b * Z^3`. -/
def onProj (a b X Y Z : R) : Prop :=
  Y ^ 2 * Z = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3

/-- Exact `12M + 2S` general projective addition (EFD `add-1998-cmo-2`). -/
def projAdd (X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let Y1Z2 := Y1 * Z2
  let X1Z2 := X1 * Z2
  let Z1Z2 := Z1 * Z2
  let u := Y2 * Z1 - Y1Z2
  let uu := u ^ 2
  let v := X2 * Z1 - X1Z2
  let vv := v ^ 2
  let vvv := v * vv
  let Rc := vv * X1Z2
  let Ac := uu * Z1Z2 - vvv - 2 * Rc
  let X3 := v * Ac
  let Y3 := u * (Rc - Ac) - vvv * Y1Z2
  let Z3 := vvv * Z1Z2
  (X3, Y3, Z3)

/-- Scale invariance of homogeneous projective coordinates `(λ X, λ Y, λ Z)`. -/
theorem proj_scale_invariant (a b lam X Y Z : R) (h : onProj a b X Y Z) :
    onProj a b (lam * X) (lam * Y) (lam * Z) := by
  dsimp only [onProj] at h ⊢
  linear_combination lam ^ 3 * h

/-- **`12M + 2S` projective addition preserves the curve equation** over any `[CommRing R]`. -/
theorem proj_add_12m2s_on_curve (a b X1 Y1 Z1 X2 Y2 Z2 : R)
    (h1 : onProj a b X1 Y1 Z1) (h2 : onProj a b X2 Y2 Z2) :
    onProj a b (projAdd X1 Y1 Z1 X2 Y2 Z2).1
      (projAdd X1 Y1 Z1 X2 Y2 Z2).2.1
      (projAdd X1 Y1 Z1 X2 Y2 Z2).2.2 := by
  dsimp only [onProj, projAdd] at h1 h2 ⊢
  set Y1Z2 := Y1 * Z2
  set X1Z2 := X1 * Z2
  set Z1Z2 := Z1 * Z2
  set Y2Z1 := Y2 * Z1
  set X2Z1 := X2 * Z1
  set u := Y2Z1 - Y1Z2
  set v := X2Z1 - X1Z2
  have h1s : Y1Z2 ^ 2 * Z1Z2 = X1Z2 ^ 3 + a * X1Z2 * Z1Z2 ^ 2 + b * Z1Z2 ^ 3 := by
    linear_combination Z2 ^ 3 * h1
  have h2s : Y2Z1 ^ 2 * Z1Z2 = X2Z1 ^ 3 + a * X2Z1 * Z1Z2 ^ 2 + b * Z1Z2 ^ 3 := by
    linear_combination Z1 ^ 3 * h2
  linear_combination
    (v ^ 6 * (2 * v ^ 3 + 3 * v ^ 2 * X1Z2 - u ^ 2 * Z1Z2)) * h1s +
    (v ^ 6 * (u ^ 2 * Z1Z2 - v ^ 3 - 3 * v ^ 2 * X1Z2)) * h2s

end Projective12M2S

section ProjectiveAffineEquiv

variable {F : Type*} [Field F]

/-- **Affine equivalence of `12M + 2S` projective addition**: for `Z1 ≠ 0`, `Z2 ≠ 0`,
and distinct affine x-coordinates `X1/Z1 ≠ X2/Z2`, `(X3/Z3, Y3/Z3)` matches affine addition. -/
theorem proj_add_12m2s_matches_affine (X1 Y1 Z1 X2 Y2 Z2 : F)
    (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) (hx : X1 / Z1 ≠ X2 / Z2) :
    let x1 := X1 / Z1
    let y1 := Y1 / Z1
    let x2 := X2 / Z2
    let y2 := Y2 / Z2
    let lam := (y2 - y1) / (x2 - x1)
    let x3 := lam ^ 2 - x1 - x2
    let y3 := lam * (x1 - x3) - y1
    let A := projAdd X1 Y1 Z1 X2 Y2 Z2
    A.1 / A.2.2 = x3 ∧ A.2.1 / A.2.2 = y3 := by
  dsimp only [projAdd]
  have hdx : X2 / Z2 - X1 / Z1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hv : X2 * Z1 - X1 * Z2 ≠ 0 := by
    intro h0
    apply hdx
    field_simp [hZ1, hZ2]
    linear_combination h0
  have hlam : (Y2 / Z2 - Y1 / Z1) / (X2 / Z2 - X1 / Z1) =
      (Y2 * Z1 - Y1 * Z2) / (X2 * Z1 - X1 * Z2) := by
    field_simp [hZ1, hZ2, hdx, hv]
  rw [hlam]
  generalize hvdef : X2 * Z1 - X1 * Z2 = v at hv ⊢
  constructor
  · field_simp [hZ1, hZ2, hv]
    rw [← hvdef]
    ring
  · field_simp [hZ1, hZ2, hv]
    rw [← hvdef]
    ring

/-- **Non-canonical coordinate obstruction (Jacobian)**: scaling `(X, Y, Z)` by `λ` with
`λ^2 ≠ 1` changes `X` whenever `X ≠ 0`, even though the affine point `(X/Z^2, Y/Z^3)` is unchanged. -/
theorem jacobian_noncanonical_coord (lam X : F) (hX : X ≠ 0) (hlam : lam ^ 2 ≠ 1) :
    lam ^ 2 * X ≠ X := by
  intro h
  apply hlam
  exact mul_right_cancel₀ hX (by rw [h, one_mul])

/-- **Non-canonical coordinate obstruction (Projective)**: scaling `(X, Y, Z)` by `λ ≠ 1`
changes `X` whenever `X ≠ 0`, even though `(X/Z, Y/Z)` is unchanged. -/
theorem projective_noncanonical_coord (lam X : F) (hX : X ≠ 0) (hlam : lam ≠ 1) :
    lam * X ≠ X := by
  intro h
  apply hlam
  exact mul_right_cancel₀ hX (by rw [h, one_mul])

end ProjectiveAffineEquiv

section MontgomeryBatchInversion

variable {F : Type*} [Field F]

/-- Two-pass Montgomery simultaneous inversion helper returning `(inverses, product)` in one
recursion with ZERO inversions inside the recursion (only a single `⁻¹` at the top level):
given `(l, acc, invAll)` where `invAll = (acc * l.prod)⁻¹`, returns
`(l.map (·⁻¹), l.prod)` using 3 multiplications per element (standard Montgomery trick). -/
def montgomeryRec (acc : F) : List F → F → List F × F
  | [], _ => ([], 1)
  | a :: t, invAll =>
      let (tInvs, tProd) := montgomeryRec (acc * a) t invAll
      let aInv := (invAll * tProd) * acc
      (aInv :: tInvs, a * tProd)

/-- Top-level Montgomery simultaneous inversion: ONE field inversion `(l.prod)⁻¹` for any `n`. -/
def montgomeryBatchInv (l : List F) : List F :=
  (montgomeryRec 1 l (l.prod)⁻¹).1

/-- Core invariant of `montgomeryRec`: for any nonzero prefix `acc` and list `l` of nonzero
elements with `invAll = (acc * l.prod)⁻¹`, `montgomeryRec` computes `(l.map (·⁻¹), l.prod)`. -/
theorem montgomery_rec_correct (l : List F) :
    ∀ (acc invAll : F),
      acc ≠ 0 →
      (∀ x ∈ l, x ≠ 0) →
      invAll = (acc * l.prod)⁻¹ →
      montgomeryRec acc l invAll = (l.map (·⁻¹), l.prod) := by
  induction l with
  | nil =>
      intro acc invAll _ _ _
      rfl
  | cons a t ih =>
      intro acc invAll hacc hnz hinv
      have ha : a ≠ 0 := hnz a (List.mem_cons_self ..)
      have ht : ∀ x ∈ t, x ≠ 0 := fun x hx => hnz x (List.mem_cons_of_mem a hx)
      have hprod_t : t.prod ≠ 0 := List.prod_ne_zero (fun h0 => ht 0 h0 rfl)
      have hacc_a : acc * a ≠ 0 := mul_ne_zero hacc ha
      have hinv' : invAll = (acc * a * t.prod)⁻¹ := by
        rw [hinv, List.prod_cons, mul_assoc]
      have hrec := ih (acc * a) invAll hacc_a ht hinv'
      dsimp only [montgomeryRec]
      rw [hrec]
      refine Prod.ext ?_ ?_
      · rw [List.map_cons]
        congr 1
        rw [hinv, List.prod_cons]
        field_simp [hacc, ha, hprod_t]
      · rw [List.prod_cons]

/-- **Arbitrary-length Montgomery simultaneous inversion theorem**: for any list `l` of nonzero
field elements, `montgomeryBatchInv l = l.map (·⁻¹)` using a single field inversion. -/
theorem montgomery_batch_inv_correct (l : List F) (hnz : ∀ x ∈ l, x ≠ 0) :
    montgomeryBatchInv l = l.map (·⁻¹) := by
  dsimp only [montgomeryBatchInv]
  have h := montgomery_rec_correct l 1 (l.prod)⁻¹ one_ne_zero hnz (by rw [one_mul])
  rw [h]

end MontgomeryBatchInversion

section PollardRhoExtraction

/-- **Group-level Pollard-rho collision relation**: if `G_gen` has exact order `r`
(`m • G_gen = 0 ↔ r ∣ m`) and `Q = k • G_gen`, then any collision
`a1 • G_gen + b1 • Q = a2 • G_gen + b2 • Q` implies `r ∣ ((a1 - a2) - (b2 - b1) * k)`. -/
theorem pollard_rho_group_collision {G : Type*} [AddCommGroup G]
    (G_gen Q : G) (r k a1 b1 a2 b2 : ℤ)
    (hord : ∀ m : ℤ, m • G_gen = 0 ↔ r ∣ m)
    (hQ : Q = k • G_gen)
    (hcoll : a1 • G_gen + b1 • Q = a2 • G_gen + b2 • Q) :
    r ∣ ((a1 - a2) - (b2 - b1) * k) := by
  rw [hQ, smul_smul, smul_smul, ← add_smul, ← add_smul] at hcoll
  have hzero : ((a1 - a2) - (b2 - b1) * k) • G_gen = 0 := by
    have hdiff : ((a1 + b1 * k) - (a2 + b2 * k)) • G_gen = 0 := by
      rw [sub_smul, hcoll, sub_self]
    have halg : (a1 + b1 * k) - (a2 + b2 * k) = (a1 - a2) - (b2 - b1) * k := by ring
    rwa [halg] at hdiff
  exact (hord _).mp hzero

/-- **Scalar extraction in `ZMod r`** for prime `r`: given `a1 + b1 * k = a2 + b2 * k`
and `b1 ≠ b2`, we recover `k = (a1 - a2) * (b2 - b1)⁻¹`. -/
theorem pollard_rho_collision_extract {r : ℕ} [Fact (Nat.Prime r)]
    (a1 b1 a2 b2 k : ZMod r)
    (h : a1 + b1 * k = a2 + b2 * k)
    (hb : b1 ≠ b2) :
    (a1 - a2) * (b2 - b1)⁻¹ = k := by
  have hne : b2 - b1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  have hsub : a1 - a2 = (b2 - b1) * k := by
    linear_combination h
  rw [hsub]
  field_simp [hne]

end PollardRhoExtraction

end PollardRhoCoords

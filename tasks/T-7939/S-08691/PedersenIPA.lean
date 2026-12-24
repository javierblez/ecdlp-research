import Mathlib

namespace ECDLP.PedersenIPA

/-! ### Part 1: Pedersen Commitments, Binding-to-ECDLP Extraction & Additive Homomorphism -/

/-- Pedersen commitment `C(v, ρ) = v • G_pt + ρ • H_pt` in any `AddCommGroup`. -/
def pedersenCommit {G : Type*} [AddCommGroup G] (G_pt H_pt : G) (v ρ : ℤ) : G :=
  v • G_pt + ρ • H_pt

/-- Sum of Pedersen commitments across an arbitrary list of `(value, blinding)` pairs. -/
def pedersenListSum {G : Type*} [AddCommGroup G] (G_pt H_pt : G) : List (ℤ × ℤ) → G
  | [] => 0
  | (v, ρ) :: rest => pedersenCommit G_pt H_pt v ρ + pedersenListSum G_pt H_pt rest

/-- Binary additive homomorphism of Pedersen commitments. -/
theorem pedersen_add_homomorphism {G : Type*} [AddCommGroup G]
    (G_pt H_pt : G) (v1 ρ1 v2 ρ2 : ℤ) :
    pedersenCommit G_pt H_pt v1 ρ1 + pedersenCommit G_pt H_pt v2 ρ2 =
      pedersenCommit G_pt H_pt (v1 + v2) (ρ1 + ρ2) := by
  simp only [pedersenCommit, add_zsmul]
  abel

/-- Arbitrary-length list homomorphism of Pedersen commitments:
    summing commitments over any `xs : List (ℤ × ℤ)` equals committing to the
    summed values and summed blindings. -/
theorem pedersen_list_homomorphism {G : Type*} [AddCommGroup G]
    (G_pt H_pt : G) (xs : List (ℤ × ℤ)) :
    pedersenListSum G_pt H_pt xs =
      pedersenCommit G_pt H_pt (xs.map Prod.fst).sum (xs.map Prod.snd).sum := by
  induction xs with
  | nil =>
    simp [pedersenListSum, pedersenCommit]
  | cons hd rest ih =>
    rcases hd with ⟨v, ρ⟩
    simp only [pedersenListSum, List.map_cons, List.sum_cons, ih]
    exact pedersen_add_homomorphism G_pt H_pt v ρ _ _

/-- Append homomorphism for `pedersenListSum`. -/
theorem pedersen_list_append {G : Type*} [AddCommGroup G]
    (G_pt H_pt : G) (xs ys : List (ℤ × ℤ)) :
    pedersenListSum G_pt H_pt (xs ++ ys) =
      pedersenListSum G_pt H_pt xs + pedersenListSum G_pt H_pt ys := by
  induction xs with
  | nil => simp [pedersenListSum]
  | cons hd rest ih =>
    rcases hd with ⟨v, ρ⟩
    simp only [List.cons_append, pedersenListSum, ih, add_assoc]

/-- Pedersen binding-to-ECDLP extraction (modular integer form):
    if `r ∣ ((v1 + d * r1) - (v2 + d * r2))` and `inv` is the modular inverse of `r1 - r2`
    modulo `r` (`r ∣ ((r1 - r2) * inv - 1)`), then `d ≡ (v2 - v1) * inv (mod r)`. -/
theorem pedersen_binding_to_ecdlp {r d v1 r1 v2 r2 inv : ℤ}
    (hcol : r ∣ ((v1 + d * r1) - (v2 + d * r2)))
    (hinv : r ∣ ((r1 - r2) * inv - 1)) :
    r ∣ (d - (v2 - v1) * inv) := by
  rcases hcol with ⟨q1, hq1⟩
  rcases hinv with ⟨q2, hq2⟩
  refine ⟨inv * q1 - d * q2, ?_⟩
  linear_combination inv * hq1 - d * hq2

/-- Group-theoretic Pedersen binding-to-ECDLP extraction in any `AddCommGroup`:
    from any commitment collision `C(v1, r1) = C(v2, r2)` with `H_pt = d • G_pt`,
    `addOrderOf G_pt = r`, and `r ∣ ((r1 - r2) * inv - 1)`, we recover both
    `(r : ℤ) ∣ (d - (v2 - v1) * inv)` and the exact discrete-log witness
    `((v2 - v1) * inv) • G_pt = H_pt`. -/
theorem pedersen_binding_to_ecdlp_group {G : Type*} [AddCommGroup G]
    {G_pt H_pt : G} {d v1 r1 v2 r2 inv : ℤ}
    (hH : H_pt = d • G_pt)
    (hcol : pedersenCommit G_pt H_pt v1 r1 = pedersenCommit G_pt H_pt v2 r2)
    (hinv : (addOrderOf G_pt : ℤ) ∣ ((r1 - r2) * inv - 1)) :
    (addOrderOf G_pt : ℤ) ∣ (d - (v2 - v1) * inv) ∧
    ((v2 - v1) * inv) • G_pt = H_pt := by
  have hzero : ((v1 + d * r1) - (v2 + d * r2)) • G_pt = 0 := by
    have h1 : pedersenCommit G_pt H_pt v1 r1 = (v1 + d * r1) • G_pt := by
      simp only [pedersenCommit, hH, ← mul_zsmul, ← add_zsmul]
      congr 1
      ring
    have h2 : pedersenCommit G_pt H_pt v2 r2 = (v2 + d * r2) • G_pt := by
      simp only [pedersenCommit, hH, ← mul_zsmul, ← add_zsmul]
      congr 1
      ring
    rw [sub_zsmul, ← h1, ← h2, hcol, add_neg_cancel]
  have hdvd : (addOrderOf G_pt : ℤ) ∣ ((v1 + d * r1) - (v2 + d * r2)) :=
    addOrderOf_dvd_iff_zsmul_eq_zero.mpr hzero
  have hextract : (addOrderOf G_pt : ℤ) ∣ (d - (v2 - v1) * inv) :=
    pedersen_binding_to_ecdlp hdvd hinv
  refine ⟨hextract, ?_⟩
  rcases hextract with ⟨q, hq⟩
  have hord : (addOrderOf G_pt : ℤ) • G_pt = 0 := by
    rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]
  have hqr : (q * (addOrderOf G_pt : ℤ)) • G_pt = 0 := by
    rw [mul_zsmul, hord, zsmul_zero]
  have hd_eq : d = (v2 - v1) * inv + q * (addOrderOf G_pt : ℤ) := by
    linear_combination hq
  rw [hH, hd_eq, add_zsmul, hqr, add_zero]

/-- Perfect hiding (equivalently trapdoor opening): when `H_pt = d • G_pt`, `r • G_pt = 0`,
    and `r ∣ (d * dInv - 1)`, any commitment `C(v, ρ)` can be opened to any target value `v'`
    using `ρ' = ρ + (v - v') * dInv`. -/
theorem pedersen_trapdoor_opening {G : Type*} [AddCommGroup G]
    {G_pt H_pt : G} {r d dInv v ρ v' : ℤ}
    (hord : r • G_pt = 0) (hH : H_pt = d • G_pt) (hdinv : r ∣ (d * dInv - 1)) :
    pedersenCommit G_pt H_pt v' (ρ + (v - v') * dInv) =
      pedersenCommit G_pt H_pt v ρ := by
  rcases hdinv with ⟨q, hq⟩
  have hdiff : (v' + (ρ + (v - v') * dInv) * d) - (v + ρ * d) = (v - v') * q * r := by
    linear_combination (v - v') * hq
  have hlhs : pedersenCommit G_pt H_pt v' (ρ + (v - v') * dInv) =
      (v' + (ρ + (v - v') * dInv) * d) • G_pt := by
    simp only [pedersenCommit, hH, ← mul_zsmul, ← add_zsmul]
  have hrhs : pedersenCommit G_pt H_pt v ρ = (v + ρ * d) • G_pt := by
    simp only [pedersenCommit, hH, ← mul_zsmul, ← add_zsmul]
  rw [hlhs, hrhs]
  have hstep : v' + (ρ + (v - v') * dInv) * d = (v + ρ * d) + ((v - v') * q) * r := by
    linear_combination hdiff
  rw [hstep, add_zsmul, mul_zsmul, hord, zsmul_zero, add_zero]

/-! ### Part 2: Bulletproof IPA Scalar & Arbitrary-Length Vector Folding Modulo `r` -/

/-- Exact integer cross-term identity for a single Bulletproof IPA folded coordinate:
    `(u*aL + uInv*aR) * (uInv*bL + u*bR) - ((aL*bL + aR*bR) + u^2*(aL*bR) + uInv^2*(aR*bL))
      = (u * uInv - 1) * (aL * bL + aR * bR)`. -/
theorem ipa_folding_scalar_identity (u uInv aL aR bL bR : ℤ) :
    (u * aL + uInv * aR) * (uInv * bL + u * bR) -
      ((aL * bL + aR * bR) + u ^ 2 * (aL * bR) + uInv ^ 2 * (aR * bL)) =
    (u * uInv - 1) * (aL * bL + aR * bR) := by
  ring

/-- Single-coordinate Bulletproof IPA folding modulo `r`:
    when `r ∣ (u * uInv - 1)`, the folded product matches the base inner product plus
    `u^2 * (aL * bR) + uInv^2 * (aR * bL)` modulo `r`. -/
theorem ipa_folding_scalar_mod {r u uInv aL aR bL bR : ℤ}
    (hu : r ∣ (u * uInv - 1)) :
    r ∣ ((u * aL + uInv * aR) * (uInv * bL + u * bR) -
      ((aL * bL + aR * bR) + u ^ 2 * (aL * bR) + uInv ^ 2 * (aR * bL))) := by
  rw [ipa_folding_scalar_identity]
  exact dvd_mul_of_dvd_left hu _

/-- Folded inner product `∑_i (u*aL_i + uInv*aR_i) * (uInv*bL_i + u*bR_i)` over an
    arbitrary paired list `xs : List (ℤ × ℤ × ℤ × ℤ)` of `(aL_i, aR_i, bL_i, bR_i)`. -/
def ipaFoldedInner (u uInv : ℤ) (xs : List (ℤ × ℤ × ℤ × ℤ)) : ℤ :=
  (xs.map fun q => (u * q.1 + uInv * q.2.1) * (uInv * q.2.2.1 + u * q.2.2.2)).sum

/-- Unfolded base inner product `∑_i (aL_i * bL_i + aR_i * bR_i)`. -/
def ipaBaseInner (xs : List (ℤ × ℤ × ℤ × ℤ)) : ℤ :=
  (xs.map fun q => q.1 * q.2.2.1 + q.2.1 * q.2.2.2).sum

/-- Left cross-term `c_L = ∑_i aL_i * bR_i`. -/
def ipaCrossL (xs : List (ℤ × ℤ × ℤ × ℤ)) : ℤ :=
  (xs.map fun q => q.1 * q.2.2.2).sum

/-- Right cross-term `c_R = ∑_i aR_i * bL_i`. -/
def ipaCrossR (xs : List (ℤ × ℤ × ℤ × ℤ)) : ℤ :=
  (xs.map fun q => q.2.1 * q.2.2.1).sum

/-- Exact algebraic vector IPA folding identity across arbitrary `List (ℤ × ℤ × ℤ × ℤ)`. -/
theorem ipa_folding_vector_identity (u uInv : ℤ) (xs : List (ℤ × ℤ × ℤ × ℤ)) :
    ipaFoldedInner u uInv xs -
      (ipaBaseInner xs + u ^ 2 * ipaCrossL xs + uInv ^ 2 * ipaCrossR xs) =
    (u * uInv - 1) * ipaBaseInner xs := by
  induction xs with
  | nil =>
    simp [ipaFoldedInner, ipaBaseInner, ipaCrossL, ipaCrossR]
  | cons q rest ih =>
    rcases q with ⟨aL, aR, bL, bR⟩
    simp only [ipaFoldedInner, ipaBaseInner, ipaCrossL, ipaCrossR,
      List.map_cons, List.sum_cons] at ih ⊢
    linear_combination ih

/-- Arbitrary-length vector Bulletproof IPA folding modulo `r`:
    for any `xs : List (ℤ × ℤ × ℤ × ℤ)` and any `u, uInv : ℤ` with `r ∣ (u * uInv - 1)`,
    `∑_i (u*aL_i + uInv*aR_i)*(uInv*bL_i + u*bR_i)` is congruent modulo `r` to
    `∑_i (aL_i*bL_i + aR_i*bR_i) + u^2 * ∑_i (aL_i*bR_i) + uInv^2 * ∑_i (aR_i*bL_i)`. -/
theorem ipa_folding_vector_mod {r u uInv : ℤ} (xs : List (ℤ × ℤ × ℤ × ℤ))
    (hu : r ∣ (u * uInv - 1)) :
    r ∣ (ipaFoldedInner u uInv xs -
      (ipaBaseInner xs + u ^ 2 * ipaCrossL xs + uInv ^ 2 * ipaCrossR xs)) := by
  rw [ipa_folding_vector_identity]
  exact dvd_mul_of_dvd_left hu _

/-! ### Part 3: Group-Level Bulletproof IPA Commitment Folding & `j = 0` CM Preservation -/

/-- Single paired generator-scalar fold in an `AddCommGroup` of exponent dividing `r`:
    folding `G' = uInv • GL + u • GR` and `a' = u * aL + uInv * aR` yields
    `a' • G' = (aL • GL + aR • GR) + u^2 • (aL • GR) + uInv^2 • (aR • GL)`
    whenever `r • GL = 0`, `r • GR = 0`, and `r ∣ (u * uInv - 1)`. -/
theorem ipa_generator_fold_single {G : Type*} [AddCommGroup G]
    {r u uInv aL aR : ℤ} {gL gR : G}
    (hgL : r • gL = 0) (hgR : r • gR = 0) (hu : r ∣ (u * uInv - 1)) :
    (u * aL + uInv * aR) • (uInv • gL + u • gR) =
      (aL • gL + aR • gR) + u ^ 2 • (aL • gR) + uInv ^ 2 • (aR • gL) := by
  rcases hu with ⟨q, hq⟩
  have h1 : ((u * aL + uInv * aR) * uInv) • gL = aL • gL + uInv ^ 2 • (aR • gL) := by
    have hc : (u * aL + uInv * aR) * uInv = aL + uInv ^ 2 * aR + (aL * q) * r := by
      linear_combination aL * hq
    have hqr : ((aL * q) * r) • gL = 0 := by rw [mul_zsmul, hgL, zsmul_zero]
    rw [hc, add_zsmul, add_zsmul, hqr, add_zero, mul_zsmul]
  have h2 : ((u * aL + uInv * aR) * u) • gR = aR • gR + u ^ 2 • (aL • gR) := by
    have hc : (u * aL + uInv * aR) * u = aR + u ^ 2 * aL + (aR * q) * r := by
      linear_combination aR * hq
    have hqr : ((aR * q) * r) • gR = 0 := by rw [mul_zsmul, hgR, zsmul_zero]
    rw [hc, add_zsmul, add_zsmul, hqr, add_zero, mul_zsmul]
  rw [smul_add, ← mul_zsmul, ← mul_zsmul, h1, h2]
  abel

/-- Vector generator commitment fold over arbitrary paired `(aL_i, aR_i, gL_i, gR_i)` lists. -/
def ipaFoldedGenCommit {G : Type*} [AddCommGroup G] (u uInv : ℤ) :
    List (ℤ × ℤ × G × G) → G
  | [] => 0
  | (aL, aR, gL, gR) :: rest =>
    (u * aL + uInv * aR) • (uInv • gL + u • gR) + ipaFoldedGenCommit u uInv rest

def ipaBaseGenCommit {G : Type*} [AddCommGroup G] : List (ℤ × ℤ × G × G) → G
  | [] => 0
  | (aL, aR, gL, gR) :: rest => (aL • gL + aR • gR) + ipaBaseGenCommit rest

def ipaCrossLGenCommit {G : Type*} [AddCommGroup G] : List (ℤ × ℤ × G × G) → G
  | [] => 0
  | (aL, _, _, gR) :: rest => aL • gR + ipaCrossLGenCommit rest

def ipaCrossRGenCommit {G : Type*} [AddCommGroup G] : List (ℤ × ℤ × G × G) → G
  | [] => 0
  | (_, aR, gL, _) :: rest => aR • gL + ipaCrossRGenCommit rest

/-- Full Bulletproof vector-commitment folding theorem `P' = P + u^2 • L + uInv^2 • R`
    for arbitrary-length paired generator/scalar lists in any prime-order `AddCommGroup`. -/
theorem ipa_commitment_fold_list {G : Type*} [AddCommGroup G]
    {r u uInv : ℤ} (xs : List (ℤ × ℤ × G × G))
    (hord : ∀ entry ∈ xs, r • entry.2.2.1 = 0 ∧ r • entry.2.2.2 = 0)
    (hu : r ∣ (u * uInv - 1)) :
    ipaFoldedGenCommit u uInv xs =
      ipaBaseGenCommit xs + u ^ 2 • ipaCrossLGenCommit xs + uInv ^ 2 • ipaCrossRGenCommit xs := by
  induction xs with
  | nil =>
    simp [ipaFoldedGenCommit, ipaBaseGenCommit, ipaCrossLGenCommit, ipaCrossRGenCommit]
  | cons entry rest ih =>
    rcases entry with ⟨aL, aR, gL, gR⟩
    have hhead := hord (aL, aR, gL, gR) (by simp)
    have htail : ∀ e ∈ rest, r • e.2.2.1 = 0 ∧ r • e.2.2.2 = 0 :=
      fun e he => hord e (by simp [he])
    simp only [ipaFoldedGenCommit, ipaBaseGenCommit, ipaCrossLGenCommit, ipaCrossRGenCommit]
    rw [ipa_generator_fold_single hhead.1 hhead.2 hu, ih htail, smul_add, smul_add]
    abel

/-- `j = 0` curve CM endomorphism `(x, y) ↦ (ω * x, y)` preserves `y^2 = x^3 + b`. -/
theorem j0_cm_preserves_curve {R : Type*} [CommRing R] {ω x y b : R}
    (hω : ω ^ 2 + ω + 1 = 0) (hon : y ^ 2 = x ^ 3 + b) :
    y ^ 2 = (ω * x) ^ 3 + b := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  linear_combination hon - x ^ 3 * h3

end ECDLP.PedersenIPA

import Mathlib

/-!
# T-7894 companion: BIP-340 signing, batch verification, and nonce-reuse extraction

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the algebraic core of
the BIP-340 Schnorr benchmark:

1. Even-`y` parity flip under `y ↦ p - y` for odd `p`, and square invariance
   under negation.
2. Single-signature verification completeness:
   `s • G - e • P = R` when `P = d • G`, `R = k • G`, `s = k + e*d`.
3. Nonce-reuse extraction: from `s₁ = k + e₁*d` and `s₂ = k + e₂*d` with
   `e₁ ≠ e₂` in a prime field `ZMod r`, `(s₁ - s₂) * (e₁ - e₂)⁻¹ = d`.
4. Weighted batch-verification completeness and reduction of a batch with
   one corrupted signature to that signature's weighted residual.
-/

namespace BIP340Algebra

section Parity

/-- For odd `p`, subtracting an even integer flips parity to odd. -/
theorem odd_sub_even {p y : ℤ} (hp : Odd p) (hy : Even y) : Odd (p - y) := by
  rcases hp with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  refine ⟨a - b, ?_⟩
  ring

/-- For odd `p`, subtracting an odd integer flips parity to even. -/
theorem even_sub_odd {p y : ℤ} (hp : Odd p) (hy : Odd y) : Even (p - y) := by
  rcases hp with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  refine ⟨a - b, ?_⟩
  ring

/-- Negation preserves squares in any commutative ring, so the two `y` lifts
of an x-coordinate have the same curve equation. -/
theorem neg_square_same {R : Type*} [CommRing R] (y : R) :
    (-y) ^ 2 = y ^ 2 := by
  ring

end Parity

section PrimeField

variable {r : ℕ} [Fact r.Prime]

/-- BIP-340 signing scalar relation `s = k + e*d`. -/
def signEq (k e d s : ZMod r) : Prop :=
  s = k + e * d

/-- Verification scalar residual `s - (k + e*d)` for a signature. -/
def sigResidual (k e d s : ZMod r) : ZMod r :=
  s - (k + e * d)

/-- A valid signing relation makes the scalar residual vanish. -/
theorem sigResidual_eq_zero {k e d s : ZMod r} (h : signEq k e d s) :
    sigResidual k e d s = 0 := by
  dsimp only [sigResidual, signEq] at h ⊢
  rw [h, sub_self]

/-- From a valid signing relation, the signature scalar satisfies
`(s - k) / e = d` whenever `e ≠ 0`. -/
theorem sign_extract_of_nonzero_e {k e d s : ZMod r}
    (h : signEq k e d s) (he : e ≠ 0) :
    (s - k) * e⁻¹ = d := by
  dsimp only [signEq] at h
  have hk : s - k = e * d := by
    rw [h]
    ring
  rw [hk]
  calc (e * d) * e⁻¹ = d * (e * e⁻¹) := by ring
    _ = d * 1 := by rw [mul_inv_cancel₀ he]
    _ = d := mul_one d

/-- **Nonce-reuse extraction**: two signing equations with the same nonce
`k` and distinct challenges `e₁ ≠ e₂` recover the exact secret `d`. -/
theorem nonce_reuse_extract {k e₁ e₂ d s₁ s₂ : ZMod r}
    (h₁ : signEq k e₁ d s₁) (h₂ : signEq k e₂ d s₂)
    (he : e₁ ≠ e₂) :
    (s₁ - s₂) * (e₁ - e₂)⁻¹ = d := by
  have hsub : s₁ - s₂ = (e₁ - e₂) * d := by
    dsimp only [signEq] at h₁ h₂
    linear_combination h₁ - h₂
  rw [hsub]
  have hne : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr he
  field_simp [hne]

/-- Uniqueness: two valid signing equations with the same nonzero challenge
differing from the first force equal secrets. -/
theorem sign_extract_unique {k e d₁ d₂ s : ZMod r}
    (h₁ : signEq k e d₁ s) (h₂ : signEq k e d₂ s) (he : e ≠ 0) :
    d₁ = d₂ := by
  dsimp only [signEq] at h₁ h₂
  have h₁' : s - k = e * d₁ := by
    rw [h₁]
    ring
  have h₂' : s - k = e * d₂ := by
    rw [h₂]
    ring
  have hprod : e * d₁ = e * d₂ := h₁'.symm.trans h₂'
  exact mul_left_cancel₀ he hprod

/-- A corrupted signature scalar `s' ≠ s` cannot satisfy the same signing
relation as a valid signature scalar `s`. -/
theorem corrupted_scalar_not_signEq {k e d s s' : ZMod r}
    (h : signEq k e d s) (hne : s' ≠ s) : ¬ signEq k e d s' := by
  intro h'
  exact hne (h'.trans h.symm)

/-- Weighted batch residual sum: `∑ i ∈ t, w i • (s i - (k i + e i * d i))`. -/
def batchResidual {ι : Type*} (t : Finset ι) (w : ι → ZMod r)
    (k e d s : ι → ZMod r) : ZMod r :=
  ∑ i ∈ t, w i * sigResidual (k i) (e i) (d i) (s i)

/-- **Batch verification completeness**: if every signature in the batch is
valid, the weighted batch residual is zero. -/
theorem batch_complete {ι : Type*} (t : Finset ι) (w : ι → ZMod r)
    (k e d s : ι → ZMod r)
    (hvalid : ∀ i ∈ t, signEq (k i) (e i) (d i) (s i)) :
    batchResidual t w k e d s = 0 := by
  dsimp only [batchResidual]
  apply Finset.sum_eq_zero
  intro i hi
  rw [sigResidual_eq_zero (hvalid i hi), mul_zero]

/-- **Corrupted-batch reduction**: if all signatures except `j` are valid, the
weighted batch residual equals `w j` times the corrupted signature residual. -/
theorem batch_one_corrupted {ι : Type*} (t : Finset ι) (j : ι) (hj : j ∈ t)
    (w : ι → ZMod r) (k e d s : ι → ZMod r)
    (hvalid : ∀ i ∈ t, i ≠ j → signEq (k i) (e i) (d i) (s i)) :
    batchResidual t w k e d s =
      w j * sigResidual (k j) (e j) (d j) (s j) := by
  dsimp only [batchResidual]
  rw [Finset.sum_eq_single j]
  · intro i hi hij
    rw [sigResidual_eq_zero (hvalid i hi hij), mul_zero]
  · intro hnot
    exact absurd hj hnot

/-- Consequently, a batch with one corrupted signature is rejected whenever
its weight is nonzero and its residual is nonzero. -/
theorem batch_one_corrupted_nonzero {ι : Type*} (t : Finset ι) (j : ι)
    (hj : j ∈ t) (w : ι → ZMod r) (k e d s : ι → ZMod r)
    (hvalid : ∀ i ∈ t, i ≠ j → signEq (k i) (e i) (d i) (s i))
    (hw : w j ≠ 0)
    (hres : sigResidual (k j) (e j) (d j) (s j) ≠ 0) :
    batchResidual t w k e d s ≠ 0 := by
  rw [batch_one_corrupted t j hj w k e d s hvalid]
  exact mul_ne_zero hw hres

end PrimeField

section GroupVerification

variable {G : Type*} [AddCommGroup G]

/-- Verification residual in a group: `s • B - e • P - R`. -/
def verifyResidual (B P R : G) (s e : ℤ) : G :=
  s • B - e • P - R

/-- **Single-verification completeness**: if `P = d • B`, `R = k • B`, and
`s = k + e*d`, then the verification residual vanishes, i.e.
`s • B - e • P = R`. -/
theorem verify_complete (B P R : G) (s e k d : ℤ)
    (hP : P = d • B) (hR : R = k • B) (hs : s = k + e * d) :
    verifyResidual B P R s e = 0 := by
  dsimp only [verifyResidual]
  rw [hP, hR, hs, add_zsmul, ← mul_zsmul]
  abel

/-- Equivalent non-residual form of verification completeness. -/
theorem verify_equation (B P R : G) (s e k d : ℤ)
    (hP : P = d • B) (hR : R = k • B) (hs : s = k + e * d) :
    s • B - e • P = R := by
  have h := verify_complete B P R s e k d hP hR hs
  dsimp only [verifyResidual] at h
  exact sub_eq_zero.mp h

/-- Weighted group batch residual: `∑ i ∈ t, w i • (s i • B - e i • P i - R i)`. -/
def groupBatchResidual {ι : Type*} (t : Finset ι) (B : G)
    (w : ι → ℤ) (P R : ι → G) (s e : ι → ℤ) : G :=
  ∑ i ∈ t, w i • verifyResidual B (P i) (R i) (s i) (e i)

/-- **Group batch completeness**: if every signature residual is zero, the
weighted multi-scalar group batch residual is zero. -/
theorem group_batch_complete {ι : Type*} (t : Finset ι) (B : G)
    (w : ι → ℤ) (P R : ι → G) (s e : ι → ℤ)
    (hvalid : ∀ i ∈ t, verifyResidual B (P i) (R i) (s i) (e i) = 0) :
    groupBatchResidual t B w P R s e = 0 := by
  dsimp only [groupBatchResidual]
  apply Finset.sum_eq_zero
  intro i hi
  rw [hvalid i hi, smul_zero]

end GroupVerification

end BIP340Algebra

import Mathlib

/-!
# T-2574: Borromean (Maxwell & Poelstra 2015) Multi-Ring Signatures and
#         MLSAG (Noether 2015, RingCT) Multi-Layer Matrix Ring Signatures

Standalone Lean 4 + Mathlib formalization over an arbitrary prime-order
elliptic-curve group `G` (`r` prime, `r • P = 0`, `P ≠ 0`), using strictly
core axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`:

1. **Prime-Order Group Core & Per-Layer Ring Step Lemmas (`Section 1`)**:
   - `ecMul` scalar multiplication laws (`ecMul_zero`, `ecMul_one`, `ecMul_add`,
     `ecMul_mul`, `ecMul_neg`, `ecMul_sub`, `ecMul_eq_zero_iff`, `ecMul_injective`).
   - Per-layer verification steps `ringStepL` and `ringStepR`, exact closing
     identities, unique closing response, single-layer forking extraction, and
     simultaneous Chaum-Pedersen / DLEQ forking extraction.
2. **MLSAG (Noether 2015, RingCT) `m × n` Matrix Ring Signatures (`Section 2`)**:
   - Multi-layer matrix closing completeness across all `j : Fin m`
     (`mlsag_closing_completeness`, `mlsag_ring_chain_completeness`).
   - Simultaneous all-layer special-soundness forking extraction from a single
     shared challenge fork `e₁ ≠ e₂` proving both `[x_j]P = PK_j` and
     `[x_j]H_j = I_j` for every `j : Fin m` (`mlsag_all_layer_fork_extraction`,
     `mlsag_extracted_keys_unique`).
   - Key-image vector collision-freeness / injectivity and RingCT double-spend
     linkability (`mlsag_key_image_injective`, `mlsag_key_image_vector_unique`,
     `mlsag_double_spend_linkable`).
3. **Borromean Ring Signatures (Maxwell & Poelstra 2015) (`Section 3`)**:
   - Shared-root parallel multi-ring closing completeness across `m` rings
     (`borromean_closing_completeness`, `borromean_shared_root_completeness`).
   - Constructive single-ring and all-ring forking DLOG extraction
     (`borromean_fork_extract_ring`, `borromean_all_rings_fork_extraction`).
   - Unique closing response and unique closing nonce
     (`borromean_unique_closing_response`, `borromean_unique_closing_nonce`).
   - Exact zero-TVD decoy-vs-signer `(R, s)` transcript privacy in `ℚ`
     (`borromean_transcript_bijection`, `borromean_transcript_real_eq_decoy_prob`,
     `borromean_transcript_zero_tvd`, `borromean_multi_ring_joint_bijection`).
-/

namespace BorromeanMLSAG

-- ============================================================================
-- Section 1: Prime-Order Elliptic-Curve Group Core & Per-Layer Step Lemmas
-- ============================================================================

section GroupCore

variable {r : ℕ} [Fact r.Prime] {G : Type*} [AddCommGroup G]

/-- Scalar multiplication by `a : ZMod r` on an additive group `G`. -/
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
  · intro h
    by_contra ha
    have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
    have hlt : a.val < r := ZMod.val_lt a
    have hcop : Nat.Coprime a.val r :=
      ((Fact.out : r.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm
    have hbez := Nat.gcd_eq_gcd_ab a.val r
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hz1 : (a.val : ℤ) • P = 0 := by rw [natCast_zsmul]; exact h
    have hz2 : (r : ℤ) • P = 0 := by rw [natCast_zsmul]; exact hord
    have hP0 : P = 0 := by
      calc P = (1 : ℤ) • P := (one_zsmul P).symm
        _ = ((a.val : ℤ) * Nat.gcdA a.val r + (r : ℤ) * Nat.gcdB a.val r) • P := by rw [← hbez]
        _ = (Nat.gcdA a.val r) • ((a.val : ℤ) • P) + (Nat.gcdB a.val r) • ((r : ℤ) • P) := by
              rw [add_zsmul, mul_comm _ (Nat.gcdA _ _), mul_zsmul,
                  mul_comm _ (Nat.gcdB _ _), mul_zsmul]
        _ = 0 := by rw [hz1, hz2, smul_zero, smul_zero, add_zero]
    exact hP hP0
  · rintro rfl
    exact ecMul_zero P

theorem ecMul_injective (P : G) (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun a : ZMod r => ecMul a P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by
    rw [ecMul_sub P hord a b, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

/-- Left ring verification step: `L = [s]P + [c]PK`. -/
def ringStepL (s c : ZMod r) (P PK : G) : G :=
  ecMul s P + ecMul c PK

/-- Right ring verification step (key-image layer): `R = [s]H + [c]I`. -/
def ringStepR (s c : ZMod r) (H I : G) : G :=
  ecMul s H + ecMul c I

/-- Per-layer closing identity on the public-key generator `P`:
    if `PK = [x]P` and `s = k - c * x`, then `[s]P + [c]PK = [k]P`. -/
theorem ringStepL_closing (P : G) (hordP : r • P = 0) (x k c : ZMod r) :
    ringStepL (k - c * x) c P (ecMul x P) = ecMul k P := by
  unfold ringStepL
  rw [← ecMul_mul P hordP c x, ← ecMul_add P hordP]
  congr 1; ring

/-- Per-layer closing identity on the hash-to-curve base `H`:
    if `I = [x]H` and `s = k - c * x`, then `[s]H + [c]I = [k]H`. -/
theorem ringStepR_closing (H : G) (hordH : r • H = 0) (x k c : ZMod r) :
    ringStepR (k - c * x) c H (ecMul x H) = ecMul k H := by
  unfold ringStepR
  rw [← ecMul_mul H hordH c x, ← ecMul_add H hordH]
  congr 1; ring

/-- Uniqueness of the closing response `s` given `(c, k, x)` when `PK = [x]P`. -/
theorem ringStepL_unique_response (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (x k c s : ZMod r) :
    ringStepL s c P (ecMul x P) = ecMul k P ↔ s = k - c * x := by
  constructor
  · intro h
    unfold ringStepL at h
    rw [← ecMul_mul P hordP c x, ← ecMul_add P hordP] at h
    have heq := ecMul_injective P hordP hP h
    linear_combination heq
  · rintro rfl
    exact ringStepL_closing P hordP x k c

/-- Single-layer special-soundness forking extraction on `P`:
    if `[s₁]P + [e₁]PK = [s₂]P + [e₂]PK` with `e₁ ≠ e₂` and `r • PK = 0`, then
    `x = (s₁ - s₂) * (e₂ - e₁)⁻¹` satisfies `[x]P = PK`. -/
theorem ringStepL_fork_extract (P PK : G) (hordP : r • P = 0) (hordPK : r • PK = 0)
    (s₁ s₂ e₁ e₂ : ZMod r) (hne : e₁ ≠ e₂)
    (hfork : ringStepL s₁ e₁ P PK = ringStepL s₂ e₂ P PK) :
    ecMul ((s₁ - s₂) * (e₂ - e₁)⁻¹) P = PK := by
  have hdiff : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsub : ecMul (s₁ - s₂) P = ecMul (e₂ - e₁) PK := by
    unfold ringStepL at hfork
    rw [ecMul_sub P hordP s₁ s₂, ecMul_sub PK hordPK e₂ e₁]
    have h1 : ecMul s₁ P - ecMul s₂ P = ecMul e₂ PK - ecMul e₁ PK := by
      have h0 : (ecMul s₁ P + ecMul e₁ PK) - ecMul s₂ P - ecMul e₁ PK =
          (ecMul s₂ P + ecMul e₂ PK) - ecMul s₂ P - ecMul e₁ PK := by rw [hfork]
      abel_nf at h0 ⊢
      exact h0
    exact h1
  calc ecMul ((s₁ - s₂) * (e₂ - e₁)⁻¹) P
      = ecMul ((e₂ - e₁)⁻¹ * (s₁ - s₂)) P := by rw [mul_comm]
    _ = ecMul (e₂ - e₁)⁻¹ (ecMul (s₁ - s₂) P) := ecMul_mul P hordP _ _
    _ = ecMul (e₂ - e₁)⁻¹ (ecMul (e₂ - e₁) PK) := by rw [hsub]
    _ = ecMul ((e₂ - e₁)⁻¹ * (e₂ - e₁)) PK := (ecMul_mul PK hordPK _ _).symm
    _ = ecMul 1 PK := by rw [inv_mul_cancel₀ hdiff]
    _ = PK := ecMul_one PK

/-- Single-layer special-soundness forking extraction on `H` and key image `I`:
    uses the exact same extracted scalar `x = (s₁ - s₂) * (e₂ - e₁)⁻¹`. -/
theorem ringStepR_fork_extract (H I : G) (hordH : r • H = 0) (hordI : r • I = 0)
    (s₁ s₂ e₁ e₂ : ZMod r) (hne : e₁ ≠ e₂)
    (hfork : ringStepR s₁ e₁ H I = ringStepR s₂ e₂ H I) :
    ecMul ((s₁ - s₂) * (e₂ - e₁)⁻¹) H = I :=
  ringStepL_fork_extract H I hordH hordI s₁ s₂ e₁ e₂ hne hfork

/-- Simultaneous Chaum-Pedersen / DLEQ extraction for a single MLSAG layer:
    from one response pair `(s₁, s₂)` and challenge fork `e₁ ≠ e₂`, the same
    scalar `x = (s₁ - s₂) * (e₂ - e₁)⁻¹` proves both `[x]P = PK` and `[x]H = I`. -/
theorem ringStep_simultaneous_fork (P PK H I : G)
    (hordP : r • P = 0) (hordPK : r • PK = 0) (hordH : r • H = 0) (hordI : r • I = 0)
    (s₁ s₂ e₁ e₂ : ZMod r) (hne : e₁ ≠ e₂)
    (hforkL : ringStepL s₁ e₁ P PK = ringStepL s₂ e₂ P PK)
    (hforkR : ringStepR s₁ e₁ H I = ringStepR s₂ e₂ H I) :
    ecMul ((s₁ - s₂) * (e₂ - e₁)⁻¹) P = PK ∧ ecMul ((s₁ - s₂) * (e₂ - e₁)⁻¹) H = I :=
  ⟨ringStepL_fork_extract P PK hordP hordPK s₁ s₂ e₁ e₂ hne hforkL,
   ringStepR_fork_extract H I hordH hordI s₁ s₂ e₁ e₂ hne hforkR⟩

end GroupCore

-- ============================================================================
-- Section 2: MLSAG (Noether 2015, RingCT) Multi-Layer Matrix Ring Signatures
-- ============================================================================

section MLSAG

variable {r : ℕ} [Fact r.Prime] {G : Type*} [AddCommGroup G]

/-- Public `m × n` MLSAG matrix ring and key-image vector. -/
structure MLSAGInstance (r : ℕ) (G : Type*) (m n : ℕ) where
  P : G
  PK : Fin m → Fin n → G
  H : Fin m → Fin n → G
  I : Fin m → G

/-- Honest MLSAG closing response vector at signer column `π` across all `m` layers. -/
def mlsagClosingResponse {m : ℕ} (α x : Fin m → ZMod r) (c : ZMod r) : Fin m → ZMod r :=
  fun j => α j - c * x j

/-- **MLSAG multi-layer matrix closing completeness**:
    for an honest signer owning secret vector `x : Fin m → ZMod r` at column `π`
    (`PK j π = [x j]P` and `I j = [x j](H j π)` for every `j : Fin m`), the
    closing response vector `s_j = α_j - c_π * x_j` reproduces both commitment
    vectors `([α_j]P)` and `([α_j]H_{j,π})` simultaneously across all `m` layers. -/
theorem mlsag_closing_completeness {m n : ℕ}
    (inst : MLSAGInstance r G m n)
    (hordP : r • inst.P = 0)
    (π : Fin n)
    (hordH : ∀ j : Fin m, r • inst.H j π = 0)
    (x α : Fin m → ZMod r)
    (hPK : ∀ j : Fin m, inst.PK j π = ecMul (x j) inst.P)
    (hI : ∀ j : Fin m, inst.I j = ecMul (x j) (inst.H j π))
    (cπ : ZMod r) :
    ∀ j : Fin m,
      ringStepL (mlsagClosingResponse α x cπ j) cπ inst.P (inst.PK j π) = ecMul (α j) inst.P ∧
      ringStepR (mlsagClosingResponse α x cπ j) cπ (inst.H j π) (inst.I j) =
        ecMul (α j) (inst.H j π) := by
  intro j
  rw [hPK j, hI j]
  exact ⟨ringStepL_closing inst.P hordP (x j) (α j) cπ,
         ringStepR_closing (inst.H j π) (hordH j) (x j) (α j) cπ⟩

/-- **MLSAG full-ring challenge-chain closing completeness**:
    if the verifier challenge hash `Hch` maps the signer's initial commitments
    `([α_j]P, [α_j]H_{j,π})` to the next-column challenge `c_next`, then verifying
    the closing column `π` with `s_close = α - c_π * x` reproduces the exact
    same challenge `c_next` across all `m` layers. -/
theorem mlsag_ring_chain_completeness {m n : ℕ}
    (inst : MLSAGInstance r G m n)
    (hordP : r • inst.P = 0)
    (π : Fin n)
    (hordH : ∀ j : Fin m, r • inst.H j π = 0)
    (x α : Fin m → ZMod r)
    (hPK : ∀ j : Fin m, inst.PK j π = ecMul (x j) inst.P)
    (hI : ∀ j : Fin m, inst.I j = ecMul (x j) (inst.H j π))
    (cπ : ZMod r)
    (Hch : (Fin m → G) → (Fin m → G) → ZMod r) :
    Hch (fun j => ringStepL (mlsagClosingResponse α x cπ j) cπ inst.P (inst.PK j π))
        (fun j => ringStepR (mlsagClosingResponse α x cπ j) cπ (inst.H j π) (inst.I j)) =
      Hch (fun j => ecMul (α j) inst.P) (fun j => ecMul (α j) (inst.H j π)) := by
  have hcomp := mlsag_closing_completeness inst hordP π hordH x α hPK hI cπ
  congr 1
  · funext j; exact (hcomp j).1
  · funext j; exact (hcomp j).2

/-- Explicit MLSAG all-layer forking extractor from one shared challenge fork `e₁ ≠ e₂`. -/
def mlsagForkExtractor {m : ℕ} (s₁ s₂ : Fin m → ZMod r) (e₁ e₂ : ZMod r) : Fin m → ZMod r :=
  fun j => (s₁ j - s₂ j) * (e₂ - e₁)⁻¹

/-- **MLSAG simultaneous all-layer special-soundness forking extraction**:
    given two accepting response vectors `s₁, s₂ : Fin m → ZMod r` at column `π`
    for distinct shared challenges `e₁ ≠ e₂` matching the same commitment vectors
    `(L, R)` across every layer `j : Fin m`, the extractor `x_ext j = (s₁ j - s₂ j) * (e₂ - e₁)⁻¹`
    simultaneously recovers ALL `m` secret keys and proves BOTH `[x_ext j]P = PK j π`
    and `[x_ext j](H j π) = I j` for every `j : Fin m`. -/
theorem mlsag_all_layer_fork_extraction {m n : ℕ}
    (inst : MLSAGInstance r G m n)
    (hordP : r • inst.P = 0)
    (π : Fin n)
    (hordPK : ∀ j : Fin m, r • inst.PK j π = 0)
    (hordH : ∀ j : Fin m, r • inst.H j π = 0)
    (hordI : ∀ j : Fin m, r • inst.I j = 0)
    (s₁ s₂ : Fin m → ZMod r) (e₁ e₂ : ZMod r) (hne : e₁ ≠ e₂)
    (hforkL : ∀ j : Fin m,
      ringStepL (s₁ j) e₁ inst.P (inst.PK j π) = ringStepL (s₂ j) e₂ inst.P (inst.PK j π))
    (hforkR : ∀ j : Fin m,
      ringStepR (s₁ j) e₁ (inst.H j π) (inst.I j) = ringStepR (s₂ j) e₂ (inst.H j π) (inst.I j)) :
    ∀ j : Fin m,
      ecMul (mlsagForkExtractor s₁ s₂ e₁ e₂ j) inst.P = inst.PK j π ∧
      ecMul (mlsagForkExtractor s₁ s₂ e₁ e₂ j) (inst.H j π) = inst.I j := by
  intro j
  exact ringStep_simultaneous_fork inst.P (inst.PK j π) (inst.H j π) (inst.I j)
    hordP (hordPK j) (hordH j) (hordI j) (s₁ j) (s₂ j) e₁ e₂ hne (hforkL j) (hforkR j)

/-- Uniqueness of the extracted MLSAG secret key vector against any true witness vector `x`. -/
theorem mlsag_extracted_keys_unique {m n : ℕ}
    (inst : MLSAGInstance r G m n)
    (hordP : r • inst.P = 0) (hP : inst.P ≠ 0)
    (π : Fin n)
    (hordPK : ∀ j : Fin m, r • inst.PK j π = 0)
    (hordH : ∀ j : Fin m, r • inst.H j π = 0)
    (hordI : ∀ j : Fin m, r • inst.I j = 0)
    (x s₁ s₂ : Fin m → ZMod r) (e₁ e₂ : ZMod r) (hne : e₁ ≠ e₂)
    (hPK : ∀ j : Fin m, inst.PK j π = ecMul (x j) inst.P)
    (hforkL : ∀ j : Fin m,
      ringStepL (s₁ j) e₁ inst.P (inst.PK j π) = ringStepL (s₂ j) e₂ inst.P (inst.PK j π))
    (hforkR : ∀ j : Fin m,
      ringStepR (s₁ j) e₁ (inst.H j π) (inst.I j) = ringStepR (s₂ j) e₂ (inst.H j π) (inst.I j)) :
    mlsagForkExtractor s₁ s₂ e₁ e₂ = x := by
  have hext := mlsag_all_layer_fork_extraction inst hordP π hordPK hordH hordI
    s₁ s₂ e₁ e₂ hne hforkL hforkR
  funext j
  apply ecMul_injective inst.P hordP hP
  dsimp only
  rw [(hext j).1, hPK j]

/-- Single-layer key-image injectivity (collision-freeness). -/
theorem mlsag_key_image_injective (H : G) (hordH : r • H = 0) (hH : H ≠ 0)
    (x₁ x₂ : ZMod r) :
    ecMul x₁ H = ecMul x₂ H ↔ x₁ = x₂ :=
  ⟨fun h => ecMul_injective H hordH hH h, fun h => by rw [h]⟩

/-- **MLSAG key-image vector uniqueness (collision-freeness)**:
    two secret key vectors `x₁, x₂ : Fin m → ZMod r` produce identical key-image
    vectors `(I_j = [x_j]H_j)` if and only if `x₁ = x₂`. -/
theorem mlsag_key_image_vector_unique {m : ℕ}
    (H : Fin m → G) (hordH : ∀ j, r • H j = 0) (hH : ∀ j, H j ≠ 0)
    (x₁ x₂ : Fin m → ZMod r) :
    (fun j : Fin m => ecMul (x₁ j) (H j)) = (fun j : Fin m => ecMul (x₂ j) (H j)) ↔ x₁ = x₂ := by
  constructor
  · intro heq
    funext j
    have hj : ecMul (x₁ j) (H j) = ecMul (x₂ j) (H j) := congrFun heq j
    exact ecMul_injective (H j) (hordH j) (hH j) hj
  · intro h
    rw [h]

/-- **MLSAG RingCT double-spend linkability**:
    any two valid signatures spending the same public-key column `(PK j π)`
    must carry identical key-image vectors `I₁ = I₂`. -/
theorem mlsag_double_spend_linkable {m : ℕ}
    (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (PK H I₁ I₂ : Fin m → G) (x₁ x₂ : Fin m → ZMod r)
    (hPK₁ : ∀ j, ecMul (x₁ j) P = PK j)
    (hPK₂ : ∀ j, ecMul (x₂ j) P = PK j)
    (hI₁ : ∀ j, I₁ j = ecMul (x₁ j) (H j))
    (hI₂ : ∀ j, I₂ j = ecMul (x₂ j) (H j)) :
    I₁ = I₂ := by
  funext j
  have hx : x₁ j = x₂ j :=
    ecMul_injective P hordP hP ((hPK₁ j).trans (hPK₂ j).symm)
  rw [hI₁ j, hI₂ j, hx]

end MLSAG

-- ============================================================================
-- Section 3: Borromean Ring Signatures (Maxwell & Poelstra 2015)
-- ============================================================================

section Borromean

variable {r : ℕ} [Fact r.Prime] {G : Type*} [AddCommGroup G]

/-- Public `m`-ring Borromean instance with ring width `n`. -/
structure BorromeanInstance (G : Type*) (m n : ℕ) where
  P : G
  PK : Fin m → Fin n → G

/-- Honest Borromean closing response vector across `m` parallel rings. -/
def borromeanClosingResponse {m : ℕ} (k x eClose : Fin m → ZMod r) : Fin m → ZMod r :=
  fun j => k j - eClose j * x j

/-- **Borromean parallel multi-ring closing completeness**:
    for `m` parallel rings where ring `j` has signer at index `π j` with
    `PK j (π j) = [x j]P`, closing commitment `k j`, and incoming challenge
    `eClose j` (derived from the shared root `e₀`), setting
    `s_j = k_j - eClose_j * x_j` closes every ring `j : Fin m` simultaneously. -/
theorem borromean_closing_completeness {m n : ℕ}
    (inst : BorromeanInstance G m n)
    (hordP : r • inst.P = 0)
    (π : Fin m → Fin n)
    (x k eClose : Fin m → ZMod r)
    (hPK : ∀ j : Fin m, inst.PK j (π j) = ecMul (x j) inst.P) :
    ∀ j : Fin m,
      ringStepL (borromeanClosingResponse k x eClose j) (eClose j) inst.P (inst.PK j (π j)) =
        ecMul (k j) inst.P := by
  intro j
  rw [hPK j]
  exact ringStepL_closing inst.P hordP (x j) (k j) (eClose j)

/-- **Borromean shared-root completeness**:
    when all `m` parallel rings close to `[k j]P`, the forward hash continuation
    `tailCommit j` of each ring from `[k j]P` to its final commitment reproduces
    the exact shared root challenge `e₀ = H_root(tailCommit_0([k_0]P), ..., tailCommit_{m-1}([k_{m-1}]P))`. -/
theorem borromean_shared_root_completeness {m n : ℕ}
    (inst : BorromeanInstance G m n)
    (hordP : r • inst.P = 0)
    (π : Fin m → Fin n)
    (x k eClose : Fin m → ZMod r)
    (hPK : ∀ j : Fin m, inst.PK j (π j) = ecMul (x j) inst.P)
    (tailCommit : Fin m → G → G)
    (Hroot : (Fin m → G) → ZMod r) :
    Hroot (fun j => tailCommit j
        (ringStepL (borromeanClosingResponse k x eClose j) (eClose j) inst.P (inst.PK j (π j)))) =
      Hroot (fun j => tailCommit j (ecMul (k j) inst.P)) := by
  have hcomp := borromean_closing_completeness inst hordP π x k eClose hPK
  congr 1
  funext j
  rw [hcomp j]

/-- **Borromean unique closing response**:
    in each ring `j`, for fixed incoming challenge `eClose`, commitment nonce `k`,
    and secret key `x`, `s = k - eClose * x` is the unique closing response. -/
theorem borromean_unique_closing_response (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (x k eClose s : ZMod r) :
    ringStepL s eClose P (ecMul x P) = ecMul k P ↔ s = k - eClose * x :=
  ringStepL_unique_response P hordP hP x k eClose s

/-- **Borromean unique closing nonce**:
    in each ring `j`, for fixed response `s`, incoming challenge `eClose`, and
    secret key `x`, `k = s + eClose * x` is the unique commitment nonce matching
    `[s]P + [eClose]([x]P) = [k]P`. -/
theorem borromean_unique_closing_nonce (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (x s eClose k : ZMod r) :
    ringStepL s eClose P (ecMul x P) = ecMul k P ↔ k = s + eClose * x := by
  rw [ringStepL_unique_response P hordP hP x k eClose s]
  constructor <;> intro h <;> linear_combination -h

/-- **Borromean single-ring constructive forking DLOG extraction**:
    from any forked challenge pair `e₁ ≠ e₂` on ring `j` with equal closing
    commitments, `x_ext = (s₁ - s₂) * (e₂ - e₁)⁻¹` satisfies `[x_ext]P = PK`. -/
theorem borromean_fork_extract_ring (P PK : G) (hordP : r • P = 0) (hordPK : r • PK = 0)
    (s₁ s₂ e₁ e₂ : ZMod r) (hne : e₁ ≠ e₂)
    (hfork : ringStepL s₁ e₁ P PK = ringStepL s₂ e₂ P PK) :
    ecMul ((s₁ - s₂) * (e₂ - e₁)⁻¹) P = PK :=
  ringStepL_fork_extract P PK hordP hordPK s₁ s₂ e₁ e₂ hne hfork

/-- **Borromean parallel all-ring constructive forking DLOG extraction**:
    extracts valid DLOG witnesses for all `m` rings simultaneously whenever each
    ring forks on `e₁ j ≠ e₂ j` with matching closing commitments. -/
theorem borromean_all_rings_fork_extraction {m n : ℕ}
    (inst : BorromeanInstance G m n)
    (hordP : r • inst.P = 0)
    (π : Fin m → Fin n)
    (hordPK : ∀ j : Fin m, r • inst.PK j (π j) = 0)
    (s₁ s₂ e₁ e₂ : Fin m → ZMod r)
    (hne : ∀ j : Fin m, e₁ j ≠ e₂ j)
    (hfork : ∀ j : Fin m,
      ringStepL (s₁ j) (e₁ j) inst.P (inst.PK j (π j)) =
        ringStepL (s₂ j) (e₂ j) inst.P (inst.PK j (π j))) :
    ∀ j : Fin m,
      ecMul ((s₁ j - s₂ j) * (e₂ j - e₁ j)⁻¹) inst.P = inst.PK j (π j) := by
  intro j
  exact borromean_fork_extract_ring inst.P (inst.PK j (π j)) hordP (hordPK j)
    (s₁ j) (s₂ j) (e₁ j) (e₂ j) (hne j) (hfork j)

-- ============================================================================
-- Section 4: Exact Zero-TVD Decoy-vs-Signer (R, s) Transcript Privacy in ℚ
-- ============================================================================

section ZeroTVDPrivacy

/-- Real signer `(R, s)` transcript generated by commitment nonce `k : ZMod r`. -/
def signerTranscript (P : G) (x e k : ZMod r) : G × ZMod r :=
  (ecMul k P, k - e * x)

/-- Decoy / simulator `(R, s)` transcript generated by uniform response `s : ZMod r`. -/
def decoyTranscript (P PK : G) (e s : ZMod r) : G × ZMod r :=
  (ringStepL s e P PK, s)

/-- Bijection between signer nonces `k` and decoy responses `s = k - e * x`. -/
def nonceToResponseEquiv (x e : ZMod r) : ZMod r ≃ ZMod r where
  toFun := fun k => k - e * x
  invFun := fun s => s + e * x
  left_inv := fun k => by ring
  right_inv := fun s => by ring

/-- Exact transcript identity under the bijection `k ↦ s = k - e * x`:
    `decoyTranscript P ([x]P) e (k - e * x) = signerTranscript P x e k`. -/
theorem borromean_transcript_bijection (P : G) (hordP : r • P = 0) (x e k : ZMod r) :
    decoyTranscript P (ecMul x P) e (nonceToResponseEquiv x e k) =
      signerTranscript P x e k := by
  unfold decoyTranscript signerTranscript nonceToResponseEquiv
  exact Prod.ext (ringStepL_closing P hordP x k e) rfl

/-- Exact inverse transcript identity: `signerTranscript P x e (s + e * x) = decoyTranscript P ([x]P) e s`. -/
theorem borromean_transcript_bijection_inv (P : G) (hordP : r • P = 0) (x e s : ZMod r) :
    signerTranscript P x e ((nonceToResponseEquiv x e).symm s) =
      decoyTranscript P (ecMul x P) e s := by
  have h := borromean_transcript_bijection P hordP x e ((nonceToResponseEquiv x e).symm s)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- **Multi-ring joint transcript privacy bijection**:
    across all `m` parallel rings simultaneously, the product equivalence
    `k ↦ (j ↦ k j - e j * x j)` maps uniform independent signer nonces onto
    uniform independent decoy transcripts with exact zero TVD. -/
def multiRingNonceEquiv {m : ℕ} (x e : Fin m → ZMod r) :
    (Fin m → ZMod r) ≃ (Fin m → ZMod r) where
  toFun := fun k j => k j - e j * x j
  invFun := fun s j => s j + e j * x j
  left_inv := fun k => by funext j; ring
  right_inv := fun s => by funext j; ring

theorem borromean_multi_ring_joint_bijection {m : ℕ} (P : G) (hordP : r • P = 0)
    (x e k : Fin m → ZMod r) :
    (fun j : Fin m => decoyTranscript P (ecMul (x j) P) (e j) (multiRingNonceEquiv x e k j)) =
      (fun j : Fin m => signerTranscript P (x j) (e j) (k j)) := by
  funext j
  exact borromean_transcript_bijection P hordP (x j) (e j) (k j)

variable [DecidableEq G]

/-- Decidable predicate: signer nonce `k` yields transcript `t`. -/
abbrev isSignerMatch (P : G) (x e : ZMod r) (t : G × ZMod r) (k : ZMod r) : Prop :=
  signerTranscript P x e k = t

/-- Decidable predicate: decoy response `s` yields transcript `t`. -/
abbrev isDecoyMatch (P PK : G) (e : ZMod r) (t : G × ZMod r) (s : ZMod r) : Prop :=
  decoyTranscript P PK e s = t

/-- Exact rational probability mass of transcript `t` under the real signer distribution. -/
def realTranscriptProb (P : G) (x e : ZMod r) (t : G × ZMod r) : ℚ :=
  ((Finset.univ.filter (isSignerMatch P x e t)).card : ℚ) / (r : ℚ)

/-- Exact rational probability mass of transcript `t` under the decoy / simulator distribution. -/
def decoyTranscriptProb (P PK : G) (e : ZMod r) (t : G × ZMod r) : ℚ :=
  ((Finset.univ.filter (isDecoyMatch P PK e t)).card : ℚ) / (r : ℚ)

/-- Exact pointwise equality of real-signer and decoy `(R, s)` probability masses in `ℚ`. -/
theorem borromean_transcript_real_eq_decoy_prob (P : G) (hordP : r • P = 0)
    (x e : ZMod r) (t : G × ZMod r) :
    realTranscriptProb P x e t = decoyTranscriptProb P (ecMul x P) e t := by
  unfold realTranscriptProb decoyTranscriptProb
  congr 1
  norm_cast
  refine Finset.card_bij (fun k _ => nonceToResponseEquiv x e k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSignerMatch, isDecoyMatch] at hk ⊢
    rw [borromean_transcript_bijection P hordP x e k, hk]
  · intro k₁ _ k₂ _ heq
    exact (nonceToResponseEquiv x e).injective heq
  · intro s hs
    refine ⟨(nonceToResponseEquiv x e).symm s, ?_, (nonceToResponseEquiv x e).apply_symm_apply s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSignerMatch, isDecoyMatch] at hs ⊢
    rw [borromean_transcript_bijection_inv P hordP x e s, hs]

/-- **Exact Zero-TVD Decoy-vs-Signer Transcript Privacy in `ℚ`**:
    over any finite set `Ω : Finset (G × ZMod r)` of `(R, s)` transcripts, the
    total variation distance between the real Borromean signer step and a decoy
    step is identically `0 : ℚ`. -/
theorem borromean_transcript_zero_tvd (P : G) (hordP : r • P = 0)
    (x e : ZMod r) (Ω : Finset (G × ZMod r)) :
    (1 / 2 : ℚ) * ∑ t ∈ Ω,
      |realTranscriptProb P x e t - decoyTranscriptProb P (ecMul x P) e t| = 0 := by
  have hzero : ∀ t ∈ Ω,
      |realTranscriptProb P x e t - decoyTranscriptProb P (ecMul x P) e t| = 0 := by
    intro t _
    rw [borromean_transcript_real_eq_decoy_prob P hordP x e t, sub_self, abs_zero]
  rw [Finset.sum_eq_zero hzero, mul_zero]

/-- Explicit closed-form probability mass: each valid pair `(ringStepL s e P ([x]P), s)`
    has exact probability `1 / r` under both real-signer and decoy distributions. -/
theorem borromean_valid_transcript_prob_eq_inv_r (P : G) (hordP : r • P = 0)
    (x e s : ZMod r) :
    realTranscriptProb P x e (decoyTranscript P (ecMul x P) e s) = 1 / (r : ℚ) := by
  rw [borromean_transcript_real_eq_decoy_prob P hordP x e]
  unfold decoyTranscriptProb
  have hfilt : Finset.univ.filter (isDecoyMatch P (ecMul x P) e (decoyTranscript P (ecMul x P) e s)) =
      {s} := by
    ext s'
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, isDecoyMatch, decoyTranscript, Prod.mk.injEq]
    constructor
    · intro h; exact h.2
    · rintro rfl; exact ⟨rfl, rfl⟩
  rw [hfilt, Finset.card_singleton, Nat.cast_one]

end ZeroTVDPrivacy

end Borromean

end BorromeanMLSAG

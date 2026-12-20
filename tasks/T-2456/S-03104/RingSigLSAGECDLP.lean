import Mathlib

/-!
# T-2456: Linkable Ring Signatures (LSAG/bLSAG) & 1-out-of-n CDS Proofs in Lean 4

Standalone Lean 4 + Mathlib formalization over any prime-order elliptic-curve group
`[AddCommGroup G]` with generator `P : G` satisfying `r • P = 0` and `P ≠ 0` (prime `r`):

1. **Prime-order group arithmetic**: `ZMod r` scalar multiplication `ecMul`, full algebraic laws,
   trivial kernel (`ecMul_eq_zero_iff`), injectivity (`ecMul_injective`), and prime-order linear
   inversion (`ecMul_solve_of_ord`, explicitly requiring `r • Q = 0`).
2. **1-out-of-n CDS disjunctive Schnorr proofs**: verification predicate `cdsVerify`, completeness
   (`cds_completeness`), explicit `Equiv` bijection (`cdsCoinsEquivTranscript`) between prover
   randomness and valid `(e, s)` transcripts summing to `eroot`, commitment consistency,
   exact unit fiber cardinality (`cds_transcript_fiber_card_eq_one`), zero-distance exact signer
   anonymity across arbitrary ring members `π₁, π₂` (`cds_anonymity_same_prob`,
   `cds_anonymity_zero_distance`), exact rational Bayes posterior `1 / n`
   (`cds_exact_posterior_one_over_n`), and two-transcript special-soundness ECDLP extraction
   explicitly requiring `r • Y i = 0` (`cds_two_transcript_extract`).
3. **Linkable Ring Signatures (LSAG/bLSAG)**: full-ring verification predicate `lsagVerify`,
   completeness (`lsag_completeness`), two-transcript special-soundness extraction binding BOTH
   `[x*]P = Y i*` and `[x*]Hp i* = I` (`lsag_two_transcript_extract`), same-signer linkability
   from key-image binding (`lsag_same_signer_linkable`), and `(n+1)`-signature pigeonhole
   linkability (`lsag_pigeonhole_linkability`, `lsag_max_unlinkable_le_n`).
4. **Ring-size-independent `≤ 1 / r` false-key-image soundness**: for any fake key image
   `I = [u]P` with `∀ i, u ≠ x i * h i` (even knowing all `n` secret keys `x i` and hash-to-point
   discrete logs `h i`), every local challenge `e i` is uniquely forced by `(R, RH)`
   (`lsag_false_key_image_unique_e`, `lsag_false_key_image_explicit_e`), admitting at most `1`
   root challenge `eroot ∈ ZMod r` (`lsag_false_key_image_card_le_one`) and exact rational
   soundness probability `≤ 1 / r` (`lsag_false_key_image_soundness_le_inv_r`).

Strictly standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace RingSigLSAGECDLP

open Finset
open scoped Classical

/-! ## 1. Prime-Order Group Arithmetic over `[AddCommGroup G]` -/

section PrimeOrderGroup

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication by `a : ZMod r` in an additive group `G`, defined as `a.val • Q`. -/
def ecMul (a : ZMod r) (Q : G) : G :=
  a.val • Q

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  unfold ecMul
  rw [ZMod.val_zero, zero_nsmul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  have hr : 1 < r := (Fact.out : Nat.Prime r).one_lt
  unfold ecMul
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hr, one_nsmul]

omit [Fact (Nat.Prime r)] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (n : ℕ) : (n % r) • Q = n • Q := by
  conv_rhs => rw [← Nat.div_add_mod n r]
  rw [add_nsmul, mul_nsmul, hord, nsmul_zero, zero_add]

theorem ecMul_natCast (Q : G) (hord : r • Q = 0) (n : ℕ) :
    ecMul (n : ZMod r) Q = n • Q := by
  unfold ecMul
  rw [ZMod.val_natCast, nsmul_mod_eq Q hord n]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  unfold ecMul
  rw [ZMod.val_add, nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  unfold ecMul
  rw [ZMod.val_mul, nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

theorem ecMul_neg (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -(ecMul a Q) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ecMul_add Q hord (-a) a, neg_add_cancel, ecMul_zero]

theorem ecMul_sub (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hord a (-b), ecMul_neg Q hord b, ← sub_eq_add_neg]

theorem ecMul_sum {ι : Type*} (s : Finset ι) (Q : G) (hord : r • Q = 0) (f : ι → ZMod r) :
    ecMul (∑ i ∈ s, f i) Q = ∑ i ∈ s, ecMul (f i) Q := by
  induction s using Finset.induction_on with
  | empty => simp [ecMul_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ecMul_add Q hord, ih]

omit [Fact (Nat.Prime r)] in
theorem ord_ecMul (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    r • ecMul a Q = 0 := by
  unfold ecMul
  rw [← mul_nsmul, mul_comm a.val r, mul_nsmul, hord, nsmul_zero]

/-- **Trivial kernel**: for prime-order `P ≠ 0` (`r • P = 0`), `[a]P = 0 ↔ a = 0`. -/
theorem ecMul_eq_zero_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (a : ZMod r) :
    ecMul a P = 0 ↔ a = 0 := by
  constructor
  · intro ha
    by_contra hne
    have h1 : ecMul (1 : ZMod r) P = 0 := by
      rw [← inv_mul_cancel₀ hne, ecMul_mul P hord a⁻¹ a, ha]
      unfold ecMul
      exact nsmul_zero _
    rw [ecMul_one] at h1
    exact hP h1
  · intro ha
    rw [ha, ecMul_zero]

/-- **Prime-order scalar-multiplication injectivity**: `a ↦ [a]P` is injective on `ZMod r`. -/
theorem ecMul_injective (P : G) (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun a : ZMod r => ecMul a P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by
    rw [ecMul_sub P hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

theorem ecMul_eq_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (a b : ZMod r) :
    ecMul a P = ecMul b P ↔ a = b :=
  ⟨fun h => ecMul_injective P hord hP h, fun h => by rw [h]⟩

/-- **Prime-order linear inversion**: from `[d]Q = [c]P` with `d ≠ 0` and BOTH `r • P = 0` and
`r • Q = 0`, we constructively recover `[c / d]P = Q`. The subgroup check `r • Q = 0` is essential
to prevent small-subgroup / cofactor ambiguity in `ecMul d⁻¹ (ecMul d Q) = Q`. -/
theorem ecMul_solve_of_ord (P Q : G) (hordP : r • P = 0) (hordQ : r • Q = 0)
    (c d : ZMod r) (hd : d ≠ 0) (heq : ecMul d Q = ecMul c P) :
    ecMul (c / d) P = Q := by
  have h1 : ecMul d⁻¹ (ecMul d Q) = ecMul d⁻¹ (ecMul c P) := congrArg (ecMul d⁻¹) heq
  rw [← ecMul_mul Q hordQ, inv_mul_cancel₀ hd, ecMul_one] at h1
  rw [← ecMul_mul P hordP, mul_comm d⁻¹ c, ← div_eq_mul_inv] at h1
  exact h1.symm

end PrimeOrderGroup

/-! ## 2. 1-out-of-n CDS Disjunctive Schnorr Proofs -/

section CDSRingProof

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Helper splitting a sum over `Fin n` into index `π` plus the subtype `{i : Fin n // i ≠ π}`. -/
lemma sum_fin_split {M : Type*} [AddCommMonoid M] {n : ℕ} (π : Fin n) (f : Fin n → M) :
    ∑ i : Fin n, f i = f π + ∑ j : {i : Fin n // i ≠ π}, f j.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ π)]
  congr 1
  refine Finset.sum_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.erase π) =>
      (⟨i, (Finset.mem_erase.mp hi).1⟩ : {i : Fin n // i ≠ π})) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a1 _ a2 _ h; exact congrArg Subtype.val h
  · intro b _; exact ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩
  · intro _ _; rfl

/-- **CDS 1-out-of-n verification predicate**: every ring member `i` satisfies the Schnorr
relation `[s_i]P - [e_i]Y_i = R_i`, and the local challenges sum to `eroot`. -/
def cdsVerify {n : ℕ} (P : G) (Y R : Fin n → G) (e s : Fin n → ZMod r) (eroot : ZMod r) : Prop :=
  (∀ i : Fin n, ecMul (s i) P - ecMul (e i) (Y i) = R i) ∧ (∑ i : Fin n, e i = eroot)

/-- Prover randomness for signer `π : Fin n`: real nonce `k : ZMod r`, simulated local
challenges `e_sim` on `i ≠ π`, and simulated responses `s_sim` on `i ≠ π`. -/
abbrev CDSCoins (r n : ℕ) (π : Fin n) :=
  ZMod r × ({i : Fin n // i ≠ π} → ZMod r) × ({i : Fin n // i ≠ π} → ZMod r)

/-- Valid `(e, s)` challenge-response transcripts summing to a given root challenge `eroot`. -/
abbrev CDSTranscript (r n : ℕ) (eroot : ZMod r) :=
  { es : (Fin n → ZMod r) × (Fin n → ZMod r) // ∑ i : Fin n, es.1 i = eroot }

/-- Challenge vector produced by honest signer `π` on coins `c` and root challenge `eroot`. -/
def cdsProveE {n : ℕ} (π : Fin n) (eroot : ZMod r) (c : CDSCoins r n π) : Fin n → ZMod r :=
  fun i => if h : i = π then eroot - ∑ j : {j : Fin n // j ≠ π}, c.2.1 j else c.2.1 ⟨i, h⟩

/-- Response vector produced by honest signer `π` with secret `x_π` on coins `c` and `eroot`. -/
def cdsProveS {n : ℕ} (π : Fin n) (x_π eroot : ZMod r) (c : CDSCoins r n π) : Fin n → ZMod r :=
  fun i => if h : i = π then c.1 + cdsProveE π eroot c π * x_π else c.2.2 ⟨i, h⟩

/-- Commitment vector produced by honest signer `π` on coins `c`:
real branch `R_π = [k]P`, simulated branches `R_i = [s_i]P - [e_i]Y_i`. -/
def cdsProveR {n : ℕ} (P : G) (Y : Fin n → G) (π : Fin n) (c : CDSCoins r n π) : Fin n → G :=
  fun i => if h : i = π then ecMul c.1 P else ecMul (c.2.2 ⟨i, h⟩) P - ecMul (c.2.1 ⟨i, h⟩) (Y i)

/-- Commitment vector uniquely determined by any transcript `(e, s)` via `[s_i]P - [e_i]Y_i`. -/
def cdsCommitOfES {n : ℕ} (P : G) (Y : Fin n → G) (e s : Fin n → ZMod r) : Fin n → G :=
  fun i => ecMul (s i) P - ecMul (e i) (Y i)

theorem cdsProveE_sum {n : ℕ} (π : Fin n) (eroot : ZMod r) (c : CDSCoins r n π) :
    ∑ i : Fin n, cdsProveE π eroot c i = eroot := by
  rw [sum_fin_split π]
  have hpi : cdsProveE π eroot c π = eroot - ∑ j : {j : Fin n // j ≠ π}, c.2.1 j := by
    simp [cdsProveE]
  have hrest : ∑ j : {i : Fin n // i ≠ π}, cdsProveE π eroot c j.1 =
      ∑ j : {i : Fin n // i ≠ π}, c.2.1 j := by
    refine Finset.sum_congr rfl ?_
    intro j _
    simp [cdsProveE, j.2]
  rw [hpi, hrest]
  ring

/-- **CDS 1-out-of-n completeness**: honest signing by member `π` with secret `x_π`
(`Y π = [x_π]P`) satisfies `cdsVerify` for every root challenge `eroot` and every coin tuple. -/
theorem cds_completeness {n : ℕ} (P : G) (hordP : r • P = 0) (Y : Fin n → G)
    (π : Fin n) (x_π : ZMod r) (hYπ : Y π = ecMul x_π P)
    (eroot : ZMod r) (c : CDSCoins r n π) :
    cdsVerify P Y (cdsProveR P Y π c) (cdsProveE π eroot c) (cdsProveS π x_π eroot c) eroot := by
  refine ⟨?_, cdsProveE_sum π eroot c⟩
  intro i
  by_cases hi : i = π
  · subst hi
    simp only [cdsProveR, cdsProveS, ↓reduceDIte, hYπ]
    rw [ecMul_add P hordP, ← ecMul_mul P hordP, add_sub_cancel_right]
  · simp [cdsProveR, cdsProveS, cdsProveE, hi]

/-- The honest commitment vector `cdsProveR` agrees identically with `cdsCommitOfES` applied to
the prover's `(e, s)` transcript. -/
theorem cdsProveR_eq_commitOfES {n : ℕ} (P : G) (hordP : r • P = 0) (Y : Fin n → G)
    (π : Fin n) (x_π : ZMod r) (hYπ : Y π = ecMul x_π P)
    (eroot : ZMod r) (c : CDSCoins r n π) :
    cdsProveR P Y π c = cdsCommitOfES P Y (cdsProveE π eroot c) (cdsProveS π x_π eroot c) := by
  funext i
  exact ((cds_completeness P hordP Y π x_π hYπ eroot c).1 i).symm

/-- **Explicit `Equiv` bijection** between prover randomness `CDSCoins r n π` and all valid
challenge-response transcripts `CDSTranscript r n eroot` summing to `eroot`. -/
def cdsCoinsEquivTranscript {n : ℕ} (π : Fin n) (x_π eroot : ZMod r) :
    CDSCoins r n π ≃ CDSTranscript r n eroot where
  toFun c := ⟨(cdsProveE π eroot c, cdsProveS π x_π eroot c), cdsProveE_sum π eroot c⟩
  invFun T := (T.1.2 π - T.1.1 π * x_π, fun j => T.1.1 j.1, fun j => T.1.2 j.1)
  left_inv c := by
    rcases c with ⟨k, e_sim, s_sim⟩
    apply Prod.ext
    · simp only [cdsProveS, ↓reduceDIte]
      ring
    · apply Prod.ext
      · funext j; simp [cdsProveE, j.2]
      · funext j; simp [cdsProveS, j.2]
  right_inv T := by
    rcases T with ⟨⟨e, s⟩, hsum⟩
    apply Subtype.ext
    apply Prod.ext
    · funext i
      by_cases hi : i = π
      · subst hi
        simp only [cdsProveE, ↓reduceDIte]
        have hsp := sum_fin_split i e
        rw [hsum] at hsp
        rw [hsp]
        ring
      · simp [cdsProveE, hi]
    · funext i
      by_cases hi : i = π
      · subst hi
        have he_eq : cdsProveE i eroot (s i - e i * x_π, fun j => e j.1, fun j => s j.1) i = e i := by
          simp only [cdsProveE, ↓reduceDIte]
          have hsp := sum_fin_split i e
          rw [hsum] at hsp
          rw [hsp]
          ring
        simp only [cdsProveS, ↓reduceDIte, he_eq]
        ring
      · simp [cdsProveS, hi]

/-- Explicit coin-space bijection between any two ring members `π₁, π₂ : Fin n` preserving the
produced `(e, s)` transcript (and hence also the full commitment vector `R`). -/
def cdsSignerCoinEquiv {n : ℕ} (π₁ π₂ : Fin n) (x₁ x₂ eroot : ZMod r) :
    CDSCoins r n π₁ ≃ CDSCoins r n π₂ :=
  (cdsCoinsEquivTranscript π₁ x₁ eroot).trans (cdsCoinsEquivTranscript π₂ x₂ eroot).symm

/-- Every valid transcript `T` is hit by **exact 1** coin tuple under signer `π`. -/
theorem cds_transcript_fiber_card_eq_one {n : ℕ} (π : Fin n) (x_π eroot : ZMod r)
    (T : CDSTranscript r n eroot) :
    (Finset.univ.filter (fun c : CDSCoins r n π =>
      cdsCoinsEquivTranscript π x_π eroot c = T)).card = 1 := by
  have hfilt :
      Finset.univ.filter (fun c : CDSCoins r n π =>
        cdsCoinsEquivTranscript π x_π eroot c = T) =
      {(cdsCoinsEquivTranscript π x_π eroot).symm T} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ((cdsCoinsEquivTranscript π x_π eroot).eq_symm_apply).symm
  rw [hfilt, Finset.card_singleton]

/-- Coin-space cardinality equals transcript-space cardinality, independent of signer index `π`. -/
theorem cds_coins_card_eq_transcript_card {n : ℕ} (π : Fin n) (x_π eroot : ZMod r) :
    Fintype.card (CDSCoins r n π) = Fintype.card (CDSTranscript r n eroot) :=
  Fintype.card_congr (cdsCoinsEquivTranscript π x_π eroot)

/-- For any transcript event `E`, the number of coins of signer `π` landing in `E` equals `E.card`,
completely independent of `π` and `x_π`. -/
theorem cds_event_count_eq_card {n : ℕ} (π : Fin n) (x_π eroot : ZMod r)
    (E : Finset (CDSTranscript r n eroot)) :
    (Finset.univ.filter (fun c : CDSCoins r n π =>
      cdsCoinsEquivTranscript π x_π eroot c ∈ E)).card = E.card := by
  refine Finset.card_bij (fun c _ => cdsCoinsEquivTranscript π x_π eroot c) ?_ ?_ ?_
  · intro c hc; exact (Finset.mem_filter.mp hc).2
  · intro c1 _ c2 _ h; exact (cdsCoinsEquivTranscript π x_π eroot).injective h
  · intro T hT
    refine ⟨(cdsCoinsEquivTranscript π x_π eroot).symm T, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      exact hT
    · exact Equiv.apply_symm_apply _ T

/-- **Exact zero-distance signer anonymity**: for ANY two ring members `π₁, π₂ : Fin n` with
secrets `x₁, x₂` and ANY transcript event `E`, the exact rational event probabilities under
uniform coins are identical (`Pr_{π₁}[E] = Pr_{π₂}[E]`, statistical distance `= 0`). -/
theorem cds_anonymity_same_prob {n : ℕ} (π₁ π₂ : Fin n) (x₁ x₂ eroot : ZMod r)
    (E : Finset (CDSTranscript r n eroot)) :
    ((Finset.univ.filter (fun c : CDSCoins r n π₁ =>
        cdsCoinsEquivTranscript π₁ x₁ eroot c ∈ E)).card : ℚ) /
      (Fintype.card (CDSCoins r n π₁) : ℚ) =
    ((Finset.univ.filter (fun c : CDSCoins r n π₂ =>
        cdsCoinsEquivTranscript π₂ x₂ eroot c ∈ E)).card : ℚ) /
      (Fintype.card (CDSCoins r n π₂) : ℚ) := by
  rw [cds_event_count_eq_card π₁ x₁ eroot E, cds_event_count_eq_card π₂ x₂ eroot E,
      cds_coins_card_eq_transcript_card π₁ x₁ eroot,
      cds_coins_card_eq_transcript_card π₂ x₂ eroot]

theorem cds_anonymity_zero_distance {n : ℕ} (π₁ π₂ : Fin n) (x₁ x₂ eroot : ZMod r)
    (E : Finset (CDSTranscript r n eroot)) :
    |(((Finset.univ.filter (fun c : CDSCoins r n π₁ =>
        cdsCoinsEquivTranscript π₁ x₁ eroot c ∈ E)).card : ℚ) /
        (Fintype.card (CDSCoins r n π₁) : ℚ)) -
     (((Finset.univ.filter (fun c : CDSCoins r n π₂ =>
        cdsCoinsEquivTranscript π₂ x₂ eroot c ∈ E)).card : ℚ) /
        (Fintype.card (CDSCoins r n π₂) : ℚ))| = 0 := by
  rw [cds_anonymity_same_prob π₁ π₂ x₁ x₂ eroot E, sub_self, abs_zero]

/-- **Exact `1 / n` rational Bayes posterior**: under a uniform prior over ring members `π : Fin n`
and uniform prover randomness, observing ANY valid transcript `T` gives exact posterior probability
`1 / n` for every candidate signer `π* : Fin n`. -/
theorem cds_exact_posterior_one_over_n {n : ℕ} (x : Fin n → ZMod r) (eroot : ZMod r)
    (π_star : Fin n) (T : CDSTranscript r n eroot) :
    ((Finset.univ.filter (fun c : CDSCoins r n π_star =>
        cdsCoinsEquivTranscript π_star (x π_star) eroot c = T)).card : ℚ) /
      (∑ π : Fin n, ((Finset.univ.filter (fun c : CDSCoins r n π =>
        cdsCoinsEquivTranscript π (x π) eroot c = T)).card : ℚ)) =
    1 / (n : ℚ) := by
  rw [cds_transcript_fiber_card_eq_one π_star (x π_star) eroot T]
  have hden : ∑ π : Fin n, ((Finset.univ.filter (fun c : CDSCoins r n π =>
      cdsCoinsEquivTranscript π (x π) eroot c = T)).card : ℚ) = (n : ℚ) := by
    have h1 : ∀ π : Fin n, ((Finset.univ.filter (fun c : CDSCoins r n π =>
        cdsCoinsEquivTranscript π (x π) eroot c = T)).card : ℚ) = 1 := by
      intro π
      rw [cds_transcript_fiber_card_eq_one π (x π) eroot T]
      norm_num
    simp [h1]
  rw [hden]
  norm_num

/-- **CDS two-transcript special-soundness ECDLP extraction**: two valid transcripts sharing
the same commitment vector `R` with distinct root challenges `eroot₁ ≠ eroot₂` locate a forked
ring member `i*` with `e₁ i* ≠ e₂ i*` and extract `x* = (s₁ i* - s₂ i*) / (e₁ i* - e₂ i*)`
satisfying `[x*]P = Y i*`. Explicitly requires the prime-order subgroup check `∀ i, r • Y i = 0`. -/
theorem cds_two_transcript_extract {n : ℕ} (P : G) (hordP : r • P = 0)
    (Y : Fin n → G) (hordY : ∀ i : Fin n, r • Y i = 0) (R : Fin n → G)
    (e₁ s₁ e₂ s₂ : Fin n → ZMod r) (eroot₁ eroot₂ : ZMod r)
    (hv₁ : cdsVerify P Y R e₁ s₁ eroot₁) (hv₂ : cdsVerify P Y R e₂ s₂ eroot₂)
    (hne : eroot₁ ≠ eroot₂) :
    ∃ i : Fin n, e₁ i ≠ e₂ i ∧
      ecMul ((s₁ i - s₂ i) / (e₁ i - e₂ i)) P = Y i := by
  have hdiff : ∃ i : Fin n, e₁ i ≠ e₂ i := by
    by_contra hall
    push Not at hall
    apply hne
    rw [← hv₁.2, ← hv₂.2]
    exact Finset.sum_congr rfl (fun i _ => hall i)
  obtain ⟨i, hi⟩ := hdiff
  refine ⟨i, hi, ?_⟩
  have hden : e₁ i - e₂ i ≠ 0 := sub_ne_zero.mpr hi
  have hrel : ecMul (e₁ i - e₂ i) (Y i) = ecMul (s₁ i - s₂ i) P := by
    rw [ecMul_sub (Y i) (hordY i), ecMul_sub P hordP]
    have h1 := hv₁.1 i
    have h2 := hv₂.1 i
    have heq : ecMul (s₁ i) P - ecMul (e₁ i) (Y i) = ecMul (s₂ i) P - ecMul (e₂ i) (Y i) := by
      rw [h1, h2]
    calc ecMul (e₁ i) (Y i) - ecMul (e₂ i) (Y i)
        = (ecMul (s₁ i) P - ecMul (s₂ i) P) -
          ((ecMul (s₁ i) P - ecMul (e₁ i) (Y i)) - (ecMul (s₂ i) P - ecMul (e₂ i) (Y i))) := by abel
      _ = ecMul (s₁ i) P - ecMul (s₂ i) P := by rw [heq, sub_self, sub_zero]
  exact ecMul_solve_of_ord P (Y i) hordP (hordY i) (s₁ i - s₂ i) (e₁ i - e₂ i) hden hrel

end CDSRingProof

/-! ## 3. Linkable Ring Signatures (LSAG / bLSAG) -/

section LSAGRingSig

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- **Full-ring LSAG/bLSAG verification predicate**: every ring member `i : Fin n` satisfies BOTH
the public-key Schnorr equation `[s_i]P - [e_i]Y_i = R_i` and the key-image equation
`[s_i](Hp i) - [e_i]I = RH_i`, and the local challenges sum to `eroot`. -/
def lsagVerify {n : ℕ} (P : G) (Y Hp : Fin n → G) (I : G) (R RH : Fin n → G)
    (e s : Fin n → ZMod r) (eroot : ZMod r) : Prop :=
  (∀ i : Fin n, ecMul (s i) P - ecMul (e i) (Y i) = R i) ∧
  (∀ i : Fin n, ecMul (s i) (Hp i) - ecMul (e i) I = RH i) ∧
  (∑ i : Fin n, e i = eroot)

/-- Key-image commitment vector produced by honest LSAG signer `π` on coins `c`:
real branch `RH_π = [k](Hp π)`, simulated branches `RH_i = [s_i](Hp i) - [e_i]I`. -/
def lsagProveRH {n : ℕ} (Hp : Fin n → G) (I : G) (π : Fin n) (c : CDSCoins r n π) : Fin n → G :=
  fun i => if h : i = π then ecMul c.1 (Hp π) else ecMul (c.2.2 ⟨i, h⟩) (Hp i) - ecMul (c.2.1 ⟨i, h⟩) I

/-- **LSAG/bLSAG completeness**: honest signer `π` with `Y π = [x_π]P` and key image
`I = [x_π](Hp π)` produces a full-ring valid LSAG transcript across all `n` ring members. -/
theorem lsag_completeness {n : ℕ} (P : G) (hordP : r • P = 0)
    (Y Hp : Fin n → G) (hordHp : ∀ i : Fin n, r • Hp i = 0)
    (π : Fin n) (x_π : ZMod r) (hYπ : Y π = ecMul x_π P)
    (eroot : ZMod r) (c : CDSCoins r n π) :
    let I : G := ecMul x_π (Hp π)
    lsagVerify P Y Hp I (cdsProveR P Y π c) (lsagProveRH Hp I π c)
      (cdsProveE π eroot c) (cdsProveS π x_π eroot c) eroot := by
  intro I
  have hcds := cds_completeness P hordP Y π x_π hYπ eroot c
  refine ⟨hcds.1, ?_, hcds.2⟩
  intro i
  by_cases hi : i = π
  · subst hi
    simp only [lsagProveRH, cdsProveS, ↓reduceDIte, I]
    rw [ecMul_add (Hp i) (hordHp i), ← ecMul_mul (Hp i) (hordHp i), add_sub_cancel_right]
  · simp [lsagProveRH, cdsProveS, cdsProveE, hi]

/-- **LSAG two-transcript special-soundness extraction + key-image binding**: two valid LSAG
transcripts sharing the same commitments `(R, RH)` and key image `I` with distinct root challenges
`eroot₁ ≠ eroot₂` locate a forked member `i*` and extract `x* = (s₁ i* - s₂ i*) / (e₁ i* - e₂ i*)`
binding BOTH `[x*]P = Y i*` AND `[x*](Hp i*) = I`. -/
theorem lsag_two_transcript_extract {n : ℕ} (P : G) (hordP : r • P = 0)
    (Y Hp : Fin n → G) (hordY : ∀ i : Fin n, r • Y i = 0)
    (hordHp : ∀ i : Fin n, r • Hp i = 0)
    (I : G) (hordI : r • I = 0) (R RH : Fin n → G)
    (e₁ s₁ e₂ s₂ : Fin n → ZMod r) (eroot₁ eroot₂ : ZMod r)
    (hv₁ : lsagVerify P Y Hp I R RH e₁ s₁ eroot₁)
    (hv₂ : lsagVerify P Y Hp I R RH e₂ s₂ eroot₂)
    (hne : eroot₁ ≠ eroot₂) :
    ∃ i : Fin n, e₁ i ≠ e₂ i ∧
      ecMul ((s₁ i - s₂ i) / (e₁ i - e₂ i)) P = Y i ∧
      ecMul ((s₁ i - s₂ i) / (e₁ i - e₂ i)) (Hp i) = I := by
  have hdiff : ∃ i : Fin n, e₁ i ≠ e₂ i := by
    by_contra hall
    push Not at hall
    apply hne
    rw [← hv₁.2.2, ← hv₂.2.2]
    exact Finset.sum_congr rfl (fun i _ => hall i)
  obtain ⟨i, hi⟩ := hdiff
  have hden : e₁ i - e₂ i ≠ 0 := sub_ne_zero.mpr hi
  have hrelP : ecMul (e₁ i - e₂ i) (Y i) = ecMul (s₁ i - s₂ i) P := by
    rw [ecMul_sub (Y i) (hordY i), ecMul_sub P hordP]
    have heq : ecMul (s₁ i) P - ecMul (e₁ i) (Y i) = ecMul (s₂ i) P - ecMul (e₂ i) (Y i) := by
      rw [hv₁.1 i, hv₂.1 i]
    calc ecMul (e₁ i) (Y i) - ecMul (e₂ i) (Y i)
        = (ecMul (s₁ i) P - ecMul (s₂ i) P) -
          ((ecMul (s₁ i) P - ecMul (e₁ i) (Y i)) - (ecMul (s₂ i) P - ecMul (e₂ i) (Y i))) := by abel
      _ = ecMul (s₁ i) P - ecMul (s₂ i) P := by rw [heq, sub_self, sub_zero]
  have hrelH : ecMul (e₁ i - e₂ i) I = ecMul (s₁ i - s₂ i) (Hp i) := by
    rw [ecMul_sub I hordI, ecMul_sub (Hp i) (hordHp i)]
    have heq : ecMul (s₁ i) (Hp i) - ecMul (e₁ i) I = ecMul (s₂ i) (Hp i) - ecMul (e₂ i) I := by
      rw [hv₁.2.1 i, hv₂.2.1 i]
    calc ecMul (e₁ i) I - ecMul (e₂ i) I
        = (ecMul (s₁ i) (Hp i) - ecMul (s₂ i) (Hp i)) -
          ((ecMul (s₁ i) (Hp i) - ecMul (e₁ i) I) - (ecMul (s₂ i) (Hp i) - ecMul (e₂ i) I)) := by abel
      _ = ecMul (s₁ i) (Hp i) - ecMul (s₂ i) (Hp i) := by rw [heq, sub_self, sub_zero]
  refine ⟨i, hi,
    ecMul_solve_of_ord P (Y i) hordP (hordY i) (s₁ i - s₂ i) (e₁ i - e₂ i) hden hrelP,
    ecMul_solve_of_ord (Hp i) I (hordHp i) hordI (s₁ i - s₂ i) (e₁ i - e₂ i) hden hrelH⟩

/-- **Same-signer linkability**: if two extracted/honest signatures bind to the same ring member
public key `Y_π` with key images `I₁` and `I₂` (under prime-order `P ≠ 0`), then their secrets
coincide (`x₁ = x₂`) and their key images are forced equal (`I₁ = I₂`). -/
theorem lsag_same_signer_linkable (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (Y_π Hp_π I₁ I₂ : G) (x₁ x₂ : ZMod r)
    (h1P : ecMul x₁ P = Y_π) (h1I : ecMul x₁ Hp_π = I₁)
    (h2P : ecMul x₂ P = Y_π) (h2I : ecMul x₂ Hp_π = I₂) :
    I₁ = I₂ := by
  have hx : x₁ = x₂ := ecMul_injective P hordP hP (h1P.trans h2P.symm)
  rw [← h1I, ← h2I, hx]

/-- **`(n+1)`-signature pigeonhole linkability**: any `n + 1` signatures bound to members of an
`n`-member ring `(Y, Hp)` MUST produce at least two distinct signatures sharing the same key image. -/
theorem lsag_pigeonhole_linkability {n : ℕ} (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (Y Hp : Fin n → G) (I : Fin (n + 1) → G)
    (signer : Fin (n + 1) → Fin n) (x : Fin (n + 1) → ZMod r)
    (hbindP : ∀ j : Fin (n + 1), ecMul (x j) P = Y (signer j))
    (hbindI : ∀ j : Fin (n + 1), ecMul (x j) (Hp (signer j)) = I j) :
    ∃ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ ∧ I j₁ = I j₂ := by
  have hnotinj : ¬ Function.Injective signer := by
    intro hinj
    have hcard := Fintype.card_le_of_injective signer hinj
    simp only [Fintype.card_fin] at hcard
    omega
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  obtain ⟨j₁, j₂, hsame, hne⟩ := hnotinj
  refine ⟨j₁, j₂, hne, ?_⟩
  have hP2 : ecMul (x j₂) P = Y (signer j₁) := by rw [hsame]; exact hbindP j₂
  have hI2 : ecMul (x j₂) (Hp (signer j₁)) = I j₂ := by rw [hsame]; exact hbindI j₂
  exact lsag_same_signer_linkable P hordP hP (Y (signer j₁)) (Hp (signer j₁))
    (I j₁) (I j₂) (x j₁) (x j₂) (hbindP j₁) (hbindI j₁) hP2 hI2

/-- Equivalent cardinality form: any `m` signatures bound to an `n`-member ring that have
pairwise-distinct (unlinkable) key images must satisfy `m ≤ n`. -/
theorem lsag_max_unlinkable_le_n {n m : ℕ} (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (Y Hp : Fin n → G) (I : Fin m → G)
    (signer : Fin m → Fin n) (x : Fin m → ZMod r)
    (hbindP : ∀ j : Fin m, ecMul (x j) P = Y (signer j))
    (hbindI : ∀ j : Fin m, ecMul (x j) (Hp (signer j)) = I j)
    (hunlink : Function.Injective I) :
    m ≤ n := by
  have hsinj : Function.Injective signer := by
    intro j₁ j₂ hsame
    have hP2 : ecMul (x j₂) P = Y (signer j₁) := by rw [hsame]; exact hbindP j₂
    have hI2 : ecMul (x j₂) (Hp (signer j₁)) = I j₂ := by rw [hsame]; exact hbindI j₂
    have hIeq : I j₁ = I j₂ :=
      lsag_same_signer_linkable P hordP hP (Y (signer j₁)) (Hp (signer j₁))
        (I j₁) (I j₂) (x j₁) (x j₂) (hbindP j₁) (hbindI j₁) hP2 hI2
    exact hunlink hIeq
  have hcard := Fintype.card_le_of_injective signer hsinj
  simpa only [Fintype.card_fin] using hcard

end LSAGRingSig

/-! ## 4. Ring-Size-Independent `≤ 1 / r` False-Key-Image Soundness -/

section FalseKeyImageSoundness

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- **Uniqueness of all local challenges under a fake key image**: even for an adversary knowing
ALL `n` secret keys `x : Fin n → ZMod r` and ALL hash-to-point discrete logs `h : Fin n → ZMod r`,
if the committed key image `I = [u]P` is fake (`∀ i, u ≠ x i * h i`), then for ANY fixed
commitments `(R, RH)` (not even restricted to `⟨P⟩`), any two valid LSAG transcripts
`(e₁, s₁, eroot₁)` and `(e₂, s₂, eroot₂)` MUST satisfy `e₁ = e₂` and `eroot₁ = eroot₂`. -/
theorem lsag_false_key_image_unique_e {n : ℕ} (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (x h : Fin n → ZMod r) (u : ZMod r) (hfake : ∀ i : Fin n, u ≠ x i * h i)
    (R RH : Fin n → G)
    (e₁ s₁ e₂ s₂ : Fin n → ZMod r) (eroot₁ eroot₂ : ZMod r)
    (hv₁ : lsagVerify P (fun i => ecMul (x i) P) (fun i => ecMul (h i) P) (ecMul u P) R RH e₁ s₁ eroot₁)
    (hv₂ : lsagVerify P (fun i => ecMul (x i) P) (fun i => ecMul (h i) P) (ecMul u P) R RH e₂ s₂ eroot₂) :
    e₁ = e₂ ∧ eroot₁ = eroot₂ := by
  have he : ∀ i : Fin n, e₁ i = e₂ i := by
    intro i
    have hPeq : ecMul (s₁ i - s₂ i) P = ecMul ((e₁ i - e₂ i) * x i) P := by
      rw [ecMul_sub P hordP, ecMul_mul P hordP, ecMul_sub (ecMul (x i) P) (ord_ecMul P hordP (x i))]
      have h12 : ecMul (s₁ i) P - ecMul (e₁ i) (ecMul (x i) P) =
          ecMul (s₂ i) P - ecMul (e₂ i) (ecMul (x i) P) := by
        rw [hv₁.1 i, hv₂.1 i]
      calc ecMul (s₁ i) P - ecMul (s₂ i) P
          = (ecMul (e₁ i) (ecMul (x i) P) - ecMul (e₂ i) (ecMul (x i) P)) +
            ((ecMul (s₁ i) P - ecMul (e₁ i) (ecMul (x i) P)) -
             (ecMul (s₂ i) P - ecMul (e₂ i) (ecMul (x i) P))) := by abel
        _ = ecMul (e₁ i) (ecMul (x i) P) - ecMul (e₂ i) (ecMul (x i) P) := by
            rw [h12, sub_self, add_zero]
    have hs_diff : s₁ i - s₂ i = (e₁ i - e₂ i) * x i :=
      ecMul_injective P hordP hP hPeq
    have hHeq : ecMul ((s₁ i - s₂ i) * h i) P = ecMul ((e₁ i - e₂ i) * u) P := by
      rw [ecMul_mul P hordP, ecMul_sub (ecMul (h i) P) (ord_ecMul P hordP (h i)),
          ecMul_mul P hordP, ecMul_sub (ecMul u P) (ord_ecMul P hordP u)]
      have h12 : ecMul (s₁ i) (ecMul (h i) P) - ecMul (e₁ i) (ecMul u P) =
          ecMul (s₂ i) (ecMul (h i) P) - ecMul (e₂ i) (ecMul u P) := by
        rw [hv₁.2.1 i, hv₂.2.1 i]
      calc ecMul (s₁ i) (ecMul (h i) P) - ecMul (s₂ i) (ecMul (h i) P)
          = (ecMul (e₁ i) (ecMul u P) - ecMul (e₂ i) (ecMul u P)) +
            ((ecMul (s₁ i) (ecMul (h i) P) - ecMul (e₁ i) (ecMul u P)) -
             (ecMul (s₂ i) (ecMul (h i) P) - ecMul (e₂ i) (ecMul u P))) := by abel
        _ = ecMul (e₁ i) (ecMul u P) - ecMul (e₂ i) (ecMul u P) := by
            rw [h12, sub_self, add_zero]
    have hh_diff : (s₁ i - s₂ i) * h i = (e₁ i - e₂ i) * u :=
      ecMul_injective P hordP hP hHeq
    have hprod : (e₁ i - e₂ i) * (u - x i * h i) = 0 := by
      linear_combination -hh_diff + h i * hs_diff
    have hnz : u - x i * h i ≠ 0 := sub_ne_zero.mpr (hfake i)
    have hed : e₁ i - e₂ i = 0 := (mul_eq_zero.mp hprod).resolve_right hnz
    exact sub_eq_zero.mp hed
  have he_fun : e₁ = e₂ := funext he
  refine ⟨he_fun, ?_⟩
  rw [← hv₁.2.2, ← hv₂.2.2, he_fun]

/-- **Explicit closed-form forced challenge under a fake key image**: when commitments lie in `⟨P⟩`
as `R i = [α i]P` and `RH i = [β i]P`, every valid LSAG transcript with fake `I = [u]P`
(`∀ i, u ≠ x i * h i`) uniquely forces `e i = (α i * h i - β i) / (u - x i * h i)` at every
ring slot `i` and `eroot = ∑ i, (α i * h i - β i) / (u - x i * h i)`. -/
theorem lsag_false_key_image_explicit_e {n : ℕ} (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (x h α β : Fin n → ZMod r) (u : ZMod r) (hfake : ∀ i : Fin n, u ≠ x i * h i)
    (e s : Fin n → ZMod r) (eroot : ZMod r)
    (hv : lsagVerify P (fun i => ecMul (x i) P) (fun i => ecMul (h i) P) (ecMul u P)
      (fun i => ecMul (α i) P) (fun i => ecMul (β i) P) e s eroot) :
    (∀ i : Fin n, e i = (α i * h i - β i) / (u - x i * h i)) ∧
    eroot = ∑ i : Fin n, (α i * h i - β i) / (u - x i * h i) := by
  have he : ∀ i : Fin n, e i = (α i * h i - β i) / (u - x i * h i) := by
    intro i
    have h1P : ecMul (s i - e i * x i) P = ecMul (α i) P := by
      rw [ecMul_sub P hordP, ecMul_mul P hordP]
      exact hv.1 i
    have h1 : s i - e i * x i = α i := ecMul_injective P hordP hP h1P
    have h2P : ecMul (s i * h i - e i * u) P = ecMul (β i) P := by
      rw [ecMul_sub P hordP, ecMul_mul P hordP, ecMul_mul P hordP]
      exact hv.2.1 i
    have h2 : s i * h i - e i * u = β i := ecMul_injective P hordP hP h2P
    have hlin : e i * (u - x i * h i) = α i * h i - β i := by
      linear_combination h i * h1 - h2
    have hnz : u - x i * h i ≠ 0 := sub_ne_zero.mpr (hfake i)
    exact eq_div_of_mul_eq hnz hlin
  refine ⟨he, ?_⟩
  rw [← hv.2.2]
  exact Finset.sum_congr rfl (fun i _ => he i)

/-- **At most one admissible root challenge**: for any fake key image `I = [u]P`
(`∀ i, u ≠ x i * h i`) and any fixed commitments `(R, RH)`, the set of root challenges
`eroot ∈ ZMod r` admitting ANY valid LSAG transcript `(e, s)` has cardinality `≤ 1`. -/
theorem lsag_false_key_image_card_le_one {n : ℕ} (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (x h : Fin n → ZMod r) (u : ZMod r) (hfake : ∀ i : Fin n, u ≠ x i * h i)
    (R RH : Fin n → G) :
    (Finset.univ.filter (fun eroot : ZMod r =>
      ∃ e s : Fin n → ZMod r,
        lsagVerify P (fun i => ecMul (x i) P) (fun i => ecMul (h i) P) (ecMul u P)
          R RH e s eroot)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro er₁ her₁ er₂ her₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at her₁ her₂
  obtain ⟨e₁, s₁, hv₁⟩ := her₁
  obtain ⟨e₂, s₂, hv₂⟩ := her₂
  exact (lsag_false_key_image_unique_e P hordP hP x h u hfake R RH e₁ s₁ e₂ s₂ er₁ er₂ hv₁ hv₂).2

/-- **Exact ring-size-independent `≤ 1 / r` false-key-image soundness bound**:
even knowing all `n` secret keys `x i` and hash-to-point discrete logs `h i`, the probability over
a uniform root challenge `eroot ∈ ZMod r` that a fake key image `I = [u]P` (`∀ i, u ≠ x i * h i`)
admits ANY valid LSAG response `(e, s)` is at most `1 / r`, completely independent of `n`. -/
theorem lsag_false_key_image_soundness_le_inv_r {n : ℕ} (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (x h : Fin n → ZMod r) (u : ZMod r) (hfake : ∀ i : Fin n, u ≠ x i * h i)
    (R RH : Fin n → G) :
    ((Finset.univ.filter (fun eroot : ZMod r =>
        ∃ e s : Fin n → ZMod r,
          lsagVerify P (fun i => ecMul (x i) P) (fun i => ecMul (h i) P) (ecMul u P)
            R RH e s eroot)).card : ℚ) / (r : ℚ) ≤ 1 / (r : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  have hle : ((Finset.univ.filter (fun eroot : ZMod r =>
        ∃ e s : Fin n → ZMod r,
          lsagVerify P (fun i => ecMul (x i) P) (fun i => ecMul (h i) P) (ecMul u P)
            R RH e s eroot)).card : ℚ) ≤ 1 := by
    exact_mod_cast lsag_false_key_image_card_le_one P hordP hP x h u hfake R RH
  exact div_le_div_of_nonneg_right hle (le_of_lt hrpos)

end FalseKeyImageSoundness

end RingSigLSAGECDLP

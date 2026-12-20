import Mathlib

/-!
# T-2474: Schnorr Adaptor Signatures, Scriptless Atomic Swaps, & Multi-Hop Decorrelated PTLC Cascades in Lean 4

Standalone Lean 4 + Mathlib formalization over any prime-order elliptic-curve group
`[AddCommGroup G]` with generator `P : G` satisfying `r • P = 0` and `P ≠ 0` (prime `r`):

1. **Prime-order group arithmetic**: `ZMod r` scalar multiplication `ecMul`, algebraic laws,
   trivial kernel (`ecMul_eq_zero_iff`), injectivity (`ecMul_injective`), and prime-order linear
   inversion (`ecMul_solve_of_ord`, explicitly requiring `r • Q = 0`).
2. **Schnorr Adaptor Signatures (ASIACRYPT 2021)**:
   - Pre-signature completeness (`adaptor_presign_completeness`), adaptation completeness
     (`adaptor_adapt_completeness`), exact point & scalar witness extraction
     (`adaptor_witness_extract_point`, `adaptor_witness_extract_scalar` via `ecMul_injective`),
     1-to-1 pre-sig/completed equivalence (`adaptor_pre_completed_equiv`, `adaptorScalarEquiv`),
     two-transcript special-soundness ECDLP extraction requiring `r • Q = 0`
     (`adaptor_two_transcript_ecdlp_extract`), and exact zero-distance pre-signature HVZK
     (`adaptorHVZKEquiv`, `adaptor_hvzk_accept_count_eq`, `adaptor_hvzk_zero_distance`).
3. **2-party scriptless cross-chain atomic swap fairness**:
   - `atomic_swap_fairness`: Alice's completed Chain-A signature deterministically yields
     `t_rec = s_A - s̃_A` (`[t_rec]P = T`, and `t_rec = t` when `T = [t]P`), completing Bob's
     standard Schnorr signature `s_B = s̃_B + t_rec` on Chain B.
4. **Single-hop & `n`-hop decorrelated Lightning PTLC backward cascades & hop-unlinkability**:
   - `ptlc_single_hop_settle`, `ptlc_nhop_backward_cascade`, and
     `ptlc_nhop_cascade_from_final_sig`: unlocking the final hop deterministically settles every
     upstream hop `k < n` with a valid standard Schnorr signature.
   - Explicit `Equiv` bijections `ptlcSingleHopEquiv`, `ptlcNHopOffsetsEquiv`, and
     `ptlcNHopPathEquiv` proving exact zero-distance hop-unlinkability across 1 hop
     (`ptlc_single_hop_unlinkability_zero_distance`) and all `n` downstream hops
     (`ptlc_nhop_unlinkability_zero_distance`).

Strictly standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace SchnorrAdaptorSwapPTLC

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
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  conv_rhs => rw [← Nat.div_add_mod m r]
  rw [add_nsmul, mul_nsmul, hord, nsmul_zero, zero_add]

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

theorem ecMul_injective (P : G) (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun a : ZMod r => ecMul a P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by
    rw [ecMul_sub P hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

theorem ecMul_solve_of_ord (P Q : G) (hordP : r • P = 0) (hordQ : r • Q = 0)
    (c d : ZMod r) (hd : d ≠ 0) (heq : ecMul d Q = ecMul c P) :
    ecMul (c / d) P = Q := by
  have h1 : ecMul d⁻¹ (ecMul d Q) = ecMul d⁻¹ (ecMul c P) := congrArg (ecMul d⁻¹) heq
  rw [← ecMul_mul Q hordQ, inv_mul_cancel₀ hd, ecMul_one] at h1
  rw [← ecMul_mul P hordP, mul_comm d⁻¹ c, ← div_eq_mul_inv] at h1
  exact h1.symm

end PrimeOrderGroup

/-! ## 2. Schnorr Adaptor Signatures: Completeness, Extraction, Equivalence, & Zero-Distance HVZK -/

section SchnorrAdaptorCore

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- **Standard Schnorr verification**: `[s]P = R + [c]Q`. -/
def schnorrVerify (P Q R : G) (c s : ZMod r) : Prop :=
  ecMul s P = R + ecMul c Q

/-- **Schnorr adaptor pre-signature verification**: `[s̃]P = R + [c]Q`. -/
def adaptorPreVerify (P Q R : G) (c s_tilde : ZMod r) : Prop :=
  ecMul s_tilde P = R + ecMul c Q

/-- **Schnorr adaptor completed signature verification**: `[s]P = (R + T) + [c]Q`
(identical to standard Schnorr verification with effective nonce `R + T`). -/
def adaptorCompVerify (P Q R T : G) (c s : ZMod r) : Prop :=
  schnorrVerify P Q (R + T) c s

/-- **Pre-signature completeness**: honest pre-signer with `Q = [x]P`, nonce `R = [k]P`, and
`s̃ = k + c * x` satisfies `adaptorPreVerify P Q R c s̃`. -/
theorem adaptor_presign_completeness (P : G) (hordP : r • P = 0) (x k c : ZMod r) :
    adaptorPreVerify P (ecMul x P) (ecMul k P) c (k + c * x) := by
  unfold adaptorPreVerify
  rw [ecMul_add P hordP, ← ecMul_mul P hordP]

/-- **Adaptation completeness**: given valid pre-signature `s̃` and adaptor witness `t` with
`T = [t]P`, adapting `s = s̃ + t` satisfies `[s̃ + t]P = (R + T) + [c]Q`. -/
theorem adaptor_adapt_completeness (P Q R T : G) (hordP : r • P = 0)
    (c s_tilde t : ZMod r) (hT : T = ecMul t P)
    (hpre : adaptorPreVerify P Q R c s_tilde) :
    adaptorCompVerify P Q R T c (s_tilde + t) := by
  unfold adaptorCompVerify schnorrVerify
  unfold adaptorPreVerify at hpre
  rw [ecMul_add P hordP, hpre, hT]
  abel

/-- **Exact witness extraction (point level)**: any valid pre-signature `s̃` and completed
signature `s` on the same `(R, T, c)` yield `[s - s̃]P = T`. -/
theorem adaptor_witness_extract_point (P Q R T : G) (hordP : r • P = 0)
    (c s_tilde s : ZMod r)
    (hpre : adaptorPreVerify P Q R c s_tilde)
    (hcomp : adaptorCompVerify P Q R T c s) :
    ecMul (s - s_tilde) P = T := by
  unfold adaptorPreVerify at hpre
  unfold adaptorCompVerify schnorrVerify at hcomp
  rw [ecMul_sub P hordP, hcomp, hpre]
  abel

/-- **Exact witness extraction (scalar level)**: when `T = [t]P` and `P ≠ 0` (`r • P = 0`),
`adaptorPreVerify` + `adaptorCompVerify` force **`s - s̃ = t`** identically via `ecMul_injective`. -/
theorem adaptor_witness_extract_scalar (P Q R T : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (c s_tilde s t : ZMod r) (hT : T = ecMul t P)
    (hpre : adaptorPreVerify P Q R c s_tilde)
    (hcomp : adaptorCompVerify P Q R T c s) :
    s - s_tilde = t := by
  have hpt := adaptor_witness_extract_point P Q R T hordP c s_tilde s hpre hcomp
  rw [hT] at hpt
  exact ecMul_injective P hordP hP hpt

/-- **Constructive 1-to-1 equivalence between pre-signatures and completed signatures given `t`**:
`adaptorPreVerify P Q R c s̃ ↔ adaptorCompVerify P Q R ([t]P) c (s̃ + t)`. -/
theorem adaptor_pre_completed_equiv (P Q R T : G) (hordP : r • P = 0)
    (c s_tilde t : ZMod r) (hT : T = ecMul t P) :
    adaptorPreVerify P Q R c s_tilde ↔ adaptorCompVerify P Q R T c (s_tilde + t) := by
  constructor
  · exact adaptor_adapt_completeness P Q R T hordP c s_tilde t hT
  · intro hcomp
    unfold adaptorPreVerify
    unfold adaptorCompVerify schnorrVerify at hcomp
    rw [ecMul_add P hordP, hT] at hcomp
    calc ecMul s_tilde P = (ecMul s_tilde P + ecMul t P) - ecMul t P := by abel
      _ = (R + ecMul t P + ecMul c Q) - ecMul t P := by rw [hcomp]
      _ = R + ecMul c Q := by abel

/-- Explicit `Equiv` bijection between valid pre-signatures and valid completed signatures given `t`. -/
def adaptorPreCompEquiv (P Q R T : G) (hordP : r • P = 0) (c t : ZMod r) (hT : T = ecMul t P) :
    {s_tilde : ZMod r // adaptorPreVerify P Q R c s_tilde} ≃
    {s : ZMod r // adaptorCompVerify P Q R T c s} where
  toFun st := ⟨st.1 + t, (adaptor_pre_completed_equiv P Q R T hordP c st.1 t hT).mp st.2⟩
  invFun s :=
    ⟨s.1 - t, by
      have h : (s.1 - t) + t = s.1 := by ring
      have hcomp : adaptorCompVerify P Q R T c ((s.1 - t) + t) := by rw [h]; exact s.2
      exact (adaptor_pre_completed_equiv P Q R T hordP c (s.1 - t) t hT).mpr hcomp⟩
  left_inv st := by apply Subtype.ext; ring
  right_inv s := by apply Subtype.ext; ring

/-- **Two-transcript special-soundness ECDLP extraction**: two valid Schnorr / pre-signature
transcripts `(c₁, s₁)` and `(c₂, s₂)` on the same commitment `R` with `c₁ ≠ c₂`
(explicitly requiring prime-order checks `r • P = 0` and `r • Q = 0`) extract
`x* = (s₁ - s₂) / (c₁ - c₂)` satisfying `[x*]P = Q`. -/
theorem adaptor_two_transcript_ecdlp_extract (P Q R : G)
    (hordP : r • P = 0) (hordQ : r • Q = 0)
    (c₁ s₁ c₂ s₂ : ZMod r) (hne : c₁ ≠ c₂)
    (hv₁ : schnorrVerify P Q R c₁ s₁) (hv₂ : schnorrVerify P Q R c₂ s₂) :
    ecMul ((s₁ - s₂) / (c₁ - c₂)) P = Q := by
  have hrel : ecMul (c₁ - c₂) Q = ecMul (s₁ - s₂) P := by
    rw [ecMul_sub Q hordQ, ecMul_sub P hordP, hv₁, hv₂]
    abel
  exact ecMul_solve_of_ord P Q hordP hordQ (s₁ - s₂) (c₁ - c₂) (sub_ne_zero.mpr hne) hrel

/-- Real pre-signature transcript `(R, s̃) = ([k]P, k + c * x)`. -/
def adaptorRealPreTx (P : G) (x c k : ZMod r) : G × ZMod r :=
  (ecMul k P, k + c * x)

/-- Zero-knowledge pre-signature simulator transcript `([s̃]P - [c]Q, s̃)`. -/
def adaptorSimPreTx (P Q : G) (c s_tilde : ZMod r) : G × ZMod r :=
  (ecMul s_tilde P - ecMul c Q, s_tilde)

/-- **Explicit HVZK `Equiv` bijection** mapping real nonce `k` to simulator response `k + c * x`. -/
def adaptorHVZKEquiv (x c : ZMod r) : ZMod r ≃ ZMod r where
  toFun k := k + c * x
  invFun s := s - c * x
  left_inv k := by ring
  right_inv s := by ring

theorem adaptor_hvzk_point_commute (P : G) (hordP : r • P = 0) (x c k : ZMod r) :
    adaptorRealPreTx P x c k = adaptorSimPreTx P (ecMul x P) c (adaptorHVZKEquiv x c k) := by
  unfold adaptorRealPreTx adaptorSimPreTx
  simp only [adaptorHVZKEquiv, Equiv.coe_fn_mk]
  refine Prod.ext ?_ rfl
  rw [ecMul_add P hordP, ← ecMul_mul P hordP, add_sub_cancel_right]

theorem adaptor_hvzk_accept_count_eq (P : G) (hordP : r • P = 0) (x c : ZMod r)
    (D : G × ZMod r → Bool) :
    (Finset.univ.filter (fun k : ZMod r => D (adaptorRealPreTx P x c k) = true)).card =
    (Finset.univ.filter (fun s : ZMod r => D (adaptorSimPreTx P (ecMul x P) c s) = true)).card := by
  refine Finset.card_bij (fun k _ => adaptorHVZKEquiv x c k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [← adaptor_hvzk_point_commute P hordP x c k]
    exact hk
  · intro k₁ _ k₂ _ heq
    exact (adaptorHVZKEquiv x c).injective heq
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨(adaptorHVZKEquiv x c).symm s, ?_, Equiv.apply_symm_apply _ s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [adaptor_hvzk_point_commute P hordP x c ((adaptorHVZKEquiv x c).symm s),
        Equiv.apply_symm_apply]
    exact hs

/-- **Exact zero-distance pre-signature HVZK**: for ANY distinguisher `D : G × ZMod r → Bool`,
the exact rational probability difference between real and simulated pre-signatures is `0`. -/
theorem adaptor_hvzk_zero_distance (P : G) (hordP : r • P = 0) (x c : ZMod r)
    (D : G × ZMod r → Bool) :
    |(((Finset.univ.filter (fun k : ZMod r => D (adaptorRealPreTx P x c k) = true)).card : ℚ) /
        (r : ℚ)) -
     (((Finset.univ.filter (fun s : ZMod r =>
        D (adaptorSimPreTx P (ecMul x P) c s) = true)).card : ℚ) /
        (r : ℚ))| = 0 := by
  rw [adaptor_hvzk_accept_count_eq P hordP x c D, sub_self, abs_zero]

end SchnorrAdaptorCore

/-! ## 3. 2-Party Scriptless Cross-Chain Atomic Swap Settlement Fairness -/

section AtomicSwapFairness

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- **2-party scriptless cross-chain atomic swap settlement fairness**:
Alice (Chain A, key `Q_A`, nonce `R_A`, pre-sig `s̃_A`) and Bob (Chain B, key `Q_B`, nonce `R_B`,
pre-sig `s̃_B`) lock both chains to the same adaptor point `T`. Whenever Alice publishes a valid
completed signature `s_A` on Chain A, Bob deterministically extracts `t_rec = s_A - s̃_A`
satisfying `[t_rec]P = T` and completes his standard Schnorr signature `s_B = s̃_B + t_rec`
on Chain B (`schnorrVerify P Q_B (R_B + T) c_B s_B`). -/
theorem atomic_swap_fairness (P Q_A Q_B R_A R_B T : G) (hordP : r • P = 0)
    (c_A c_B s_tilde_A s_tilde_B s_A : ZMod r)
    (hpreA : adaptorPreVerify P Q_A R_A c_A s_tilde_A)
    (hpreB : adaptorPreVerify P Q_B R_B c_B s_tilde_B)
    (hcompA : adaptorCompVerify P Q_A R_A T c_A s_A) :
    let t_rec : ZMod r := s_A - s_tilde_A
    let s_B : ZMod r := s_tilde_B + t_rec
    ecMul t_rec P = T ∧
    schnorrVerify P Q_B (R_B + T) c_B s_B := by
  intro t_rec s_B
  have hT : ecMul t_rec P = T :=
    adaptor_witness_extract_point P Q_A R_A T hordP c_A s_tilde_A s_A hpreA hcompA
  exact ⟨hT, adaptor_adapt_completeness P Q_B R_B T hordP c_B s_tilde_B t_rec hT.symm hpreB⟩

/-- When `T = [t]P` and `P ≠ 0`, Bob's extracted witness `t_rec` equals Alice's exact secret `t`. -/
theorem atomic_swap_exact_secret (P Q_A Q_B R_A R_B T : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (c_A c_B s_tilde_A s_tilde_B s_A t : ZMod r) (hT : T = ecMul t P)
    (hpreA : adaptorPreVerify P Q_A R_A c_A s_tilde_A)
    (hpreB : adaptorPreVerify P Q_B R_B c_B s_tilde_B)
    (hcompA : adaptorCompVerify P Q_A R_A T c_A s_A) :
    let t_rec : ZMod r := s_A - s_tilde_A
    t_rec = t ∧ schnorrVerify P Q_B (R_B + T) c_B (s_tilde_B + t_rec) := by
  intro t_rec
  have ht : t_rec = t :=
    adaptor_witness_extract_scalar P Q_A R_A T hordP hP c_A s_tilde_A s_A t hT hpreA hcompA
  have hfair := atomic_swap_fairness P Q_A Q_B R_A R_B T hordP c_A c_B s_tilde_A s_tilde_B s_A
    hpreA hpreB hcompA
  exact ⟨ht, hfair.2⟩

end AtomicSwapFairness

/-! ## 4. Decorrelated Multi-Hop Lightning PTLC Backward Cascades & Zero-Distance Hop-Unlinkability -/

section PTLCBackwardCascadeAndUnlinkability

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Decorrelated adaptor point at hop `k`: `T_k = T_0 + [∑_{j < k} δ_j]P`. -/
def ptlcPoint (P T₀ : G) (δ : ℕ → ZMod r) (k : ℕ) : G :=
  T₀ + ecMul (∑ j ∈ Finset.range k, δ j) P

/-- **Single-hop PTLC backward settlement**:
given `T₁ = T₀ + [δ₀]P`, valid pre-signatures on hop 0 and hop 1, and a completed signature `s₁`
unlocking hop 1, extracting `t₁ = s₁ - s̃₁` and subtracting the hop offset `t₀ = t₁ - δ₀` yields
`[t₀]P = T₀` and settles hop 0 with a valid standard Schnorr signature `s̃₀ + t₀`. -/
theorem ptlc_single_hop_settle (P T₀ Q₀ Q₁ R₀ R₁ : G) (hordP : r • P = 0)
    (δ₀ c₀ c₁ s_pre0 s_pre1 s₁ : ZMod r)
    (hpre₀ : adaptorPreVerify P Q₀ R₀ c₀ s_pre0)
    (hpre₁ : adaptorPreVerify P Q₁ R₁ c₁ s_pre1)
    (hcomp₁ : adaptorCompVerify P Q₁ R₁ (T₀ + ecMul δ₀ P) c₁ s₁) :
    let t₀ : ZMod r := (s₁ - s_pre1) - δ₀
    ecMul t₀ P = T₀ ∧ schnorrVerify P Q₀ (R₀ + T₀) c₀ (s_pre0 + t₀) := by
  intro t₀
  have ht₁ : ecMul (s₁ - s_pre1) P = T₀ + ecMul δ₀ P :=
    adaptor_witness_extract_point P Q₁ R₁ (T₀ + ecMul δ₀ P) hordP c₁ s_pre1 s₁ hpre₁ hcomp₁
  have ht₀ : ecMul t₀ P = T₀ := by
    dsimp only [t₀]
    rw [ecMul_sub P hordP, ht₁, add_sub_cancel_right]
  exact ⟨ht₀, adaptor_adapt_completeness P Q₀ R₀ T₀ hordP c₀ s_pre0 t₀ ht₀.symm hpre₀⟩

/-- **`n`-hop decorrelated PTLC backward cascade settlement from final-hop witness `t_n`**:
with `T_k = T_0 + [∑_{j < k} δ_j]P`, a final-hop witness `t_n` satisfying `[t_n]P = T_n`
deterministically settles EVERY upstream hop `k < n`: setting `t_k = t_n - ∑_{j=k}^{n-1} δ_j`
gives `[t_k]P = T_k` AND completes hop `k`'s pre-signature into a valid standard Schnorr
signature `schnorrVerify P (Q k) (R k + T_k) (c k) (s_pre k + t_k)`. -/
theorem ptlc_nhop_backward_cascade (n : ℕ) (P T₀ : G) (hordP : r • P = 0)
    (δ : ℕ → ZMod r) (Q R : ℕ → G) (c s_pre : ℕ → ZMod r) (t_n : ZMod r)
    (hpre : ∀ k < n, adaptorPreVerify P (Q k) (R k) (c k) (s_pre k))
    (hfinal : ecMul t_n P = ptlcPoint P T₀ δ n) :
    ∀ k < n,
      let t_k : ZMod r := t_n - ∑ j ∈ Finset.Ico k n, δ j
      ecMul t_k P = ptlcPoint P T₀ δ k ∧
      schnorrVerify P (Q k) (R k + ptlcPoint P T₀ δ k) (c k) (s_pre k + t_k) := by
  intro k hk t_k
  have hle : k ≤ n := Nat.le_of_lt hk
  have hsplit : ∑ j ∈ Finset.range n, δ j =
      (∑ j ∈ Finset.range k, δ j) + ∑ j ∈ Finset.Ico k n, δ j :=
    (Finset.sum_range_add_sum_Ico δ hle).symm
  have htk : ecMul t_k P = ptlcPoint P T₀ δ k := by
    dsimp only [t_k, ptlcPoint] at hfinal ⊢
    rw [ecMul_sub P hordP, hfinal, hsplit, ecMul_add P hordP]
    abel
  exact ⟨htk, adaptor_adapt_completeness P (Q k) (R k) (ptlcPoint P T₀ δ k)
    hordP (c k) (s_pre k) t_k htk.symm (hpre k hk)⟩

/-- **End-to-end `n`-hop PTLC cascade triggered by final-hop on-chain signature `s_n`**:
publishing a valid completed signature `s_n` at hop `n` extracts `t_n = s_n - s_pre n` and
deterministically settles EVERY upstream hop `k < n`. -/
theorem ptlc_nhop_cascade_from_final_sig (n : ℕ) (P T₀ : G) (hordP : r • P = 0)
    (δ : ℕ → ZMod r) (Q R : ℕ → G) (c s_pre : ℕ → ZMod r) (s_n : ZMod r)
    (hpre : ∀ k ≤ n, adaptorPreVerify P (Q k) (R k) (c k) (s_pre k))
    (hcomp_n : adaptorCompVerify P (Q n) (R n) (ptlcPoint P T₀ δ n) (c n) s_n) :
    ∀ k < n,
      let t_k : ZMod r := (s_n - s_pre n) - ∑ j ∈ Finset.Ico k n, δ j
      ecMul t_k P = ptlcPoint P T₀ δ k ∧
      schnorrVerify P (Q k) (R k + ptlcPoint P T₀ δ k) (c k) (s_pre k + t_k) := by
  have hfinal : ecMul (s_n - s_pre n) P = ptlcPoint P T₀ δ n :=
    adaptor_witness_extract_point P (Q n) (R n) (ptlcPoint P T₀ δ n)
      hordP (c n) (s_pre n) s_n (hpre n (le_refl n)) hcomp_n
  exact ptlc_nhop_backward_cascade n P T₀ hordP δ Q R c s_pre (s_n - s_pre n)
    (fun k hk => hpre k (Nat.le_of_lt hk)) hfinal

/-- **Single-hop PTLC unlinkability `Equiv` bijection** `δ ↦ t₀ + δ`. -/
def ptlcSingleHopEquiv (t₀ : ZMod r) : ZMod r ≃ ZMod r where
  toFun δ := t₀ + δ
  invFun t₁ := t₁ - t₀
  left_inv δ := by ring
  right_inv t₁ := by ring

/-- **Exact zero-distance single-hop PTLC unlinkability**: for ANY two initial secrets
`t₀, t₀' : ZMod r` and ANY distinguisher `D : G → Bool` observing `T₁ = [t₀ + δ]P`, the exact
statistical distance over uniform `δ ∈ ZMod r` is `0`. -/
theorem ptlc_single_hop_unlinkability_zero_distance (P : G) (t₀ t₀' : ZMod r)
    (D : G → Bool) :
    |(((Finset.univ.filter (fun δ : ZMod r => D (ecMul (t₀ + δ) P) = true)).card : ℚ) /
        (r : ℚ)) -
     (((Finset.univ.filter (fun δ : ZMod r => D (ecMul (t₀' + δ) P) = true)).card : ℚ) /
        (r : ℚ))| = 0 := by
  let φ : ZMod r ≃ ZMod r := (ptlcSingleHopEquiv t₀).trans (ptlcSingleHopEquiv t₀').symm
  have hcard :
      (Finset.univ.filter (fun δ : ZMod r => D (ecMul (t₀ + δ) P) = true)).card =
      (Finset.univ.filter (fun δ : ZMod r => D (ecMul (t₀' + δ) P) = true)).card := by
    refine Finset.card_bij (fun δ _ => φ δ) ?_ ?_ ?_
    · intro δ hδ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
      have harg : t₀' + φ δ = t₀ + δ := by
        simp only [φ, ptlcSingleHopEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        ring
      rw [harg]
      exact hδ
    · intro δ₁ _ δ₂ _ heq
      exact φ.injective heq
    · intro δ' hδ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ'
      refine ⟨φ.symm δ', ?_, Equiv.apply_symm_apply φ δ'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have harg : t₀ + φ.symm δ' = t₀' + δ' := by
        simp only [φ, ptlcSingleHopEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
          Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        ring
      rw [harg]
      exact hδ'
  rw [hcard, sub_self, abs_zero]

/-- Prefix-sum scalar at hop `k + 1` (`k : Fin n`) starting from initial secret `t₀` and
blinding offsets `δ : Fin n → ZMod r`: `t_{k+1} = t₀ + ∑_{j ≤ k} δ_j`. -/
def ptlcHopScalar {n : ℕ} (t₀ : ZMod r) (δ : Fin n → ZMod r) (k : Fin n) : ZMod r :=
  t₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ k.1), δ j

/-- Recursive step identity for prefix sums over `Fin n`. -/
lemma ptlcHopScalar_step {n : ℕ} (t₀ : ZMod r) (δ : Fin n → ZMod r) (k : Fin n) :
    (if _hk : k.1 = 0 then ptlcHopScalar t₀ δ k - t₀
     else ptlcHopScalar t₀ δ k - ptlcHopScalar t₀ δ ⟨k.1 - 1, by omega⟩) = δ k := by
  by_cases hk : k.1 = 0
  · simp only [hk, ↓reduceDIte]
    unfold ptlcHopScalar
    have hfilt : Finset.univ.filter (fun j : Fin n => j.1 ≤ k.1) = {k} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj; exact Fin.ext (by omega)
      · intro hj; subst hj; omega
    rw [hfilt, Finset.sum_singleton]
    ring
  · simp only [hk, ↓reduceDIte]
    unfold ptlcHopScalar
    have hmem : k ∉ Finset.univ.filter (fun j : Fin n => j.1 ≤ k.1 - 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hfilt : Finset.univ.filter (fun j : Fin n => j.1 ≤ k.1) =
        insert k (Finset.univ.filter (fun j : Fin n => j.1 ≤ k.1 - 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hj
        by_cases hjk : j.1 = k.1
        · exact Or.inl (Fin.ext hjk)
        · exact Or.inr (by omega)
      · intro hj
        rcases hj with rfl | hj
        · exact le_refl _
        · omega
    rw [hfilt, Finset.sum_insert hmem]
    ring

/-- **Explicit `n`-hop PTLC offset-to-hop-secrets `Equiv` bijection**:
for any fixed starting secret `t₀ : ZMod r`, the map `δ ↦ (t_1, ..., t_n)` from blinding offsets
`Fin n → ZMod r` to the `n` downstream hop secrets `Fin n → ZMod r` is an explicit bijection! -/
def ptlcNHopOffsetsEquiv (n : ℕ) (t₀ : ZMod r) : (Fin n → ZMod r) ≃ (Fin n → ZMod r) where
  toFun δ := ptlcHopScalar t₀ δ
  invFun ts k := if _hk : k.1 = 0 then ts k - t₀ else ts k - ts ⟨k.1 - 1, by omega⟩
  left_inv δ := by
    funext k
    exact ptlcHopScalar_step t₀ δ k
  right_inv ts := by
    funext k
    -- Strong induction on k.1 < n
    suffices h : ∀ (m : ℕ) (hm : m < n),
        ptlcHopScalar t₀
          (fun i : Fin n => if _hi : i.1 = 0 then ts i - t₀ else ts i - ts ⟨i.1 - 1, by omega⟩)
          ⟨m, hm⟩ = ts ⟨m, hm⟩ from h k.1 k.2
    intro m
    induction m with
    | zero =>
      intro hm
      have hstep := ptlcHopScalar_step t₀
        (fun i : Fin n => if _hi : i.1 = 0 then ts i - t₀ else ts i - ts ⟨i.1 - 1, by omega⟩)
        ⟨0, hm⟩
      simp only [↓reduceDIte] at hstep
      linear_combination hstep
    | succ m ih =>
      intro hm
      have hm' : m < n := Nat.lt_of_succ_lt hm
      have hprev := ih hm'
      have hstep := ptlcHopScalar_step t₀
        (fun i : Fin n => if _hi : i.1 = 0 then ts i - t₀ else ts i - ts ⟨i.1 - 1, by omega⟩)
        ⟨m + 1, hm⟩
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      simp only [hne, ↓reduceDIte, Nat.add_sub_cancel] at hstep
      linear_combination hstep + hprev

/-- **Exact zero-distance `n`-hop PTLC hop-unlinkability**:
for ANY two initial lock secrets `t₀, t₀' : ZMod r` and ANY distinguisher
`D : (Fin n → G) → Bool` observing ALL `n` downstream hop adaptor points
`(T_1, ..., T_n) = ([ptlcHopScalar t₀ δ k]P)_{k < n}`, the exact statistical distance over
uniform independent blinding offsets `δ ∈ (Fin n → ZMod r)` is identically `0`. -/
theorem ptlc_nhop_unlinkability_zero_distance (n : ℕ) (P : G) (t₀ t₀' : ZMod r)
    (D : (Fin n → G) → Bool) :
    |(((Finset.univ.filter (fun δ : Fin n → ZMod r =>
          D (fun k => ecMul (ptlcHopScalar t₀ δ k) P) = true)).card : ℚ) /
        (Fintype.card (Fin n → ZMod r) : ℚ)) -
     (((Finset.univ.filter (fun δ : Fin n → ZMod r =>
          D (fun k => ecMul (ptlcHopScalar t₀' δ k) P) = true)).card : ℚ) /
        (Fintype.card (Fin n → ZMod r) : ℚ))| = 0 := by
  let φ : (Fin n → ZMod r) ≃ (Fin n → ZMod r) :=
    (ptlcNHopOffsetsEquiv n t₀).trans (ptlcNHopOffsetsEquiv n t₀').symm
  have hcomm : ∀ δ : Fin n → ZMod r, ptlcHopScalar t₀' (φ δ) = ptlcHopScalar t₀ δ := by
    intro δ
    change (ptlcNHopOffsetsEquiv n t₀') ((ptlcNHopOffsetsEquiv n t₀').symm
      (ptlcNHopOffsetsEquiv n t₀ δ)) = ptlcNHopOffsetsEquiv n t₀ δ
    exact Equiv.apply_symm_apply _ _
  have hcard :
      (Finset.univ.filter (fun δ : Fin n → ZMod r =>
        D (fun k => ecMul (ptlcHopScalar t₀ δ k) P) = true)).card =
      (Finset.univ.filter (fun δ : Fin n → ZMod r =>
        D (fun k => ecMul (ptlcHopScalar t₀' δ k) P) = true)).card := by
    refine Finset.card_bij (fun δ _ => φ δ) ?_ ?_ ?_
    · intro δ hδ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
      rw [hcomm δ]
      exact hδ
    · intro δ₁ _ δ₂ _ heq
      exact φ.injective heq
    · intro δ' hδ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ'
      refine ⟨φ.symm δ', ?_, Equiv.apply_symm_apply φ δ'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hback : ptlcHopScalar t₀ (φ.symm δ') = ptlcHopScalar t₀' δ' := by
        have := hcomm (φ.symm δ')
        rw [Equiv.apply_symm_apply] at this
        exact this.symm
      rw [hback]
      exact hδ'
  rw [hcard, sub_self, abs_zero]

end PTLCBackwardCascadeAndUnlinkability

end SchnorrAdaptorSwapPTLC

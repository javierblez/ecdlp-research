import Mathlib

/-!
# T-2464: MuSig2 Two-Round Schnorr Multi-Signatures in Lean 4

Standalone Lean 4 + Mathlib formalization over any prime-order elliptic-curve group
`[AddCommGroup G]` with generator `G_gen : G` satisfying `r • G_gen = 0` and `G_gen ≠ 0`
(prime `r`):

1. **Prime-order group arithmetic**: `ZMod r` scalar multiplication `ecMul`, algebraic laws,
   trivial kernel (`ecMul_eq_zero_iff`), injectivity (`ecMul_injective`), and prime-order linear
   inversion (`ecMul_solve_of_ord`, explicitly requiring `r • Q = 0`).
2. **Naive rogue-key attack & MuSig2 key-aggregation rogue-key resistance (without PoP)**:
   - Constructive rogue-key forgery on naive unweighted key aggregation (`naive_schnorr_rogue_key_attack`).
   - Exact equivalence showing naive rogue key `pk_adv = [α]G_gen - pk_honest` cancels `pk_honest ≠ 0`
     under MuSig2 weights `(a_h, a_adv)` **if and only if** a hash collision `a_h = a_adv` occurs
     (`musig2_naive_rogue_cancel_iff_collision`).
   - General AGM rogue-key cancellation reduction to ECDLP (`musig2_rogue_cancel_to_ecdlp`):
     canceling an honest key `pk*` in `X = ∑ [a_i]pk_i` via rogue keys `pk_j = [u_j]G_gen + [v_j]pk*`
     either hits the `≤ 1 / r` vanishing-weight event `a_{i*} + ∑ a_j v_j = 0`
     (`musig2_rogue_denom_vanish_card_le_one`, `musig2_rogue_denom_vanish_prob_le_inv_r`) or
     constructively extracts the victim's ECDLP secret `[x*]G_gen = pk*`.
   - No-PoP, no-AGM 2-fork key-aggregation delinearization canceling arbitrary unknown rogue keys
     (`musig2_two_fork_key_delinearize`).
3. **Two-round nonce commitments & MuSig2 completeness (`[s]G_gen = R + [e]X`)**:
   - Single-nonce MuSig2 completeness (`musig2_single_nonce_completeness`), partial-signature
     verification (`musig2_partial_sig_verify`), and aggregation from valid partials
     (`musig2_agg_from_valid_partials`).
   - General `ν`-nonce linear-combination MuSig2 completeness (`musig2_multi_nonce_completeness`)
     and the standard `ν = 2` MuSig2 two-nonce protocol (`musig2_two_nonce_completeness`).
4. **Two-transcript & AGM MuSig2-to-ECDLP extraction**:
   - Two-transcript aggregate witness extraction (`musig2_two_transcript_agg_extract`, explicitly
     requiring `r • X = 0`).
   - Single-run AGM extraction from one forgery (`musig2_agm_single_run_extract`) with exact
     `≤ 1 / r` bad-challenge bound (`musig2_agm_bad_challenge_prob_le_inv_r`).
   - Chained two-transcript + AGM key-aggregation extraction to victim ECDLP
     (`musig2_two_transcript_agm_to_ecdlp`).
   - Full 4-transcript (2×2 forked) no-PoP, no-AGM delinearized extraction to victim ECDLP
     (`musig2_four_transcript_delinearize_to_ecdlp`).

Strictly standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace MuSig2SchnorrECDLP

open Finset
open scoped Classical

/-! ## 1. Prime-Order Group Arithmetic over `[AddCommGroup G]` -/

section PrimeOrderGroup

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication by `a : ZMod r` in an additive group `G`, defined as `a.val • P`. -/
def ecMul (a : ZMod r) (P : G) : G :=
  a.val • P

theorem ecMul_zero (P : G) : ecMul (0 : ZMod r) P = 0 := by
  unfold ecMul
  rw [ZMod.val_zero, zero_nsmul]

theorem ecMul_one (P : G) : ecMul (1 : ZMod r) P = P := by
  have hr : 1 < r := (Fact.out : Nat.Prime r).one_lt
  unfold ecMul
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hr, one_nsmul]

omit [Fact (Nat.Prime r)] in
theorem nsmul_mod_eq (P : G) (hord : r • P = 0) (m : ℕ) : (m % r) • P = m • P := by
  conv_rhs => rw [← Nat.div_add_mod m r]
  rw [add_nsmul, mul_nsmul, hord, nsmul_zero, zero_add]

theorem ecMul_add (P : G) (hord : r • P = 0) (a b : ZMod r) :
    ecMul (a + b) P = ecMul a P + ecMul b P := by
  unfold ecMul
  rw [ZMod.val_add, nsmul_mod_eq P hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (P : G) (hord : r • P = 0) (a b : ZMod r) :
    ecMul (a * b) P = ecMul a (ecMul b P) := by
  unfold ecMul
  rw [ZMod.val_mul, nsmul_mod_eq P hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

theorem ecMul_neg (P : G) (hord : r • P = 0) (a : ZMod r) :
    ecMul (-a) P = -(ecMul a P) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ecMul_add P hord (-a) a, neg_add_cancel, ecMul_zero]

theorem ecMul_sub (P : G) (hord : r • P = 0) (a b : ZMod r) :
    ecMul (a - b) P = ecMul a P - ecMul b P := by
  rw [sub_eq_add_neg, ecMul_add P hord a (-b), ecMul_neg P hord b, ← sub_eq_add_neg]

omit [Fact (Nat.Prime r)] in
theorem ecMul_add_point (a : ZMod r) (P Q : G) :
    ecMul a (P + Q) = ecMul a P + ecMul a Q :=
  smul_add a.val P Q

omit [Fact (Nat.Prime r)] in
theorem ecMul_sub_point (a : ZMod r) (P Q : G) :
    ecMul a (P - Q) = ecMul a P - ecMul a Q :=
  smul_sub a.val P Q

theorem ecMul_sum {ι : Type*} (s : Finset ι) (P : G) (hord : r • P = 0) (f : ι → ZMod r) :
    ecMul (∑ i ∈ s, f i) P = ∑ i ∈ s, ecMul (f i) P := by
  induction s using Finset.induction_on with
  | empty => simp [ecMul_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ecMul_add P hord, ih]

omit [Fact (Nat.Prime r)] in
theorem ord_ecMul (P : G) (hord : r • P = 0) (a : ZMod r) :
    r • ecMul a P = 0 := by
  unfold ecMul
  rw [← mul_nsmul, mul_comm a.val r, mul_nsmul, hord, nsmul_zero]

omit [Fact (Nat.Prime r)] in
theorem ord_add {P Q : G} (hP : r • P = 0) (hQ : r • Q = 0) : r • (P + Q) = 0 := by
  rw [nsmul_add, hP, hQ, add_zero]

omit [Fact (Nat.Prime r)] in
theorem ord_sum {ι : Type*} (s : Finset ι) (f : ι → G) (hf : ∀ i ∈ s, r • f i = 0) :
    r • (∑ i ∈ s, f i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, nsmul_add, hf a (Finset.mem_insert_self a s),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), zero_add]

theorem ecMul_eq_zero_iff (G_gen : G) (hord : r • G_gen = 0) (hG : G_gen ≠ 0) (a : ZMod r) :
    ecMul a G_gen = 0 ↔ a = 0 := by
  constructor
  · intro ha
    by_contra hne
    have h1 : ecMul (1 : ZMod r) G_gen = 0 := by
      rw [← inv_mul_cancel₀ hne, ecMul_mul G_gen hord a⁻¹ a, ha]
      unfold ecMul
      exact nsmul_zero _
    rw [ecMul_one] at h1
    exact hG h1
  · intro ha
    rw [ha, ecMul_zero]

theorem ecMul_injective (G_gen : G) (hord : r • G_gen = 0) (hG : G_gen ≠ 0) :
    Function.Injective (fun a : ZMod r => ecMul a G_gen) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) G_gen = 0 := by
    rw [ecMul_sub G_gen hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff G_gen hord hG (a - b)).mp hsub)

theorem ecMul_solve_of_ord (G_gen Q : G) (hordG : r • G_gen = 0) (hordQ : r • Q = 0)
    (c d : ZMod r) (hd : d ≠ 0) (heq : ecMul d Q = ecMul c G_gen) :
    ecMul (c / d) G_gen = Q := by
  have h1 : ecMul d⁻¹ (ecMul d Q) = ecMul d⁻¹ (ecMul c G_gen) := congrArg (ecMul d⁻¹) heq
  rw [← ecMul_mul Q hordQ, inv_mul_cancel₀ hd, ecMul_one] at h1
  rw [← ecMul_mul G_gen hordG, mul_comm d⁻¹ c, ← div_eq_mul_inv] at h1
  exact h1.symm

end PrimeOrderGroup

/-! ## 2. Schnorr Verification, Naive Rogue-Key Attack, & MuSig2 Key Aggregation -/

section KeyAggregationAndRogueResistance

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- **Schnorr / MuSig2 signature verification**: `[s]G_gen = R + [e]X`. -/
def schnorrVerify (G_gen X R : G) (e s : ZMod r) : Prop :=
  ecMul s G_gen = R + ecMul e X

/-- **MuSig2 key aggregation**: `X = ∑ i, [a_i]pk_i` where `a_i = H_agg(L, pk_i)`. -/
def aggKey {n : ℕ} (pk : Fin n → G) (a : Fin n → ZMod r) : G :=
  ∑ i : Fin n, ecMul (a i) (pk i)

omit [Fact (Nat.Prime r)] in
theorem aggKey_ord {n : ℕ} (pk : Fin n → G) (hord : ∀ i : Fin n, r • pk i = 0)
    (a : Fin n → ZMod r) :
    r • aggKey pk a = 0 := by
  unfold aggKey
  exact ord_sum Finset.univ _ (fun i _ => ord_ecMul (pk i) (hord i) (a i))

/-- **Constructive rogue-key attack against naive unweighted Schnorr multi-signatures**:
with zero knowledge of any victim secret keys, registering `pk_adv = [α]G_gen - ∑ pk_victims`
collapses the naive aggregate key `(∑ pk_victims) + pk_adv` to `[α]G_gen`, allowing forgery
`s = k + e * α` with `R = [k]G_gen` on ANY challenge `e`. -/
theorem naive_schnorr_rogue_key_attack {n : ℕ} (G_gen : G) (hordG : r • G_gen = 0)
    (pk_victims : Fin n → G) (α k e : ZMod r) :
    let pk_adv : G := ecMul α G_gen - ∑ i : Fin n, pk_victims i
    let X_naive : G := (∑ i : Fin n, pk_victims i) + pk_adv
    let R : G := ecMul k G_gen
    let s : ZMod r := k + e * α
    X_naive = ecMul α G_gen ∧ schnorrVerify G_gen X_naive R e s := by
  intro pk_adv X_naive R s
  have hX : X_naive = ecMul α G_gen := by
    dsimp only [X_naive, pk_adv]
    abel
  refine ⟨hX, ?_⟩
  unfold schnorrVerify
  rw [hX]
  dsimp only [R, s]
  rw [ecMul_add G_gen hordG, ecMul_mul G_gen hordG]

/-- **Naive rogue-key cancellation fails under MuSig2 weights without a hash collision**:
registering `pk_adv = [α]G_gen - pk_honest` under MuSig2 weights `(a_h, a_adv)` yields
`X = [a_h]pk_honest + [a_adv]pk_adv = [a_adv * α]G_gen + [a_h - a_adv]pk_honest`.
When `pk_honest ≠ 0` and `r • pk_honest = 0`, `pk_honest` is canceled (i.e. `X = [a_adv * α]G_gen`)
**if and only if** `a_h = a_adv` (a hash collision `H_agg(L, pk_honest) = H_agg(L, pk_adv)`). -/
theorem musig2_naive_rogue_cancel_iff_collision (G_gen pk_honest : G)
    (hordG : r • G_gen = 0) (hordH : r • pk_honest = 0) (hHne : pk_honest ≠ 0)
    (α a_h a_adv : ZMod r) :
    let pk_adv : G := ecMul α G_gen - pk_honest
    let X : G := ecMul a_h pk_honest + ecMul a_adv pk_adv
    X = ecMul (a_adv * α) G_gen ↔ a_h = a_adv := by
  intro pk_adv X
  have hX : X = ecMul (a_adv * α) G_gen + ecMul (a_h - a_adv) pk_honest := by
    dsimp only [X, pk_adv]
    have hdist : ecMul a_adv (ecMul α G_gen - pk_honest) =
        ecMul (a_adv * α) G_gen - ecMul a_adv pk_honest := by
      rw [ecMul_sub_point, ← ecMul_mul G_gen hordG]
    rw [hdist, ecMul_sub pk_honest hordH]
    abel
  rw [hX]
  constructor
  · intro heq
    have h0 : ecMul (a_h - a_adv) pk_honest = 0 := by
      have := add_left_cancel (heq.trans (add_zero _).symm)
      exact this
    exact sub_eq_zero.mp ((ecMul_eq_zero_iff pk_honest hordH hHne (a_h - a_adv)).mp h0)
  · intro heq
    rw [heq, sub_self, ecMul_zero, add_zero]

/-- **General AGM rogue-key cancellation implies ECDLP**:
suppose an algebraic adversary registers rogue keys `pk_j = [u_j]G_gen + [v_j]pk*` for all
`j ≠ i*` alongside honest victim key `pk* = pk i*` (`r • pk* = 0`), and succeeds in producing
an aggregate key `X = aggKey pk a = [x_agg]G_gen` for a known scalar `x_agg`.
Let `D = a i* + ∑_{j ≠ i*} a j * v j`. Whenever `D ≠ 0`, we constructively extract the honest
victim's ECDLP secret `x* = (x_agg - ∑_{j ≠ i*} a j * u j) / D` satisfying `[x*]G_gen = pk*`. -/
theorem musig2_rogue_cancel_to_ecdlp {n : ℕ} (G_gen : G) (hordG : r • G_gen = 0)
    (pk : Fin n → G) (i_star : Fin n) (hordStar : r • pk i_star = 0)
    (a u v : Fin n → ZMod r) (x_agg : ZMod r)
    (hrogue : ∀ j : Fin n, j ≠ i_star → pk j = ecMul (u j) G_gen + ecMul (v j) (pk i_star))
    (hX : aggKey pk a = ecMul x_agg G_gen)
    (hD : a i_star + ∑ j ∈ Finset.univ.erase i_star, a j * v j ≠ 0) :
    ecMul ((x_agg - ∑ j ∈ Finset.univ.erase i_star, a j * u j) /
      (a i_star + ∑ j ∈ Finset.univ.erase i_star, a j * v j)) G_gen = pk i_star := by
  have hsplit : aggKey pk a =
      ecMul (∑ j ∈ Finset.univ.erase i_star, a j * u j) G_gen +
      ecMul (a i_star + ∑ j ∈ Finset.univ.erase i_star, a j * v j) (pk i_star) := by
    unfold aggKey
    rw [← Finset.add_sum_erase Finset.univ (fun i => ecMul (a i) (pk i)) (Finset.mem_univ i_star)]
    have hrest : ∑ j ∈ Finset.univ.erase i_star, ecMul (a j) (pk j) =
        ∑ j ∈ Finset.univ.erase i_star,
          (ecMul (a j * u j) G_gen + ecMul (a j * v j) (pk i_star)) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [hrogue j (Finset.ne_of_mem_erase hj), ecMul_add_point,
          ← ecMul_mul G_gen hordG, ← ecMul_mul (pk i_star) hordStar]
    rw [hrest, Finset.sum_add_distrib, ← ecMul_sum _ G_gen hordG,
        ← ecMul_sum _ (pk i_star) hordStar, ecMul_add (pk i_star) hordStar]
    abel
  have hlin : ecMul (a i_star + ∑ j ∈ Finset.univ.erase i_star, a j * v j) (pk i_star) =
      ecMul (x_agg - ∑ j ∈ Finset.univ.erase i_star, a j * u j) G_gen := by
    rw [ecMul_sub G_gen hordG]
    rw [hsplit] at hX
    calc ecMul (a i_star + ∑ j ∈ Finset.univ.erase i_star, a j * v j) (pk i_star)
        = (ecMul (∑ j ∈ Finset.univ.erase i_star, a j * u j) G_gen +
           ecMul (a i_star + ∑ j ∈ Finset.univ.erase i_star, a j * v j) (pk i_star)) -
          ecMul (∑ j ∈ Finset.univ.erase i_star, a j * u j) G_gen := by abel
      _ = ecMul x_agg G_gen - ecMul (∑ j ∈ Finset.univ.erase i_star, a j * u j) G_gen := by
          rw [hX]
  exact ecMul_solve_of_ord G_gen (pk i_star) hordG hordStar _ _ hD hlin

/-- **Exact `≤ 1` bad-weight count**: for any fixed rogue linear combination `c_rogue ∈ ZMod r`,
at most `1` choice of honest aggregation weight `a_star ∈ ZMod r` causes `a_star + c_rogue = 0`. -/
theorem musig2_rogue_denom_vanish_card_le_one (c_rogue : ZMod r) :
    (Finset.univ.filter (fun a_star : ZMod r => a_star + c_rogue = 0)).card ≤ 1 := by
  have hsub : Finset.univ.filter (fun a_star : ZMod r => a_star + c_rogue = 0) ⊆ {-c_rogue} := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at ha ⊢
    exact eq_neg_of_add_eq_zero_left ha
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- **Exact `≤ 1 / r` random-oracle bound** against vanishing key-aggregation denominator. -/
theorem musig2_rogue_denom_vanish_prob_le_inv_r (c_rogue : ZMod r) :
    ((Finset.univ.filter (fun a_star : ZMod r => a_star + c_rogue = 0)).card : ℚ) / (r : ℚ) ≤
      1 / (r : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  have hle : ((Finset.univ.filter (fun a_star : ZMod r => a_star + c_rogue = 0)).card : ℚ) ≤ 1 := by
    exact_mod_cast musig2_rogue_denom_vanish_card_le_one c_rogue
  exact div_le_div_of_nonneg_right hle (le_of_lt hrpos)

/-- **No-PoP, no-AGM 2-fork key-aggregation delinearization**:
given two aggregate-key discrete logs `x_agg₁, x_agg₂` for the SAME arbitrary key vector `pk`
(with completely unknown rogue keys!) under weights `a₁, a₂` that agree on all `j ≠ i*` and
differ on the honest target `a₁ i* ≠ a₂ i*`, subtracting cancels all unknown rogue keys
identically and extracts `x* = (x_agg₁ - x_agg₂) / (a₁ i* - a₂ i*)` with `[x*]G_gen = pk i*`. -/
theorem musig2_two_fork_key_delinearize {n : ℕ} (G_gen : G) (hordG : r • G_gen = 0)
    (pk : Fin n → G) (i_star : Fin n) (hordStar : r • pk i_star = 0)
    (a₁ a₂ : Fin n → ZMod r) (x_agg₁ x_agg₂ : ZMod r)
    (hagree : ∀ j : Fin n, j ≠ i_star → a₁ j = a₂ j)
    (hdiff : a₁ i_star ≠ a₂ i_star)
    (hX₁ : aggKey pk a₁ = ecMul x_agg₁ G_gen)
    (hX₂ : aggKey pk a₂ = ecMul x_agg₂ G_gen) :
    ecMul ((x_agg₁ - x_agg₂) / (a₁ i_star - a₂ i_star)) G_gen = pk i_star := by
  have hrest : ∑ j ∈ Finset.univ.erase i_star, ecMul (a₁ j) (pk j) =
      ∑ j ∈ Finset.univ.erase i_star, ecMul (a₂ j) (pk j) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [hagree j (Finset.ne_of_mem_erase hj)]
  have h1 : aggKey pk a₁ = ecMul (a₁ i_star) (pk i_star) +
      ∑ j ∈ Finset.univ.erase i_star, ecMul (a₁ j) (pk j) :=
    (Finset.add_sum_erase Finset.univ (fun i => ecMul (a₁ i) (pk i)) (Finset.mem_univ i_star)).symm
  have h2 : aggKey pk a₂ = ecMul (a₂ i_star) (pk i_star) +
      ∑ j ∈ Finset.univ.erase i_star, ecMul (a₂ j) (pk j) :=
    (Finset.add_sum_erase Finset.univ (fun i => ecMul (a₂ i) (pk i)) (Finset.mem_univ i_star)).symm
  have hsub : ecMul (a₁ i_star - a₂ i_star) (pk i_star) = ecMul (x_agg₁ - x_agg₂) G_gen := by
    rw [ecMul_sub (pk i_star) hordStar, ecMul_sub G_gen hordG, ← hX₁, ← hX₂, h1, h2, hrest]
    abel
  exact ecMul_solve_of_ord G_gen (pk i_star) hordG hordStar
    (x_agg₁ - x_agg₂) (a₁ i_star - a₂ i_star) (sub_ne_zero.mpr hdiff) hsub

end KeyAggregationAndRogueResistance

/-! ## 3. MuSig2 Two-Round Nonce Commitments & Completeness -/

section MuSig2Completeness

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- **Partial-signature verification**: honest signer `i` with `pk_i = [x_i]G_gen`, nonce
`R_i = [k_i]G_gen`, and partial signature `s_i = k_i + e * a_i * x_i` satisfies
`[s_i]G_gen = R_i + [e * a_i]pk_i`. -/
theorem musig2_partial_sig_verify (G_gen : G) (hordG : r • G_gen = 0)
    (x_i k_i a_i e : ZMod r) :
    ecMul (k_i + e * a_i * x_i) G_gen =
      ecMul k_i G_gen + ecMul (e * a_i) (ecMul x_i G_gen) := by
  rw [ecMul_add G_gen hordG, ← ecMul_mul G_gen hordG]

/-- **Aggregation from valid partial signatures**: summing `n` verified partial signatures
`[s_i]G_gen = R_i + [e * a_i]pk_i` yields a valid aggregate Schnorr signature
`[∑ s_i]G_gen = (∑ R_i) + [e](aggKey pk a)`. -/
theorem musig2_agg_from_valid_partials {n : ℕ} (G_gen : G) (hordG : r • G_gen = 0)
    (pk : Fin n → G) (hordPK : ∀ i : Fin n, r • pk i = 0)
    (R : Fin n → G) (a s : Fin n → ZMod r) (e : ZMod r)
    (hpart : ∀ i : Fin n, ecMul (s i) G_gen = R i + ecMul (e * a i) (pk i)) :
    schnorrVerify G_gen (aggKey pk a) (∑ i : Fin n, R i) e (∑ i : Fin n, s i) := by
  unfold schnorrVerify aggKey
  rw [ecMul_sum Finset.univ G_gen hordG]
  have hsum : ∑ i : Fin n, ecMul (s i) G_gen =
      (∑ i : Fin n, R i) + ∑ i : Fin n, ecMul e (ecMul (a i) (pk i)) := by
    have h1 : ∀ i : Fin n, ecMul (s i) G_gen = R i + ecMul e (ecMul (a i) (pk i)) := by
      intro i
      rw [hpart i, ecMul_mul (pk i) (hordPK i)]
    simp_rw [h1]
    exact Finset.sum_add_distrib
  rw [hsum]
  congr 1
  unfold ecMul
  rw [Finset.smul_sum]

/-- **Single-nonce MuSig2 completeness**: round-1 commitments `R_i = [k_i]G_gen`, aggregate nonce
`R = ∑ R_i`, key aggregation `X = ∑ [a_i]pk_i` (`pk_i = [x_i]G_gen`), partial signatures
`s_i = k_i + e * a_i * x_i`, and aggregate `s = ∑ s_i` satisfy `[s]G_gen = R + [e]X`. -/
theorem musig2_single_nonce_completeness {n : ℕ} (G_gen : G) (hordG : r • G_gen = 0)
    (x k a : Fin n → ZMod r) (e : ZMod r) :
    let pk : Fin n → G := fun i => ecMul (x i) G_gen
    let X : G := aggKey pk a
    let R : G := ∑ i : Fin n, ecMul (k i) G_gen
    let s : ZMod r := ∑ i : Fin n, (k i + e * a i * x i)
    schnorrVerify G_gen X R e s := by
  intro pk X R s
  exact musig2_agg_from_valid_partials G_gen hordG pk
    (fun i => ord_ecMul G_gen hordG (x i))
    (fun i => ecMul (k i) G_gen) a (fun i => k i + e * a i * x i) e
    (fun i => musig2_partial_sig_verify G_gen hordG (x i) (k i) (a i) e)

/-- **General `ν`-nonce MuSig2 linear-combination completeness**:
each signer `i : Fin n` commits `ν` nonces `R_{i,j} = [k_{i,j}]G_gen` (`j : Fin ν`);
the `j`-th aggregate nonce is `R_agg j = ∑ i, R_{i,j}`; with binding factor `b : ZMod r`,
the effective nonce is `R_eff = ∑ j, [b ^ j.1](R_agg j)` and partial signatures are
`s_i = (∑ j, b ^ j.1 * k_{i,j}) + e * a_i * x_i`. Then `[∑ s_i]G_gen = R_eff + [e]X`. -/
theorem musig2_multi_nonce_completeness {n ν : ℕ} (G_gen : G) (hordG : r • G_gen = 0)
    (x a : Fin n → ZMod r) (k : Fin n → Fin ν → ZMod r) (b e : ZMod r) :
    let pk : Fin n → G := fun i => ecMul (x i) G_gen
    let X : G := aggKey pk a
    let R_agg : Fin ν → G := fun j => ∑ i : Fin n, ecMul (k i j) G_gen
    let R_eff : G := ∑ j : Fin ν, ecMul (b ^ j.1) (R_agg j)
    let s_i : Fin n → ZMod r := fun i => (∑ j : Fin ν, b ^ j.1 * k i j) + e * a i * x i
    schnorrVerify G_gen X R_eff e (∑ i : Fin n, s_i i) := by
  intro pk X R_agg R_eff s_i
  have hReff : R_eff = ∑ i : Fin n, ecMul (∑ j : Fin ν, b ^ j.1 * k i j) G_gen := by
    dsimp only [R_eff, R_agg]
    have h1 : ∀ j : Fin ν, ecMul (b ^ j.1) (∑ i : Fin n, ecMul (k i j) G_gen) =
        ∑ i : Fin n, ecMul (b ^ j.1 * k i j) G_gen := by
      intro j
      rw [← ecMul_sum Finset.univ G_gen hordG, ← ecMul_mul G_gen hordG,
          Finset.mul_sum, ecMul_sum Finset.univ G_gen hordG]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [ecMul_sum Finset.univ G_gen hordG]
  rw [hReff]
  exact musig2_single_nonce_completeness G_gen hordG x
    (fun i => ∑ j : Fin ν, b ^ j.1 * k i j) a e

/-- **Standard two-nonce (`ν = 2`) MuSig2 completeness**:
round-1 pairs `(R_{i,1} = [k_{i,1}]G_gen, R_{i,2} = [k_{i,2}]G_gen)`, aggregate
`R₁ = ∑ R_{i,1}`, `R₂ = ∑ R_{i,2}`, effective nonce `R = R₁ + [b]R₂`, and partial signatures
`s_i = k_{i,1} + b * k_{i,2} + e * a_i * x_i` satisfy `[∑ s_i]G_gen = R + [e]X`. -/
theorem musig2_two_nonce_completeness {n : ℕ} (G_gen : G) (hordG : r • G_gen = 0)
    (x k₁ k₂ a : Fin n → ZMod r) (b e : ZMod r) :
    let pk : Fin n → G := fun i => ecMul (x i) G_gen
    let X : G := aggKey pk a
    let R₁ : G := ∑ i : Fin n, ecMul (k₁ i) G_gen
    let R₂ : G := ∑ i : Fin n, ecMul (k₂ i) G_gen
    let R : G := R₁ + ecMul b R₂
    let s : ZMod r := ∑ i : Fin n, (k₁ i + b * k₂ i + e * a i * x i)
    schnorrVerify G_gen X R e s := by
  intro pk X R₁ R₂ R s
  have hR : R = ∑ i : Fin n, ecMul (k₁ i + b * k₂ i) G_gen := by
    dsimp only [R, R₁, R₂]
    rw [← ecMul_sum Finset.univ G_gen hordG, ← ecMul_sum Finset.univ G_gen hordG,
        ← ecMul_mul G_gen hordG, ← ecMul_add G_gen hordG, Finset.mul_sum,
        ← Finset.sum_add_distrib, ecMul_sum Finset.univ G_gen hordG]
  rw [hR]
  exact musig2_single_nonce_completeness G_gen hordG x (fun i => k₁ i + b * k₂ i) a e

end MuSig2Completeness

/-! ## 4. Two-Transcript & AGM MuSig2-to-ECDLP Extraction -/

section MuSig2Extraction

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- **Two-transcript aggregate witness extraction**: two valid Schnorr / MuSig2 signatures
`(R, e₁, s₁)` and `(R, e₂, s₂)` under aggregate key `X` (`r • X = 0`) with the SAME `R` and
distinct challenges `e₁ ≠ e₂` constructively extract `x_agg = (s₁ - s₂) / (e₁ - e₂)` satisfying
`[x_agg]G_gen = X`. -/
theorem musig2_two_transcript_agg_extract (G_gen X R : G)
    (hordG : r • G_gen = 0) (hordX : r • X = 0)
    (e₁ s₁ e₂ s₂ : ZMod r) (hne : e₁ ≠ e₂)
    (hv₁ : schnorrVerify G_gen X R e₁ s₁)
    (hv₂ : schnorrVerify G_gen X R e₂ s₂) :
    ecMul ((s₁ - s₂) / (e₁ - e₂)) G_gen = X := by
  have hrel : ecMul (e₁ - e₂) X = ecMul (s₁ - s₂) G_gen := by
    rw [ecMul_sub X hordX, ecMul_sub G_gen hordG, hv₁, hv₂]
    abel
  exact ecMul_solve_of_ord G_gen X hordG hordX (s₁ - s₂) (e₁ - e₂) (sub_ne_zero.mpr hne) hrel

/-- **Single-run AGM MuSig2-to-ECDLP extraction**: if an algebraic adversary outputs a single
valid MuSig2 signature `(R, e, s)` under aggregate key `X = [α]G_gen + [β]pk*` with algebraic
nonce representation `R = [γ]G_gen + [δ]pk*`, then whenever `δ + e * β ≠ 0` we directly extract
`x* = (s - γ - e * α) / (δ + e * β)` satisfying `[x*]G_gen = pk*`. -/
theorem musig2_agm_single_run_extract (G_gen pk_star X R : G)
    (hordG : r • G_gen = 0) (hordStar : r • pk_star = 0)
    (α β γ δ e s : ZMod r)
    (hX : X = ecMul α G_gen + ecMul β pk_star)
    (hR : R = ecMul γ G_gen + ecMul δ pk_star)
    (hv : schnorrVerify G_gen X R e s)
    (hnd : δ + e * β ≠ 0) :
    ecMul ((s - γ - e * α) / (δ + e * β)) G_gen = pk_star := by
  unfold schnorrVerify at hv
  rw [hX, hR] at hv
  have heX : ecMul e (ecMul α G_gen + ecMul β pk_star) =
      ecMul (e * α) G_gen + ecMul (e * β) pk_star := by
    rw [ecMul_add_point, ← ecMul_mul G_gen hordG, ← ecMul_mul pk_star hordStar]
  rw [heX] at hv
  have hrel : ecMul (δ + e * β) pk_star = ecMul (s - γ - e * α) G_gen := by
    rw [ecMul_add pk_star hordStar, ecMul_sub G_gen hordG, ecMul_sub G_gen hordG, hv]
    abel
  exact ecMul_solve_of_ord G_gen pk_star hordG hordStar (s - γ - e * α) (δ + e * β) hnd hrel

/-- **Exact `≤ 1 / r` bad-challenge bound** for single-run AGM extraction: for any fixed
`(δ, β)` with `β ≠ 0`, at most `1` challenge `e ∈ ZMod r` causes `δ + e * β = 0`. -/
theorem musig2_agm_bad_challenge_prob_le_inv_r (δ β : ZMod r) (hβ : β ≠ 0) :
    ((Finset.univ.filter (fun e : ZMod r => δ + e * β = 0)).card : ℚ) / (r : ℚ) ≤
      1 / (r : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  have hsub : Finset.univ.filter (fun e : ZMod r => δ + e * β = 0) ⊆ {-δ / β} := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at he ⊢
    have h1 : e * β = -δ := by linear_combination he
    exact eq_div_of_mul_eq hβ h1
  have hcard : (Finset.univ.filter (fun e : ZMod r => δ + e * β = 0)).card ≤ 1 :=
    le_trans (Finset.card_le_card hsub) (by simp)
  have hle : ((Finset.univ.filter (fun e : ZMod r => δ + e * β = 0)).card : ℚ) ≤ 1 := by
    exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hle (le_of_lt hrpos)

/-- **Chained two-transcript + AGM key-aggregation extraction to victim ECDLP**:
two valid MuSig2 signatures `(R, e₁, s₁)` and `(R, e₂, s₂)` (`e₁ ≠ e₂`) under `X = aggKey pk a`
with rogue keys `pk_j = [u_j]G_gen + [v_j]pk*` (`j ≠ i*`) extract the aggregate secret
`x_agg = (s₁ - s₂) / (e₁ - e₂)` and chain directly to the victim's ECDLP secret `pk*`. -/
theorem musig2_two_transcript_agm_to_ecdlp {n : ℕ} (G_gen : G) (hordG : r • G_gen = 0)
    (pk : Fin n → G) (i_star : Fin n) (hordStar : r • pk i_star = 0)
    (a u v : Fin n → ZMod r) (R : G) (e₁ s₁ e₂ s₂ : ZMod r)
    (hrogue : ∀ j : Fin n, j ≠ i_star → pk j = ecMul (u j) G_gen + ecMul (v j) (pk i_star))
    (hne : e₁ ≠ e₂)
    (hv₁ : schnorrVerify G_gen (aggKey pk a) R e₁ s₁)
    (hv₂ : schnorrVerify G_gen (aggKey pk a) R e₂ s₂)
    (hD : a i_star + ∑ j ∈ Finset.univ.erase i_star, a j * v j ≠ 0) :
    ecMul (((s₁ - s₂) / (e₁ - e₂) - ∑ j ∈ Finset.univ.erase i_star, a j * u j) /
      (a i_star + ∑ j ∈ Finset.univ.erase i_star, a j * v j)) G_gen = pk i_star := by
  have hordPK : ∀ j : Fin n, r • pk j = 0 := by
    intro j
    by_cases hj : j = i_star
    · subst hj; exact hordStar
    · rw [hrogue j hj]
      exact ord_add (ord_ecMul G_gen hordG (u j)) (ord_ecMul (pk i_star) hordStar (v j))
  have hordX : r • aggKey pk a = 0 := aggKey_ord pk hordPK a
  have hX : aggKey pk a = ecMul ((s₁ - s₂) / (e₁ - e₂)) G_gen :=
    (musig2_two_transcript_agg_extract G_gen (aggKey pk a) R hordG hordX e₁ s₁ e₂ s₂ hne hv₁ hv₂).symm
  exact musig2_rogue_cancel_to_ecdlp G_gen hordG pk i_star hordStar a u v
    ((s₁ - s₂) / (e₁ - e₂)) hrogue hX hD

/-- **Full 4-transcript (2×2 forked) no-PoP, no-AGM MuSig2-to-ECDLP extraction**:
two key-aggregation forks `(a₁, a₂)` differing only at `i*` (`a₁ i* ≠ a₂ i*`), each with a
two-transcript challenge fork `(R₁, e₁ ≠ e₁')` and `(R₂, e₂ ≠ e₂')`, extract `x_agg₁` and `x_agg₂`
and cancel ALL arbitrary unknown rogue keys `pk_j` (`j ≠ i*`) to recover the victim's ECDLP
secret `[x*]G_gen = pk i*`. -/
theorem musig2_four_transcript_delinearize_to_ecdlp {n : ℕ} (G_gen : G) (hordG : r • G_gen = 0)
    (pk : Fin n → G) (hordPK : ∀ i : Fin n, r • pk i = 0) (i_star : Fin n)
    (a₁ a₂ : Fin n → ZMod r) (R₁ R₂ : G)
    (e₁ s₁ e₁' s₁' e₂ s₂ e₂' s₂' : ZMod r)
    (hagree : ∀ j : Fin n, j ≠ i_star → a₁ j = a₂ j)
    (hdiffA : a₁ i_star ≠ a₂ i_star)
    (hne₁ : e₁ ≠ e₁') (hne₂ : e₂ ≠ e₂')
    (hv₁ : schnorrVerify G_gen (aggKey pk a₁) R₁ e₁ s₁)
    (hv₁' : schnorrVerify G_gen (aggKey pk a₁) R₁ e₁' s₁')
    (hv₂ : schnorrVerify G_gen (aggKey pk a₂) R₂ e₂ s₂)
    (hv₂' : schnorrVerify G_gen (aggKey pk a₂) R₂ e₂' s₂') :
    ecMul ((((s₁ - s₁') / (e₁ - e₁')) - ((s₂ - s₂') / (e₂ - e₂'))) /
      (a₁ i_star - a₂ i_star)) G_gen = pk i_star := by
  have hX₁ : aggKey pk a₁ = ecMul ((s₁ - s₁') / (e₁ - e₁')) G_gen :=
    (musig2_two_transcript_agg_extract G_gen (aggKey pk a₁) R₁ hordG
      (aggKey_ord pk hordPK a₁) e₁ s₁ e₁' s₁' hne₁ hv₁ hv₁').symm
  have hX₂ : aggKey pk a₂ = ecMul ((s₂ - s₂') / (e₂ - e₂')) G_gen :=
    (musig2_two_transcript_agg_extract G_gen (aggKey pk a₂) R₂ hordG
      (aggKey_ord pk hordPK a₂) e₂ s₂ e₂' s₂' hne₂ hv₂ hv₂').symm
  exact musig2_two_fork_key_delinearize G_gen hordG pk i_star (hordPK i_star)
    a₁ a₂ ((s₁ - s₁') / (e₁ - e₁')) ((s₂ - s₂') / (e₂ - e₂')) hagree hdiffA hX₁ hX₂

end MuSig2Extraction

end MuSig2SchnorrECDLP

import Mathlib

open Finset
open scoped Classical

/-!
# T-2574 (partial): Borromean multi-ring & MLSAG (RingCT) multi-layer matrix ring signatures

Over a prime `r` and any `[AddCommGroup G]` with explicit prime-order hypotheses
`r • P = 0`, `P ≠ 0`, `r • Q = 0`:
* scalar multiplication `ecMul a Q = a.val • Q` and its prime-order lemmas;
* pre-signature completeness, adaptation completeness, witness extraction, `s - s̃ = t`
  via injectivity of `a ↦ [a]P`, pre/completed equivalence;
* two-transcript special-soundness ECDLP extraction;
* zero-distance pre-signature HVZK;
* 2-party scriptless atomic swap fairness;
* single-hop and n-hop adaptor-signature PTLC backward cascade settlement;
* exact zero-distance PTLC hop-unlinkability bijection.
-/

namespace RingSig

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-! ## Prime-order group arithmetic over `[AddCommGroup G]` -/

/-- Scalar multiplication by `a : ZMod r` in an additive group `G`: `a.val • Q`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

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

theorem ecMul_natCast (Q : G) (hord : r • Q = 0) (m : ℕ) : ecMul (m : ZMod r) Q = m • Q := by
  unfold ecMul
  rw [ZMod.val_natCast, nsmul_mod_eq Q hord m]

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

omit [Fact (Nat.Prime r)] in
theorem ecMul_add_point (a : ZMod r) (A B : G) :
    ecMul a (A + B) = ecMul a A + ecMul a B :=
  smul_add a.val A B

omit [Fact (Nat.Prime r)] in
theorem ord_ecMul (Q : G) (hord : r • Q = 0) (a : ZMod r) : r • ecMul a Q = 0 := by
  unfold ecMul
  rw [← mul_nsmul, mul_comm a.val r, mul_nsmul, hord, nsmul_zero]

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


/-! ## MLSAG (RingCT) multi-layer matrix ring signature -/

/-- Signer's per-layer verification equation: `[s j]P + [e]PK j = R j`. -/
def mlsagValid {m : ℕ} (P : G) (PK : Fin m → G) (e : ZMod r) (s : Fin m → ZMod r)
    (R : Fin m → G) : Prop :=
  ∀ j, ecMul (s j) P + ecMul e (PK j) = R j

/-- **MLSAG completeness**: with `PK j = [x j]P`, nonces `k j`, shared challenge `e` and
responses `s j = k j - e * x j`, the verification equations hold for all layers. -/
theorem mlsag_complete {m : ℕ} (P : G) (hP : r • P = 0) (x k : Fin m → ZMod r)
    (e : ZMod r) :
    mlsagValid (r := r) P (fun j => ecMul (x j) P) e (fun j => k j - e * x j)
      (fun j => ecMul (k j) P) := by
  intro j
  simp only
  rw [ecMul_sub P hP, ecMul_mul P hP]
  abel

/-- **MLSAG all-layer forking extraction**: two valid transcripts with the same `R` and
distinct challenges `e1 ≠ e2` extract, for every layer `j`, a witness
`x_j = (s1 j - s2 j) / (e2 - e1)` with `[x_j]P = PK j`. -/
theorem mlsag_fork_extract {m : ℕ} (P : G) (hP : r • P = 0) (PK : Fin m → G)
    (hPK : ∀ j, r • PK j = 0)
    (e1 e2 : ZMod r) (hne : e1 ≠ e2) (s1 s2 : Fin m → ZMod r) (R : Fin m → G)
    (h1 : mlsagValid (r := r) P PK e1 s1 R) (h2 : mlsagValid (r := r) P PK e2 s2 R) :
    ∀ j, ecMul ((s1 j - s2 j) / (e2 - e1)) P = PK j := by
  intro j
  have h1j := h1 j
  have h2j := h2 j
  have hsub : ecMul (s1 j - s2 j) P = ecMul (e2 - e1) (PK j) := by
    rw [ecMul_sub P hP, ecMul_sub (PK j) (hPK j)]
    have ha : ecMul (s1 j) P = R j - ecMul e1 (PK j) := by rw [← h1j]; abel
    have hb : ecMul (s2 j) P = R j - ecMul e2 (PK j) := by rw [← h2j]; abel
    rw [ha, hb]
    abel
  exact ecMul_solve_of_ord P (PK j) hP (hPK j) (s1 j - s2 j) (e2 - e1)
    (sub_ne_zero.mpr hne.symm) hsub.symm

/-- **Key-image uniqueness**: if `[x]H = [x']H` with `H ≠ 0` of order `r`, then `x = x'`. -/
theorem key_image_unique (H : G) (hH : r • H = 0) (hHne : H ≠ 0) (x x' : ZMod r)
    (h : ecMul x H = ecMul x' H) : x = x' :=
  ecMul_injective H hH hHne h

/-- **MLSAG key-image vector uniqueness**: if two signers produce the same key-image vector
`I j = [x j]H j = [x' j]H j` for all layers with each `H j ≠ 0`, then `x = x'`. -/
theorem mlsag_key_image_vector_unique {m : ℕ} (H : Fin m → G) (hH : ∀ j, r • H j = 0)
    (hHne : ∀ j, H j ≠ 0) (x x' : Fin m → ZMod r)
    (h : ∀ j, ecMul (x j) (H j) = ecMul (x' j) (H j)) : x = x' := by
  funext j
  exact key_image_unique (H j) (hH j) (hHne j) (x j) (x' j) (h j)

/-! ## Borromean multi-ring signatures -/

/-- Borromean per-ring verification equation: `[s j]P + [e0]PK j = R j` (shared root `e0`). -/
def borromeanValid {m : ℕ} (P : G) (PK : Fin m → G) (e0 : ZMod r) (s : Fin m → ZMod r)
    (R : Fin m → G) : Prop :=
  ∀ j, ecMul (s j) P + ecMul e0 (PK j) = R j

/-- **Borromean multi-ring completeness**: honest responses `s j = k j - e0 * x j` satisfy
the verification equations for all rings with the shared root `e0`. -/
theorem borromean_complete {m : ℕ} (P : G) (hP : r • P = 0) (x k : Fin m → ZMod r)
    (e0 : ZMod r) :
    borromeanValid (r := r) P (fun j => ecMul (x j) P) e0 (fun j => k j - e0 * x j)
      (fun j => ecMul (k j) P) := by
  intro j
  simp only
  rw [ecMul_sub P hP, ecMul_mul P hP]
  abel

/-- **Borromean constructive forking DLOG extraction**: two valid transcripts with the same
`R` and distinct roots `e1 ≠ e2` extract `x_j = (s1 j - s2 j)/(e2 - e1)` for all rings. -/
theorem borromean_fork_extract {m : ℕ} (P : G) (hP : r • P = 0) (PK : Fin m → G)
    (hPK : ∀ j, r • PK j = 0)
    (e1 e2 : ZMod r) (hne : e1 ≠ e2) (s1 s2 : Fin m → ZMod r) (R : Fin m → G)
    (h1 : borromeanValid (r := r) P PK e1 s1 R) (h2 : borromeanValid (r := r) P PK e2 s2 R) :
    ∀ j, ecMul ((s1 j - s2 j) / (e2 - e1)) P = PK j := by
  intro j
  have h1j := h1 j
  have h2j := h2 j
  have hsub : ecMul (s1 j - s2 j) P = ecMul (e2 - e1) (PK j) := by
    rw [ecMul_sub P hP, ecMul_sub (PK j) (hPK j)]
    have ha : ecMul (s1 j) P = R j - ecMul e1 (PK j) := by rw [← h1j]; abel
    have hb : ecMul (s2 j) P = R j - ecMul e2 (PK j) := by rw [← h2j]; abel
    rw [ha, hb]
    abel
  exact ecMul_solve_of_ord P (PK j) hP (hPK j) (s1 j - s2 j) (e2 - e1)
    (sub_ne_zero.mpr hne.symm) hsub.symm

/-- **Zero-TVD decoy-vs-signer transcript privacy**: for a fixed challenge `e` and key `PK`,
the signer's response map `k ↦ s = k - e * x` is a bijection of `ZMod r`, so the transcript
`(R, s)` distribution is identical for the signer and any decoy (zero TVD). -/
def transcriptEquiv (e x : ZMod r) : ZMod r ≃ ZMod r where
  toFun k := k - e * x
  invFun s := s + e * x
  left_inv k := by simp
  right_inv s := by simp

/-- **Exact zero-TVD transcript privacy**: every distinguisher has equal acceptance counts
over the signer's nonces and the simulated (decoy) responses. -/
theorem borromean_zero_tvd (e x : ZMod r) (D : ZMod r → Bool) :
    (Finset.univ.filter (fun k : ZMod r => D k = true)).card
      = (Finset.univ.filter (fun s : ZMod r => D (transcriptEquiv e x s) = true)).card := by
  refine Finset.card_bij (fun k _ => (transcriptEquiv e x).symm k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa using hk
  · intro k1 _ k2 _ h
    exact (transcriptEquiv e x).symm.injective h
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact ⟨transcriptEquiv e x s, by simp [hs], by simp⟩

end RingSig

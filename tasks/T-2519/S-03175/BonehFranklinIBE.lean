import Mathlib

/-!
# Boneh-Franklin Identity-Based Encryption (BasicIdent), BDH Reduction,
# Pairing-Verified (t, n) Threshold PKG, & Gentry-Silverberg Arbitrary-Depth HIBE

Standalone Lean 4 + Mathlib formalization over any Type-III prime-order bilinear pairing group
`e : G1 → G2 → GT` (`r • P1 = 0`, `r • P2 = 0`, `r • PT = 0`, `PT ≠ 0`, `e P1 P2 = PT`, prime `r`):

1. **Type-III Prime-Order Bilinear Group Core**: `ZMod r` scalar multiplication `ecMul`,
   algebraic laws, injectivity, and bilinear pairing laws (`e_ecMul_left`, `e_ecMul_right`,
   `e_ecMul_generators`, `e_sum_left`, `e_sum_right`).
2. **Boneh-Franklin `BasicIdent` IBE & Bilinear Diffie-Hellman (BDH) Reduction**:
   - Pairing decryption identity `e([k]P1, [s]Q_ID) = [k]e([s]P1, Q_ID)`
     (`bf_ibe_pairing_completeness`) and full decryption completeness (`bf_ibe_decryption_completeness`),
   - Constructive BDH reduction (`bf_ibe_bdh_reduction`): any pairing-token oracle computing
     `e(U, [s]Q_ID)` from `(P_pub, Q_ID, U)` computes the exact BDH target `[a * b * c]PT` for
     every `(a, b, c) ∈ (ZMod r)^3`,
   - Exact zero-TVD ROM IND-ID-CPA message hiding (`bf_ibe_rom_zero_tvd_hiding`).
3. **Pairing-Verified `(t, n)` Threshold PKG Key Extraction**:
   - Shamir / Lagrange reconstruction at `0` (`lagrange_eval_zero_sum`),
   - Honest partial identity-key pairing verification (`bf_threshold_pkg_share_verify`),
   - Exact non-degeneracy share soundness (`bf_threshold_pkg_share_soundness`): any partial key
     `d_i = [δ_i]P2` passing `e(P1, d_i) = e([s_i]P1, [q]P2)` (`q ≠ 0`) is forced to equal
     `[s_i]([q]P2)` with ZERO extra NIZK required,
   - Threshold PKG Lagrange reconstruction & end-to-end decryption (`bf_threshold_pkg_reconstruction`).
4. **Gentry-Silverberg (ASIACRYPT 2002) Arbitrary-Depth `L`-Level HIBE**:
   - Arbitrary hierarchy depth `L : ℕ` with identity vector `Q : Fin (L + 1) → G2`,
   - Exact cancellation of all `L` delegation cross-terms recovering `[k]e([s₀]P1, Q 0)`
     (`gs_hibe_decryption_completeness`),
   - Master-key-free delegation invariant extending depth `L` to `L + 1` (`gs_hibe_delegation_step`).

Strictly standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace BonehFranklinIBE

open Finset Polynomial

-- ============================================================================
-- Section 1: Type-III Prime-Order Bilinear Pairing Group Core
-- ============================================================================

section BilinearGroupCore

variable {r : ℕ} [Fact r.Prime]
variable {G G1 G2 GT : Type*} [AddCommGroup G] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Scalar multiplication `[a]Q := a.val • Q` by `a : ZMod r`. -/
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

theorem ecMul_sum {ι : Type*} (s : Finset ι) (Q : G) (hord : r • Q = 0) (f : ι → ZMod r) :
    ecMul (∑ i ∈ s, f i) Q = ∑ i ∈ s, ecMul (f i) Q := by
  induction s using Finset.cons_induction with
  | empty => simp [ecMul_zero]
  | cons a s _ha ih => rw [Finset.sum_cons, Finset.sum_cons, ecMul_add Q hord, ih]

theorem ecMul_eq_zero_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (a : ZMod r) :
    ecMul a P = 0 ↔ a = 0 := by
  constructor
  · intro ha
    by_contra hne
    have h1 : ecMul (1 : ZMod r) P = 0 := by
      rw [← inv_mul_cancel₀ hne, ecMul_mul P hord a⁻¹ a, ha]
      simp [ecMul]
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

/-- Type-III prime-order non-degenerate bilinear pairing group `e : G1 → G2 → GT`. -/
structure BilinearGroup (G1 G2 GT : Type*) [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (r : ℕ) where
  P1 : G1
  P2 : G2
  PT : GT
  e : G1 → G2 → GT
  ordP1 : r • P1 = 0
  ordP2 : r • P2 = 0
  ordPT : r • PT = 0
  hPT : PT ≠ 0
  e_P1_P2 : e P1 P2 = PT
  e_add_left : ∀ X Y Z, e (X + Y) Z = e X Z + e Y Z
  e_add_right : ∀ X Y Z, e X (Y + Z) = e X Y + e X Z

omit [Fact r.Prime] in
theorem BilinearGroup.e_zero_left (bg : BilinearGroup G1 G2 GT r) (Y : G2) :
    bg.e 0 Y = 0 := by
  have h := bg.e_add_left 0 0 Y
  rw [zero_add] at h
  exact add_right_cancel (by rw [zero_add]; exact h.symm)

omit [Fact r.Prime] in
theorem BilinearGroup.e_zero_right (bg : BilinearGroup G1 G2 GT r) (X : G1) :
    bg.e X 0 = 0 := by
  have h := bg.e_add_right X 0 0
  rw [zero_add] at h
  exact add_right_cancel (by rw [zero_add]; exact h.symm)

omit [Fact r.Prime] in
theorem BilinearGroup.e_nsmul_left (bg : BilinearGroup G1 G2 GT r) (n : ℕ) (X : G1) (Y : G2) :
    bg.e (n • X) Y = n • bg.e X Y := by
  induction n with
  | zero => simp [bg.e_zero_left]
  | succ k ih => rw [succ_nsmul, bg.e_add_left, ih, succ_nsmul]

omit [Fact r.Prime] in
theorem BilinearGroup.e_nsmul_right (bg : BilinearGroup G1 G2 GT r) (n : ℕ) (X : G1) (Y : G2) :
    bg.e X (n • Y) = n • bg.e X Y := by
  induction n with
  | zero => simp [bg.e_zero_right]
  | succ k ih => rw [succ_nsmul, bg.e_add_right, ih, succ_nsmul]

omit [Fact r.Prime] in
theorem BilinearGroup.e_ecMul_left (bg : BilinearGroup G1 G2 GT r) (a : ZMod r) (X : G1) (Y : G2) :
    bg.e (ecMul a X) Y = ecMul a (bg.e X Y) :=
  bg.e_nsmul_left a.val X Y

omit [Fact r.Prime] in
theorem BilinearGroup.e_ecMul_right (bg : BilinearGroup G1 G2 GT r) (a : ZMod r) (X : G1) (Y : G2) :
    bg.e X (ecMul a Y) = ecMul a (bg.e X Y) :=
  bg.e_nsmul_right a.val X Y

theorem BilinearGroup.e_ecMul_generators (bg : BilinearGroup G1 G2 GT r) (a b : ZMod r) :
    bg.e (ecMul a bg.P1) (ecMul b bg.P2) = ecMul (a * b) bg.PT := by
  rw [bg.e_ecMul_left, bg.e_ecMul_right, bg.e_P1_P2, ← ecMul_mul bg.PT bg.ordPT]

omit [Fact r.Prime] in
theorem BilinearGroup.e_sum_right {ι : Type*} (bg : BilinearGroup G1 G2 GT r)
    (T : Finset ι) (X : G1) (f : ι → G2) :
    bg.e X (∑ i ∈ T, f i) = ∑ i ∈ T, bg.e X (f i) := by
  induction T using Finset.cons_induction with
  | empty => simp [bg.e_zero_right]
  | cons a T _ha ih => rw [Finset.sum_cons, bg.e_add_right, ih, Finset.sum_cons]

end BilinearGroupCore

-- ============================================================================
-- Section 2: Boneh-Franklin BasicIdent IBE, BDH Reduction & Zero-TVD ROM Hiding
-- ============================================================================

section BasicIdentAndBDH

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Boneh-Franklin `BasicIdent` ciphertext `(U, V) ∈ G1 × ZMod r`. -/
structure BFCiphertext (G1 : Type*) (r : ℕ) where
  U : G1
  V : ZMod r
  deriving DecidableEq

/-- Boneh-Franklin `BasicIdent` encryption using master public key `P_pub`, identity point `Q_ID`,
    mask hash `H2 : GT → ZMod r`, message `m : ZMod r`, and ephemeral nonce `k : ZMod r`. -/
def bfEncrypt (bg : BilinearGroup G1 G2 GT r) (H2 : GT → ZMod r)
    (P_pub : G1) (Q_ID : G2) (m k : ZMod r) : BFCiphertext G1 r :=
  ⟨ecMul k bg.P1, m + H2 (ecMul k (bg.e P_pub Q_ID))⟩

/-- Boneh-Franklin `BasicIdent` decryption using extracted identity secret key `d_ID ∈ G2`. -/
def bfDecrypt (bg : BilinearGroup G1 G2 GT r) (H2 : GT → ZMod r)
    (d_ID : G2) (ct : BFCiphertext G1 r) : ZMod r :=
  ct.V - H2 (bg.e ct.U d_ID)

omit [Fact r.Prime] in
/-- **Boneh-Franklin Core Pairing Identity**:
    For ANY master secret `s`, ephemeral nonce `k`, and identity point `Q_ID ∈ G2`,
    `e([k]P1, [s]Q_ID) = [k]e([s]P1, Q_ID)` identically! -/
theorem bf_ibe_pairing_completeness (bg : BilinearGroup G1 G2 GT r)
    (Q_ID : G2) (s k : ZMod r) :
    bg.e (ecMul k bg.P1) (ecMul s Q_ID) = ecMul k (bg.e (ecMul s bg.P1) Q_ID) := by
  rw [bg.e_ecMul_left, bg.e_ecMul_right, bg.e_ecMul_left]

/-- **Boneh-Franklin `BasicIdent` Decryption Completeness**:
    Decrypting `bfEncrypt` with `d_ID = [s]Q_ID` recovers exact plaintext `m` for ALL `s, k, m`! -/
theorem bf_ibe_decryption_completeness (bg : BilinearGroup G1 G2 GT r) (H2 : GT → ZMod r)
    (Q_ID : G2) (s m k : ZMod r) :
    bfDecrypt bg H2 (ecMul s Q_ID) (bfEncrypt bg H2 (ecMul s bg.P1) Q_ID m k) = m := by
  unfold bfDecrypt bfEncrypt
  dsimp only
  rw [bf_ibe_pairing_completeness bg Q_ID s k, add_sub_cancel_right]

/-- **Exact Bilinear Diffie-Hellman (BDH) Reduction**:
    Suppose `TokenOracle : G1 → G2 → G1 → GT` is ANY procedure computing the Boneh-Franklin
    decryption pairing token `e(U, [s]Q_ID)` from `(P_pub = [s]P1, Q_ID, U)`.
    Then on ANY BDH tuple `(A, B, C) = ([a]P1, [b]P1, [c]P2)`, `TokenOracle A C B` returns the
    EXACT BDH solution `[a * b * c]PT`! -/
theorem bf_ibe_bdh_reduction (bg : BilinearGroup G1 G2 GT r)
    (TokenOracle : G1 → G2 → G1 → GT)
    (hspec : ∀ (s : ZMod r) (Q_ID : G2) (U : G1),
      TokenOracle (ecMul s bg.P1) Q_ID U = bg.e U (ecMul s Q_ID))
    (a b c : ZMod r) :
    TokenOracle (ecMul a bg.P1) (ecMul c bg.P2) (ecMul b bg.P1) =
    ecMul (a * b * c) bg.PT := by
  rw [hspec a (ecMul c bg.P2) (ecMul b bg.P1)]
  rw [← ecMul_mul bg.P2 bg.ordP2, bg.e_ecMul_generators]
  congr 1; ring

/-- **Exact Zero-TVD ROM IND-ID-CPA Message Hiding**:
    When `H2(g_ID^k)` is modeled as an independent uniform mask `u ∈ ZMod r`, the ciphertext body
    `m + u` has exact statistical distance `0` in `ℚ` for ANY two messages `m₀, m₁ : ZMod r`
    and ANY distinguisher `D : ZMod r → Bool`! -/
theorem bf_ibe_rom_zero_tvd_hiding (m₀ m₁ : ZMod r) (D : ZMod r → Bool) :
    |(((Finset.univ.filter (fun u : ZMod r => D (m₀ + u) = true)).card : ℚ) / (r : ℚ)) -
     (((Finset.univ.filter (fun u : ZMod r => D (m₁ + u) = true)).card : ℚ) / (r : ℚ))| = 0 := by
  have hcard :
      (Finset.univ.filter (fun u : ZMod r => D (m₀ + u) = true)).card =
      (Finset.univ.filter (fun u : ZMod r => D (m₁ + u) = true)).card := by
    refine Finset.card_bij (fun u _ => u + (m₀ - m₁)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have harg : m₁ + (u + (m₀ - m₁)) = m₀ + u := by ring
      rw [harg]; exact hu
    · intro a _ b _ heq; exact add_right_cancel heq
    · intro u' hu'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu'
      refine ⟨u' - (m₀ - m₁), ?_, by ring⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have harg : m₀ + (u' - (m₀ - m₁)) = m₁ + u' := by ring
      rw [harg]; exact hu'
  rw [hcard, sub_self, abs_zero]

end BasicIdentAndBDH

-- ============================================================================
-- Section 3: Pairing-Verified (t, n) Threshold PKG Key Extraction
-- ============================================================================

section ThresholdPKG

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Lagrange basis polynomial `L_{S,i}(X) = ∏_{j ∈ S.erase i} (X - C j) * C (i - j)⁻¹`. -/
noncomputable def lagrangeBasis (S : Finset (ZMod r)) (i : ZMod r) : Polynomial (ZMod r) :=
  ∏ j ∈ S.erase i, (X - C j) * C ((i - j)⁻¹)

/-- Public Lagrange coefficient at `0`: `λ_i = ∏_{j ∈ S \ {i}} (-j) * (i - j)⁻¹`. -/
def lagrangeCoeff (S : Finset (ZMod r)) (i : ZMod r) : ZMod r :=
  ∏ j ∈ S.erase i, (-j) * (i - j)⁻¹

private theorem eval_sum_aux {ι : Type*} (T : Finset ι)
    (g : ι → Polynomial (ZMod r)) (x : ZMod r) :
    (∑ i ∈ T, g i).eval x = ∑ i ∈ T, (g i).eval x := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a T _ha ih => rw [Finset.sum_cons, eval_add, ih, Finset.sum_cons]

private theorem eval_prod_aux {ι : Type*} (T : Finset ι)
    (g : ι → Polynomial (ZMod r)) (x : ZMod r) :
    (∏ i ∈ T, g i).eval x = ∏ i ∈ T, (g i).eval x := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a T _ha ih => rw [Finset.prod_cons, eval_mul, ih, Finset.prod_cons]

private theorem natDegree_sum_le_aux {ι : Type*} (T : Finset ι)
    (g : ι → Polynomial (ZMod r)) (d : ℕ) (h : ∀ i ∈ T, (g i).natDegree ≤ d) :
    (∑ i ∈ T, g i).natDegree ≤ d := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a T _ha ih =>
    rw [Finset.sum_cons]
    exact le_trans (natDegree_add_le _ _)
      (max_le (h a (Finset.mem_cons_self a T))
        (ih (fun i hi => h i (Finset.mem_cons_of_mem hi))))

private theorem natDegree_prod_le_aux {ι : Type*} (T : Finset ι)
    (g : ι → Polynomial (ZMod r)) (h : ∀ i ∈ T, (g i).natDegree ≤ 1) :
    (∏ i ∈ T, g i).natDegree ≤ T.card := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a T _ha ih =>
    rw [Finset.prod_cons, Finset.card_cons]
    have h1 := h a (Finset.mem_cons_self a T)
    have h2 := ih (fun i hi => h i (Finset.mem_cons_of_mem hi))
    have hmul : (g a * ∏ i ∈ T, g i).natDegree ≤ (g a).natDegree + (∏ i ∈ T, g i).natDegree :=
      natDegree_mul_le
    omega

/-- **Shamir / Lagrange Master-Key Reconstruction at `0`**. -/
theorem lagrange_eval_zero_sum (S : Finset (ZMod r)) (f : Polynomial (ZMod r))
    (hdeg : f.natDegree < S.card) :
    ∑ i ∈ S, f.eval i * lagrangeCoeff S i = f.eval 0 := by
  let Q : Polynomial (ZMod r) := ∑ i ∈ S, C (f.eval i) * lagrangeBasis S i
  let P : Polynomial (ZMod r) := Q - f
  have hbasis_deg : ∀ i ∈ S, (C (f.eval i) * lagrangeBasis S i).natDegree ≤ S.card - 1 := by
    intro i hi
    have hfac : ∀ j ∈ S.erase i, ((X - C j) * C ((i - j)⁻¹)).natDegree ≤ 1 := by
      intro j _
      calc ((X - C j) * C ((i - j)⁻¹)).natDegree
          ≤ (X - C j).natDegree + (C ((i - j)⁻¹)).natDegree := natDegree_mul_le
        _ = 1 + 0 := by rw [natDegree_X_sub_C, natDegree_C]
        _ = 1 := rfl
    have hL : (lagrangeBasis S i).natDegree ≤ (S.erase i).card :=
      natDegree_prod_le_aux (S.erase i) _ hfac
    rw [Finset.card_erase_of_mem hi] at hL
    calc (C (f.eval i) * lagrangeBasis S i).natDegree
        ≤ (C (f.eval i)).natDegree + (lagrangeBasis S i).natDegree := natDegree_mul_le
      _ ≤ 0 + (S.card - 1) := by rw [natDegree_C]; exact Nat.add_le_add_left hL 0
      _ = S.card - 1 := Nat.zero_add _
  have hQdeg : Q.natDegree ≤ S.card - 1 := natDegree_sum_le_aux S _ (S.card - 1) hbasis_deg
  have hPdeg : P.natDegree ≤ S.card - 1 :=
    le_trans (natDegree_sub_le Q f) (max_le hQdeg (by omega))
  have hPeval : ∀ k ∈ S, P.eval k = 0 := by
    intro k hk
    dsimp only [P, Q]
    rw [eval_sub, eval_sum_aux]
    have hsum : (∑ i ∈ S, (C (f.eval i) * lagrangeBasis S i).eval k) = f.eval k := by
      rw [Finset.sum_eq_single k]
      · simp only [eval_mul, eval_C, lagrangeBasis, eval_prod_aux, eval_sub, eval_X]
        have h1 : (∏ j ∈ S.erase k, (k - j) * (k - j)⁻¹) = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          exact mul_inv_cancel₀ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hj).symm)
        rw [h1, mul_one]
      · intro i _hi hne
        simp only [eval_mul, eval_C, lagrangeBasis, eval_prod_aux, eval_sub, eval_X]
        have hmem : k ∈ S.erase i := Finset.mem_erase.mpr ⟨hne.symm, hk⟩
        rw [Finset.prod_eq_zero hmem (by simp), mul_zero]
      · intro hnot; exact absurd hk hnot
    rw [hsum, sub_self]
  have hPzero : P = 0 := by
    by_contra hne
    have hsub : S ⊆ P.roots.toFinset := by
      intro k hk
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
      exact hPeval k hk
    have hcard : S.card ≤ P.natDegree :=
      le_trans (Finset.card_le_card hsub)
        (le_trans (Multiset.toFinset_card_le P.roots) (Polynomial.card_roots' P))
    omega
  have hev := congrArg (fun p : Polynomial (ZMod r) => p.eval 0) (sub_eq_zero.mp hPzero)
  dsimp only [Q] at hev
  rw [eval_sum_aux] at hev
  rw [← hev]
  apply Finset.sum_congr rfl; intro i _
  simp only [eval_mul, eval_C, lagrangeBasis, lagrangeCoeff, eval_prod_aux, eval_sub,
    eval_X, zero_sub]

omit [Fact r.Prime] in
/-- **Honest Threshold PKG Share Pairing Verification**:
    Authority `i` with public key `PK_i = [s_i]P1` and partial identity key `d_i = [s_i]Q_ID`
    passes the non-interactive pairing check `e(P1, d_i) = e(PK_i, Q_ID)`. -/
theorem bf_threshold_pkg_share_verify (bg : BilinearGroup G1 G2 GT r)
    (Q_ID : G2) (s_i : ZMod r) :
    bg.e bg.P1 (ecMul s_i Q_ID) = bg.e (ecMul s_i bg.P1) Q_ID := by
  rw [bg.e_ecMul_right, bg.e_ecMul_left]

/-- **Pairing-Verified Threshold PKG Share Soundness (Zero Extra NIZK Needed!)**:
    For any identity point `Q_ID = [q]P2` and authority public key `PK_i = [s_i]P1`, ANY claimed
    partial key `d_i = [δ_i]P2` passing `e(P1, d_i) = e(PK_i, Q_ID)` is FORCED by pairing
    non-degeneracy (`ecMul_injective bg.PT`) to satisfy `δ_i = s_i * q`, hence `d_i = [s_i]Q_ID`! -/
theorem bf_threshold_pkg_share_soundness (bg : BilinearGroup G1 G2 GT r)
    (s_i q δ_i : ZMod r)
    (hchk : bg.e bg.P1 (ecMul δ_i bg.P2) = bg.e (ecMul s_i bg.P1) (ecMul q bg.P2)) :
    δ_i = s_i * q ∧ ecMul δ_i bg.P2 = ecMul s_i (ecMul q bg.P2) := by
  have h1 : ecMul δ_i bg.PT = ecMul (s_i * q) bg.PT := by
    rw [bg.e_ecMul_right, bg.e_P1_P2, bg.e_ecMul_generators] at hchk
    exact hchk
  have hδ : δ_i = s_i * q := ecMul_injective bg.PT bg.ordPT bg.hPT h1
  refine ⟨hδ, ?_⟩
  rw [hδ, ecMul_mul bg.P2 bg.ordP2]

/-- **`(t, n)` Threshold PKG Reconstruction & End-to-End IBE Decryption**:
    Combining verified partial identity keys `d_i = [f(i)]Q_ID` from ANY coalition `S` of size
    `|S| > f.natDegree` via public Lagrange coefficients recovers `d_ID = [f(0)]Q_ID` and
    decrypts `BasicIdent` ciphertexts under `P_pub = [f(0)]P1` to exact plaintext `m`! -/
theorem bf_threshold_pkg_reconstruction (bg : BilinearGroup G1 G2 GT r) (H2 : GT → ZMod r)
    (Q_ID : G2) (hordQ : r • Q_ID = 0)
    (S : Finset (ZMod r)) (f : Polynomial (ZMod r)) (hdeg : f.natDegree < S.card)
    (m k : ZMod r) :
    let d_rec := ∑ i ∈ S, ecMul (lagrangeCoeff S i) (ecMul (f.eval i) Q_ID)
    d_rec = ecMul (f.eval 0) Q_ID ∧
    bfDecrypt bg H2 d_rec (bfEncrypt bg H2 (ecMul (f.eval 0) bg.P1) Q_ID m k) = m := by
  intro d_rec
  have hrec : d_rec = ecMul (f.eval 0) Q_ID := by
    dsimp only [d_rec]
    have hterm : ∀ i ∈ S, ecMul (lagrangeCoeff S i) (ecMul (f.eval i) Q_ID) =
        ecMul (f.eval i * lagrangeCoeff S i) Q_ID := by
      intro i _
      rw [← ecMul_mul Q_ID hordQ, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← ecMul_sum S Q_ID hordQ, lagrange_eval_zero_sum S f hdeg]
  refine ⟨hrec, ?_⟩
  rw [hrec]
  exact bf_ibe_decryption_completeness bg H2 Q_ID (f.eval 0) m k

end ThresholdPKG

-- ============================================================================
-- Section 4: Gentry-Silverberg Arbitrary-Depth L-Level HIBE
-- ============================================================================

section GentrySilverbergHIBE

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Level-`L` Gentry-Silverberg HIBE secret key for root identity `Q₀` and `L` descendant
    identities `Q_sub : Fin L → G2`: `S_L = [s₀]Q₀ + ∑_{j : Fin L} [s_j]Q_sub_j`. -/
def hibeSecretKey {L : ℕ} (Q₀ : G2) (Q_sub : Fin L → G2)
    (s₀ : ZMod r) (s_sub : Fin L → ZMod r) : G2 :=
  ecMul s₀ Q₀ + ∑ j : Fin L, ecMul (s_sub j) (Q_sub j)

/-- **Gentry-Silverberg Arbitrary-Depth `L`-Level HIBE Decryption Completeness**:
    With `U₀ = [k]P1`, delegation keys `R_j = [s_j]P1`, and ciphertext components `U_j = [k]Q_sub_j`,
    the HIBE decryption pairing expression `e(U₀, S_L) - ∑ j, e(R_j, U_j)` cancels ALL `L`
    delegation cross-terms identically, recovering `[k]e([s₀]P1, Q₀)` for EVERY depth `L : ℕ`! -/
theorem gs_hibe_decryption_completeness {L : ℕ} (bg : BilinearGroup G1 G2 GT r)
    (Q₀ : G2)
    (Q_sub : Fin L → G2) (hordSub : ∀ j : Fin L, r • Q_sub j = 0)
    (s₀ : ZMod r) (s_sub : Fin L → ZMod r) (k : ZMod r) :
    let S_L := hibeSecretKey Q₀ Q_sub s₀ s_sub
    bg.e (ecMul k bg.P1) S_L -
      ∑ j : Fin L, bg.e (ecMul (s_sub j) bg.P1) (ecMul k (Q_sub j)) =
    ecMul k (bg.e (ecMul s₀ bg.P1) Q₀) := by
  intro S_L
  dsimp only [S_L, hibeSecretKey]
  rw [bg.e_add_right, bg.e_sum_right]
  have hcancel : ∀ j : Fin L,
      bg.e (ecMul k bg.P1) (ecMul (s_sub j) (Q_sub j)) =
      bg.e (ecMul (s_sub j) bg.P1) (ecMul k (Q_sub j)) := by
    intro j
    have hordE : r • bg.e bg.P1 (Q_sub j) = 0 := by
      rw [← bg.e_nsmul_right r bg.P1 (Q_sub j), hordSub j, bg.e_zero_right]
    rw [bg.e_ecMul_left, bg.e_ecMul_right, bg.e_ecMul_left, bg.e_ecMul_right]
    rw [← ecMul_mul (bg.e bg.P1 (Q_sub j)) hordE, ← ecMul_mul (bg.e bg.P1 (Q_sub j)) hordE,
        mul_comm]
  rw [Finset.sum_congr rfl (fun j _ => hcancel j), add_sub_cancel_right]
  exact bf_ibe_pairing_completeness bg Q₀ s₀ k

/-- **Master-Key-Free HIBE Delegation Step (`L → L + 1`)**:
    Given ANY valid level-`L` secret key `S_L` satisfying `e([k]P1, S_L) - Σ_{j<L} e(R_j, U_j) = g`,
    delegating to a child identity `Q_new` with fresh secret `s_new` (`S_{L+1} = S_L + [s_new]Q_new`,
    `R_new = [s_new]P1`) preserves the exact decryption target `g` WITHOUT knowledge of master key `s₀`! -/
theorem gs_hibe_delegation_step (bg : BilinearGroup G1 G2 GT r)
    (S_L Q_new : G2) (hordNew : r • Q_new = 0)
    (prevSum target : GT) (s_new k : ZMod r)
    (hprev : bg.e (ecMul k bg.P1) S_L - prevSum = target) :
    bg.e (ecMul k bg.P1) (S_L + ecMul s_new Q_new) -
      (prevSum + bg.e (ecMul s_new bg.P1) (ecMul k Q_new)) = target := by
  rw [bg.e_add_right]
  have hordE : r • bg.e bg.P1 Q_new = 0 := by
    rw [← bg.e_nsmul_right r bg.P1 Q_new, hordNew, bg.e_zero_right]
  have hterm : bg.e (ecMul k bg.P1) (ecMul s_new Q_new) =
      bg.e (ecMul s_new bg.P1) (ecMul k Q_new) := by
    rw [bg.e_ecMul_left, bg.e_ecMul_right, bg.e_ecMul_left, bg.e_ecMul_right]
    rw [← ecMul_mul (bg.e bg.P1 Q_new) hordE, ← ecMul_mul (bg.e bg.P1 Q_new) hordE, mul_comm]
  rw [hterm, ← hprev]
  abel

end GentrySilverbergHIBE

end BonehFranklinIBE

import Mathlib

/-!
# SCRAPE (Cascudo-David, ACNS 2017) Publicly Verifiable Secret Sharing (`PVSS`):
# Dual Reed-Solomon Code Orthogonality, `O(n)` Public Share Verification, & Threshold Recovery

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Reed-Solomon Dual-Code Orthogonality Theorem (Lagrange Leading-Coefficient Extraction)**:
   - For ANY `n ≥ 2` distinct evaluation points `α : Fin n → F` with barycentric weights
     `v i = (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹`:
     - Exact Lagrange interpolation `lagrange_interp_exact`: every polynomial `Q` of degree `< n`
       satisfies `Q = ∑ i, C (Q.eval (α i) * v i) * ∏ j ≠ i, (X - C (α j))`.
     - **Exact Barycentric Vanishing Theorem (`barycentric_sum_eval_zero`)**:
       for EVERY polynomial `Q` with `Q.natDegree + 1 < n` (`deg Q ≤ n - 2`),
       `∑ i : Fin n, v i * Q.eval (α i) = 0`!
     - **SCRAPE Dual Reed-Solomon Orthogonality (`scrape_dual_rs_orthogonal`)**:
       for ANY secret polynomial `f` (`f.natDegree < t`) and ANY dual test polynomial `m`
       (`m.natDegree < n - t`, `1 ≤ t < n`), `∑ i : Fin n, (v i * m.eval (α i)) * f.eval (α i) = 0`!
2. **SCRAPE `O(n)` Publicly Verifiable Secret Sharing (`PVSS`) Verification & Soundness**:
   - **SCRAPE Public Verification Completeness (`scrape_pvss_verify_completeness`)**:
     for honest commitments `C_i = f(α_i) • G` (`r • G = 0`, `deg f < t`), ANY dual test
     polynomial `m` (`deg m < n - t`) satisfies `∑ i, (v_i * m(α_i)) • C_i = 0`!
   - **SCRAPE Random Parity-Check Soundness (`scrape_dual_soundness_le`, `≤ 1 / r` in `ℚ`)**:
     if a committed vector `s : Fin n → ZMod r` fails even ONE parity check `H_k` (`∑_i H_k(i) * s_i ≠ 0`),
     then at most `1 / r` of random linear combinations `c : Fin m → ZMod r` falsely accept!
3. **SCRAPE Recipient Share Decryption & Lagrange Threshold Reconstruction (`scrape_decrypt_and_reconstruct`)**:
   - Decrypting `E_i = s_i • (sk_i • H)` via `S_i = sk_i⁻¹ • E_i` recovers `s_i • H`, and
     combining `t` decrypted shares with Lagrange weights `λ_j` recovers the exact secret `f(0) • H`!
-/

namespace SCRAPEPVSS

open Polynomial
open scoped BigOperators

/-! ## Section 1: Reed-Solomon Dual-Code Orthogonality via Lagrange Leading Coefficient -/

/-- Monic Lagrange numerator `N_i(X) = ∏_{j ≠ i} (X - C (α j))`. -/
noncomputable def lagNum {F : Type*} [CommRing F] {n : ℕ} (α : Fin n → F) (i : Fin n) :
    Polynomial F :=
  ∏ j ∈ Finset.univ.erase i, (X - C (α j))

/-- Barycentric weight `v_i = (∏_{j ≠ i} (α i - α j))⁻¹`. -/
noncomputable def baryWeight {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (i : Fin n) : F :=
  (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹

private lemma eval_prod_local {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (x : F) :
    (∏ i ∈ s, p i).eval x = ∏ i ∈ s, (p i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, eval_mul, ih]

private lemma eval_sum_local {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (x : F) :
    (∑ i ∈ s, p i).eval x = ∑ i ∈ s, (p i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, eval_add, ih]

private lemma coeff_sum_local {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (d : ℕ) :
    (∑ i ∈ s, p i).coeff d = ∑ i ∈ s, (p i).coeff d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, coeff_add, ih]

private lemma lagNum_monic {F : Type*} [CommRing F] {n : ℕ} (α : Fin n → F) (i : Fin n) :
    (lagNum α i).Monic := by
  unfold lagNum
  exact monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C (α j))

private lemma lagNum_natDegree {F : Type*} [CommRing F] [Nontrivial F] {n : ℕ}
    (α : Fin n → F) (i : Fin n) :
    (lagNum α i).natDegree = n - 1 := by
  have hdeg : ∀ s : Finset (Fin n),
      (∏ j ∈ s, (X - C (α j))).natDegree = s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
      have hm1 : (X - C (α a)).Monic := monic_X_sub_C (α a)
      have hm2 : (∏ j ∈ t, (X - C (α j))).Monic := monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C (α j))
      rw [hm1.natDegree_mul hm2, natDegree_X_sub_C, ih, add_comm]
  unfold lagNum
  rw [hdeg, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- **Exact Lagrange Interpolation Over Distinct Points (`deg Q < n`)**:
    for `n` distinct points `α : Fin n → F` and ANY polynomial `Q` with `Q.natDegree < n`,
    `Q = ∑ i, C (Q.eval (α i) * baryWeight α i) * lagNum α i`. -/
theorem lagrange_interp_exact {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (hinj : Function.Injective α)
    (Q : Polynomial F) (hdeg : Q.natDegree < n) :
    Q = ∑ i : Fin n, C (Q.eval (α i) * baryWeight α i) * lagNum α i := by
  classical
  set L : Polynomial F := ∑ i : Fin n, C (Q.eval (α i) * baryWeight α i) * lagNum α i
  have hLdeg : L.natDegree < n := by
    have hsum_deg : ∀ (s : Finset (Fin n)),
        (∑ i ∈ s, C (Q.eval (α i) * baryWeight α i) * lagNum α i).natDegree ≤ n - 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.sum_insert hat]
        refine le_trans (natDegree_add_le _ _) (max_le ?_ ih)
        exact le_trans (natDegree_C_mul_le _ _) (le_of_eq (lagNum_natDegree α a))
    have hle : L.natDegree ≤ n - 1 := hsum_deg Finset.univ
    omega
  have hdiff_eval : ∀ k : Fin n, (Q - L).eval (α k) = 0 := by
    intro k
    rw [eval_sub, sub_eq_zero]
    symm
    dsimp only [L]
    rw [eval_sum_local, Finset.sum_eq_single k]
    · rw [eval_mul, eval_C]
      unfold lagNum baryWeight
      rw [eval_prod_local]
      have hne : (∏ j ∈ Finset.univ.erase k, (α k - α j)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j hj
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        exact sub_ne_zero.mpr (fun heq => hjk (hinj heq.symm))
      have hprod_eval : (∏ j ∈ Finset.univ.erase k, (X - C (α j)).eval (α k)) =
          ∏ j ∈ Finset.univ.erase k, (α k - α j) := by
        apply Finset.prod_congr rfl
        intro j _
        simp
      rw [hprod_eval, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    · intro i _ hik
      rw [eval_mul, eval_C]
      unfold lagNum
      rw [eval_prod_local]
      have hmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
      have h0 : (∏ j ∈ Finset.univ.erase i, (X - C (α j)).eval (α k)) = 0 :=
        Finset.prod_eq_zero hmem (by simp)
      rw [h0, mul_zero]
    · intro hnm; exact absurd (Finset.mem_univ k) hnm
  by_contra hne
  have hsub_ne : Q - L ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (Q - L).natDegree < n := by
    have := natDegree_sub_le Q L
    omega
  have hsub_img : Finset.univ.image α ⊆ (Q - L).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hsub_ne, IsRoot]
    exact hdiff_eval k
  have hcard1 : (Finset.univ.image α).card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcard2 : (Finset.univ.image α).card ≤ (Q - L).natDegree :=
    le_trans (Finset.card_le_card hsub_img)
      (le_trans (Multiset.toFinset_card_le _) (card_roots' _))
  omega

/-- **Exact Barycentric Vanishing Theorem (`∑ v_i * Q(α_i) = 0` for `deg Q ≤ n - 2`)**:
    extracting the `(n - 1)`-th coefficient of Lagrange interpolation proves that EVERY
    polynomial `Q` with `Q.natDegree + 1 < n` is orthogonal to the barycentric weights `v_i`! -/
theorem barycentric_sum_eval_zero {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (hinj : Function.Injective α)
    (Q : Polynomial F) (hdeg : Q.natDegree + 1 < n) :
    ∑ i : Fin n, baryWeight α i * Q.eval (α i) = 0 := by
  have hinterp := lagrange_interp_exact α hinj Q (by omega)
  have hcoeff := congrArg (fun P : Polynomial F => P.coeff (n - 1)) hinterp
  have hQ0 : Q.coeff (n - 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hQ0, coeff_sum_local] at hcoeff
  have hterm : ∀ i : Fin n,
      (C (Q.eval (α i) * baryWeight α i) * lagNum α i).coeff (n - 1) =
      baryWeight α i * Q.eval (α i) := by
    intro i
    rw [coeff_C_mul]
    have hlead : (lagNum α i).coeff (n - 1) = 1 := by
      rw [← lagNum_natDegree α i]
      exact (lagNum_monic α i).leadingCoeff
    rw [hlead, mul_one, mul_comm]
  simp_rw [hterm] at hcoeff
  exact hcoeff.symm

/-- **SCRAPE (ACNS 2017) Dual Reed-Solomon Code Orthogonality Theorem**:
    for ANY degree-`< t` secret polynomial `f` (`f.natDegree < t`, `1 ≤ t`) and ANY dual
    codeword polynomial `m` (`m.natDegree < n - t`, `t < n`),
    `∑ i : Fin n, (baryWeight α i * m.eval (α i)) * f.eval (α i) = 0`! -/
theorem scrape_dual_rs_orthogonal {F : Type*} [Field F] {n t : ℕ}
    (α : Fin n → F) (hinj : Function.Injective α)
    (ht1 : 1 ≤ t) (htn : t < n)
    (f m : Polynomial F) (hf : f.natDegree < t) (hm : m.natDegree < n - t) :
    ∑ i : Fin n, (baryWeight α i * m.eval (α i)) * f.eval (α i) = 0 := by
  have hdeg : (f * m).natDegree + 1 < n := by
    have hle := natDegree_mul_le (p := f) (q := m)
    omega
  have h0 := barycentric_sum_eval_zero α hinj (f * m) hdeg
  rw [← h0]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul]
  ring

/-! ## Section 2: SCRAPE O(n) Public PVSS Verification, Soundness, & Threshold Recovery -/

/-- Prime-order EC scalar multiplication by `ZMod r`. -/
def ecMul {G : Type*} [AddCommGroup G] {r : ℕ} (s : ZMod r) (P : G) : G :=
  s.val • P

private lemma ecMul_add {G : Type*} [AddCommGroup G] {r : ℕ} [NeZero r]
    (P : G) (hord : r • P = 0) (a b : ZMod r) :
    ecMul (a + b) P = ecMul a P + ecMul b P := by
  unfold ecMul
  rw [ZMod.val_add]
  have hdm : r * ((a.val + b.val) / r) + (a.val + b.val) % r = a.val + b.val :=
    Nat.div_add_mod (a.val + b.val) r
  have h1 : (a.val + b.val) • P = ((a.val + b.val) % r) • P := by
    conv_lhs => rw [← hdm]
    rw [add_nsmul, mul_nsmul, hord, smul_zero, zero_add]
  rw [← h1, add_nsmul]

private lemma ecMul_mul {G : Type*} [AddCommGroup G] {r : ℕ} [NeZero r]
    (P : G) (hord : r • P = 0) (a b : ZMod r) :
    ecMul (a * b) P = ecMul a (ecMul b P) := by
  unfold ecMul
  rw [ZMod.val_mul]
  have hdm : r * ((a.val * b.val) / r) + (a.val * b.val) % r = a.val * b.val :=
    Nat.div_add_mod (a.val * b.val) r
  have h1 : (a.val * b.val) • P = ((a.val * b.val) % r) • P := by
    conv_lhs => rw [← hdm]
    rw [add_nsmul, mul_nsmul, hord, smul_zero, zero_add]
  rw [← h1, mul_comm a.val b.val, mul_nsmul]

private lemma ecMul_sum {G ι : Type*} [AddCommGroup G] [DecidableEq ι] {r : ℕ} [NeZero r]
    (P : G) (hord : r • P = 0) (s : Finset ι) (f : ι → ZMod r) :
    ecMul (∑ i ∈ s, f i) P = ∑ i ∈ s, ecMul (f i) P := by
  induction s using Finset.induction_on with
  | empty => simp [ecMul]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, ecMul_add P hord, ih]

/-- **SCRAPE `O(n)` Publicly Verifiable Secret-Sharing Verification Completeness**:
    for honest Shamir share commitments `C_i = f(α_i) • G` (`deg f < t`) over prime-order `G`,
    testing against ANY dual RS codeword `c_i = v_i * m(α_i)` (`deg m < n - t`) yields
    `∑ i, c_i • C_i = 0` in ONE multi-scalar multiplication! -/
theorem scrape_pvss_verify_completeness {G : Type*} [AddCommGroup G] {r n t : ℕ} [Fact r.Prime]
    (P : G) (hord : r • P = 0)
    (α : Fin n → ZMod r) (hinj : Function.Injective α)
    (ht1 : 1 ≤ t) (htn : t < n)
    (f m : Polynomial (ZMod r)) (hf : f.natDegree < t) (hm : m.natDegree < n - t) :
    ∑ i : Fin n, ecMul (baryWeight α i * m.eval (α i)) (ecMul (f.eval (α i)) P) = 0 := by
  have hterm : ∀ i : Fin n,
      ecMul (baryWeight α i * m.eval (α i)) (ecMul (f.eval (α i)) P) =
      ecMul ((baryWeight α i * m.eval (α i)) * f.eval (α i)) P :=
    fun i => (ecMul_mul P hord _ _).symm
  simp_rw [hterm]
  rw [← ecMul_sum P hord Finset.univ, scrape_dual_rs_orthogonal α hinj ht1 htn f m hf hm]
  unfold ecMul
  simp

/-- **SCRAPE Random Dual-Code Parity-Check Soundness (`≤ 1 / r` in `ℚ`)**:
    if a dishonest dealer's share vector fails at least one basis parity check (`D k0 ≠ 0`),
    then over uniform random dual polynomial coefficients `c : Fin K → ZMod r`, at most
    `1 / r` of challenges satisfy `∑ k, c k * D k = 0`! -/
theorem scrape_dual_soundness_le {r K : ℕ} [Fact r.Prime]
    (D : Fin K → ZMod r) (k0 : Fin K) (hbad : D k0 ≠ 0) :
    ((Finset.univ.filter (fun c : Fin K → ZMod r => ∑ k : Fin K, c k * D k = 0)).card : ℚ) /
      ((r : ℚ) ^ K) ≤ (1 : ℚ) / (r : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  have hcard_mul :
      (Finset.univ.filter (fun c : Fin K → ZMod r => ∑ k : Fin K, c k * D k = 0)).card * r ≤
      r ^ K := by
    let f : ((Fin K → ZMod r) × ZMod r) → (Fin K → ZMod r) := fun p => Function.update p.1 k0 p.2
    let S := (Finset.univ.filter (fun c : Fin K → ZMod r => ∑ k : Fin K, c k * D k = 0)) ×ˢ
      (Finset.univ : Finset (ZMod r))
    have hinj : Set.InjOn f S := by
      intro p1 hp1 p2 hp2 heq
      simp only [S, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, and_true] at hp1 hp2
      have h2 : p1.2 = p2.2 := by simpa [f] using congrFun heq k0
      have hother : ∀ k : Fin K, k ≠ k0 → p1.1 k = p2.1 k := by
        intro k hk; simpa [f, hk] using congrFun heq k
      have hsum_er : ∑ k ∈ Finset.univ.erase k0, p1.1 k * D k =
          ∑ k ∈ Finset.univ.erase k0, p2.1 k * D k := by
        apply Finset.sum_congr rfl
        intro k hk; rw [hother k (Finset.mem_erase.mp hk).1]
      have hp1' := hp1; have hp2' := hp2
      rw [← Finset.add_sum_erase Finset.univ (fun k => p1.1 k * D k) (Finset.mem_univ k0)] at hp1'
      rw [← Finset.add_sum_erase Finset.univ (fun k => p2.1 k * D k) (Finset.mem_univ k0)] at hp2'
      have hk0_eq : p1.1 k0 = p2.1 k0 := by
        have hmul : (p1.1 k0 - p2.1 k0) * D k0 = 0 := by linear_combination hp1' - hp2' - hsum_er
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hbad)
      apply Prod.ext
      · funext k
        by_cases hk : k = k0
        · rw [hk, hk0_eq]
        · exact hother k hk
      · exact h2
    have hle : S.card ≤ (Finset.univ : Finset (Fin K → ZMod r)).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_univ _
    simpa [S, Finset.card_product, Fintype.card_fun, Fintype.card_fin, ZMod.card] using hle
  rw [div_le_div_iff₀ (pow_pos hrpos K) hrpos]
  have hq : ((Finset.univ.filter (fun c : Fin K → ZMod r => ∑ k : Fin K, c k * D k = 0)).card : ℚ) *
      (r : ℚ) ≤ 1 * (r : ℚ) ^ K := by
    rw [one_mul]; exact_mod_cast hcard_mul
  exact hq

/-- **SCRAPE Recipient Share Decryption & Lagrange Threshold Secret Recovery**:
    given encrypted shares `E_i = s_i • (sk_i • H)` (`sk_i ≠ 0`) decrypted to `S_i = sk_i⁻¹ • E_i`,
    every decrypted share equals `s_i • H`, and combining any `t` decrypted shares with Lagrange
    weights `λ_i` satisfying `∑ λ_i * s_i = s0` recovers the exact secret element `s0 • H`! -/
theorem scrape_decrypt_and_reconstruct {G : Type*} [AddCommGroup G] {r t : ℕ} [Fact r.Prime]
    (H : G) (hord : r • H = 0)
    (s sk lam : Fin t → ZMod r) (s0 : ZMod r)
    (hsk : ∀ i : Fin t, sk i ≠ 0)
    (hlag : ∑ i : Fin t, lam i * s i = s0) :
    let E := fun i : Fin t => ecMul (s i) (ecMul (sk i) H)
    let S := fun i : Fin t => ecMul (sk i)⁻¹ (E i)
    (∀ i : Fin t, S i = ecMul (s i) H) ∧
    (∑ i : Fin t, ecMul (lam i) (S i) = ecMul s0 H) := by
  intro E S
  have hdec : ∀ i : Fin t, S i = ecMul (s i) H := by
    intro i
    dsimp only [S, E]
    rw [← ecMul_mul H hord (s i) (sk i), ← ecMul_mul H hord (sk i)⁻¹ (s i * sk i)]
    congr 1
    calc (sk i)⁻¹ * (s i * sk i) = s i * ((sk i)⁻¹ * sk i) := by ring
      _ = s i * 1 := by rw [inv_mul_cancel₀ (hsk i)]
      _ = s i := mul_one _
  refine ⟨hdec, ?_⟩
  simp_rw [hdec]
  have hterm : ∀ i : Fin t, ecMul (lam i) (ecMul (s i) H) = ecMul (lam i * s i) H :=
    fun i => (ecMul_mul H hord _ _).symm
  simp_rw [hterm]
  rw [← ecMul_sum H hord Finset.univ, hlag]

end SCRAPEPVSS

import Mathlib

/-!
# T-2448: Bulletproofs Logarithmic Inner-Product Argument (IPA) Folding,
Recursive `2^k -> 1` Completeness, Pedersen Vector-Commitment ECDLP Reduction,
and 4-Challenge Laurent-Vandermonde Special Soundness in Lean 4

Standalone Mathlib formalization using strictly standard core axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry` / `axiom` / `native_decide`.

Sections:
1. Prime-order group arithmetic (`ecMul`) in any `[AddCommGroup G]` and Pedersen vector
   commitment binding -> non-trivial discrete-log relation -> constructive ECDLP extraction
   `ecMul x P = Q` under challenge embedding `G_i = ecMul (alpha i) P + ecMul (beta i) Q`
2. Exact single-round IPA inner-product folding identity
   `<a', b'> = x^2 <aL, bR> + <a, b> + (x^-1)^2 <aR, bL>` and commitment invariant
   `ipaCommit g' h' u a' b' = ecMul (x^2) L + P + ecMul ((x^-1)^2) R`
3. Recursive `k`-round prover `ipaRun` (returning `2 * k` cross-term group elements `L_j, R_j`)
   and verifier target fold `ipaFoldTarget`, proving exact `2^k -> 1` completeness for arbitrary `k`
4. Closed-form 3x3 Laurent-Vandermonde inverse weights for `[s_j, 1, s_j^-1]`,
   prime-field quadratic (3-point) and cubic (4-point) vanishing lemmas, and the full
   4-challenge Bulletproofs special-soundness dichotomy (explicit witness `(a_P, b_P)` with
   `ipaCommit g h u a_P b_P = P` OR an explicit non-trivial discrete-log relation among `(g, h, u)`)
-/

open Finset

namespace BulletproofsIPA

/-! ## 1. Prime-Order Group Arithmetic & Pedersen Vector-Commitment Binding -> ECDLP -/

section PrimeOrderPedersen

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication `k ↦ k.val • Q` of a group element `Q : G` by `k : ZMod r`. -/
def ecMul (k : ZMod r) (Q : G) : G := k.val • Q

theorem ecMul_zero (Q : G) : ecMul (r := r) 0 Q = 0 := by
  simp [ecMul]

theorem ecMul_one (Q : G) : ecMul (r := r) 1 Q = Q := by
  have hr1 : 1 < r := Nat.Prime.one_lt Fact.out
  simp [ecMul, ZMod.val_one'' hr1.ne']

omit [Fact (Nat.Prime r)] in
theorem nsmul_mod_eq (Q : G) (hQ : r • Q = 0) (n : ℕ) :
    n • Q = (n % r) • Q := by
  have hdiv : n = r * (n / r) + n % r := (Nat.div_add_mod n r).symm
  conv_lhs => rw [hdiv]
  rw [add_nsmul, mul_nsmul, hQ, smul_zero, zero_add]

theorem ecMul_add (Q : G) (hQ : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  unfold ecMul
  rw [ZMod.val_add, ← nsmul_mod_eq Q hQ (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hQ : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  unfold ecMul
  rw [ZMod.val_mul, ← nsmul_mod_eq Q hQ (a.val * b.val), mul_comm, mul_nsmul]

theorem ecMul_neg (Q : G) (hQ : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -(ecMul a Q) := by
  have h := ecMul_add Q hQ a (-a)
  rw [add_neg_cancel, ecMul_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem ecMul_sub (Q : G) (hQ : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hQ, ecMul_neg Q hQ, sub_eq_add_neg]

theorem ecMul_sum {ι : Type*} (Q : G) (hQ : r • Q = 0) (s : Finset ι) (f : ι → ZMod r) :
    ecMul (∑ i ∈ s, f i) Q = ∑ i ∈ s, ecMul (f i) Q := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [ecMul_zero]
  · intro i s' hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ecMul_add Q hQ, ih]

omit [Fact (Nat.Prime r)] in
theorem ecMul_add_point (k : ZMod r) (A B : G) :
    ecMul (r := r) k (A + B) = ecMul k A + ecMul k B :=
  nsmul_add A B k.val

omit [Fact (Nat.Prime r)] in
theorem ecMul_sub_point (k : ZMod r) (A B : G) :
    ecMul (r := r) k (A - B) = ecMul k A - ecMul k B :=
  smul_sub k.val A B

omit [Fact (Nat.Prime r)] in
theorem ecMul_sum_points {ι : Type*} (k : ZMod r) (s : Finset ι) (f : ι → G) :
    ecMul (r := r) k (∑ i ∈ s, f i) = ∑ i ∈ s, ecMul k (f i) :=
  smul_sum

omit [Fact (Nat.Prime r)] in
theorem ord_add {A B : G} (hA : r • A = 0) (hB : r • B = 0) : r • (A + B) = 0 := by
  rw [smul_add, hA, hB, add_zero]

omit [Fact (Nat.Prime r)] in
theorem ord_ecMul {A : G} (hA : r • A = 0) (k : ZMod r) : r • ecMul k A = 0 := by
  unfold ecMul
  rw [← mul_nsmul, mul_comm, mul_nsmul, hA, smul_zero]

omit [Fact (Nat.Prime r)] in
theorem ord_sum {ι : Type*} (s : Finset ι) (f : ι → G) (hf : ∀ i ∈ s, r • f i = 0) :
    r • (∑ i ∈ s, f i) = 0 := by
  classical
  refine Finset.induction_on s (by simp) ?_ hf
  intro i s' hi ih h'
  rw [Finset.sum_insert hi, smul_add, h' i (Finset.mem_insert_self i s'), zero_add]
  exact ih (fun j hj => h' j (Finset.mem_insert_of_mem hj))

/-- Multi-generator Pedersen vector commitment `∑ i, [v_i] G_i`. -/
def pedersenVecCommit {n : ℕ} (gens : Fin n → G) (v : Fin n → ZMod r) : G :=
  ∑ i : Fin n, ecMul (v i) (gens i)

/-- A non-trivial discrete-log relation among generators `gens : Fin n → G`. -/
def IsNontrivialDLogRelation {n : ℕ} (gens : Fin n → G) (c : Fin n → ZMod r) : Prop :=
  (∃ i : Fin n, c i ≠ 0) ∧ (∑ i : Fin n, ecMul (c i) (gens i) = 0)

/-- **Pedersen Vector Commitment Binding → Non-Trivial Discrete-Log Relation**:
any two distinct openings `v1 ≠ v2` of the same vector commitment produce an explicit
non-trivial discrete-log relation `c = v1 - v2`. -/
theorem pedersen_vec_binding_to_dlog_rel {n : ℕ} (gens : Fin n → G)
    (hord : ∀ i : Fin n, r • gens i = 0)
    (v1 v2 : Fin n → ZMod r) (hne : v1 ≠ v2)
    (hcol : pedersenVecCommit gens v1 = pedersenVecCommit gens v2) :
    IsNontrivialDLogRelation gens (fun i => v1 i - v2 i) := by
  constructor
  · by_contra hall
    push Not at hall
    apply hne
    funext i
    exact sub_eq_zero.mp (hall i)
  · have hsub : ∑ i : Fin n, ecMul (v1 i - v2 i) (gens i) =
        pedersenVecCommit gens v1 - pedersenVecCommit gens v2 := by
      unfold pedersenVecCommit
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      exact ecMul_sub (gens i) (hord i) (v1 i) (v2 i)
    rw [hsub, hcol, sub_self]

/-- **Constructive ECDLP Extraction from a Discrete-Log Relation under Challenge Embedding**:
given ECDLP target `(P, Q)` with `r • P = 0` and `r • Q = 0`, and embedded generators
`G_i = [α_i]P + [β_i]Q`, any discrete-log relation `∑ [c_i] G_i = 0` with
`B = ∑ c_i β_i ≠ 0` deterministically extracts `x = -(∑ c_i α_i) / (∑ c_i β_i)` satisfying
`ecMul x P = Q`. -/
theorem dlog_rel_to_ecdlp_extract {n : ℕ} (P Q : G)
    (hordP : r • P = 0) (hordQ : r • Q = 0)
    (α β c : Fin n → ZMod r)
    (hrel : ∑ i : Fin n, ecMul (c i) (ecMul (α i) P + ecMul (β i) Q) = 0)
    (hB : ∑ i : Fin n, c i * β i ≠ 0) :
    ecMul (-(∑ i : Fin n, c i * α i) / (∑ i : Fin n, c i * β i)) P = Q := by
  let A : ZMod r := ∑ i : Fin n, c i * α i
  let B : ZMod r := ∑ i : Fin n, c i * β i
  have hsum : ecMul A P + ecMul B Q = 0 := by
    rw [← hrel]
    unfold A B
    rw [ecMul_sum P hordP, ecMul_sum Q hordQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [ecMul_add_point, ecMul_mul P hordP, ecMul_mul Q hordQ]
  have hBQ : ecMul B Q = ecMul (-A) P := by
    rw [ecMul_neg P hordP]
    exact eq_neg_of_add_eq_zero_right hsum
  have hinv := congrArg (fun X : G => ecMul (B⁻¹) X) hBQ
  rw [← ecMul_mul Q hordQ, ← ecMul_mul P hordP, inv_mul_cancel₀ hB, ecMul_one] at hinv
  have hdiv : -A / B = B⁻¹ * (-A) := div_eq_inv_mul (-A) B
  rw [hdiv]
  exact hinv.symm

/-- End-to-end Pedersen vector binding collision → constructive ECDLP extraction `[x]P = Q`. -/
theorem pedersen_vec_collision_to_ecdlp {n : ℕ} (P Q : G)
    (hordP : r • P = 0) (hordQ : r • Q = 0)
    (α β v1 v2 : Fin n → ZMod r)
    (hcol : pedersenVecCommit (fun i => ecMul (α i) P + ecMul (β i) Q) v1 =
            pedersenVecCommit (fun i => ecMul (α i) P + ecMul (β i) Q) v2)
    (hB : ∑ i : Fin n, (v1 i - v2 i) * β i ≠ 0) :
    ecMul (-(∑ i : Fin n, (v1 i - v2 i) * α i) / (∑ i : Fin n, (v1 i - v2 i) * β i)) P = Q := by
  have hord : ∀ i : Fin n, r • (ecMul (α i) P + ecMul (β i) Q) = 0 :=
    fun i => ord_add (ord_ecMul hordP (α i)) (ord_ecMul hordQ (β i))
  have hrel : ∑ i : Fin n, ecMul (v1 i - v2 i) (ecMul (α i) P + ecMul (β i) Q) = 0 := by
    have hsub : ∑ i : Fin n, ecMul (v1 i - v2 i) (ecMul (α i) P + ecMul (β i) Q) =
        pedersenVecCommit (fun i => ecMul (α i) P + ecMul (β i) Q) v1 -
        pedersenVecCommit (fun i => ecMul (α i) P + ecMul (β i) Q) v2 := by
      unfold pedersenVecCommit
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      exact ecMul_sub _ (hord i) (v1 i) (v2 i)
    rw [hsub, hcol, sub_self]
  exact dlog_rel_to_ecdlp_extract P Q hordP hordQ α β (fun i => v1 i - v2 i) hrel hB

end PrimeOrderPedersen

/-! ## 2. Single-Round IPA Inner-Product Folding & Commitment Invariant -/

section IPASingleRound

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Inner product `<a, b> = ∑ i, a_i * b_i` over `ZMod r`. -/
def ip {n : ℕ} (a b : Fin n → ZMod r) : ZMod r := ∑ i : Fin n, a i * b i

/-- Generalized IPA commitment with arbitrary `u`-coefficient `c`:
`∑ a_i • g_i + ∑ b_i • h_i + c • u`. -/
def pedCommit {n : ℕ} (g h : Fin n → G) (u : G) (a b : Fin n → ZMod r) (c : ZMod r) : G :=
  (∑ i : Fin n, ecMul (a i) (g i)) + (∑ i : Fin n, ecMul (b i) (h i)) + ecMul c u

/-- Bulletproofs IPA commitment `ipaCommit g h u a b = ∑ [a_i]g_i + ∑ [b_i]h_i + [<a, b>]u`. -/
def ipaCommit {n : ℕ} (g h : Fin n → G) (u : G) (a b : Fin n → ZMod r) : G :=
  pedCommit g h u a b (ip a b)

/-- Left half of a length `m + m` vector. -/
def halfL {α : Type*} {m : ℕ} (v : Fin (m + m) → α) : Fin m → α :=
  fun i => v (finSumFinEquiv (Sum.inl i))

/-- Right half of a length `m + m` vector. -/
def halfR {α : Type*} {m : ℕ} (v : Fin (m + m) → α) : Fin m → α :=
  fun i => v (finSumFinEquiv (Sum.inr i))

/-- Recombine left and right halves into a length `m + m` vector. -/
def joinHalves {α : Type*} {m : ℕ} (vL vR : Fin m → α) : Fin (m + m) → α :=
  fun i => Sum.elim vL vR (finSumFinEquiv.symm i)

theorem halfL_joinHalves {α : Type*} {m : ℕ} (vL vR : Fin m → α) :
    halfL (joinHalves vL vR) = vL := by
  funext i; simp only [halfL, joinHalves, Equiv.symm_apply_apply, Sum.elim_inl]

theorem halfR_joinHalves {α : Type*} {m : ℕ} (vL vR : Fin m → α) :
    halfR (joinHalves vL vR) = vR := by
  funext i; simp only [halfR, joinHalves, Equiv.symm_apply_apply, Sum.elim_inr]

theorem joinHalves_halfL_halfR {α : Type*} {m : ℕ} (v : Fin (m + m) → α) :
    joinHalves (halfL v) (halfR v) = v := by
  funext i
  unfold joinHalves halfL halfR
  cases h : finSumFinEquiv.symm i with
  | inl j =>
    have hi : i = finSumFinEquiv (Sum.inl j) := by
      have := congrArg finSumFinEquiv h
      simpa only [Equiv.apply_symm_apply] using this
    rw [hi]; simp
  | inr j =>
    have hi : i = finSumFinEquiv (Sum.inr j) := by
      have := congrArg finSumFinEquiv h
      simpa only [Equiv.apply_symm_apply] using this
    rw [hi]; simp

theorem sum_halves {α : Type*} [AddCommMonoid α] {m : ℕ} (f : Fin (m + m) → α) :
    ∑ i : Fin (m + m), f i = (∑ i : Fin m, halfL f i) + (∑ i : Fin m, halfR f i) := by
  unfold halfL halfR
  rw [← Equiv.sum_comp finSumFinEquiv f, Fintype.sum_sum_type]

/-- Folded witness vectors `a' = x * aL + x⁻¹ * aR` and `b' = x⁻¹ * bL + x * bR`. -/
def foldA {m : ℕ} (x : ZMod r) (a : Fin (m + m) → ZMod r) : Fin m → ZMod r :=
  fun i => x * halfL a i + x⁻¹ * halfR a i

def foldB {m : ℕ} (x : ZMod r) (b : Fin (m + m) → ZMod r) : Fin m → ZMod r :=
  fun i => x⁻¹ * halfL b i + x * halfR b i

/-- Folded generators `g' = [x⁻¹]gL + [x]gR` and `h' = [x]hL + [x⁻¹]hR`. -/
def foldG {m : ℕ} (x : ZMod r) (g : Fin (m + m) → G) : Fin m → G :=
  fun i => ecMul (x⁻¹) (halfL g i) + ecMul x (halfR g i)

def foldH {m : ℕ} (x : ZMod r) (h : Fin (m + m) → G) : Fin m → G :=
  fun i => ecMul x (halfL h i) + ecMul (x⁻¹) (halfR h i)

omit [Fact (Nat.Prime r)] in
theorem foldG_ord {m : ℕ} (x : ZMod r) (g : Fin (m + m) → G)
    (hord : ∀ i, r • g i = 0) (i : Fin m) : r • foldG x g i = 0 :=
  ord_add (ord_ecMul (hord _) _) (ord_ecMul (hord _) _)

omit [Fact (Nat.Prime r)] in
theorem foldH_ord {m : ℕ} (x : ZMod r) (h : Fin (m + m) → G)
    (hord : ∀ i, r • h i = 0) (i : Fin m) : r • foldH x h i = 0 :=
  ord_add (ord_ecMul (hord _) _) (ord_ecMul (hord _) _)

/-- Single-round cross-terms `L` and `R`. -/
def ipaL {m : ℕ} (g h : Fin (m + m) → G) (u : G) (a b : Fin (m + m) → ZMod r) : G :=
  (∑ i : Fin m, ecMul (halfL a i) (halfR g i)) +
  (∑ i : Fin m, ecMul (halfR b i) (halfL h i)) +
  ecMul (ip (halfL a) (halfR b)) u

def ipaR {m : ℕ} (g h : Fin (m + m) → G) (u : G) (a b : Fin (m + m) → ZMod r) : G :=
  (∑ i : Fin m, ecMul (halfR a i) (halfL g i)) +
  (∑ i : Fin m, ecMul (halfL b i) (halfR h i)) +
  ecMul (ip (halfR a) (halfL b)) u

/-- **Exact Single-Round IPA Inner-Product Folding Identity**:
`<a', b'> = x^2 <aL, bR> + <a, b> + (x⁻¹)^2 <aR, bL>`. -/
theorem ipa_inner_product_fold {m : ℕ} (x : ZMod r) (hx : x ≠ 0)
    (a b : Fin (m + m) → ZMod r) :
    ip (foldA x a) (foldB x b) =
      x ^ 2 * ip (halfL a) (halfR b) + ip a b + (x⁻¹) ^ 2 * ip (halfR a) (halfL b) := by
  unfold ip
  rw [sum_halves (fun i => a i * b i)]
  simp only [foldA, foldB, halfL, halfR]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  field_simp [hx]
  ring

theorem fold_term_a (x : ZMod r) (hx : x ≠ 0) (a1 a2 : ZMod r) (g1 g2 : G)
    (hg1 : r • g1 = 0) (hg2 : r • g2 = 0) :
    ecMul (x * a1 + x⁻¹ * a2) (ecMul (x⁻¹) g1 + ecMul x g2) =
      ecMul a1 g1 + ecMul (x ^ 2) (ecMul a1 g2) +
      ecMul ((x⁻¹) ^ 2) (ecMul a2 g1) + ecMul a2 g2 := by
  rw [ecMul_add_point, ecMul_add _ (ord_ecMul hg1 _), ecMul_add _ (ord_ecMul hg2 _)]
  rw [← ecMul_mul g1 hg1, ← ecMul_mul g1 hg1, ← ecMul_mul g2 hg2, ← ecMul_mul g2 hg2]
  rw [← ecMul_mul g2 hg2, ← ecMul_mul g1 hg1]
  have h1 : x * a1 * x⁻¹ = a1 := by field_simp [hx]
  have h2 : x * a1 * x = x ^ 2 * a1 := by ring
  have h3 : x⁻¹ * a2 * x⁻¹ = (x⁻¹) ^ 2 * a2 := by ring
  have h4 : x⁻¹ * a2 * x = a2 := by field_simp [hx]
  rw [h1, h2, h3, h4]
  abel

theorem fold_term_b (x : ZMod r) (hx : x ≠ 0) (b1 b2 : ZMod r) (h1 h2 : G)
    (hh1 : r • h1 = 0) (hh2 : r • h2 = 0) :
    ecMul (x⁻¹ * b1 + x * b2) (ecMul x h1 + ecMul (x⁻¹) h2) =
      ecMul b1 h1 + ecMul ((x⁻¹) ^ 2) (ecMul b1 h2) +
      ecMul (x ^ 2) (ecMul b2 h1) + ecMul b2 h2 := by
  rw [ecMul_add_point, ecMul_add _ (ord_ecMul hh1 _), ecMul_add _ (ord_ecMul hh2 _)]
  rw [← ecMul_mul h1 hh1, ← ecMul_mul h1 hh1, ← ecMul_mul h2 hh2, ← ecMul_mul h2 hh2]
  rw [← ecMul_mul h2 hh2, ← ecMul_mul h1 hh1]
  have h1' : x⁻¹ * b1 * x = b1 := by field_simp [hx]
  have h2' : x⁻¹ * b1 * x⁻¹ = (x⁻¹) ^ 2 * b1 := by ring
  have h3' : x * b2 * x = x ^ 2 * b2 := by ring
  have h4' : x * b2 * x⁻¹ = b2 := by field_simp [hx]
  rw [h1', h2', h3', h4']
  abel

/-- **Exact Single-Round IPA Commitment Folding Invariant**:
`ipaCommit g' h' u a' b' = [x^2]L + P + [(x⁻¹)^2]R`. -/
theorem ipa_commitment_fold {m : ℕ} (x : ZMod r) (hx : x ≠ 0)
    (g h : Fin (m + m) → G) (u : G)
    (hordG : ∀ i, r • g i = 0) (hordH : ∀ i, r • h i = 0) (hordU : r • u = 0)
    (a b : Fin (m + m) → ZMod r) :
    ipaCommit (foldG x g) (foldH x h) u (foldA x a) (foldB x b) =
      ecMul (x ^ 2) (ipaL g h u a b) + ipaCommit g h u a b + ecMul ((x⁻¹) ^ 2) (ipaR g h u a b) := by
  unfold ipaCommit pedCommit
  rw [ipa_inner_product_fold x hx a b]
  rw [ecMul_add u hordU, ecMul_add u hordU, ecMul_mul u hordU, ecMul_mul u hordU]
  unfold foldG foldH foldA foldB ipaL ipaR
  rw [sum_halves (fun i => ecMul (a i) (g i)), sum_halves (fun i => ecMul (b i) (h i))]
  have hA : ∑ i : Fin m, ecMul (x * halfL a i + x⁻¹ * halfR a i)
        (ecMul (x⁻¹) (halfL g i) + ecMul x (halfR g i)) =
      (∑ i : Fin m, ecMul (halfL a i) (halfL g i)) +
      ecMul (x ^ 2) (∑ i : Fin m, ecMul (halfL a i) (halfR g i)) +
      ecMul ((x⁻¹) ^ 2) (∑ i : Fin m, ecMul (halfR a i) (halfL g i)) +
      (∑ i : Fin m, ecMul (halfR a i) (halfR g i)) := by
    rw [ecMul_sum_points, ecMul_sum_points, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact fold_term_a x hx (halfL a i) (halfR a i) (halfL g i) (halfR g i)
      (hordG _) (hordG _)
  have hB : ∑ i : Fin m, ecMul (x⁻¹ * halfL b i + x * halfR b i)
        (ecMul x (halfL h i) + ecMul (x⁻¹) (halfR h i)) =
      (∑ i : Fin m, ecMul (halfL b i) (halfL h i)) +
      ecMul ((x⁻¹) ^ 2) (∑ i : Fin m, ecMul (halfL b i) (halfR h i)) +
      ecMul (x ^ 2) (∑ i : Fin m, ecMul (halfR b i) (halfL h i)) +
      (∑ i : Fin m, ecMul (halfR b i) (halfR h i)) := by
    rw [ecMul_sum_points, ecMul_sum_points, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact fold_term_b x hx (halfL b i) (halfR b i) (halfL h i) (halfR h i)
      (hordH _) (hordH _)
  rw [hA, hB]
  simp only [ecMul_add_point, halfL, halfR]
  abel

end IPASingleRound

/-! ## 3. Recursive `k`-Round `2^k -> 1` Prover `ipaRun`, Verifier Fold `ipaFoldTarget`, and Completeness -/

section IPARecursive

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- IPA folding state of length `n`, bundling generators, prime-order proofs, and witness vectors. -/
structure IPAState (r : ℕ) (G : Type*) [AddCommGroup G] (n : ℕ) where
  g : Fin n → G
  h : Fin n → G
  ordG : ∀ i : Fin n, r • g i = 0
  ordH : ∀ i : Fin n, r • h i = 0
  a : Fin n → ZMod r
  b : Fin n → ZMod r

def IPAState.cast {n n' : ℕ} (heq : n = n') (st : IPAState r G n) : IPAState r G n' :=
  heq ▸ st

theorem ipaCommit_cast {n n' : ℕ} (heq : n = n') (st : IPAState r G n) (u : G) :
    ipaCommit (st.cast heq).g (st.cast heq).h u (st.cast heq).a (st.cast heq).b =
      ipaCommit st.g st.h u st.a st.b := by
  subst heq
  rfl

/-- Single folding step on an `IPAState` of length `m + m`. -/
def ipaStep {m : ℕ} (x : ZMod r) (st : IPAState r G (m + m)) : IPAState r G m where
  g := foldG x st.g
  h := foldH x st.h
  ordG := foldG_ord x st.g st.ordG
  ordH := foldH_ord x st.h st.ordH
  a := foldA x st.a
  b := foldB x st.b

/-- Output of the `k`-round recursive IPA prover: final length-1 state plus `k` pairs `(L_j, R_j)`
(`2 * k` cross-term group elements, `O(log n)` proof size for `n = 2^k`). -/
structure IPAProof (r : ℕ) (G : Type*) [AddCommGroup G] (k : ℕ) where
  finalState : IPAState r G 1
  crossTerms : List (G × G)
  crossTerms_length : crossTerms.length = k

/-- Recursive `k`-round IPA prover `ipaRun` folding a length-`2^k` instance down to length `1`
using `k` challenges `xs : Fin k → ZMod r`, emitting exactly `k` pairs `(L_j, R_j)` (`2 * k` group elements). -/
def ipaRun (u : G) :
    ∀ (k : ℕ), IPAState r G (2 ^ k) → (Fin k → ZMod r) → IPAProof r G k
  | 0, st, _ =>
      { finalState := st.cast (by simp : 2 ^ 0 = 1)
        crossTerms := []
        crossTerms_length := rfl }
  | k + 1, st, xs =>
      let stc : IPAState r G (2 ^ k + 2 ^ k) :=
        st.cast (by rw [pow_succ, mul_two] : 2 ^ (k + 1) = 2 ^ k + 2 ^ k)
      let L := ipaL stc.g stc.h u stc.a stc.b
      let R := ipaR stc.g stc.h u stc.a stc.b
      let recRes := ipaRun u k (ipaStep (xs 0) stc) (fun i => xs i.succ)
      { finalState := recRes.finalState
        crossTerms := (L, R) :: recRes.crossTerms
        crossTerms_length := by simp [recRes.crossTerms_length] }

/-- Proof size theorem: `ipaRun` emits exactly `2 * k` cross-term group elements
(`k` pairs `(L_j, R_j)`). -/
theorem ipaRun_proof_group_elements (u : G) (k : ℕ) (st : IPAState r G (2 ^ k))
    (xs : Fin k → ZMod r) :
    2 * (ipaRun u k st xs).crossTerms.length = 2 * k := by
  rw [(ipaRun u k st xs).crossTerms_length]

/-- Verifier target folding `ipaFoldTarget`: folds initial commitment `P` through `k` pairs
`(L_j, R_j)` and challenges `xs`. -/
def ipaFoldTarget : ∀ (k : ℕ), G → List (G × G) → (Fin k → ZMod r) → G
  | 0, P, _, _ => P
  | k + 1, P, (L, R) :: rest, xs =>
      ipaFoldTarget k (ecMul (xs 0 ^ 2) L + P + ecMul ((xs 0)⁻¹ ^ 2) R) rest (fun i => xs i.succ)
  | _ + 1, P, [], _ => P

/-- **Recursive `k`-Round `2^k -> 1` IPA Completeness**:
for arbitrary `k` and any nonzero challenges `xs : Fin k → ZMod r`, the final length-1
commitment produced by `ipaRun` equals the verifier-folded target `ipaFoldTarget`. -/
theorem ipa_recursive_completeness (u : G) (hordU : r • u = 0) :
    ∀ (k : ℕ) (st : IPAState r G (2 ^ k)) (xs : Fin k → ZMod r),
      (∀ i : Fin k, xs i ≠ 0) →
      let pf := ipaRun u k st xs
      let P0 := ipaCommit st.g st.h u st.a st.b
      ipaCommit pf.finalState.g pf.finalState.h u pf.finalState.a pf.finalState.b =
        ipaFoldTarget k P0 pf.crossTerms xs
  | 0, st, xs, _ => by
      dsimp only [ipaRun, ipaFoldTarget]
      exact ipaCommit_cast (by simp : 2 ^ 0 = 1) st u
  | k + 1, st, xs, hxs => by
      let stc : IPAState r G (2 ^ k + 2 ^ k) :=
        st.cast (by rw [pow_succ, mul_two] : 2 ^ (k + 1) = 2 ^ k + 2 ^ k)
      let st1 : IPAState r G (2 ^ k) := ipaStep (xs 0) stc
      have h0 : xs 0 ≠ 0 := hxs 0
      have htail : ∀ i : Fin k, (fun j : Fin k => xs j.succ) i ≠ 0 := fun i => hxs i.succ
      have hstep : ipaCommit st1.g st1.h u st1.a st1.b =
          ecMul (xs 0 ^ 2) (ipaL stc.g stc.h u stc.a stc.b) +
          ipaCommit st.g st.h u st.a st.b +
          ecMul ((xs 0)⁻¹ ^ 2) (ipaR stc.g stc.h u stc.a stc.b) := by
        have h1 := ipa_commitment_fold (xs 0) h0 stc.g stc.h u stc.ordG stc.ordH hordU stc.a stc.b
        rw [ipaCommit_cast (by rw [pow_succ, mul_two]) st u] at h1
        exact h1
      have ih := ipa_recursive_completeness u hordU k st1 (fun i => xs i.succ) htail
      dsimp only [ipaRun, ipaFoldTarget]
      rw [← hstep]
      exact ih

end IPARecursive

/-! ## 4. Laurent-Vandermonde 3×3 Inverse, Quadratic/Cubic Vanishing & 4-Challenge Special Soundness -/

section SpecialSoundness

variable {r : ℕ} [Fact (Nat.Prime r)]

/-! ### 4a. Closed-Form 3×3 Laurent-Vandermonde Inverse Weights for `[s_j, 1, s_j⁻¹]` -/

/-- Closed-form 3×3 Laurent-Vandermonde inverse row extracting the `s_j` (`L`) component. -/
def lvWeightL (s0 s1 s2 : ZMod r) : Fin 3 → ZMod r
  | ⟨0, _⟩ => s0 / ((s0 - s1) * (s0 - s2))
  | ⟨1, _⟩ => s1 / ((s1 - s0) * (s1 - s2))
  | ⟨2, _⟩ => s2 / ((s2 - s0) * (s2 - s1))

/-- Closed-form 3×3 Laurent-Vandermonde inverse row extracting the `1` (`P`) component. -/
def lvWeightP (s0 s1 s2 : ZMod r) : Fin 3 → ZMod r
  | ⟨0, _⟩ => -(s0 * (s1 + s2)) / ((s0 - s1) * (s0 - s2))
  | ⟨1, _⟩ => -(s1 * (s0 + s2)) / ((s1 - s0) * (s1 - s2))
  | ⟨2, _⟩ => -(s2 * (s0 + s1)) / ((s2 - s0) * (s2 - s1))

/-- Closed-form 3×3 Laurent-Vandermonde inverse row extracting the `s_j⁻¹` (`R`) component. -/
def lvWeightR (s0 s1 s2 : ZMod r) : Fin 3 → ZMod r
  | ⟨0, _⟩ => (s0 * s1 * s2) / ((s0 - s1) * (s0 - s2))
  | ⟨1, _⟩ => (s1 * s0 * s2) / ((s1 - s0) * (s1 - s2))
  | ⟨2, _⟩ => (s2 * s0 * s1) / ((s2 - s0) * (s2 - s1))

/-- Exact 3×3 Laurent-Vandermonde inverse identities for `lvWeightL`:
`∑ wL_j * [s_j, 1, s_j⁻¹] = [1, 0, 0]`. -/
theorem lvWeightL_inv (s0 s1 s2 : ZMod r)
    (hs0 : s0 ≠ 0) (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0)
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2) :
    let w := lvWeightL s0 s1 s2
    (w 0 * s0 + w 1 * s1 + w 2 * s2 = 1) ∧
    (w 0 + w 1 + w 2 = 0) ∧
    (w 0 * s0⁻¹ + w 1 * s1⁻¹ + w 2 * s2⁻¹ = 0) := by
  have d01 : s0 - s1 ≠ 0 := sub_ne_zero.mpr h01
  have d02 : s0 - s2 ≠ 0 := sub_ne_zero.mpr h02
  have d10 : s1 - s0 ≠ 0 := sub_ne_zero.mpr h01.symm
  have d12 : s1 - s2 ≠ 0 := sub_ne_zero.mpr h12
  have d20 : s2 - s0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have d21 : s2 - s1 ≠ 0 := sub_ne_zero.mpr h12.symm
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [lvWeightL]; field_simp [d01, d02, d10, d12, d20, d21]; ring
  · dsimp only [lvWeightL]; field_simp [d01, d02, d10, d12, d20, d21]; ring
  · dsimp only [lvWeightL]; field_simp [hs0, hs1, hs2, d01, d02, d10, d12, d20, d21]; ring

/-- Exact 3×3 Laurent-Vandermonde inverse identities for `lvWeightP`:
`∑ wP_j * [s_j, 1, s_j⁻¹] = [0, 1, 0]`. -/
theorem lvWeightP_inv (s0 s1 s2 : ZMod r)
    (hs0 : s0 ≠ 0) (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0)
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2) :
    let w := lvWeightP s0 s1 s2
    (w 0 * s0 + w 1 * s1 + w 2 * s2 = 0) ∧
    (w 0 + w 1 + w 2 = 1) ∧
    (w 0 * s0⁻¹ + w 1 * s1⁻¹ + w 2 * s2⁻¹ = 0) := by
  have d01 : s0 - s1 ≠ 0 := sub_ne_zero.mpr h01
  have d02 : s0 - s2 ≠ 0 := sub_ne_zero.mpr h02
  have d10 : s1 - s0 ≠ 0 := sub_ne_zero.mpr h01.symm
  have d12 : s1 - s2 ≠ 0 := sub_ne_zero.mpr h12
  have d20 : s2 - s0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have d21 : s2 - s1 ≠ 0 := sub_ne_zero.mpr h12.symm
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [lvWeightP]; field_simp [d01, d02, d10, d12, d20, d21]; ring
  · dsimp only [lvWeightP]; field_simp [d01, d02, d10, d12, d20, d21]; ring
  · dsimp only [lvWeightP]; field_simp [hs0, hs1, hs2, d01, d02, d10, d12, d20, d21]; ring

/-- Exact 3×3 Laurent-Vandermonde inverse identities for `lvWeightR`:
`∑ wR_j * [s_j, 1, s_j⁻¹] = [0, 0, 1]`. -/
theorem lvWeightR_inv (s0 s1 s2 : ZMod r)
    (hs0 : s0 ≠ 0) (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0)
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2) :
    let w := lvWeightR s0 s1 s2
    (w 0 * s0 + w 1 * s1 + w 2 * s2 = 0) ∧
    (w 0 + w 1 + w 2 = 0) ∧
    (w 0 * s0⁻¹ + w 1 * s1⁻¹ + w 2 * s2⁻¹ = 1) := by
  have d01 : s0 - s1 ≠ 0 := sub_ne_zero.mpr h01
  have d02 : s0 - s2 ≠ 0 := sub_ne_zero.mpr h02
  have d10 : s1 - s0 ≠ 0 := sub_ne_zero.mpr h01.symm
  have d12 : s1 - s2 ≠ 0 := sub_ne_zero.mpr h12
  have d20 : s2 - s0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have d21 : s2 - s1 ≠ 0 := sub_ne_zero.mpr h12.symm
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [lvWeightR]; field_simp [d01, d02, d10, d12, d20, d21]; ring
  · dsimp only [lvWeightR]; field_simp [d01, d02, d10, d12, d20, d21]; ring
  · dsimp only [lvWeightR]; field_simp [hs0, hs1, hs2, d01, d02, d10, d12, d20, d21]; ring

/-! ### 4b. Prime-Field Quadratic (3-Point) & Cubic (4-Point) Vanishing Lemmas -/

/-- **Prime-Field Quadratic (3-Point) Vanishing Lemma**:
if `c2 * s^2 + c1 * s + c0 = 0` at 3 pairwise distinct points `s0, s1, s2 ∈ ZMod r`,
then `c2 = 0 ∧ c1 = 0 ∧ c0 = 0`. -/
theorem quadratic_vanish_three_points (c2 c1 c0 s0 s1 s2 : ZMod r)
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2)
    (e0 : c2 * s0 ^ 2 + c1 * s0 + c0 = 0)
    (e1 : c2 * s1 ^ 2 + c1 * s1 + c0 = 0)
    (e2 : c2 * s2 ^ 2 + c1 * s2 + c0 = 0) :
    c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  have d01 : s0 - s1 ≠ 0 := sub_ne_zero.mpr h01
  have d02 : s0 - s2 ≠ 0 := sub_ne_zero.mpr h02
  have d12 : s1 - s2 ≠ 0 := sub_ne_zero.mpr h12
  have eq01 : c2 * (s0 + s1) + c1 = 0 := by
    have h : (s0 - s1) * (c2 * (s0 + s1) + c1) = 0 := by linear_combination e0 - e1
    exact (mul_eq_zero.mp h).resolve_left d01
  have eq02 : c2 * (s0 + s2) + c1 = 0 := by
    have h : (s0 - s2) * (c2 * (s0 + s2) + c1) = 0 := by linear_combination e0 - e2
    exact (mul_eq_zero.mp h).resolve_left d02
  have hc2 : c2 = 0 := by
    have h : (s1 - s2) * c2 = 0 := by linear_combination eq01 - eq02
    exact (mul_eq_zero.mp h).resolve_left d12
  have hc1 : c1 = 0 := by rw [hc2] at eq01; linear_combination eq01
  have hc0 : c0 = 0 := by rw [hc2, hc1] at e0; linear_combination e0
  exact ⟨hc2, hc1, hc0⟩

/-- **Prime-Field Cubic (4-Point) Vanishing Lemma**:
if `c3 * s^3 + c2 * s^2 + c1 * s + c0 = 0` at 4 pairwise distinct points `s0, s1, s2, s3 ∈ ZMod r`,
then `c3 = 0 ∧ c2 = 0 ∧ c1 = 0 ∧ c0 = 0`. -/
theorem cubic_vanish_four_points (c3 c2 c1 c0 s0 s1 s2 s3 : ZMod r)
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h03 : s0 ≠ s3)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3)
    (e0 : c3 * s0 ^ 3 + c2 * s0 ^ 2 + c1 * s0 + c0 = 0)
    (e1 : c3 * s1 ^ 3 + c2 * s1 ^ 2 + c1 * s1 + c0 = 0)
    (e2 : c3 * s2 ^ 3 + c2 * s2 ^ 2 + c1 * s2 + c0 = 0)
    (e3 : c3 * s3 ^ 3 + c2 * s3 ^ 2 + c1 * s3 + c0 = 0) :
    c3 = 0 ∧ c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  have d01 : s0 - s1 ≠ 0 := sub_ne_zero.mpr h01
  have d02 : s0 - s2 ≠ 0 := sub_ne_zero.mpr h02
  have d03 : s0 - s3 ≠ 0 := sub_ne_zero.mpr h03
  have q1 : c3 * s1 ^ 2 + (c3 * s0 + c2) * s1 + (c3 * s0 ^ 2 + c2 * s0 + c1) = 0 := by
    have h : (s0 - s1) * (c3 * s1 ^ 2 + (c3 * s0 + c2) * s1 + (c3 * s0 ^ 2 + c2 * s0 + c1)) = 0 := by
      linear_combination e0 - e1
    exact (mul_eq_zero.mp h).resolve_left d01
  have q2 : c3 * s2 ^ 2 + (c3 * s0 + c2) * s2 + (c3 * s0 ^ 2 + c2 * s0 + c1) = 0 := by
    have h : (s0 - s2) * (c3 * s2 ^ 2 + (c3 * s0 + c2) * s2 + (c3 * s0 ^ 2 + c2 * s0 + c1)) = 0 := by
      linear_combination e0 - e2
    exact (mul_eq_zero.mp h).resolve_left d02
  have q3 : c3 * s3 ^ 2 + (c3 * s0 + c2) * s3 + (c3 * s0 ^ 2 + c2 * s0 + c1) = 0 := by
    have h : (s0 - s3) * (c3 * s3 ^ 2 + (c3 * s0 + c2) * s3 + (c3 * s0 ^ 2 + c2 * s0 + c1)) = 0 := by
      linear_combination e0 - e3
    exact (mul_eq_zero.mp h).resolve_left d03
  have ⟨hc3, hq1, hq0⟩ := quadratic_vanish_three_points
    c3 (c3 * s0 + c2) (c3 * s0 ^ 2 + c2 * s0 + c1) s1 s2 s3 h12 h13 h23 q1 q2 q3
  have hc2 : c2 = 0 := by rw [hc3] at hq1; linear_combination hq1
  have hc1 : c1 = 0 := by rw [hc3, hc2] at hq0; linear_combination hq0
  have hc0 : c0 = 0 := by rw [hc3, hc2, hc1] at e0; linear_combination e0
  exact ⟨hc3, hc2, hc1, hc0⟩

/-! ### 4c. Full 4-Challenge Bulletproofs Special-Soundness Dichotomy -/

variable {G : Type*} [AddCommGroup G]

/-- A non-trivial discrete-log relation among the IPA generators `(g, h, u)`. -/
def IsIPADLogRelation {n : ℕ} (g h : Fin n → G) (u : G)
    (da db : Fin n → ZMod r) (dc : ZMod r) : Prop :=
  (da ≠ 0 ∨ db ≠ 0 ∨ dc ≠ 0) ∧ pedCommit g h u da db dc = 0

/-- Linear combination of `pedCommit` across 3 transcripts with weights `w : Fin 3 → ZMod r`. -/
theorem pedCommit_lincomb3 {n : ℕ} (g h : Fin n → G) (u : G)
    (hordG : ∀ i, r • g i = 0) (hordH : ∀ i, r • h i = 0) (hordU : r • u = 0)
    (w : Fin 3 → ZMod r)
    (A B : Fin 3 → Fin n → ZMod r) (C : Fin 3 → ZMod r) :
    ecMul (w 0) (pedCommit g h u (A 0) (B 0) (C 0)) +
    ecMul (w 1) (pedCommit g h u (A 1) (B 1) (C 1)) +
    ecMul (w 2) (pedCommit g h u (A 2) (B 2) (C 2)) =
      pedCommit g h u
        (fun i => w 0 * A 0 i + w 1 * A 1 i + w 2 * A 2 i)
        (fun i => w 0 * B 0 i + w 1 * B 1 i + w 2 * B 2 i)
        (w 0 * C 0 + w 1 * C 1 + w 2 * C 2) := by
  unfold pedCommit
  simp only [ecMul_add_point, ecMul_sum_points]
  have hG : (∑ i : Fin n, ecMul (w 0) (ecMul (A 0 i) (g i))) +
      (∑ i : Fin n, ecMul (w 1) (ecMul (A 1 i) (g i))) +
      (∑ i : Fin n, ecMul (w 2) (ecMul (A 2 i) (g i))) =
      ∑ i : Fin n, ecMul (w 0 * A 0 i + w 1 * A 1 i + w 2 * A 2 i) (g i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [ecMul_add _ (hordG i), ecMul_add _ (hordG i), ecMul_mul _ (hordG i),
      ecMul_mul _ (hordG i), ecMul_mul _ (hordG i)]
  have hH : (∑ i : Fin n, ecMul (w 0) (ecMul (B 0 i) (h i))) +
      (∑ i : Fin n, ecMul (w 1) (ecMul (B 1 i) (h i))) +
      (∑ i : Fin n, ecMul (w 2) (ecMul (B 2 i) (h i))) =
      ∑ i : Fin n, ecMul (w 0 * B 0 i + w 1 * B 1 i + w 2 * B 2 i) (h i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [ecMul_add _ (hordH i), ecMul_add _ (hordH i), ecMul_mul _ (hordH i),
      ecMul_mul _ (hordH i), ecMul_mul _ (hordH i)]
  have hU : ecMul (w 0) (ecMul (C 0) u) + ecMul (w 1) (ecMul (C 1) u) + ecMul (w 2) (ecMul (C 2) u) =
      ecMul (w 0 * C 0 + w 1 * C 1 + w 2 * C 2) u := by
    rw [ecMul_add _ hordU, ecMul_add _ hordU, ecMul_mul _ hordU, ecMul_mul _ hordU,
      ecMul_mul _ hordU]
  rw [← hG, ← hH, ← hU]
  abel

/-- Unfolding a folded commitment `ipaCommit (foldG x g) (foldH x h) u a' b'` back into the
original basis `(g, h, u)`. -/
theorem folded_ipaCommit_eq_pedCommit {m : ℕ} (x : ZMod r)
    (g h : Fin (m + m) → G) (u : G)
    (hordG : ∀ i, r • g i = 0) (hordH : ∀ i, r • h i = 0)
    (a' b' : Fin m → ZMod r) :
    ipaCommit (foldG x g) (foldH x h) u a' b' =
      pedCommit g h u
        (joinHalves (fun i => x⁻¹ * a' i) (fun i => x * a' i))
        (joinHalves (fun i => x * b' i) (fun i => x⁻¹ * b' i))
        (ip a' b') := by
  unfold ipaCommit pedCommit foldG foldH
  rw [sum_halves (fun i => ecMul (joinHalves (fun j => x⁻¹ * a' j) (fun j => x * a' j) i) (g i))]
  rw [sum_halves (fun i => ecMul (joinHalves (fun j => x * b' j) (fun j => x⁻¹ * b' j) i) (h i))]
  have hA : ∑ i : Fin m, ecMul (a' i) (ecMul (x⁻¹) (halfL g i) + ecMul x (halfR g i)) =
      (∑ i : Fin m, halfL (fun k => ecMul (joinHalves (fun j => x⁻¹ * a' j) (fun j => x * a' j) k) (g k)) i) +
      (∑ i : Fin m, halfR (fun k => ecMul (joinHalves (fun j => x⁻¹ * a' j) (fun j => x * a' j) k) (g k)) i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [halfL, halfR, joinHalves, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    rw [ecMul_add_point, ← ecMul_mul _ (hordG _), ← ecMul_mul _ (hordG _),
      mul_comm (a' i) (x⁻¹), mul_comm (a' i) x]
  have hB : ∑ i : Fin m, ecMul (b' i) (ecMul x (halfL h i) + ecMul (x⁻¹) (halfR h i)) =
      (∑ i : Fin m, halfL (fun k => ecMul (joinHalves (fun j => x * b' j) (fun j => x⁻¹ * b' j) k) (h k)) i) +
      (∑ i : Fin m, halfR (fun k => ecMul (joinHalves (fun j => x * b' j) (fun j => x⁻¹ * b' j) k) (h k)) i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [halfL, halfR, joinHalves, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    rw [ecMul_add_point, ← ecMul_mul _ (hordH _), ← ecMul_mul _ (hordH _),
      mul_comm (b' i) x, mul_comm (b' i) (x⁻¹)]
  rw [hA, hB]

theorem pedCommit_sub {n : ℕ} (g h : Fin n → G) (u : G)
    (hordG : ∀ i, r • g i = 0) (hordH : ∀ i, r • h i = 0) (hordU : r • u = 0)
    (a1 a2 b1 b2 : Fin n → ZMod r) (c1 c2 : ZMod r) :
    pedCommit g h u (fun i => a1 i - a2 i) (fun i => b1 i - b2 i) (c1 - c2) =
      pedCommit g h u a1 b1 c1 - pedCommit g h u a2 b2 c2 := by
  unfold pedCommit
  have hG : ∑ i : Fin n, ecMul (a1 i - a2 i) (g i) =
      (∑ i : Fin n, ecMul (a1 i) (g i)) - (∑ i : Fin n, ecMul (a2 i) (g i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ecMul_sub (g i) (hordG i) (a1 i) (a2 i))
  have hH : ∑ i : Fin n, ecMul (b1 i - b2 i) (h i) =
      (∑ i : Fin n, ecMul (b1 i) (h i)) - (∑ i : Fin n, ecMul (b2 i) (h i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ecMul_sub (h i) (hordH i) (b1 i) (b2 i))
  rw [hG, hH, ecMul_sub u hordU]
  abel

/-- **Full 4-Challenge Bulletproofs Special-Soundness Dichotomy**:
given any commitment `P` and cross terms `L, R` in the prime-order subgroup (`r • P = r • L = r • R = 0`),
generators `(g, h, u)` of order dividing `r`, and 4 accepting folded transcripts
`(x_j, a'_j, b'_j)` (`j : Fin 4`) with nonzero challenges `x_j ≠ 0` whose squares `s_j = x_j^2`
are pairwise distinct:
EITHER the explicitly extracted `(a_P, b_P)` is a valid IPA opening `ipaCommit g h u a_P b_P = P`,
OR there exists an explicit non-trivial discrete-log relation among `(g, h, u)`. -/
theorem bulletproofs_4challenge_special_soundness {m : ℕ}
    (g h : Fin (m + m) → G) (u P L R : G)
    (hordG : ∀ i, r • g i = 0) (hordH : ∀ i, r • h i = 0) (hordU : r • u = 0)
    (hordP : r • P = 0) (hordL : r • L = 0) (hordR : r • R = 0)
    (x : Fin 4 → ZMod r) (hx : ∀ j : Fin 4, x j ≠ 0)
    (hsq_inj : ∀ j1 j2 : Fin 4, j1 ≠ j2 → x j1 ^ 2 ≠ x j2 ^ 2)
    (a' b' : Fin 4 → Fin m → ZMod r)
    (hacc : ∀ j : Fin 4,
      ipaCommit (foldG (x j) g) (foldH (x j) h) u (a' j) (b' j) =
        ecMul (x j ^ 2) L + P + ecMul ((x j)⁻¹ ^ 2) R) :
    (∃ (aP bP : Fin (m + m) → ZMod r), ipaCommit g h u aP bP = P) ∨
    (∃ (da db : Fin (m + m) → ZMod r) (dc : ZMod r), IsIPADLogRelation g h u da db dc) := by
  let s : Fin 4 → ZMod r := fun j => x j ^ 2
  have hs_ne : ∀ j : Fin 4, s j ≠ 0 := fun j => pow_ne_zero 2 (hx j)
  have hs01 : s 0 ≠ s 1 := hsq_inj 0 1 (by decide)
  have hs02 : s 0 ≠ s 2 := hsq_inj 0 2 (by decide)
  have hs03 : s 0 ≠ s 3 := hsq_inj 0 3 (by decide)
  have hs12 : s 1 ≠ s 2 := hsq_inj 1 2 (by decide)
  have hs13 : s 1 ≠ s 3 := hsq_inj 1 3 (by decide)
  have hs23 : s 2 ≠ s 3 := hsq_inj 2 3 (by decide)
  -- Unfolded basis representations of the 4 accepting transcripts
  let A : Fin 4 → Fin (m + m) → ZMod r :=
    fun j => joinHalves (fun i => (x j)⁻¹ * a' j i) (fun i => x j * a' j i)
  let B : Fin 4 → Fin (m + m) → ZMod r :=
    fun j => joinHalves (fun i => x j * b' j i) (fun i => (x j)⁻¹ * b' j i)
  let C : Fin 4 → ZMod r := fun j => ip (a' j) (b' j)
  have htr : ∀ j : Fin 4,
      pedCommit g h u (A j) (B j) (C j) = ecMul (s j) L + P + ecMul ((s j)⁻¹) R := by
    intro j
    have h1 := folded_ipaCommit_eq_pedCommit (x j) g h u hordG hordH (a' j) (b' j)
    have hinv2 : (x j)⁻¹ ^ 2 = (s j)⁻¹ := by
      dsimp only [s]; rw [inv_pow]
    rw [← h1, hacc j, hinv2]
  -- Extract explicit (g, h, u)-representations of L, P, R via 3x3 Laurent-Vandermonde inverse
  let wL := lvWeightL (s 0) (s 1) (s 2)
  let wP := lvWeightP (s 0) (s 1) (s 2)
  let wR := lvWeightR (s 0) (s 1) (s 2)
  let A3 : Fin 3 → Fin (m + m) → ZMod r := fun k => A ⟨k.1, by omega⟩
  let B3 : Fin 3 → Fin (m + m) → ZMod r := fun k => B ⟨k.1, by omega⟩
  let C3 : Fin 3 → ZMod r := fun k => C ⟨k.1, by omega⟩
  let aL : Fin (m + m) → ZMod r := fun i => wL 0 * A3 0 i + wL 1 * A3 1 i + wL 2 * A3 2 i
  let bL : Fin (m + m) → ZMod r := fun i => wL 0 * B3 0 i + wL 1 * B3 1 i + wL 2 * B3 2 i
  let cL : ZMod r := wL 0 * C3 0 + wL 1 * C3 1 + wL 2 * C3 2
  let aP : Fin (m + m) → ZMod r := fun i => wP 0 * A3 0 i + wP 1 * A3 1 i + wP 2 * A3 2 i
  let bP : Fin (m + m) → ZMod r := fun i => wP 0 * B3 0 i + wP 1 * B3 1 i + wP 2 * B3 2 i
  let cP : ZMod r := wP 0 * C3 0 + wP 1 * C3 1 + wP 2 * C3 2
  let aR : Fin (m + m) → ZMod r := fun i => wR 0 * A3 0 i + wR 1 * A3 1 i + wR 2 * A3 2 i
  let bR : Fin (m + m) → ZMod r := fun i => wR 0 * B3 0 i + wR 1 * B3 1 i + wR 2 * B3 2 i
  let cR : ZMod r := wR 0 * C3 0 + wR 1 * C3 1 + wR 2 * C3 2
  have hlin_eval : ∀ (w : Fin 3 → ZMod r),
      ecMul (w 0) (pedCommit g h u (A3 0) (B3 0) (C3 0)) +
      ecMul (w 1) (pedCommit g h u (A3 1) (B3 1) (C3 1)) +
      ecMul (w 2) (pedCommit g h u (A3 2) (B3 2) (C3 2)) =
        ecMul (w 0 * s 0 + w 1 * s 1 + w 2 * s 2) L +
        ecMul (w 0 + w 1 + w 2) P +
        ecMul (w 0 * (s 0)⁻¹ + w 1 * (s 1)⁻¹ + w 2 * (s 2)⁻¹) R := by
    intro w
    change ecMul (w 0) (pedCommit g h u (A 0) (B 0) (C 0)) +
      ecMul (w 1) (pedCommit g h u (A 1) (B 1) (C 1)) +
      ecMul (w 2) (pedCommit g h u (A 2) (B 2) (C 2)) = _
    rw [htr 0, htr 1, htr 2]
    simp only [ecMul_add_point]
    rw [ecMul_add L hordL, ecMul_add L hordL, ecMul_add P hordP, ecMul_add P hordP,
      ecMul_add R hordR, ecMul_add R hordR]
    rw [ecMul_mul L hordL, ecMul_mul L hordL, ecMul_mul L hordL,
      ecMul_mul R hordR, ecMul_mul R hordR, ecMul_mul R hordR]
    abel
  have hL_eq : pedCommit g h u aL bL cL = L := by
    rw [← pedCommit_lincomb3 g h u hordG hordH hordU wL A3 B3 C3, hlin_eval wL]
    have ⟨h1, h2, h3⟩ := lvWeightL_inv (s 0) (s 1) (s 2) (hs_ne 0) (hs_ne 1) (hs_ne 2) hs01 hs02 hs12
    rw [h1, h2, h3, ecMul_one, ecMul_zero, ecMul_zero]
    abel
  have hP_eq : pedCommit g h u aP bP cP = P := by
    rw [← pedCommit_lincomb3 g h u hordG hordH hordU wP A3 B3 C3, hlin_eval wP]
    have ⟨h1, h2, h3⟩ := lvWeightP_inv (s 0) (s 1) (s 2) (hs_ne 0) (hs_ne 1) (hs_ne 2) hs01 hs02 hs12
    rw [h1, h2, h3, ecMul_one, ecMul_zero, ecMul_zero]
    abel
  have hR_eq : pedCommit g h u aR bR cR = R := by
    rw [← pedCommit_lincomb3 g h u hordG hordH hordU wR A3 B3 C3, hlin_eval wR]
    have ⟨h1, h2, h3⟩ := lvWeightR_inv (s 0) (s 1) (s 2) (hs_ne 0) (hs_ne 1) (hs_ne 2) hs01 hs02 hs12
    rw [h1, h2, h3, ecMul_one, ecMul_zero, ecMul_zero]
    abel
  -- For every j : Fin 4, the combination s_j*L + P + s_j^-1*R equals pedCommit of combined coeffs
  let combA : Fin 4 → Fin (m + m) → ZMod r := fun j i => s j * aL i + aP i + (s j)⁻¹ * aR i
  let combB : Fin 4 → Fin (m + m) → ZMod r := fun j i => s j * bL i + bP i + (s j)⁻¹ * bR i
  let combC : Fin 4 → ZMod r := fun j => s j * cL + cP + (s j)⁻¹ * cR
  have hcomb_eq : ∀ j : Fin 4,
      pedCommit g h u (combA j) (combB j) (combC j) = pedCommit g h u (A j) (B j) (C j) := by
    intro j
    rw [htr j, ← hL_eq, ← hP_eq, ← hR_eq]
    have h1 := pedCommit_lincomb3 g h u hordG hordH hordU
      (fun k => match k with | ⟨0, _⟩ => s j | ⟨1, _⟩ => 1 | ⟨2, _⟩ => (s j)⁻¹)
      (fun k => match k with | ⟨0, _⟩ => aL | ⟨1, _⟩ => aP | ⟨2, _⟩ => aR)
      (fun k => match k with | ⟨0, _⟩ => bL | ⟨1, _⟩ => bP | ⟨2, _⟩ => bR)
      (fun k => match k with | ⟨0, _⟩ => cL | ⟨1, _⟩ => cP | ⟨2, _⟩ => cR)
    simp only [one_mul, ecMul_one] at h1
    exact h1.symm
  -- Dichotomy: either some transcript yields a coefficient mismatch (=> DLog relation) or all 4 match
  by_cases hmatch : ∀ j : Fin 4, combA j = A j ∧ combB j = B j ∧ combC j = C j
  · -- Case 1: All 4 transcripts agree coefficient-by-coefficient => prove cP = ip aP bP!
    left
    refine ⟨aP, bP, ?_⟩
    -- Prove aL_L = 0, aL_R = aP_L, aR_L = aP_R, aR_R = 0 via 4-point cubic vanishing
    have hA_struct : ∀ i : Fin m,
        halfL aL i = 0 ∧ halfR aL i = halfL aP i ∧ halfL aR i = halfR aP i ∧ halfR aR i = 0 := by
      intro i
      have hcub : ∀ j : Fin 4,
          halfL aL i * s j ^ 3 + (halfL aP i - halfR aL i) * s j ^ 2 +
          (halfL aR i - halfR aP i) * s j + (-halfR aR i) = 0 := by
        intro j
        have hAj := (hmatch j).1
        have hL_j : s j * halfL aL i + halfL aP i + (s j)⁻¹ * halfL aR i = (x j)⁻¹ * a' j i := by
          have := congrFun (congrArg halfL hAj) i
          simpa only [halfL, combA, A, joinHalves, Equiv.symm_apply_apply, Sum.elim_inl] using this
        have hR_j : s j * halfR aL i + halfR aP i + (s j)⁻¹ * halfR aR i = x j * a' j i := by
          have := congrFun (congrArg halfR hAj) i
          simpa only [halfR, combA, A, joinHalves, Equiv.symm_apply_apply, Sum.elim_inr] using this
        have hlink : s j * ((x j)⁻¹ * a' j i) = x j * a' j i := by
          dsimp only [s]; field_simp [hx j]
        have hsj : s j ≠ 0 := hs_ne j
        have hmul : s j * (s j * ((s j * halfL aL i + halfL aP i + (s j)⁻¹ * halfL aR i)) -
            (s j * halfR aL i + halfR aP i + (s j)⁻¹ * halfR aR i)) = 0 := by
          rw [hL_j, hR_j, hlink, sub_self, mul_zero]
        have hexp : s j * (s j * (s j * halfL aL i + halfL aP i + (s j)⁻¹ * halfL aR i) -
            (s j * halfR aL i + halfR aP i + (s j)⁻¹ * halfR aR i)) =
            halfL aL i * s j ^ 3 + (halfL aP i - halfR aL i) * s j ^ 2 +
            (halfL aR i - halfR aP i) * s j + (-halfR aR i) := by
          field_simp [hsj]; ring
        rw [← hexp]; exact hmul
      have ⟨hc3, hc2, hc1, hc0⟩ := cubic_vanish_four_points
        (halfL aL i) (halfL aP i - halfR aL i) (halfL aR i - halfR aP i) (-halfR aR i)
        (s 0) (s 1) (s 2) (s 3) hs01 hs02 hs03 hs12 hs13 hs23
        (hcub 0) (hcub 1) (hcub 2) (hcub 3)
      exact ⟨hc3, (sub_eq_zero.mp hc2).symm, sub_eq_zero.mp hc1, neg_eq_zero.mp hc0⟩
    -- Prove bL_R = 0, bL_L = bP_R, bR_R = bP_L, bR_L = 0 via 4-point cubic vanishing
    have hB_struct : ∀ i : Fin m,
        halfR bL i = 0 ∧ halfL bL i = halfR bP i ∧ halfR bR i = halfL bP i ∧ halfL bR i = 0 := by
      intro i
      have hcub : ∀ j : Fin 4,
          halfR bL i * s j ^ 3 + (halfR bP i - halfL bL i) * s j ^ 2 +
          (halfR bR i - halfL bP i) * s j + (-halfL bR i) = 0 := by
        intro j
        have hBj := (hmatch j).2.1
        have hL_j : s j * halfL bL i + halfL bP i + (s j)⁻¹ * halfL bR i = x j * b' j i := by
          have := congrFun (congrArg halfL hBj) i
          simpa only [halfL, combB, B, joinHalves, Equiv.symm_apply_apply, Sum.elim_inl] using this
        have hR_j : s j * halfR bL i + halfR bP i + (s j)⁻¹ * halfR bR i = (x j)⁻¹ * b' j i := by
          have := congrFun (congrArg halfR hBj) i
          simpa only [halfR, combB, B, joinHalves, Equiv.symm_apply_apply, Sum.elim_inr] using this
        have hlink : s j * ((x j)⁻¹ * b' j i) = x j * b' j i := by
          dsimp only [s]; field_simp [hx j]
        have hsj : s j ≠ 0 := hs_ne j
        have hmul : s j * (s j * (s j * halfR bL i + halfR bP i + (s j)⁻¹ * halfR bR i) -
            (s j * halfL bL i + halfL bP i + (s j)⁻¹ * halfL bR i)) = 0 := by
          rw [hR_j, hL_j, hlink, sub_self, mul_zero]
        have hexp : s j * (s j * (s j * halfR bL i + halfR bP i + (s j)⁻¹ * halfR bR i) -
            (s j * halfL bL i + halfL bP i + (s j)⁻¹ * halfL bR i)) =
            halfR bL i * s j ^ 3 + (halfR bP i - halfL bL i) * s j ^ 2 +
            (halfR bR i - halfL bP i) * s j + (-halfL bR i) := by
          field_simp [hsj]; ring
        rw [← hexp]; exact hmul
      have ⟨hc3, hc2, hc1, hc0⟩ := cubic_vanish_four_points
        (halfR bL i) (halfR bP i - halfL bL i) (halfR bR i - halfL bP i) (-halfL bR i)
        (s 0) (s 1) (s 2) (s 3) hs01 hs02 hs03 hs12 hs13 hs23
        (hcub 0) (hcub 1) (hcub 2) (hcub 3)
      exact ⟨hc3, (sub_eq_zero.mp hc2).symm, sub_eq_zero.mp hc1, neg_eq_zero.mp hc0⟩
    -- Therefore a' j = foldA (x j) aP and b' j = foldB (x j) bP for every j : Fin 4!
    have ha'_eq : ∀ j : Fin 4, a' j = foldA (x j) aP := by
      intro j
      funext i
      have hAj := (hmatch j).1
      have hL_j : s j * halfL aL i + halfL aP i + (s j)⁻¹ * halfL aR i = (x j)⁻¹ * a' j i := by
        have := congrFun (congrArg halfL hAj) i
        simpa only [halfL, combA, A, joinHalves, Equiv.symm_apply_apply, Sum.elim_inl] using this
      have ⟨ha1, _, ha3, _⟩ := hA_struct i
      rw [ha1, ha3] at hL_j
      unfold foldA
      have hx_ne : x j ≠ 0 := hx j
      have hmul := congrArg (fun z : ZMod r => x j * z) hL_j
      have hlhs : x j * (s j * 0 + halfL aP i + (s j)⁻¹ * halfR aP i) =
          x j * halfL aP i + (x j)⁻¹ * halfR aP i := by
        dsimp only [s]; field_simp [hx_ne]; ring
      have hrhs : x j * ((x j)⁻¹ * a' j i) = a' j i := by field_simp [hx_ne]
      rw [hlhs, hrhs] at hmul
      exact hmul.symm
    have hb'_eq : ∀ j : Fin 4, b' j = foldB (x j) bP := by
      intro j
      funext i
      have hBj := (hmatch j).2.1
      have hR_j : s j * halfR bL i + halfR bP i + (s j)⁻¹ * halfR bR i = (x j)⁻¹ * b' j i := by
        have := congrFun (congrArg halfR hBj) i
        simpa only [halfR, combB, B, joinHalves, Equiv.symm_apply_apply, Sum.elim_inr] using this
      have ⟨hb1, _, hb3, _⟩ := hB_struct i
      rw [hb1, hb3] at hR_j
      unfold foldB
      have hx_ne : x j ≠ 0 := hx j
      have hmul := congrArg (fun z : ZMod r => x j * z) hR_j
      have hlhs : x j * (s j * 0 + halfR bP i + (s j)⁻¹ * halfL bP i) =
          (x j)⁻¹ * halfL bP i + x j * halfR bP i := by
        dsimp only [s]; field_simp [hx_ne]; ring
      have hrhs : x j * ((x j)⁻¹ * b' j i) = b' j i := by field_simp [hx_ne]
      rw [hlhs, hrhs] at hmul
      exact hmul.symm
    -- Now compare C j = ip (a' j) (b' j) with combC j across 3 distinct squares s 0, s 1, s 2!
    have hquad : ∀ j : Fin 4,
        (cL - ip (halfL aP) (halfR bP)) * s j ^ 2 +
        (cP - ip aP bP) * s j +
        (cR - ip (halfR aP) (halfL bP)) = 0 := by
      intro j
      have hCj : s j * cL + cP + (s j)⁻¹ * cR = ip (a' j) (b' j) := (hmatch j).2.2
      rw [ha'_eq j, hb'_eq j, ipa_inner_product_fold (x j) (hx j) aP bP] at hCj
      have hsj : s j ≠ 0 := hs_ne j
      have hinv2 : (x j)⁻¹ ^ 2 = (s j)⁻¹ := by dsimp only [s]; rw [inv_pow]
      rw [hinv2] at hCj
      have hdiff : s j * ((s j * cL + cP + (s j)⁻¹ * cR) -
          (s j * ip (halfL aP) (halfR bP) + ip aP bP + (s j)⁻¹ * ip (halfR aP) (halfL bP))) = 0 := by
        rw [hCj, sub_self, mul_zero]
      have hexp : s j * ((s j * cL + cP + (s j)⁻¹ * cR) -
          (s j * ip (halfL aP) (halfR bP) + ip aP bP + (s j)⁻¹ * ip (halfR aP) (halfL bP))) =
          (cL - ip (halfL aP) (halfR bP)) * s j ^ 2 +
          (cP - ip aP bP) * s j +
          (cR - ip (halfR aP) (halfL bP)) := by
        field_simp [hsj]; ring
      rw [← hexp]; exact hdiff
    have ⟨_, hmid, _⟩ := quadratic_vanish_three_points
      (cL - ip (halfL aP) (halfR bP)) (cP - ip aP bP) (cR - ip (halfR aP) (halfL bP))
      (s 0) (s 1) (s 2) hs01 hs02 hs12 (hquad 0) (hquad 1) (hquad 2)
    have hcP_eq : cP = ip aP bP := sub_eq_zero.mp hmid
    unfold ipaCommit
    rw [← hcP_eq]
    exact hP_eq
  · -- Case 2: Some transcript j has a coefficient mismatch => explicit non-trivial DLog relation!
    right
    push Not at hmatch
    obtain ⟨j, hj⟩ := hmatch
    refine ⟨fun i => combA j i - A j i, fun i => combB j i - B j i, combC j - C j, ?_, ?_⟩
    · by_cases hA_ne : combA j ≠ A j
      · left
        intro h0
        apply hA_ne
        funext i
        exact sub_eq_zero.mp (congrFun h0 i)
      · push Not at hA_ne
        by_cases hB_ne : combB j ≠ B j
        · right; left
          intro h0
          apply hB_ne
          funext i
          exact sub_eq_zero.mp (congrFun h0 i)
        · push Not at hB_ne
          right; right
          exact sub_ne_zero.mpr (hj hA_ne hB_ne)
    · rw [pedCommit_sub g h u hordG hordH hordU, hcomb_eq j, sub_self]

end SpecialSoundness

end BulletproofsIPA

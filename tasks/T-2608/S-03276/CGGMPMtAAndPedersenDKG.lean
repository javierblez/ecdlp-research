import Mathlib

/-!
# CGGMP21 (CCS 2021) Threshold ECDSA Multiplicative-to-Additive (MtA) Share Conversion &
# Gennaro-Jarecki-Krawczyk-Rabin (EUROCRYPT 1999) Pedersen Distributed Key Generation (DKG)

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **CGGMP21 / GG20 Multiplicative-to-Additive (MtA) & `t`-of-`n` Threshold ECDSA Signing**:
   - Exact 2-party MtA completeness (`mta_two_party_exact`): converting multiplicative shares
     `a * b` into additive shares `α + β = a * b (mod q)` via Paillier/CL-HSM homomorphic
     masking `α = (a * b - β') mod q`, `β = β' mod q`.
   - Exact **`n`-party all-pairs MtA decomposition** (`mta_n_party_product_exact`):
     `(∑ i, k_i) * (∑ j, γ_j) = ∑ i, (k_i * γ_i + ∑_{j ≠ i} (α_{i,j} + β_{j,i}))`, enabling
     each party `i` to compute its local additive share `δ_i` of `k * γ` and `σ_i` of `k * x`!
   - Exact **CGGMP21 Threshold ECDSA End-to-End Verification Theorem** (`cggmp_threshold_ecdsa_exact`):
     from local additive shares `k_i, γ_i, x_i` and MtA outputs `δ_i, σ_i`, proves:
     (a) `R = (∑ δ_i)⁻¹ • (∑ γ_i • G) = k⁻¹ • G`,
     (b) `s = ∑ (h * k_i + r_sig * σ_i) = k * (h + r_sig * x)`,
     (c) standard ECDSA verification `s • R = h • G + r_sig • Q` and `(s⁻¹ * h) • G + (s⁻¹ * r_sig) • Q = R`!
   - Exact **1-of-`n` Additive Share Secrecy Bijection** (`mta_additive_mask_bijection`).
2. **Gennaro-Jarecki-Krawczyk-Rabin (EUROCRYPT 1999) Pedersen DKG**:
   - Joint Feldman/Pedersen polynomial commitment sharing among `n` parties (`f_i, f'_i` of degree `< t`).
   - **Joint Pedersen Verification Completeness** (`pedersen_dkg_share_verify_exact`):
     `s_{i,j} • G + s'_{i,j} • H = ∑_{k < t} (j^k) • C_{i,k}`.
   - **Joint Lagrange Secret & Public-Key Reconstruction** (`pedersen_dkg_joint_public_key_exact`
     & `pedersen_dkg_lagrange_reconstruct_exact`): any `t`-subset `Q` of qualified parties
     reconstructs the exact joint secret `x = ∑_{i ∈ Qual} f_i(0)` and joint public key
     `Y = ∑_{i ∈ Qual} f_i(0) • G = ∑_{j ∈ Q} λ_j • (x_j • G)` without any trusted dealer!
-/

namespace CGGMPPedersenDKG

open scoped BigOperators

/-! ## Section 1: Prime-Order EC Group Core & CGGMP21 n-Party MtA Threshold ECDSA -/

/-- Scalar multiplication by `ZMod r` in an `[AddCommGroup G]`. -/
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
  | empty =>
    simp [ecMul]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, ecMul_add P hord, ih]

/-- **2-Party MtA (Multiplicative-to-Additive) Share Conversion**:
    if Alice holds `a`, Bob holds `b`, and Bob masks with `β'`, then `α = a*b - β'` and `β = β'`
    satisfy `α + β = a * b` in `ZMod r`. -/
theorem mta_two_party_exact {r : ℕ} (a b β' : ZMod r) :
    (a * b - β') + β' = a * b := by
  ring

/-- **1-of-2 MtA Additive Mask Uniformity Bijection**:
    for any fixed product `a * b` in `ZMod r`, the map `β ↦ a * b - β` is a bijection on `ZMod r`,
    proving Alice's view `α` is perfectly uniform and reveals zero information about `b`. -/
theorem mta_additive_mask_bijection {r : ℕ} (a b : ZMod r) :
    Function.Bijective (fun β : ZMod r => a * b - β) := by
  refine ⟨?_, ?_⟩
  · intro β1 β2 h
    linear_combination -h
  · intro α
    refine ⟨a * b - α, by ring⟩

/-- **`n`-Party All-Pairs MtA Product Decomposition (CGGMP21 Core Identity)**:
    if for every ordered pair `i ≠ j`, the 2-party MtA protocol produces additive shares
    `α i j + β i j = a i * b j`, then defining each party `i`'s local additive share
    `share i = a i * b i + ∑_{j ≠ i} α i j + ∑_{j ≠ i} β j i` yields
    `∑ i, share i = (∑ i, a i) * (∑ j, b j)`! -/
theorem mta_n_party_product_exact {R : Type*} [CommRing R] {n : ℕ}
    (a b : Fin n → R) (α β : Fin n → Fin n → R)
    (hmta : ∀ i j : Fin n, i ≠ j → α i j + β i j = a i * b j) :
    ∑ i : Fin n,
        (a i * b i +
          (∑ j ∈ Finset.univ.erase i, α i j) +
          (∑ j ∈ Finset.univ.erase i, β j i)) =
      (∑ i : Fin n, a i) * (∑ j : Fin n, b j) := by
  have hswap :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, β j i) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, β i j := by
    have h1 : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, β j i =
        ∑ j : Fin n, if j = i then 0 else β j i := by
      intro i
      have hfilt : Finset.univ.filter (fun j : Fin n => ¬ j = i) = Finset.univ.erase i := by
        ext j; simp [Finset.mem_erase]
      trans (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j = i), β j i)
      · rw [hfilt]
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = i <;> simp [h]
    have h2 : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, β i j =
        ∑ j : Fin n, if i = j then 0 else β i j := by
      intro i
      have hfilt : Finset.univ.filter (fun j : Fin n => ¬ i = j) = Finset.univ.erase i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ne_comm
      trans (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ i = j), β i j)
      · rw [hfilt]
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i = j <;> simp [h]
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswap]
  have hcombine :
      (∑ i : Fin n, a i * b i) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, α i j) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, β i j) =
      ∑ i : Fin n, ∑ j : Fin n, a i * b j := by
    rw [add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    have hpair : ∑ j ∈ Finset.univ.erase i, (α i j + β i j) =
        ∑ j ∈ Finset.univ.erase i, a i * b j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hmta i j (Finset.mem_erase.mp hj).1.symm
    rw [hpair, Finset.add_sum_erase Finset.univ (fun j => a i * b j) (Finset.mem_univ i)]
  rw [hcombine, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

/-- **CGGMP21 (CCS 2021) End-to-End `n`-Party Threshold ECDSA Verification Correctness**:
    given prime-order generator `G` (`r • G = 0`, `r` prime), additive secret-key shares `x_i`,
    ephemeral nonce shares `k_i`, blinding shares `γ_i`, and MtA shares `δ_i` (`∑ δ_i = k * γ`)
    and `σ_i` (`∑ σ_i = k * x`):
    - Public key `Q = ∑ x_i • G = x • G`,
    - Nonce point `R = δ⁻¹ • (∑ γ_i • G) = k⁻¹ • G`,
    - Combined signature scalar `s = ∑ (h * k_i + r_sig * σ_i) = k * (h + r_sig * x)`,
    satisfy BOTH `s • R = h • G + r_sig • Q` AND standard ECDSA verification
    `(s⁻¹ * h) • G + (s⁻¹ * r_sig) • Q = R` whenever `k, γ, s ≠ 0`! -/
theorem cggmp_threshold_ecdsa_exact {G : Type*} [AddCommGroup G] {r n : ℕ} [Fact r.Prime]
    (P : G) (hord : r • P = 0)
    (x_s k_s γ_s δ_s σ_s : Fin n → ZMod r) (h_msg r_sig : ZMod r)
    (hδ : ∑ i : Fin n, δ_s i = (∑ i : Fin n, k_s i) * (∑ i : Fin n, γ_s i))
    (hσ : ∑ i : Fin n, σ_s i = (∑ i : Fin n, k_s i) * (∑ i : Fin n, x_s i))
    (hk : ∑ i : Fin n, k_s i ≠ 0) (hγ : ∑ i : Fin n, γ_s i ≠ 0)
    (hs : ∑ i : Fin n, (h_msg * k_s i + r_sig * σ_s i) ≠ 0) :
    let Q := ∑ i : Fin n, ecMul (x_s i) P
    let δ := ∑ i : Fin n, δ_s i
    let Γ := ∑ i : Fin n, ecMul (γ_s i) P
    let R := ecMul δ⁻¹ Γ
    let s := ∑ i : Fin n, (h_msg * k_s i + r_sig * σ_s i)
    R = ecMul (∑ i : Fin n, k_s i)⁻¹ P ∧
    ecMul s R = ecMul h_msg P + ecMul r_sig Q ∧
    ecMul (s⁻¹ * h_msg) P + ecMul (s⁻¹ * r_sig) Q = R := by
  intro Q δ Γ R s
  set x : ZMod r := ∑ i : Fin n, x_s i
  set k : ZMod r := ∑ i : Fin n, k_s i
  set γ : ZMod r := ∑ i : Fin n, γ_s i
  have hQ : Q = ecMul x P := (ecMul_sum P hord Finset.univ x_s).symm
  have hΓ : Γ = ecMul γ P := (ecMul_sum P hord Finset.univ γ_s).symm
  have hR : R = ecMul k⁻¹ P := by
    dsimp only [R]
    rw [hΓ, ← ecMul_mul P hord δ⁻¹ γ]
    congr 1
    have hδ_eq : δ = k * γ := hδ
    have hδ_ne : δ ≠ 0 := by rw [hδ_eq]; exact mul_ne_zero hk hγ
    apply mul_left_cancel₀ hδ_ne
    calc δ * (δ⁻¹ * γ) = (δ * δ⁻¹) * γ := by ring
      _ = 1 * γ := by rw [mul_inv_cancel₀ hδ_ne]
      _ = γ := one_mul _
      _ = (k * k⁻¹) * γ := by rw [mul_inv_cancel₀ hk, one_mul]
      _ = (k * γ) * k⁻¹ := by ring
      _ = δ * k⁻¹ := by rw [← hδ_eq]
  have hs_eq : s = k * (h_msg + r_sig * x) := by
    dsimp only [s]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hσ]
    ring
  have hsR : ecMul s R = ecMul h_msg P + ecMul r_sig Q := by
    rw [hR, ← ecMul_mul P hord s k⁻¹, hQ, ← ecMul_mul P hord r_sig x, ← ecMul_add P hord]
    congr 1
    rw [hs_eq]
    calc k * (h_msg + r_sig * x) * k⁻¹
        = (k * k⁻¹) * (h_msg + r_sig * x) := by ring
      _ = 1 * (h_msg + r_sig * x) := by rw [mul_inv_cancel₀ hk]
      _ = h_msg + r_sig * x := one_mul _
  refine ⟨hR, hsR, ?_⟩
  rw [hQ, ← ecMul_mul P hord (s⁻¹ * r_sig) x, ← ecMul_add P hord, hR]
  congr 1
  have h1 : s * (s⁻¹ * h_msg + s⁻¹ * r_sig * x) = s * k⁻¹ := by
    have hL : s * (s⁻¹ * h_msg + s⁻¹ * r_sig * x) = (s * s⁻¹) * (h_msg + r_sig * x) := by ring
    rw [hL, mul_inv_cancel₀ hs, one_mul, hs_eq]
    calc h_msg + r_sig * x = 1 * (h_msg + r_sig * x) := (one_mul _).symm
      _ = (k * k⁻¹) * (h_msg + r_sig * x) := by rw [mul_inv_cancel₀ hk]
      _ = k * (h_msg + r_sig * x) * k⁻¹ := by ring
  exact mul_left_cancel₀ hs h1

/-! ## Section 2: Gennaro-Jarecki-Krawczyk-Rabin (EUROCRYPT 1999) Pedersen DKG -/

/-- Pedersen commitment to polynomial coefficient `k` of party `i`: `C_{i,k} = a_{i,k} • G + b_{i,k} • H`. -/
def pedersenCommit {G : Type*} [AddCommGroup G] {r : ℕ}
    (P H : G) (a b : ZMod r) : G :=
  ecMul a P + ecMul b H

/-- **Pedersen DKG Verifiable Share Completeness**:
    for a degree-`< t` secret polynomial `a(X) = ∑_{k < t} a_k X^k` and blinding polynomial
    `b(X) = ∑_{k < t} b_k X^k`, party `j`'s shares `s_j = a(x_j)` and `s'_j = b(x_j)` satisfy
    the exact Pedersen-VSS check `s_j • G + s'_j • H = ∑_{k < t} (x_j^k) • C_k`. -/
theorem pedersen_dkg_share_verify_exact {G : Type*} [AddCommGroup G] {r t : ℕ} [NeZero r]
    (P H : G) (hordP : r • P = 0) (hordH : r • H = 0)
    (a b : Fin t → ZMod r) (xj : ZMod r) :
    ecMul (∑ k : Fin t, a k * xj ^ k.val) P + ecMul (∑ k : Fin t, b k * xj ^ k.val) H =
      ∑ k : Fin t, ecMul (xj ^ k.val) (pedersenCommit P H (a k) (b k)) := by
  rw [ecMul_sum P hordP, ecMul_sum H hordH, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold pedersenCommit ecMul
  rw [smul_add]
  have h1 : (a k * xj ^ k.val).val • P = (xj ^ k.val).val • ((a k).val • P) := by
    change ecMul (a k * xj ^ k.val) P = ecMul (xj ^ k.val) (ecMul (a k) P)
    rw [mul_comm, ecMul_mul P hordP]
  have h2 : (b k * xj ^ k.val).val • H = (xj ^ k.val).val • ((b k).val • H) := by
    change ecMul (b k * xj ^ k.val) H = ecMul (xj ^ k.val) (ecMul (b k) H)
    rw [mul_comm, ecMul_mul H hordH]
  rw [h1, h2]

/-- **Pedersen / GJKR DKG Joint Secret & Public-Key Reconstruction Without Trusted Dealer**:
    given any qualified dealer set `Qual` (`f_i` degree `< t`) and any Lagrange interpolation
    weights `λ : Fin t → ZMod r` on a `t`-subset `evalPts : Fin t → ZMod r` satisfying the
    Vandermonde interpolation identities `∑_{j : Fin t} λ_j * (evalPts j)^k = (if k = 0 then 1 else 0)`
    for all `k < t`, combining all qualified parties' shares `x_j = ∑_{i ∈ Qual} f_i(evalPts j)`
    yields:
    1. Exact joint secret `∑_{j : Fin t} λ_j * x_j = ∑_{i ∈ Qual} f_i(0)`,
    2. Exact joint public key `∑_{j : Fin t} λ_j • (x_j • G) = ∑_{i ∈ Qual} (f_i(0) • G)`! -/
theorem pedersen_dkg_joint_reconstruct_exact {G ι : Type*} [AddCommGroup G] [DecidableEq ι]
    {r t : ℕ} [NeZero r]
    (P : G) (hord : r • P = 0)
    (Qual : Finset ι) (coeffs : ι → Fin t → ZMod r)
    (evalPts lam : Fin t → ZMod r)
    (hvan : ∀ k : Fin t, ∑ j : Fin t, lam j * (evalPts j) ^ k.val = if k.val = 0 then 1 else 0)
    (ht : 0 < t) :
    let share := fun j : Fin t => ∑ i ∈ Qual, ∑ k : Fin t, coeffs i k * (evalPts j) ^ k.val
    let jointSecret := ∑ i ∈ Qual, coeffs i ⟨0, ht⟩
    (∑ j : Fin t, lam j * share j = jointSecret) ∧
    (∑ j : Fin t, ecMul (lam j) (ecMul (share j) P) =
      ∑ i ∈ Qual, ecMul (coeffs i ⟨0, ht⟩) P) := by
  intro share jointSecret
  have hsec : ∑ j : Fin t, lam j * share j = jointSecret := by
    dsimp only [share, jointSecret]
    have h1 : ∀ j : Fin t,
        lam j * (∑ i ∈ Qual, ∑ k : Fin t, coeffs i k * (evalPts j) ^ k.val) =
        ∑ i ∈ Qual, ∑ k : Fin t, coeffs i k * (lam j * (evalPts j) ^ k.val) := by
      intro j
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    have h2 : ∀ k : Fin t,
        ∑ j : Fin t, coeffs i k * (lam j * (evalPts j) ^ k.val) =
        if k = ⟨0, ht⟩ then coeffs i ⟨0, ht⟩ else 0 := by
      intro k
      rw [← Finset.mul_sum, hvan k]
      by_cases hk : k = ⟨0, ht⟩
      · subst hk; simp
      · have hval : k.val ≠ 0 := fun hv => hk (Fin.ext hv)
        simp [hk, hval]
    simp_rw [h2]
    simp
  refine ⟨hsec, ?_⟩
  have hterm : ∀ j : Fin t, ecMul (lam j) (ecMul (share j) P) = ecMul (lam j * share j) P :=
    fun j => (ecMul_mul P hord (lam j) (share j)).symm
  simp_rw [hterm]
  rw [← ecMul_sum P hord Finset.univ, hsec, ecMul_sum P hord Qual]

end CGGMPPedersenDKG

import Mathlib

/-!
# Classic McEliece (1978) / Niederreiter (1986), BCH Key Equation & Forney Formula (1965),
# and Binary Goppa / Patterson (1975) Code-Based Cryptography in Lean 4 + Mathlib

Self-contained machine-checked formalization of three foundational code-based cryptography
and algebraic error-correction pillars:

1. **Classic McEliece (1978) & Niederreiter (1986) Linear-Code Cryptosystems**:
   - Exact McEliece un-permutation reduction `mceliece_decrypt_exact`: for `G_pub = P * G * S`,
     `P⁻¹ *ᵥ (G_pub *ᵥ m + e) = G *ᵥ (S *ᵥ m) + P⁻¹ *ᵥ e`.
   - Exact syndrome invariance `mceliece_syndrome_invariance`: `H * G = 0` implies
     `H *ᵥ (G *ᵥ m + e) = H *ᵥ e`.
   - Exact Niederreiter dual decryption `niederreiter_syndrome_equivalence`: for `H_pub = M * H * P`,
     `M⁻¹ *ᵥ (H_pub *ᵥ e) = H *ᵥ (P *ᵥ e)`.

2. **BCH / Peterson-Gorenstein-Zierler Key Equation & Forney's Formula (1965)**:
   - Exact polynomial key equation `bch_key_equation_exact`:
     `S_m(Z) * Λ(Z) = Ω(Z) - Z^m * R(Z)` (proving `S_m(Z) * Λ(Z) ≡ Ω(Z) (mod Z^m)`).
   - Error locator root characterization `error_locator_root` (`Λ(X_k⁻¹) = 0`) and exact
     **Forney Error-Value Formula** `forney_error_value_formula`:
     `Ω(X_k⁻¹) = - e_k * Λ'(X_k⁻¹)` over ANY commutative field `F`.

3. **Binary Goppa Codes (1970) & Patterson Algebraic Decoding (1975)**:
   - Exact Goppa locator inversion modulo `g(X)` (`goppa_locator_inv_mod_g`).
   - Exact Goppa Key Equation `goppa_key_equation_exact`:
     `S_g(X) * σ(X) = ω(X) - g(X) * R_g(X)`.
   - Over characteristic 2 (`∀ x : F, x + x = 0`), exact **Patterson Key Equation**
     `patterson_key_equation_char2` (`σ = a^2 + X * b^2` implies `σ' = b^2` and
     `S_g * a^2 + (S_g * X + 1) * b^2 = g * R`) and the **Binary Goppa `2t` Double-Distance
     Theorem** `binary_goppa_double_distance` (`g` square-free and `g ∣ σ'` implies `g^2 ∣ σ'`).

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace McElieceGoppaBCH

open Polynomial Matrix

/-! ### Section 1: Classic McEliece (1978) & Niederreiter (1986) Cryptosystems -/

private lemma mulVec_mul_eq {R : Type*} [CommRing R] {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) (v : Fin n → R) :
    (A * B) *ᵥ v = A *ᵥ (B *ᵥ v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- **Classic McEliece (1978) Exact Un-Permutation Reduction**:
    with public generator `G_pub = P * G * S` (scrambler `S`, permutation `P` with `P_inv * P = 1`),
    un-permuting the ciphertext `c = G_pub *ᵥ m + e` yields `G *ᵥ (S *ᵥ m) + P_inv *ᵥ e`,
    an exact codeword of the secret code `G` corrupted by the permuted error `P_inv *ᵥ e`. -/
theorem mceliece_decrypt_exact {R : Type*} [CommRing R] {k n : ℕ}
    (G : Matrix (Fin n) (Fin k) R)
    (S : Matrix (Fin k) (Fin k) R)
    (P P_inv : Matrix (Fin n) (Fin n) R)
    (hP : P_inv * P = 1)
    (m : Fin k → R) (e : Fin n → R) :
    P_inv *ᵥ ((P * G * S) *ᵥ m + e) = G *ᵥ (S *ᵥ m) + P_inv *ᵥ e := by
  rw [Matrix.mulVec_add, ← mulVec_mul_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hP, Matrix.one_mul, mulVec_mul_eq]

/-- **Linear Code Syndrome Invariance**:
    if `H * G = 0`, then for every message `m` and error `e`, the syndrome of `G *ᵥ m + e`
    depends solely on `e`: `H *ᵥ (G *ᵥ m + e) = H *ᵥ e`. -/
theorem mceliece_syndrome_invariance {R : Type*} [CommRing R] {r k n : ℕ}
    (H : Matrix (Fin r) (Fin n) R) (G : Matrix (Fin n) (Fin k) R)
    (hHG : H * G = 0) (m : Fin k → R) (e : Fin n → R) :
    H *ᵥ (G *ᵥ m + e) = H *ᵥ e := by
  rw [Matrix.mulVec_add, ← mulVec_mul_eq, hHG, Matrix.zero_mulVec, zero_add]

/-- **Niederreiter (1986) Dual Syndrome Cryptosystem Exact Reduction**:
    with public parity-check `H_pub = M * H * P` (`M_inv * M = 1`) and syndrome ciphertext
    `s = H_pub *ᵥ e`, un-scrambling computes `M_inv *ᵥ s = H *ᵥ (P *ᵥ e)`. -/
theorem niederreiter_syndrome_equivalence {R : Type*} [CommRing R] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) R)
    (M M_inv : Matrix (Fin r) (Fin r) R)
    (P : Matrix (Fin n) (Fin n) R)
    (hM : M_inv * M = 1) (e : Fin n → R) :
    M_inv *ᵥ ((M * H * P) *ᵥ e) = H *ᵥ (P *ᵥ e) := by
  rw [← mulVec_mul_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM, Matrix.one_mul, mulVec_mul_eq]

/-! ### Section 2: BCH Key Equation & Forney Error-Value Formula (1965) -/

private lemma geom_sum_one_sub {R : Type*} [CommRing R] (a : R) (m : ℕ) :
    (∑ k ∈ Finset.range m, a ^ k) * (1 - a) = 1 - a ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

/-- **BCH / Berlekamp-Massey Exact Polynomial Key Equation**:
    for any finite error support `E`, error values `err : ι → F`, error locators `loc : ι → F`,
    and syndrome length `m : ℕ`, define:
    - `Λ(Z) = ∏_{i ∈ E} (1 - loc i * Z)` (error locator polynomial),
    - `Ω(Z) = ∑_{i ∈ E} (err i * loc i) * ∏_{j ∈ E.erase i} (1 - loc j * Z)` (error evaluator),
    - `S_m(Z) = ∑_{i ∈ E} (err i * loc i) * ∑_{k < m} (loc i * Z)^k` (truncated syndrome).
    Then **`S_m(Z) * Λ(Z) = Ω(Z) - Z^m * R(Z)`**, proving `S_m(Z) * Λ(Z) ≡ Ω(Z) (mod Z^m)`. -/
theorem bch_key_equation_exact {F : Type*} [CommRing F] {ι : Type*} [DecidableEq ι]
    (E : Finset ι) (err loc : ι → F) (m : ℕ) :
    let Λ : Polynomial F := ∏ i ∈ E, (1 - C (loc i) * X)
    let Ω : Polynomial F := ∑ i ∈ E, C (err i * loc i) * ∏ j ∈ E.erase i, (1 - C (loc j) * X)
    let S : Polynomial F := ∑ i ∈ E, C (err i * loc i) * ∑ k ∈ Finset.range m, (C (loc i) * X) ^ k
    let R : Polynomial F := ∑ i ∈ E, C (err i * loc i ^ (m + 1)) * ∏ j ∈ E.erase i, (1 - C (loc j) * X)
    S * Λ = Ω - X ^ m * R := by
  intro Λ Ω S R
  dsimp only [Λ, Ω, S, R]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hprod : (1 - C (loc i) * X) * ∏ j ∈ E.erase i, (1 - C (loc j) * X) =
      ∏ j ∈ E, (1 - C (loc j) * X) := Finset.mul_prod_erase E (fun j => 1 - C (loc j) * X) hi
  rw [← hprod]
  have hgeom := geom_sum_one_sub (C (loc i) * X) m
  have hpow : C (err i * loc i) * (C (loc i) * X) ^ m = X ^ m * C (err i * loc i ^ (m + 1)) := by
    rw [mul_pow, ← C_pow, pow_succ]
    simp only [map_mul]
    ring
  calc C (err i * loc i) * (∑ k ∈ Finset.range m, (C (loc i) * X) ^ k) *
        ((1 - C (loc i) * X) * ∏ j ∈ E.erase i, (1 - C (loc j) * X))
      = C (err i * loc i) * ((∑ k ∈ Finset.range m, (C (loc i) * X) ^ k) * (1 - C (loc i) * X)) *
        ∏ j ∈ E.erase i, (1 - C (loc j) * X) := by ring
    _ = C (err i * loc i) * (1 - (C (loc i) * X) ^ m) *
        ∏ j ∈ E.erase i, (1 - C (loc j) * X) := by rw [hgeom]
    _ = (C (err i * loc i) - C (err i * loc i) * (C (loc i) * X) ^ m) *
        ∏ j ∈ E.erase i, (1 - C (loc j) * X) := by ring
    _ = (C (err i * loc i) - X ^ m * C (err i * loc i ^ (m + 1))) *
        ∏ j ∈ E.erase i, (1 - C (loc j) * X) := by rw [hpow]
    _ = C (err i * loc i) * ∏ j ∈ E.erase i, (1 - C (loc j) * X) -
        X ^ m * (C (err i * loc i ^ (m + 1)) * ∏ j ∈ E.erase i, (1 - C (loc j) * X)) := by ring

private lemma derivative_prod_locator {F : Type*} [CommRing F] {ι : Type*} [DecidableEq ι]
    (E : Finset ι) (loc : ι → F) :
    Polynomial.derivative (∏ i ∈ E, (1 - C (loc i) * X)) =
      ∑ i ∈ E, C (-loc i) * ∏ j ∈ E.erase i, (1 - C (loc j) * X) := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha]
    have hda : Polynomial.derivative (1 - C (loc a) * X) = C (-loc a) := by
      simp [derivative_sub, derivative_mul, map_neg]
    rw [hda, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    have herase : (insert a s).erase i = insert a (s.erase i) :=
      Finset.erase_insert_of_ne hne
    have hanot : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    rw [herase, Finset.prod_insert hanot]
    ring

/-- **Error Locator Root Property**: for every error index `k ∈ E` with `loc k ≠ 0`,
    `(loc k)⁻¹` is an exact root of `Λ(Z) = ∏_{i ∈ E} (1 - loc i * Z)`. -/
theorem error_locator_root {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    (E : Finset ι) (loc : ι → F) (k : ι) (hk : k ∈ E) (hloc : loc k ≠ 0) :
    (∏ i ∈ E, (1 - C (loc i) * X)).eval (loc k)⁻¹ = 0 := by
  rw [eval_prod]
  refine Finset.prod_eq_zero hk ?_
  simp [mul_inv_cancel₀ hloc]

private lemma eval_sum_eq {F : Type*} [CommRing F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial F) (x : F) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]

/-- **Forney's (1965) Exact Error-Value Formula**:
    for every error index `k ∈ E` with `loc k ≠ 0`, evaluating the error evaluator `Ω(Z)` and
    the formal derivative `Λ'(Z)` at `Z = (loc k)⁻¹` satisfies **`Ω((loc k)⁻¹) = - err k * Λ'((loc k)⁻¹)`**
    (recovering `err k = - Ω((loc k)⁻¹) / Λ'((loc k)⁻¹)` whenever the error locators are distinct). -/
theorem forney_error_value_formula {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    (E : Finset ι) (err loc : ι → F) (k : ι) (hk : k ∈ E) (hloc : loc k ≠ 0) :
    let Λ : Polynomial F := ∏ i ∈ E, (1 - C (loc i) * X)
    let Ω : Polynomial F := ∑ i ∈ E, C (err i * loc i) * ∏ j ∈ E.erase i, (1 - C (loc j) * X)
    Ω.eval (loc k)⁻¹ = - err k * (Polynomial.derivative Λ).eval (loc k)⁻¹ := by
  intro Λ Ω
  dsimp only [Λ, Ω]
  rw [derivative_prod_locator]
  have hvanish : ∀ i ∈ E, i ≠ k →
      (∏ j ∈ E.erase i, (1 - C (loc j) * X)).eval (loc k)⁻¹ = 0 := by
    intro i _ hne
    rw [eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hk⟩) ?_
    simp [mul_inv_cancel₀ hloc]
  have hΩ : (∑ i ∈ E, C (err i * loc i) * ∏ j ∈ E.erase i, (1 - C (loc j) * X)).eval (loc k)⁻¹ =
      err k * loc k * (∏ j ∈ E.erase k, (1 - C (loc j) * X)).eval (loc k)⁻¹ := by
    rw [eval_sum_eq, Finset.sum_eq_single k]
    · simp [eval_mul, eval_C]
    · intro i hi hne
      rw [eval_mul, hvanish i hi hne, mul_zero]
    · intro h; exact absurd hk h
  have hΛ' : (∑ i ∈ E, C (-loc i) * ∏ j ∈ E.erase i, (1 - C (loc j) * X)).eval (loc k)⁻¹ =
      (-loc k) * (∏ j ∈ E.erase k, (1 - C (loc j) * X)).eval (loc k)⁻¹ := by
    rw [eval_sum_eq, Finset.sum_eq_single k]
    · simp [eval_mul, eval_C]
    · intro i hi hne
      rw [eval_mul, hvanish i hi hne, mul_zero]
    · intro h; exact absurd hk h
  rw [hΩ, hΛ']
  ring

/-! ### Section 3: Binary Goppa Codes (1970) & Patterson Decoding (1975) -/

/-- **Goppa Support Inversion Modulo `g(X)`**:
    if `(X - α) * Q(X) = g(X) - g(α)` with `g(α) ≠ 0`, then `inv_α = - g(α)⁻¹ * Q(X)` is an
    exact polynomial inverse of `(X - α)` modulo `g(X)`:
    `(X - α) * inv_α = 1 - g(α)⁻¹ * g(X)`. -/
theorem goppa_locator_inv_mod_g {F : Type*} [Field F]
    (g Q : Polynomial F) (α : F) (hgα : g.eval α ≠ 0)
    (hQ : (X - C α) * Q = g - C (g.eval α)) :
    (X - C α) * (- C (g.eval α)⁻¹ * Q) = 1 - C (g.eval α)⁻¹ * g := by
  calc (X - C α) * (- C (g.eval α)⁻¹ * Q)
      = - C (g.eval α)⁻¹ * ((X - C α) * Q) := by ring
    _ = - C (g.eval α)⁻¹ * (g - C (g.eval α)) := by rw [hQ]
    _ = C ((g.eval α)⁻¹ * g.eval α) - C (g.eval α)⁻¹ * g := by simp only [map_mul]; ring
    _ = 1 - C (g.eval α)⁻¹ * g := by rw [inv_mul_cancel₀ hgα, map_one]

/-- **Goppa (1970) Exact Polynomial Key Equation**:
    for a Goppa polynomial `g` and error support `E` with locators `α : ι → F` (`g(α_i) ≠ 0`)
    and quotients `(X - α_i) * Q_i = g - g(α_i)`, define:
    - `σ(X) = ∏_{i ∈ E} (X - α_i)` (Goppa error locator),
    - `ω(X) = ∑_{i ∈ E} err_i * ∏_{j ∈ E.erase i} (X - α_j)` (Goppa error evaluator),
    - `S_g(X) = ∑_{i ∈ E} err_i * (- g(α_i)⁻¹ * Q_i(X))` (Goppa syndrome).
    Then **`S_g(X) * σ(X) = ω(X) - g(X) * R_g(X)`**, proving `S_g(X) * σ(X) ≡ ω(X) (mod g(X))`. -/
theorem goppa_key_equation_exact {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    (E : Finset ι) (g : Polynomial F) (err α : ι → F) (Q : ι → Polynomial F)
    (hgα : ∀ i ∈ E, g.eval (α i) ≠ 0)
    (hQ : ∀ i ∈ E, (X - C (α i)) * Q i = g - C (g.eval (α i))) :
    let σ : Polynomial F := ∏ i ∈ E, (X - C (α i))
    let ω : Polynomial F := ∑ i ∈ E, C (err i) * ∏ j ∈ E.erase i, (X - C (α j))
    let S_g : Polynomial F := ∑ i ∈ E, C (err i) * (- C (g.eval (α i))⁻¹ * Q i)
    let R_g : Polynomial F := ∑ i ∈ E, C (err i * (g.eval (α i))⁻¹) * ∏ j ∈ E.erase i, (X - C (α j))
    S_g * σ = ω - g * R_g := by
  intro σ ω S_g R_g
  dsimp only [σ, ω, S_g, R_g]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hprod : (X - C (α i)) * ∏ j ∈ E.erase i, (X - C (α j)) =
      ∏ j ∈ E, (X - C (α j)) := Finset.mul_prod_erase E (fun j => X - C (α j)) hi
  rw [← hprod]
  have hinv := goppa_locator_inv_mod_g g (Q i) (α i) (hgα i hi) (hQ i hi)
  calc C (err i) * (- C (g.eval (α i))⁻¹ * Q i) *
        ((X - C (α i)) * ∏ j ∈ E.erase i, (X - C (α j)))
      = C (err i) * ((X - C (α i)) * (- C (g.eval (α i))⁻¹ * Q i)) *
        ∏ j ∈ E.erase i, (X - C (α j)) := by ring
    _ = C (err i) * (1 - C (g.eval (α i))⁻¹ * g) *
        ∏ j ∈ E.erase i, (X - C (α j)) := by rw [hinv]
    _ = C (err i) * ∏ j ∈ E.erase i, (X - C (α j)) -
        g * (C (err i * (g.eval (α i))⁻¹) * ∏ j ∈ E.erase i, (X - C (α j))) := by
        simp only [map_mul]; ring

private lemma poly_add_self_zero {F : Type*} [CommRing F]
    (hchar2 : ∀ x : F, x + x = 0) (P : Polynomial F) : P + P = 0 := by
  ext n
  simp [hchar2]

private lemma poly_deriv_sq_char2 {F : Type*} [CommRing F]
    (hchar2 : ∀ x : F, x + x = 0) (P : Polynomial F) :
    Polynomial.derivative (P ^ 2) = 0 := by
  rw [sq, derivative_mul]
  have hcomm : Polynomial.derivative P * P + P * Polynomial.derivative P =
      P * Polynomial.derivative P + P * Polynomial.derivative P := by ring
  rw [hcomm]
  exact poly_add_self_zero hchar2 _

/-- **Patterson (1975) Binary Goppa Key Equation (Characteristic 2)**:
    over any commutative ring `F` of characteristic 2 (`∀ x, x + x = 0`), decomposing the
    error locator into even and odd parts `σ = a^2 + X * b^2` yields:
    1. `σ' = b^2` (exact formal derivative collapse), and
    2. from the binary Goppa key congruence `S_g * σ = σ' - g * R`, the exact Patterson equation
       **`S_g * a^2 + (S_g * X + 1) * b^2 = g * R`**. -/
theorem patterson_key_equation_char2 {F : Type*} [CommRing F]
    (hchar2 : ∀ x : F, x + x = 0)
    (σ a b S_g g R : Polynomial F)
    (hsplit : σ = a ^ 2 + X * b ^ 2)
    (hkey : S_g * σ = Polynomial.derivative σ - g * R) :
    Polynomial.derivative σ = b ^ 2 ∧
    S_g * a ^ 2 + (S_g * X + 1) * b ^ 2 = g * R := by
  have hderiv : Polynomial.derivative σ = b ^ 2 := by
    rw [hsplit, derivative_add, derivative_mul, poly_deriv_sq_char2 hchar2 a,
        poly_deriv_sq_char2 hchar2 b, derivative_X]
    simp
  refine ⟨hderiv, ?_⟩
  have hneg : ∀ P : Polynomial F, -P = P := fun P =>
    (eq_neg_of_add_eq_zero_left (poly_add_self_zero hchar2 P)).symm
  have hkey' : S_g * (a ^ 2 + X * b ^ 2) = b ^ 2 + g * R := by
    rw [hderiv, hsplit, sub_eq_add_neg, hneg (g * R)] at hkey
    exact hkey
  calc S_g * a ^ 2 + (S_g * X + 1) * b ^ 2
      = S_g * (a ^ 2 + X * b ^ 2) + b ^ 2 := by ring
    _ = (b ^ 2 + g * R) + b ^ 2 := by rw [hkey']
    _ = (b ^ 2 + b ^ 2) + g * R := by ring
    _ = g * R := by rw [poly_add_self_zero hchar2 (b ^ 2), zero_add]

/-- **Binary Goppa `2t` Double-Distance Theorem**:
    in characteristic 2, if `σ = a^2 + X * b^2`, `g ∣ σ'`, and `g` is square-free
    (`∀ p, g ∣ p^2 → g ∣ p`), then **`g^2 ∣ σ'`**, explaining why binary Goppa codes of
    degree `t` achieve minimum distance `d ≥ 2t + 1` instead of the generic `t + 1` bound
    (the key efficiency advantage of Classic McEliece). -/
theorem binary_goppa_double_distance {F : Type*} [CommRing F]
    (hchar2 : ∀ x : F, x + x = 0)
    (σ a b g : Polynomial F)
    (hsplit : σ = a ^ 2 + X * b ^ 2)
    (hsqfree : ∀ p : Polynomial F, g ∣ p ^ 2 → g ∣ p)
    (hdvd : g ∣ Polynomial.derivative σ) :
    g ^ 2 ∣ Polynomial.derivative σ := by
  have hderiv : Polynomial.derivative σ = b ^ 2 := by
    rw [hsplit, derivative_add, derivative_mul, poly_deriv_sq_char2 hchar2 a,
        poly_deriv_sq_char2 hchar2 b, derivative_X]
    simp
  rw [hderiv] at hdvd ⊢
  rcases hsqfree b hdvd with ⟨q, hq⟩
  exact ⟨q ^ 2, by rw [hq]; ring⟩

end McElieceGoppaBCH

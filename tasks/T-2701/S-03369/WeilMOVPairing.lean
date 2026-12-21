import Mathlib

/-!
# Weil Pairing Bilinearity/Alternation, MOV (1993) ECDLP-to-`F_{q^k}^*` Reduction,
# Supersingular `j = 0` Embedding-Degree Collapse, & Pairing DDH/BLS Verification
# in Standalone Lean 4 + Mathlib

Machine-checked algebraic formalization of bilinear pairings on elliptic-curve torsion groups
and their foundational cryptographic consequences for ECDLP:

1. **Alternating Bilinear Pairing (`AlternatingBilinearPairing`)**:
   - `weil_pairing_antisym_and_smul`: proves zero annihilation `e(0, Q) = e(P, 0) = 1`,
     skew-symmetry `e(P, Q) * e(Q, P) = 1`, and full `ℕ`/`ℤ` scalar bilinearity
     `e(a • P, b • Q) = e(P, Q) ^ (a * b)`.
   - `weil_pairing_prime_order`: for `r • P = 0` with `r` prime and `e(P, T) ≠ 1`,
     `e(P, T) ^ r = 1` and **`orderOf (e P T) = r`**.

2. **MOV (Menezes-Okamoto-Vanstone, IEEE TIT 1993) Exact ECDLP Reduction**:
   - `mov_ecdlp_to_ffdlp_reduction`: given `P` with `r • P = 0` (`r` prime), `Q = d • P`, and
     `T` with `e(P, T) ≠ 1`, `g := e(P, T)` has exact multiplicative order `r`, `e(Q, T) = g ^ d`,
     and **`∀ d' : ℕ, g ^ d' = e(Q, T) ↔ d' % r = d % r`** (exact equivalence between ECDLP in
     `⟨P⟩` and finite-field DLP in `⟨g⟩ ⊆ F_{q^k}^*`)!

3. **Embedding-Degree Divisibility & Supersingular `j = 0` (`k = 2`) Collapse**:
   - `mov_embedding_degree_dvd`: if `F` is a finite field with `|F| = q ^ k` carrying an element
     `g : Fˣ` of order `r`, then **`r ∣ q ^ k - 1`** (hence `orderOf (q : ZMod r) ∣ k`).
   - `supersingular_j0_embedding_deg_two`: for ANY odd prime `r ∣ p + 1` (the exact group order
     `#E(F_p) = p + 1` of supersingular `j = 0` curves `y^2 = x^3 + b` with `p ≡ 2 mod 3`),
     **`¬ (r ∣ p - 1) ∧ (r ∣ p ^ 2 - 1)`** (exact embedding degree `k = 2`!).

4. **Frey-Rück (1994) / Joux (2000) / BLS (2001) Pairing DDH Oracle & Signature Soundness**:
   - `pairing_ddh_and_bls_soundness`: with a distortion endomorphism `ψ : G →+ G` satisfying
     `e(P, ψ(P)) ≠ 1`, proves BOTH exact DDH decidability
     `e(a • P, ψ(b • P)) = e(P, ψ(c • P)) ↔ (a * b) % r = c % r` AND BLS verification soundness!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace WeilMOVPairing

/-- Abstract alternating bilinear pairing `e : G × G → M` modeling the Weil pairing on `E[r]`. -/
structure AlternatingBilinearPairing (G : Type*) [AddCommGroup G] (M : Type*) [CommGroup M] where
  e : G → G → M
  map_add_left : ∀ P1 P2 Q : G, e (P1 + P2) Q = e P1 Q * e P2 Q
  map_add_right : ∀ P Q1 Q2 : G, e P (Q1 + Q2) = e P Q1 * e P Q2
  self_eq_one : ∀ P : G, e P P = 1

namespace AlternatingBilinearPairing

variable {G : Type*} [AddCommGroup G] {M : Type*} [CommGroup M] (W : AlternatingBilinearPairing G M)

/-- Left and right zero annihilation: `e(0, Q) = 1` and `e(P, 0) = 1`. -/
lemma map_zero_left (Q : G) : W.e 0 Q = 1 := by
  have h := W.map_add_left 0 0 Q
  rw [add_zero] at h
  calc W.e 0 Q = W.e 0 Q * (W.e 0 Q * (W.e 0 Q)⁻¹) := by simp
    _ = (W.e 0 Q * W.e 0 Q) * (W.e 0 Q)⁻¹ := by rw [mul_assoc]
    _ = W.e 0 Q * (W.e 0 Q)⁻¹ := by rw [← h]
    _ = 1 := mul_inv_cancel _

lemma map_zero_right (P : G) : W.e P 0 = 1 := by
  have h := W.map_add_right P 0 0
  rw [add_zero] at h
  calc W.e P 0 = W.e P 0 * (W.e P 0 * (W.e P 0)⁻¹) := by simp
    _ = (W.e P 0 * W.e P 0) * (W.e P 0)⁻¹ := by rw [mul_assoc]
    _ = W.e P 0 * (W.e P 0)⁻¹ := by rw [← h]
    _ = 1 := mul_inv_cancel _

/-- Left and right negation: `e(-P, Q) = e(P, Q)⁻¹` and `e(P, -Q) = e(P, Q)⁻¹`. -/
lemma map_neg_left (P Q : G) : W.e (-P) Q = (W.e P Q)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← W.map_add_left, neg_add_cancel, W.map_zero_left]

lemma map_neg_right (P Q : G) : W.e P (-Q) = (W.e P Q)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← W.map_add_right, neg_add_cancel, W.map_zero_right]

lemma map_nsmul_left (a : ℕ) (P Q : G) : W.e (a • P) Q = (W.e P Q) ^ a := by
  induction a with
  | zero => simp [W.map_zero_left]
  | succ a ih =>
      rw [succ_nsmul, W.map_add_left, ih, pow_succ]

lemma map_nsmul_right (b : ℕ) (P Q : G) : W.e P (b • Q) = (W.e P Q) ^ b := by
  induction b with
  | zero => simp [W.map_zero_right]
  | succ b ih =>
      rw [succ_nsmul, W.map_add_right, ih, pow_succ]

lemma map_zsmul_left (a : ℤ) (P Q : G) : W.e (a • P) Q = (W.e P Q) ^ a := by
  cases a with
  | ofNat k =>
      simpa using W.map_nsmul_left k P Q
  | negSucc k =>
      rw [negSucc_zsmul, W.map_neg_left, W.map_nsmul_left, zpow_negSucc]

lemma map_zsmul_right (b : ℤ) (P Q : G) : W.e P (b • Q) = (W.e P Q) ^ b := by
  cases b with
  | ofNat k =>
      simpa using W.map_nsmul_right k P Q
  | negSucc k =>
      rw [negSucc_zsmul, W.map_neg_right, W.map_nsmul_right, zpow_negSucc]

/-- **Weil Pairing Skew-Symmetry & Full `ℕ`/`ℤ` Bilinearity**:
    1. `e(P, Q) * e(Q, P) = 1` (antisymmetry from alternation + bilinearity),
    2. `∀ a b : ℕ, e(a • P, b • Q) = e(P, Q) ^ (a * b)`,
    3. `∀ a b : ℤ, e(a • P, b • Q) = e(P, Q) ^ (a * b)`! -/
theorem weil_pairing_antisym_and_smul (P Q : G) :
    W.e P Q * W.e Q P = 1 ∧
    (∀ a b : ℕ, W.e (a • P) (b • Q) = (W.e P Q) ^ (a * b)) ∧
    (∀ a b : ℤ, W.e (a • P) (b • Q) = (W.e P Q) ^ (a * b)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := W.self_eq_one (P + Q)
    rw [W.map_add_left, W.map_add_right, W.map_add_right,
        W.self_eq_one P, W.self_eq_one Q, one_mul, mul_one] at h
    exact h
  · intro a b
    rw [W.map_nsmul_left, W.map_nsmul_right, ← pow_mul, mul_comm b a]
  · intro a b
    rw [W.map_zsmul_left, W.map_zsmul_right, ← zpow_mul, mul_comm b a]

/-- **Prime-Order `r`-Torsion Root-of-Unity Image**:
    if `r` is prime, `r • P = 0`, and `e(P, T) ≠ 1`, then `e(P, T) ^ r = 1` and
    **`orderOf (e P T) = r`**! -/
theorem weil_pairing_prime_order {r : ℕ} (hr : Nat.Prime r) (P T : G)
    (hP : r • P = 0) (hne : W.e P T ≠ 1) :
    (W.e P T) ^ r = 1 ∧ orderOf (W.e P T) = r := by
  have hpow : (W.e P T) ^ r = 1 := by
    rw [← W.map_nsmul_left, hP, W.map_zero_left]
  have hdvd : orderOf (W.e P T) ∣ r := orderOf_dvd_of_pow_eq_one hpow
  rcases hr.eq_one_or_self_of_dvd _ hdvd with h1 | hr_eq
  · exfalso
    exact hne (orderOf_eq_one_iff.mp h1)
  · exact ⟨hpow, hr_eq⟩

/-- **MOV (Menezes-Okamoto-Vanstone, IEEE TIT 1993) Exact ECDLP-to-`F_{q^k}^*` Reduction**:
    given prime `r`, `r`-torsion point `P` (`r • P = 0`), target `Q = d • P`, and `T` with
    `e(P, T) ≠ 1`, let `g := e(P, T)` and `h := e(Q, T)`. Then:
    1. `orderOf g = r`,
    2. `h = g ^ d`, AND
    3. **`∀ d' : ℕ, g ^ d' = h ↔ d' % r = d % r`** (exact iff equivalence between ECDLP
       in `⟨P⟩` and finite-field DLP in `⟨g⟩`)! -/
theorem mov_ecdlp_to_ffdlp_reduction {r : ℕ} (hr : Nat.Prime r) (P Q T : G) (d : ℕ)
    (hP : r • P = 0) (hQ : Q = d • P) (hne : W.e P T ≠ 1) :
    let g := W.e P T
    let h := W.e Q T
    orderOf g = r ∧ h = g ^ d ∧ (∀ d' : ℕ, g ^ d' = h ↔ d' % r = d % r) := by
  intro g h
  have hord : orderOf g = r := (W.weil_pairing_prime_order hr P T hP hne).2
  have hpow : h = g ^ d := by
    dsimp only [g, h]
    rw [hQ, W.map_nsmul_left]
  refine ⟨hord, hpow, fun d' => ?_⟩
  rw [hpow, pow_eq_pow_iff_modEq, hord, Nat.ModEq]

/-- **Pairing DDH Oracle Collapse (Frey-Rück 1994 / Joux 2000) & BLS Signature Soundness (2001)**:
    given prime `r`, `P` with `r • P = 0`, and a distortion endomorphism `ψ : G →+ G` such that
    `e(P, ψ(P)) ≠ 1`:
    1. **Exact DDH Oracle**: `e(a • P, ψ(b • P)) = e(P, ψ(c • P)) ↔ (a * b) % r = c % r`;
    2. **BLS Completeness**: for any `sk : ℕ` and `H : G`, `e(sk • H, ψ(P)) = e(H, ψ(sk • P))`;
    3. **BLS Soundness**: for `H = h • P` with `h % r ≠ 0`, `σ = s • P` verifies iff
       `s % r = (sk * h) % r`! -/
theorem pairing_ddh_and_bls_soundness {r : ℕ} (hr : Nat.Prime r) (P : G)
    (ψ : G →+ G) (hP : r • P = 0) (hne : W.e P (ψ P) ≠ 1) :
    (∀ a b c : ℕ, W.e (a • P) (ψ (b • P)) = W.e P (ψ (c • P)) ↔ (a * b) % r = c % r) ∧
    (∀ (sk : ℕ) (H : G), W.e (sk • H) (ψ P) = W.e H (ψ (sk • P))) ∧
    (∀ sk h s : ℕ, h % r ≠ 0 →
      (W.e (s • P) (ψ P) = W.e (h • P) (ψ (sk • P)) ↔ s % r = (sk * h) % r)) := by
  have hord : orderOf (W.e P (ψ P)) = r := (W.weil_pairing_prime_order hr P (ψ P) hP hne).2
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    rw [map_nsmul ψ b P, map_nsmul ψ c P,
        (W.weil_pairing_antisym_and_smul P (ψ P)).2.1 a b,
        W.map_nsmul_right c P (ψ P), pow_eq_pow_iff_modEq, hord, Nat.ModEq]
  · intro sk H
    rw [map_nsmul ψ sk P, W.map_nsmul_left, W.map_nsmul_right]
  · intro sk h s _hh
    rw [map_nsmul ψ sk P, W.map_nsmul_left s P (ψ P),
        (W.weil_pairing_antisym_and_smul P (ψ P)).2.1 h sk,
        pow_eq_pow_iff_modEq, hord, Nat.ModEq, mul_comm h sk]

end AlternatingBilinearPairing

/-! ### Section 3: Embedding-Degree Divisibility & Supersingular `j = 0` (`k = 2`) Collapse -/

/-- **MOV Embedding-Degree Divisibility Theorem**:
    if a finite field `F` of cardinality `|F| = q ^ k` contains a unit `g : Fˣ` of exact
    multiplicative order `r` (such as `g = e_r(P, T) ∈ μ_r(F_{q^k}^*)`), then
    **`r ∣ q ^ k - 1`** AND **`orderOf (q : ZMod r) ∣ k`**! -/
theorem mov_embedding_degree_dvd {F : Type*} [Field F] [Fintype F]
    (q k r : ℕ) (hcard : Fintype.card F = q ^ k) (g : Fˣ) (hord : orderOf g = r) :
    r ∣ q ^ k - 1 ∧ orderOf (q : ZMod r) ∣ k := by
  classical
  have hdvd : r ∣ q ^ k - 1 := by
    have h1 : orderOf g ∣ Fintype.card Fˣ := orderOf_dvd_card
    rw [hord, Fintype.card_units, hcard] at h1
    exact h1
  refine ⟨hdvd, ?_⟩
  apply orderOf_dvd_of_pow_eq_one
  have hqk_pos : 1 ≤ q ^ k := by
    have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    omega
  have hcast : ((q ^ k - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hdvd
  have hsub : ((q ^ k : ℕ) : ZMod r) - 1 = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_sub hqk_pos]
    exact hcast
  rw [Nat.cast_pow] at hsub
  exact sub_eq_zero.mp hsub

/-- **Supersingular `j = 0` (`p ≡ 2 mod 3`) Embedding-Degree Collapse (`k = 2`)**:
    for ANY prime `p` and ANY odd prime `r ∣ p + 1` (every prime divisor `r > 2` of
    `#E(F_p) = p + 1` on a supersingular `y^2 = x^3 + b` curve):
    1. **`¬ (r ∣ p - 1)`** (so embedding degree `k > 1`),
    2. **`r ∣ p ^ 2 - 1`** (so embedding degree divides `2`), AND
    3. **`orderOf (p : ZMod r) = 2`** (exact MOV collapse into `F_{p^2}^*`)! -/
theorem supersingular_j0_embedding_deg_two (p r : ℕ) (hp : 1 ≤ p) (hr : Nat.Prime r)
    (hr2 : r ≠ 2) (hdvd : r ∣ p + 1) :
    ¬ (r ∣ p - 1) ∧ r ∣ p ^ 2 - 1 ∧ orderOf (p : ZMod r) = 2 := by
  have hr3 : 3 ≤ r := by
    have := hr.two_le; omega
  have hnot1 : ¬ (r ∣ p - 1) := by
    intro h1
    have hdiff : (p - 1) + 2 = p + 1 := by omega
    have hr_dvd2 : r ∣ 2 := (Nat.dvd_add_right h1).mp (hdiff.symm ▸ hdvd)
    have hle : r ≤ 2 := Nat.le_of_dvd (by omega) hr_dvd2
    omega
  have hdvd2 : r ∣ p ^ 2 - 1 := by
    have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      zify [hp, show 1 ≤ p ^ 2 by nlinarith]
      ring
    rw [hfac]
    exact dvd_mul_of_dvd_right hdvd (p - 1)
  have hord2 : orderOf (p : ZMod r) = 2 := by
    have hp_eq_neg1 : (p : ZMod r) = -1 := by
      have h0 : ((p + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hdvd
      rw [Nat.cast_add, Nat.cast_one] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hsq : (p : ZMod r) ^ 2 = 1 := by
      rw [hp_eq_neg1]; norm_num
    have hdvd_ord : orderOf (p : ZMod r) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd_ord with h1 | h2
    · exfalso
      have hp1 : (p : ZMod r) = 1 := orderOf_eq_one_iff.mp h1
      have hsub : ((p - 1 : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_sub hp, Nat.cast_one, hp1, sub_self]
      exact hnot1 ((ZMod.natCast_eq_zero_iff _ r).mp hsub)
    · exact h2
  exact ⟨hnot1, hdvd2, hord2⟩

end WeilMOVPairing

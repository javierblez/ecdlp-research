import Mathlib

/-!
# Arikan (IEEE TIT 2009) Polar Codes (`G_2^{⊗n}` Involution & Martingale Conservation) +
# Okamoto-Uchiyama (EUROCRYPT 1998) `p^2 q` Homomorphic Cryptosystem in Lean 4 + Mathlib

Self-contained machine-checked formalization of two foundational coding-theory & cryptographic
constructions:

1. **Arikan (2009) Polar Codes & Channel Polarization**:
   - Arbitrary `n`-stage Arikan Kronecker transform `G_2^{⊗n}` over `GF(2) = ZMod 2` on
     `2^n`-bit binary-tree vectors `PolarVec n`.
   - Exact linearity (`arikan_polar_linear`) and **Exact Self-Inverse Involution**
     (`arikan_polar_involutive`): `polarEnc (polarEnc u) = u` for EVERY depth `n : ℕ`!
   - **Exact BEC Bhattacharyya Polarization & Martingale Conservation**
     (`arikan_bhattacharyya_polarization`): for every erasure probability `Z ∈ [0, 1]` in `ℚ`,
     `Z⁺ = Z^2` and `Z⁻ = 2*Z - Z^2` satisfy exact martingale conservation `Z⁺ + Z⁻ = 2*Z`,
     exact ordering `0 ≤ Z⁺ ≤ Z ≤ Z⁻ ≤ 1`, and polarization spread `Z⁻ - Z⁺ = 2*Z*(1 - Z)`.

2. **Okamoto-Uchiyama (EUROCRYPT 1998) `p^2 q` Additive Homomorphic Cryptosystem**:
   - Exact binomial lifting modulo `p^2` (`ou_binomial_mod_psq_zmod` and integer lifting
     `ou_log_homomorphism_zmod`): `L((1 + k*p)^m) = ((1 + k*p)^m - 1) / p ≡ m * k (mod p)`.
   - Exact additive and scalar ciphertext homomorphisms (`ou_homomorphic_add`,
     `ou_homomorphic_smul`).
   - Exact randomizer blinding annihilation modulo `p^2` (`ou_mask_annihilation`):
     for `h = g^(p^2 * q)` in a group of exponent dividing `p * (p - 1)`,
     `E(m, r)^(p - 1) = (g^(p - 1))^m`, enabling exact decryption via `L(c^(p - 1)) / L(g^(p - 1))`.

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace PolarOkamotoUchiyama

/-! ### Section 1: Arikan (2009) Polar Codes & Channel Polarization -/

/-- Recursive `2^n`-bit vector over `GF(2) = ZMod 2` for `n`-stage Arikan polar coding. -/
abbrev PolarVec : ℕ → Type
  | 0 => ZMod 2
  | n + 1 => PolarVec n × PolarVec n

/-- Componentwise XOR addition on `PolarVec n`. -/
def polarAdd : ∀ {n : ℕ}, PolarVec n → PolarVec n → PolarVec n
  | 0, a, b => a + b
  | _ + 1, (a1, a2), (b1, b2) => (polarAdd a1 b1, polarAdd a2 b2)

/-- Recursive `n`-stage Arikan polar transform `G_2^{⊗n}`: `(u1, u2) ↦ (G(u1 + u2), G(u2))`. -/
def polarEnc : ∀ {n : ℕ}, PolarVec n → PolarVec n
  | 0, a => a
  | _ + 1, (u1, u2) => (polarEnc (polarAdd u1 u2), polarEnc u2)

private lemma zmod2_add_cancel (a b : ZMod 2) : a + b + b = a := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma polarAdd_self_cancel : ∀ {n : ℕ} (a b : PolarVec n),
    polarAdd (polarAdd a b) b = a
  | 0, a, b => zmod2_add_cancel a b
  | _ + 1, (a1, a2), (b1, b2) => by
    simp only [polarAdd]
    exact Prod.ext (polarAdd_self_cancel a1 b1) (polarAdd_self_cancel a2 b2)

private lemma polarAdd_interchange : ∀ {n : ℕ} (a b c d : PolarVec n),
    polarAdd (polarAdd a b) (polarAdd c d) = polarAdd (polarAdd a c) (polarAdd b d)
  | 0, a, b, c, d => by simp only [polarAdd]; ring
  | _ + 1, (a1, a2), (b1, b2), (c1, c2), (d1, d2) => by
    simp only [polarAdd]
    exact Prod.ext (polarAdd_interchange a1 b1 c1 d1) (polarAdd_interchange a2 b2 c2 d2)

/-- **Arikan Polar Transform `GF(2)`-Linearity**:
    for every depth `n : ℕ`, `G_2^{⊗n}(u + v) = G_2^{⊗n}(u) + G_2^{⊗n}(v)`. -/
theorem arikan_polar_linear : ∀ {n : ℕ} (u v : PolarVec n),
    polarEnc (polarAdd u v) = polarAdd (polarEnc u) (polarEnc v)
  | 0, _, _ => rfl
  | _ + 1, (u1, u2), (v1, v2) => by
    simp only [polarAdd, polarEnc]
    refine Prod.ext ?_ ?_
    · rw [polarAdd_interchange, arikan_polar_linear]
    · exact arikan_polar_linear u2 v2

/-- **Arikan `G_2^{⊗n}` Exact Self-Inverse Involution**:
    for EVERY stage depth `n : ℕ` and EVERY `2^n`-bit vector `u : PolarVec n`,
    `polarEnc (polarEnc u) = u` (`(G_2^{⊗n})^2 = I_{2^n}` over `GF(2)`). -/
theorem arikan_polar_involutive : ∀ {n : ℕ} (u : PolarVec n),
    polarEnc (polarEnc u) = u
  | 0, _ => rfl
  | _ + 1, (u1, u2) => by
    simp only [polarEnc]
    refine Prod.ext ?_ ?_
    · rw [← arikan_polar_linear, polarAdd_self_cancel, arikan_polar_involutive u1]
    · exact arikan_polar_involutive u2

/-- **Arikan BEC Channel Polarization Martingale Conservation & Spread**:
    for any erasure probability `Z ∈ [0, 1]` in `ℚ`, the synthetic polarized channels
    `Z⁺ = Z^2` and `Z⁻ = 2*Z - Z^2` satisfy:
    1. exact martingale conservation `Z⁺ + Z⁻ = 2 * Z`,
    2. exact interval & ordering bounds `0 ≤ Z⁺ ≤ Z ≤ Z⁻ ≤ 1`,
    3. exact polarization spread `Z⁻ - Z⁺ = 2 * Z * (1 - Z)` (strictly positive for `0 < Z < 1`). -/
theorem arikan_bhattacharyya_polarization (Z : ℚ) (h0 : 0 ≤ Z) (h1 : Z ≤ 1) :
    let Z_plus : ℚ := Z ^ 2
    let Z_minus : ℚ := 2 * Z - Z ^ 2
    Z_plus + Z_minus = 2 * Z ∧
    0 ≤ Z_plus ∧ Z_plus ≤ Z ∧ Z ≤ Z_minus ∧ Z_minus ≤ 1 ∧
    Z_minus - Z_plus = 2 * Z * (1 - Z) := by
  intro Z_plus Z_minus
  dsimp only [Z_plus, Z_minus]
  refine ⟨by ring, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by ring⟩

/-! ### Section 2: Okamoto-Uchiyama (EUROCRYPT 1998) `p^2 q` Homomorphic Encryption -/

/-- **Okamoto-Uchiyama Binomial Lifting in `ZMod (p^2)`**:
    `(1 + k * p)^m = 1 + m * k * p` in `ZMod (p^2)` for all `p k m : ℕ`. -/
theorem ou_binomial_mod_psq_zmod (p k m : ℕ) :
    ((1 : ZMod (p ^ 2)) + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ^ m =
      1 + (m : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have hcast : ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) := by
      push_cast; ring
    rw [hcast, ZMod.natCast_self]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ _ m, ih]
    push_cast
    calc (1 + (m : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
          (1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))
        = 1 + ((m : ZMod (p ^ 2)) + 1) * (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) +
          (m : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) ^ 2 *
          ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring
      _ = 1 + ((m : ZMod (p ^ 2)) + 1) * (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
          rw [hp2, mul_zero, add_zero]

private lemma int_binomial_psq (p k : ℤ) (m : ℕ) :
    ∃ c : ℤ, (1 + k * p) ^ m = 1 + (m : ℤ) * k * p + c * p ^ 2 := by
  induction m with
  | zero => exact ⟨0, by ring⟩
  | succ m ih =>
    rcases ih with ⟨c, hc⟩
    refine ⟨c + (m : ℤ) * k ^ 2 + c * k * p, ?_⟩
    rw [pow_succ, hc]
    push_cast
    ring

/-- **Okamoto-Uchiyama Logarithm `L(x) = (x - 1) / p` Homomorphism**:
    for any nonzero `p : ℕ`, integer `k : ℤ`, and exponent `m : ℕ`, the exact integer quotient
    `L((1 + k * p)^m) = ((1 + k * p)^m - 1) / p` projects to `(m : ZMod p) * (k : ZMod p)` in `ZMod p`! -/
theorem ou_log_homomorphism_zmod (p : ℕ) (hp : p ≠ 0) (k : ℤ) (m : ℕ) :
    ((((1 + k * (p : ℤ)) ^ m - 1) / (p : ℤ) : ℤ) : ZMod p) = (m : ZMod p) * (k : ZMod p) := by
  rcases int_binomial_psq (p : ℤ) k m with ⟨c, hc⟩
  have hpz : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp
  have hdiv : ((1 + k * (p : ℤ)) ^ m - 1) / (p : ℤ) = (m : ℤ) * k + c * (p : ℤ) := by
    have hnum : (1 + k * (p : ℤ)) ^ m - 1 = ((m : ℤ) * k + c * (p : ℤ)) * (p : ℤ) := by
      linear_combination hc
    rw [hnum, Int.mul_ediv_cancel _ hpz]
  rw [hdiv]
  push_cast
  rw [ZMod.natCast_self, mul_zero, add_zero]

/-- Okamoto-Uchiyama encryption `E(m, r) = g^m * h^r` in a commutative group `G`. -/
def ouEnc {G : Type*} [CommGroup G] (g h : G) (m r : ℕ) : G :=
  g ^ m * h ^ r

/-- **Okamoto-Uchiyama Additive Homomorphism**: `E(m1, r1) * E(m2, r2) = E(m1 + m2, r1 + r2)`. -/
theorem ou_homomorphic_add {G : Type*} [CommGroup G] (g h : G) (m1 m2 r1 r2 : ℕ) :
    ouEnc g h m1 r1 * ouEnc g h m2 r2 = ouEnc g h (m1 + m2) (r1 + r2) := by
  unfold ouEnc
  rw [pow_add, pow_add]
  calc g ^ m1 * h ^ r1 * (g ^ m2 * h ^ r2)
      = g ^ m1 * (h ^ r1 * g ^ m2) * h ^ r2 := by rw [mul_assoc, mul_assoc, ← mul_assoc (h ^ r1)]
    _ = g ^ m1 * (g ^ m2 * h ^ r1) * h ^ r2 := by rw [mul_comm (h ^ r1) (g ^ m2)]
    _ = g ^ m1 * g ^ m2 * (h ^ r1 * h ^ r2) := by rw [← mul_assoc, mul_assoc]

/-- **Okamoto-Uchiyama Scalar Homomorphism**: `E(m, r)^c = E(c * m, c * r)`. -/
theorem ou_homomorphic_smul {G : Type*} [CommGroup G] (g h : G) (m r c : ℕ) :
    (ouEnc g h m r) ^ c = ouEnc g h (c * m) (c * r) := by
  unfold ouEnc
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m c, mul_comm r c]

/-- **Okamoto-Uchiyama Randomizer Blinding Annihilation Modulo `p^2`**:
    in any commutative group `G` of exponent dividing `p * (p - 1)` (modeling `(ℤ/p^2ℤ)ˣ`),
    with public key `h = g^(p^2 * q)`, raising `E(m, r)` to `p - 1` annihilates `h^r` completely:
    `E(m, r)^(p - 1) = (g^(p - 1))^m`. -/
theorem ou_mask_annihilation {G : Type*} [CommGroup G] (g : G) (p q m r : ℕ)
    (hφ : ∀ u : G, u ^ (p * (p - 1)) = 1) :
    let h : G := g ^ (p ^ 2 * q)
    (ouEnc g h m r) ^ (p - 1) = (g ^ (p - 1)) ^ m := by
  intro h
  dsimp only [h]
  unfold ouEnc
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have hexp : p ^ 2 * q * (r * (p - 1)) = (p * (p - 1)) * (p * q * r) := by ring
  rw [hexp, pow_mul g (p * (p - 1)) (p * q * r), hφ g, one_pow, mul_one,
      mul_comm m (p - 1), pow_mul g (p - 1) m]

end PolarOkamotoUchiyama

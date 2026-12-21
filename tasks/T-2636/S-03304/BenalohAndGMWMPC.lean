import Mathlib

/-!
# Benaloh (1994) Higher-Residuosity Homomorphic Encryption & GMW (STOC 1987) Boolean MPC
# (with Brassard-Crépeau-Robert 1986 1-out-of-4 OT Reduction) in Lean 4 + Mathlib

Self-contained machine-checked formalization of two classical cryptographic protocols:

1. **Benaloh (1994) Higher-Residuosity Homomorphic Cryptosystem**:
   - Additive ciphertext homomorphism (`benaloh_homomorphic_add`):
     `E(m1, u1) * E(m2, u2) = E(m1 + m2, u1 * u2)`.
   - Scalar exponentiation homomorphism (`benaloh_homomorphic_smul`):
     `E(m, u)^k = E(k * m, u^k)`.
   - Exact randomizer blinding annihilation (`benaloh_mask_annihilation`):
     for group exponent `r * e` (`∀ u, u^(r * e) = 1`), `E(m, u)^e = (y^e)^m`.
   - Exact decryption uniqueness (`benaloh_decrypt_unique`): when `y^e` has exact order `r`,
     messages `m1, m2 < r` yield equal decrypted group elements iff `m1 = m2`.

2. **GMW (Goldreich-Micali-Wigderson, STOC 1987) Boolean Circuit MPC & 1-out-of-4 OT**:
   - Free local XOR and NOT gates (`gmw_xor_free`, `gmw_not_free`).
   - Exact 2-party OT-based AND gate over `ZMod 2` (`gmw_and_ot_exact`):
     `zA + zB = (xA + xB) * (yA + yB)`.
   - Exact Brassard-Crépeau-Robert (1986) reduction of 1-out-of-4 OT to three 1-out-of-2 OTs
     over any characteristic-2 ring/bitstring space (`ot14_from_three_ot12_exact`).
   - Exact general `n`-party GMW multiplication via pairwise 2-party OT cross-term shares
     (`gmw_nparty_and_exact`): `∑ i, z i = (∑ i, x i) * (∑ j, y j)`.

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace BenalohGMW

/-! ### Section 1: Benaloh (1994) Higher-Residuosity Homomorphic Encryption -/

/-- Benaloh encryption `E(m, u) = y^m * u^r` in an abstract commutative group `G`
    (modeling `(ℤ/Nℤ)ˣ`). -/
def benalohEnc {G : Type*} [CommGroup G] (y : G) (r m : ℕ) (u : G) : G :=
  y ^ m * u ^ r

/-- **Benaloh Additive Homomorphism**: multiplying ciphertexts adds plaintexts and multiplies
    blinding randomizers: `E(m1, u1) * E(m2, u2) = E(m1 + m2, u1 * u2)`. -/
theorem benaloh_homomorphic_add {G : Type*} [CommGroup G] (y u1 u2 : G) (r m1 m2 : ℕ) :
    benalohEnc y r m1 u1 * benalohEnc y r m2 u2 = benalohEnc y r (m1 + m2) (u1 * u2) := by
  unfold benalohEnc
  rw [pow_add, mul_pow]
  calc y ^ m1 * u1 ^ r * (y ^ m2 * u2 ^ r)
      = y ^ m1 * (u1 ^ r * y ^ m2) * u2 ^ r := by rw [mul_assoc, mul_assoc, ← mul_assoc (u1 ^ r)]
    _ = y ^ m1 * (y ^ m2 * u1 ^ r) * u2 ^ r := by rw [mul_comm (u1 ^ r) (y ^ m2)]
    _ = y ^ m1 * y ^ m2 * (u1 ^ r * u2 ^ r) := by rw [← mul_assoc, mul_assoc]

/-- **Benaloh Scalar-Multiplication Homomorphism**: raising a ciphertext to `k` scales the
    plaintext by `k`: `E(m, u)^k = E(k * m, u^k)`. -/
theorem benaloh_homomorphic_smul {G : Type*} [CommGroup G] (y u : G) (r m k : ℕ) :
    (benalohEnc y r m u) ^ k = benalohEnc y r (k * m) (u ^ k) := by
  unfold benalohEnc
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m k, mul_comm r k, pow_mul u k r]

/-- **Benaloh Randomizer Annihilation**:
    in a group of exponent dividing `r * e` (`∀ u, u^(r * e) = 1`, e.g. `e = φ(N) / r`),
    raising `E(m, u)` to `e` annihilates the blinding factor `u^r` completely:
    `E(m, u)^e = (y^e)^m`. -/
theorem benaloh_mask_annihilation {G : Type*} [CommGroup G] (y u : G) (r e m : ℕ)
    (hφ : ∀ g : G, g ^ (r * e) = 1) :
    (benalohEnc y r m u) ^ e = (y ^ e) ^ m := by
  unfold benalohEnc
  rw [mul_pow, ← pow_mul, ← pow_mul, hφ u, mul_one, mul_comm m e, pow_mul]

/-- **Benaloh Exact Decryption Uniqueness**:
    if `∀ g, g^(r * e) = 1` and `y^e` has no smaller positive period below `r`
    (`∀ d, 0 < d → d < r → (y^e)^d ≠ 1`), then any two messages `m1, m2 < r` producing
    equal decryption powers `E(m1, u1)^e = E(m2, u2)^e` must be identical (`m1 = m2`). -/
theorem benaloh_decrypt_unique {G : Type*} [CommGroup G] (y u1 u2 : G) (r e m1 m2 : ℕ)
    (hφ : ∀ g : G, g ^ (r * e) = 1)
    (hord : ∀ d : ℕ, 0 < d → d < r → (y ^ e) ^ d ≠ 1)
    (hm1 : m1 < r) (hm2 : m2 < r)
    (heq : (benalohEnc y r m1 u1) ^ e = (benalohEnc y r m2 u2) ^ e) :
    m1 = m2 := by
  rw [benaloh_mask_annihilation y u1 r e m1 hφ, benaloh_mask_annihilation y u2 r e m2 hφ] at heq
  rcases lt_trichotomy m1 m2 with hlt | rfl | hgt
  · have hsplit : m1 + (m2 - m1) = m2 := Nat.add_sub_of_le (le_of_lt hlt)
    have hmul : (y ^ e) ^ m1 * 1 = (y ^ e) ^ m1 * (y ^ e) ^ (m2 - m1) := by
      rw [mul_one, ← pow_add, hsplit, heq]
    have hone : (y ^ e) ^ (m2 - m1) = 1 := (mul_left_cancel hmul).symm
    exact absurd hone (hord (m2 - m1) (by omega) (by omega))
  · rfl
  · have hsplit : m2 + (m1 - m2) = m1 := Nat.add_sub_of_le (le_of_lt hgt)
    have hmul : (y ^ e) ^ m2 * 1 = (y ^ e) ^ m2 * (y ^ e) ^ (m1 - m2) := by
      rw [mul_one, ← pow_add, hsplit, heq]
    have hone : (y ^ e) ^ (m1 - m2) = 1 := (mul_left_cancel hmul).symm
    exact absurd hone (hord (m1 - m2) (by omega) (by omega))

/-! ### Section 2: GMW (STOC 1987) Boolean MPC & 1-out-of-4 OT Reduction -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- **GMW Free Local XOR Gate**: local addition of additive shares computes the XOR without
    any communication. -/
theorem gmw_xor_free {R : Type*} [CommRing R] (xA xB yA yB : R) :
    (xA + yA) + (xB + yB) = (xA + xB) + (yA + yB) := by
  ring

/-- **GMW Free Local NOT Gate**: Party A flipping its share (`+ 1` in `ZMod 2`) negates the
    reconstructed secret bit without any communication. -/
theorem gmw_not_free {R : Type*} [CommRing R] (xA xB : R) :
    (xA + 1) + xB = (xA + xB) + 1 := by
  ring

/-- **GMW (STOC 1987) 2-Party 1-out-of-4 OT AND Gate Exactness**:
    Alice holds shares `(xA, yA)` and random mask `rA ∈ ZMod 2`, constructs the 4-entry OT table
    `T bX bY = rA + (xA + bX) * (yA + bY)`, outputs `zA = rA`, and Bob retrieves `zB = T xB yB`
    via 1-out-of-4 OT. Then **`zA + zB = (xA + xB) * (yA + yB)`**. -/
theorem gmw_and_ot_exact (xA xB yA yB rA : ZMod 2) :
    let T : ZMod 2 → ZMod 2 → ZMod 2 := fun bX bY => rA + (xA + bX) * (yA + bY)
    rA + T xB yB = (xA + xB) * (yA + yB) := by
  intro T
  dsimp only [T]
  calc rA + (rA + (xA + xB) * (yA + yB))
      = (rA + rA) + (xA + xB) * (yA + yB) := by ring
    _ = (xA + xB) * (yA + yB) := by rw [zmod2_add_self, zero_add]

/-- **Brassard-Crépeau-Robert (1986) Exact Reduction of 1-out-of-4 OT to Three 1-out-of-2 OTs**:
    over ANY characteristic-2 additive group/ring `R` (`∀ x, x + x = 0`, modeling bitstrings of
    arbitrary length), masking the 4 table entries `T(b0, b1)` with 3 pairs of 1-out-of-2 OT keys
    `(k0, k1, k2)` lets a receiver who obtains `(k0 s0, k1 s1, k2 s1)` recover `T s0 s1` EXACTLY. -/
theorem ot14_from_three_ot12_exact {R : Type*} [CommRing R]
    (hchar2 : ∀ x : R, x + x = 0)
    (T : Bool → Bool → R) (k0 k1 k2 : Bool → R) (s0 s1 : Bool) :
    let enc : Bool → Bool → R := fun b0 b1 =>
      T b0 b1 + k0 b0 + (if b0 then k2 b1 else k1 b1)
    let r0 : R := k0 s0
    let r1 : R := k1 s1
    let r2 : R := k2 s1
    enc s0 s1 + r0 + (if s0 then r2 else r1) = T s0 s1 := by
  intro enc r0 r1 r2
  dsimp only [enc, r0, r1, r2]
  cases s0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · calc T false s1 + k0 false + k1 s1 + k0 false + k1 s1
        = T false s1 + (k0 false + k0 false) + (k1 s1 + k1 s1) := by ring
      _ = T false s1 := by rw [hchar2, hchar2, add_zero, add_zero]
  · calc T true s1 + k0 true + k2 s1 + k0 true + k2 s1
        = T true s1 + (k0 true + k0 true) + (k2 s1 + k2 s1) := by ring
      _ = T true s1 := by rw [hchar2, hchar2, add_zero, add_zero]

/-- **General `n`-Party GMW Multiplication Exactness via Pairwise 2-Party OT Shares**:
    for ANY `n` parties holding additive shares `x, y : Fin n → R` over ANY commutative ring `R`,
    and pairwise 2-party cross-term shares `u, v` satisfying `u i j + v i j = x i * y j + x j * y i`
    for all `i < j`, summing each party's output share
    `z i = x i * y i + ∑_{j > i} u i j + ∑_{j < i} v j i`
    reconstructs the EXACT global product `(∑ i, x i) * (∑ j, y j)`. -/
theorem gmw_nparty_and_exact {R : Type*} [CommRing R] {n : ℕ}
    (x y : Fin n → R) (u v : Fin n → Fin n → R)
    (hcross : ∀ i j : Fin n, i < j → u i j + v i j = x i * y j + x j * y i) :
    let z : Fin n → R := fun i =>
      x i * y i +
      (∑ j : Fin n, if i < j then u i j else 0) +
      (∑ j : Fin n, if j < i then v j i else 0)
    (∑ i : Fin n, z i) = (∑ i : Fin n, x i) * (∑ j : Fin n, y j) := by
  intro z
  dsimp only [z]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hswap_v : (∑ i : Fin n, ∑ j : Fin n, if j < i then v j i else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then v i j else 0) := by
    rw [Finset.sum_comm]
  rw [hswap_v, add_assoc, ← Finset.sum_add_distrib]
  have hcomb : (∑ i : Fin n, ((∑ j : Fin n, if i < j then u i j else 0) +
      (∑ j : Fin n, if i < j then v i j else 0))) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then x i * y j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if j < i then x i * y j else 0) := by
    have hswap_xy : (∑ i : Fin n, ∑ j : Fin n, if j < i then x i * y j else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if i < j then x j * y i else 0) := by
      rw [Finset.sum_comm]
    rw [hswap_xy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : i < j
    · simp only [hlt, ↓reduceIte]
      exact hcross i j hlt
    · simp only [hlt, ↓reduceIte, add_zero]
  rw [hcomb, ← add_assoc, Finset.sum_mul_sum]
  have hdiag : (∑ i : Fin n, x i * y i) =
      (∑ i : Fin n, ∑ j : Fin n, if i = j then x i * y j else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq Finset.univ i (fun j => x i * y j)]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hne : i ≠ j := ne_of_lt hlt
    have hnlt : ¬ j < i := not_lt_of_gt hlt
    simp only [hne, hlt, hnlt, ↓reduceIte, zero_add, add_zero]
  · have hnlt : ¬ i < i := lt_irrefl i
    simp only [hnlt, ↓reduceIte, add_zero]
  · have hne : i ≠ j := ne_of_gt hgt
    have hnlt : ¬ i < j := not_lt_of_gt hgt
    simp only [hne, hnlt, hgt, ↓reduceIte, zero_add]

end BenalohGMW

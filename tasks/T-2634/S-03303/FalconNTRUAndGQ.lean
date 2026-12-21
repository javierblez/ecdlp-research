import Mathlib

/-!
# Falcon (NIST PQC) NTRU Lattice Trapdoor (`f*G - g*F = q`) & GPV Hash-and-Sign Verification +
# Guillou-Quisquater (CRYPTO 1988) RSA Identification Completeness & Bézout Special Soundness

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Falcon / NTRU Lattice Trapdoor (`f*G - g*F = q`) & Hash-and-Sign Verification**:
   - **Exact NTRU Basis Determinant & Inverse (`ntru_trapdoor_det_inv`)**:
     for trapdoor basis `B = [[g, -f], [G, -F]]` with NTRU equation `f*G - g*F = q`,
     `det B = q` and `[[g, -f], [G, -F]] * [[-F, f], [-G, g]] = [[q, 0], [0, q]]`!
   - **Exact NTRU Public-Key Lattice Membership (`ntru_trapdoor_lattice_eq`)**:
     when `h * f = g` in quotient ring `R` (mod `q`), BOTH basis vectors `(g, -f)` and `(G, -F)`
     satisfy the NTRU lattice equation `g + (-f)*h = 0` AND `(G + (-F)*h)*f = q`!
   - **Exact Falcon GPV Hash-and-Sign Verification (`falcon_verify_exact`)**:
     reducing target `(hm, 0)` by ANY integer combination `z1*(g, -f) + z2*(G, -F)` produces
     signature `(s1, s2)` satisfying `(s1 + s2*h)*f = hm*f - z2*q`, hence `s1 + s2*h = hm` mod `q`!
2. **Guillou-Quisquater (CRYPTO 1988) RSA-Exponent `e` Identification Protocol**:
   - Over ANY commutative group `G` (modeling `(ℤ/Nℤ)ˣ` with public key `J` satisfying `B^e * J = 1`):
     - **Exact GQ Completeness (`gq_id_completeness`)**:
       for commitment `T = r^e`, challenge `d : ℕ`, and response `D = r * B^d`,
       `D^e * J^d = T`!
     - **Exact GQ 2-Special-Soundness Bézout Key Extraction (`gq_special_soundness`)**:
       given TWO accepting transcripts `(d1, D1)` and `(d2, D2)` for the SAME commitment `T`
       with Bézout relation `u * (d2 - d1) + v * e = 1` in `ℤ`, the extracted element
       `X = (D2 * D1⁻¹)^u * J^(-v)` satisfies **`X^e * J = 1`** (an exact valid secret key!)!
-/

namespace FalconNTRUGQ

/-! ## Section 1: Falcon / NTRU Lattice Trapdoor (f*G - g*F = q) & Verification -/

/-- **NTRU / Falcon Trapdoor Matrix Determinant & Adjugate Inverse Identity**:
    for `f * G - g * F = q` over ANY commutative ring `R`,
    1. `g * (-F) - (-f) * G = q` (exact determinant `q`),
    2. `[[g, -f], [G, -F]] * [[-F, f], [-G, g]] = q * I_2`! -/
theorem ntru_trapdoor_det_inv {R : Type*} [CommRing R] (f g F G q : R)
    (hntru : f * G - g * F = q) :
    (g * (-F) - (-f) * G = q) ∧
    (g * (-F) + (-f) * (-G) = q) ∧
    (g * f + (-f) * g = 0) ∧
    (G * (-F) + (-F) * (-G) = 0) ∧
    (G * f + (-F) * g = q) := by
  refine ⟨by linear_combination hntru, by linear_combination hntru, by ring, by ring,
    by linear_combination hntru⟩

/-- **NTRU Trapdoor Basis Lattice Congruences**:
    given NTRU equation `f * G - g * F = q` and public key `h` satisfying `h * f = g`
    (representing `h = g * f⁻¹` in `R_q`):
    1. `(g + (-f) * h) = 0` (first trapdoor vector lies in `ker(1, h)`),
    2. `(G + (-F) * h) * f = q` (second trapdoor vector lies in `ker(1, h)` modulo `q`)! -/
theorem ntru_trapdoor_lattice_eq {R : Type*} [CommRing R] (f g F G q h : R)
    (hntru : f * G - g * F = q) (hpk : h * f = g) :
    g + (-f) * h = 0 ∧ (G + (-F) * h) * f = q := by
  refine ⟨by linear_combination -hpk, ?_⟩
  linear_combination hntru - F * hpk

/-- **Falcon GPV Hash-and-Sign Verification Completeness**:
    sampling short lattice vector `(s1, s2) = (hm, 0) - z1*(g, -f) - z2*(G, -F)` around target
    `(hm, 0)` produces `(s1 + s2 * h) * f = hm * f - z2 * q` over `R`; in particular, whenever
    `q = 0` (working in the quotient ring `R_q`) and `h * f = g` with `f * G - g * F = 0`,
    `s1 + s2 * h = hm` whenever `f` is invertible (`f * finv = 1`)! -/
theorem falcon_verify_exact {R : Type*} [CommRing R] (f g F G q h hm z1 z2 : R)
    (hntru : f * G - g * F = q) (hpk : h * f = g) :
    let s1 := hm - z1 * g - z2 * G
    let s2 := z1 * f + z2 * F
    (s1 + s2 * h) * f = hm * f - z2 * q := by
  intro s1 s2
  dsimp only [s1, s2]
  linear_combination -z2 * hntru + (z1 * f + z2 * F) * hpk

/-- **Falcon Modulo-`q` Verification Over Invertible `f` (`f * finv = 1` in `R_q`)**:
    in `R_q` (`q = 0`, `f * finv = 1`, `h = g * finv`, `f * G - g * F = 0`),
    every Falcon signature `(s1, s2) = (hm - z1*g - z2*G, z1*f + z2*F)` satisfies `s1 + s2*h = hm`! -/
theorem falcon_verify_mod_q {R : Type*} [CommRing R] (f finv g F G hm z1 z2 : R)
    (hfinv : f * finv = 1) (hntru0 : f * G - g * F = 0) :
    let h := g * finv
    let s1 := hm - z1 * g - z2 * G
    let s2 := z1 * f + z2 * F
    s1 + s2 * h = hm := by
  intro h s1 s2
  have hpk : h * f = g := by
    dsimp only [h]
    calc g * finv * f = g * (f * finv) := by ring
      _ = g * 1 := by rw [hfinv]
      _ = g := mul_one g
  have hmul := falcon_verify_exact f g F G 0 h hm z1 z2 hntru0 hpk
  dsimp only [s1, s2] at hmul ⊢
  calc (hm - z1 * g - z2 * G + (z1 * f + z2 * F) * h)
      = (hm - z1 * g - z2 * G + (z1 * f + z2 * F) * h) * (f * finv) := by rw [hfinv, mul_one]
    _ = ((hm - z1 * g - z2 * G + (z1 * f + z2 * F) * h) * f) * finv := by ring
    _ = (hm * f - z2 * 0) * finv := by rw [hmul]
    _ = hm * (f * finv) := by ring
    _ = hm := by rw [hfinv, mul_one]

/-! ## Section 2: Guillou-Quisquater (CRYPTO 1988) RSA Identification Protocol -/

/-- **Guillou-Quisquater (CRYPTO 1988) Exact Verification Completeness**:
    in any commutative group `G` (modeling `(ℤ/Nℤ)ˣ`), if `B^e * J = 1`, commitment `T = r^e`,
    and response `D = r * B^d`, then `D^e * J^d = T`! -/
theorem gq_id_completeness {G : Type*} [CommGroup G] (B J r : G) (e d : ℕ)
    (hkey : B ^ e * J = 1) :
    (r * B ^ d) ^ e * J ^ d = r ^ e := by
  calc (r * B ^ d) ^ e * J ^ d
      = r ^ e * ((B ^ d) ^ e * J ^ d) := by rw [mul_pow, mul_assoc]
    _ = r ^ e * ((B ^ e) ^ d * J ^ d) := by rw [← pow_mul, mul_comm d e, pow_mul]
    _ = r ^ e * (B ^ e * J) ^ d := by rw [← mul_pow]
    _ = r ^ e * 1 ^ d := by rw [hkey]
    _ = r ^ e := by rw [one_pow, mul_one]

/-- **Guillou-Quisquater (CRYPTO 1988) Exact 2-Special-Soundness Bézout Key Extraction**:
    in any commutative group `G`, given TWO accepting transcripts `(d1, D1)` and `(d2, D2)` for
    the SAME commitment `T` (`D1^e * J^d1 = T` and `D2^e * J^d2 = T`) and Bézout integers `u, v : ℤ`
    satisfying `u * ((d2 : ℤ) - d1) + v * (e : ℤ) = 1`, the extracted witness
    `X = (D2 * D1⁻¹) ^ u * J ^ (-v)` satisfies **`X ^ (e : ℤ) * J = 1`** (an exact valid GQ key!)! -/
theorem gq_special_soundness {G : Type*} [CommGroup G] (J T D1 D2 : G) (e d1 d2 : ℕ)
    (u v : ℤ) (hbez : u * ((d2 : ℤ) - (d1 : ℤ)) + v * (e : ℤ) = 1)
    (h1 : D1 ^ e * J ^ d1 = T) (h2 : D2 ^ e * J ^ d2 = T) :
    let X : G := (D2 * D1⁻¹) ^ u * J ^ (-v)
    X ^ (e : ℤ) * J = 1 := by
  intro X
  have hratio : (D2 * D1⁻¹) ^ (e : ℤ) = J ^ ((d1 : ℤ) - (d2 : ℤ)) := by
    have heq : D2 ^ e * J ^ d2 = D1 ^ e * J ^ d1 := h2.trans h1.symm
    have heq_z : D2 ^ (e : ℤ) * J ^ (d2 : ℤ) = D1 ^ (e : ℤ) * J ^ (d1 : ℤ) := by
      simpa only [zpow_natCast] using heq
    have hmul : (D2 * D1⁻¹) ^ (e : ℤ) * J ^ (d2 : ℤ) = J ^ (d1 : ℤ) := by
      rw [mul_zpow, inv_zpow, mul_comm (D2 ^ (e : ℤ)), mul_assoc, heq_z, ← mul_assoc,
          inv_mul_cancel, one_mul]
    calc (D2 * D1⁻¹) ^ (e : ℤ)
        = (D2 * D1⁻¹) ^ (e : ℤ) * (J ^ (d2 : ℤ) * (J ^ (d2 : ℤ))⁻¹) := by rw [mul_inv_cancel, mul_one]
      _ = ((D2 * D1⁻¹) ^ (e : ℤ) * J ^ (d2 : ℤ)) * (J ^ (d2 : ℤ))⁻¹ := by rw [mul_assoc]
      _ = J ^ (d1 : ℤ) * J ^ (-(d2 : ℤ)) := by rw [hmul, zpow_neg]
      _ = J ^ ((d1 : ℤ) - (d2 : ℤ)) := by rw [← zpow_add, sub_eq_add_neg]
  dsimp only [X]
  rw [mul_zpow, ← zpow_mul, mul_comm u (e : ℤ), zpow_mul, hratio, ← zpow_mul, ← zpow_mul, ← zpow_add]
  have hexp : ((d1 : ℤ) - (d2 : ℤ)) * u + (-v) * (e : ℤ) = -1 := by
    linear_combination -hbez
  rw [hexp, zpow_neg_one, inv_mul_cancel]

end FalconNTRUGQ

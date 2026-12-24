import Mathlib

/-!
# T-8047 (ECDH-SelfRed.1): Lean 4 Formalization of ElGamal List Homomorphism,
# CDH-to-SqCDH (2-Call & 3-Call Polarization), Inverse-CDH-to-SqCDH, and
# ECDLP Random Self-Reducibility

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) proving:

1. `elgamal_decrypt_correct` & `elgamal_list_homomorphism`:
   Additive ElGamal over any `AddCommGroup E`: encrypting a list `L : List (ℤ × E)`
   and folding componentwise ciphertext addition equals encrypting
   `((L.map Prod.fst).sum, (L.map Prod.snd).sum)` and decrypts to `(L.map Prod.snd).sum`.
2. `cdh_from_squaring_cdh`:
   Over any prime-order `ZMod r`-module `E` (`[Fact r.Prime]`, `r % 2 = 1`),
   any Squaring-CDH oracle `sq : E → E` (`sq (x • G) = (x ^ 2) • G`) yields exact
   CDH `(a * b) • G` via both:
   - 3-call polarization: `2⁻¹ • (sq (A + B) - sq A - sq B) = (a * b) • G`, and
   - 2-call polarization: `4⁻¹ • (sq (A + B) - sq (A - B)) = (a * b) • G`.
3. `cdh_polarization_two_call`:
   Exact integer divisibility form of 2-call polarization:
   `r ∣ (4 * uInv - 1) → r ∣ (uInv * ((a + b) ^ 2 - (a - b) ^ 2) - a * b)`.
4. `inv_cdh_to_sq_cdh` & `inv_cdh_divisibility`:
   Exact Inverse-CDH-to-Squaring-CDH algebraic identity:
   `(a⁻¹ - (a + 1)⁻¹)⁻¹ - a = a ^ 2` in `ZMod r` (for `a ≠ 0`, `a + 1 ≠ 0`),
   and integer divisibility chaining `r ∣ (a * aInv - 1)`, `r ∣ ((a + 1) * a1Inv - 1)`,
   and `r ∣ ((aInv - a1Inv) * wInv - 1)` to `r ∣ ((wInv - a) - a ^ 2)`.
5. `ecdlp_random_self_reducible`:
   For any prime-order `ZMod r`-module `E`, target `Q = d • G`, and randomizer
   `(u, v) : ZMod r × ZMod r` with `u ≠ 0`:
   - `u • Q + v • G = (u * d + v) • G`,
   - if `d' = u * d + v`, then `u⁻¹ * (d' - v) = d`, and
   - `fun x : ZMod r => u * x + v` is bijective (worst-case to average-case reduction).
-/

namespace EcdhSelfRed

section ElGamalHomomorphism

variable {E : Type*} [AddCommGroup E]

/-- Additive ElGamal encryption `(k • G, M + k • PK)` in an `AddCommGroup E`. -/
def elgamalEnc (G PK : E) (km : ℤ × E) : E × E :=
  (km.1 • G, km.2 + km.1 • PK)

/-- Componentwise addition of ElGamal ciphertexts. -/
def elgamalAdd (c₁ c₂ : E × E) : E × E :=
  (c₁.1 + c₂.1, c₁.2 + c₂.2)

/-- Additive ElGamal decryption `C₂ - d • C₁`. -/
def elgamalDec (d : ℤ) (c : E × E) : E :=
  c.2 - d • c.1

/-- Single-ciphertext ElGamal decryption soundness. -/
theorem elgamal_decrypt_correct (G : E) (d k : ℤ) (M : E) :
    elgamalDec d (elgamalEnc G (d • G) (k, M)) = M := by
  dsimp only [elgamalDec, elgamalEnc]
  rw [smul_smul, smul_smul, mul_comm k d]
  abel

/-- **ElGamal list homomorphism**: folding componentwise ciphertext addition over
an arbitrary list of `(randomness, plaintext)` pairs equals encrypting the
summed randomness and summed plaintexts, and decrypts to the plaintext sum. -/
theorem elgamal_list_homomorphism (G : E) (d : ℤ) (L : List (ℤ × E)) :
    let PK := d • G
    let agg := L.foldr (fun km acc => elgamalAdd (elgamalEnc G PK km) acc) (0, 0)
    agg = elgamalEnc G PK ((L.map Prod.fst).sum, (L.map Prod.snd).sum) ∧
    elgamalDec d agg = (L.map Prod.snd).sum := by
  intro PK agg
  have hfold : agg = elgamalEnc G PK ((L.map Prod.fst).sum, (L.map Prod.snd).sum) := by
    dsimp only [agg]
    induction L with
    | nil =>
        simp [elgamalEnc]
    | cons hd tl ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        rw [ih]
        dsimp only [elgamalAdd, elgamalEnc]
        apply Prod.ext
        · rw [add_zsmul]
        · rw [add_zsmul PK hd.1 (List.map Prod.fst tl).sum]; abel
  refine ⟨hfold, ?_⟩
  rw [hfold]
  exact elgamal_decrypt_correct G d _ _

end ElGamalHomomorphism

section CDHPolarization

/-- **2-call polarization integer divisibility theorem**:
if `r ∣ (4 * uInv - 1)`, then `r ∣ (uInv * ((a + b) ^ 2 - (a - b) ^ 2) - a * b)`. -/
theorem cdh_polarization_two_call (r a b uInv : ℤ)
    (hu : r ∣ 4 * uInv - 1) :
    r ∣ uInv * ((a + b) ^ 2 - (a - b) ^ 2) - a * b := by
  have hmul : r ∣ (a * b) * (4 * uInv - 1) := dvd_mul_of_dvd_right hu (a * b)
  have hid : (a * b) * (4 * uInv - 1) = uInv * ((a + b) ^ 2 - (a - b) ^ 2) - a * b := by ring
  rw [hid] at hmul
  exact hmul

/-- **Inverse-CDH to Squaring-CDH integer divisibility theorem**:
from `r ∣ (a * aInv - 1)`, `r ∣ ((a + 1) * a1Inv - 1)`, and
`r ∣ ((aInv - a1Inv) * wInv - 1)`, proves `r ∣ ((wInv - a) - a ^ 2)`. -/
theorem inv_cdh_divisibility (r a aInv a1Inv wInv : ℤ)
    (ha : r ∣ a * aInv - 1)
    (ha1 : r ∣ (a + 1) * a1Inv - 1)
    (hw : r ∣ (aInv - a1Inv) * wInv - 1) :
    r ∣ (wInv - a) - a ^ 2 := by
  have hdiff : r ∣ a * (a + 1) * (aInv - a1Inv) - 1 := by
    have h1 : r ∣ (a + 1) * (a * aInv - 1) := dvd_mul_of_dvd_right ha (a + 1)
    have h2 : r ∣ a * ((a + 1) * a1Inv - 1) := dvd_mul_of_dvd_right ha1 a
    have hsub : r ∣ (a + 1) * (a * aInv - 1) - a * ((a + 1) * a1Inv - 1) := dvd_sub h1 h2
    have hid : (a + 1) * (a * aInv - 1) - a * ((a + 1) * a1Inv - 1) =
        a * (a + 1) * (aInv - a1Inv) - 1 := by ring
    rw [hid] at hsub
    exact hsub
  have hA : r ∣ wInv * (a * (a + 1) * (aInv - a1Inv) - 1) := dvd_mul_of_dvd_right hdiff wInv
  have hB : r ∣ (a * (a + 1)) * ((aInv - a1Inv) * wInv - 1) :=
    dvd_mul_of_dvd_right hw (a * (a + 1))
  have hsub2 : r ∣ (a * (a + 1)) * ((aInv - a1Inv) * wInv - 1) -
      wInv * (a * (a + 1) * (aInv - a1Inv) - 1) := dvd_sub hB hA
  have hid2 : (a * (a + 1)) * ((aInv - a1Inv) * wInv - 1) -
      wInv * (a * (a + 1) * (aInv - a1Inv) - 1) = (wInv - a) - a ^ 2 := by ring
  rw [hid2] at hsub2
  exact hsub2

/-- **Inverse-CDH to Squaring-CDH field identity in `ZMod r`**:
for prime `r` and `a : ZMod r` with `a ≠ 0` and `a + 1 ≠ 0`,
`(a⁻¹ - (a + 1)⁻¹)⁻¹ - a = a ^ 2`. -/
theorem inv_cdh_to_sq_cdh {r : ℕ} [Fact r.Prime] (a : ZMod r)
    (ha : a ≠ 0) (ha1 : a + 1 ≠ 0) :
    (a⁻¹ - (a + 1)⁻¹)⁻¹ - a = a ^ 2 := by
  have hsub : a⁻¹ - (a + 1)⁻¹ = (a * (a + 1))⁻¹ := by
    field_simp [ha, ha1]
    ring
  rw [hsub, inv_inv]
  ring

/-- **CDH from Squaring-CDH (both 3-call and 2-call polarization)**:
over any odd-prime `ZMod r`-module `E`, given a Squaring-CDH oracle `sq : E → E`
with `∀ x, sq (x • G) = (x ^ 2) • G`, for `A = a • G` and `B = b • G`:
1. 3-call polarization: `(2 : ZMod r)⁻¹ • (sq (A + B) - sq A - sq B) = (a * b) • G`;
2. 2-call polarization: `(4 : ZMod r)⁻¹ • (sq (A + B) - sq (A - B)) = (a * b) • G`. -/
theorem cdh_from_squaring_cdh {r : ℕ} [Fact r.Prime] (hr_odd : r % 2 = 1)
    {E : Type*} [AddCommGroup E] [Module (ZMod r) E]
    (G : E) (sq : E → E) (hsq : ∀ x : ZMod r, sq (x • G) = (x ^ 2) • G)
    (a b : ZMod r) :
    let A := a • G
    let B := b • G
    (2 : ZMod r)⁻¹ • (sq (A + B) - sq A - sq B) = (a * b) • G ∧
    (4 : ZMod r)⁻¹ • (sq (A + B) - sq (A - B)) = (a * b) • G := by
  intro A B
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h0
    have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h0)
    have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hr2 : 2 ≤ r := (Fact.out : r.Prime).two_le
    omega
  have h4ne : (4 : ZMod r) ≠ 0 := by
    have h4 : (4 : ZMod r) = 2 * 2 := by norm_num
    rw [h4]; exact mul_ne_zero h2ne h2ne
  have hAB : A + B = (a + b) • G := by dsimp only [A, B]; rw [add_smul]
  have hAsB : A - B = (a - b) • G := by dsimp only [A, B]; rw [sub_smul]
  constructor
  · rw [hAB, hsq (a + b), hsq a, hsq b, ← sub_smul, ← sub_smul, smul_smul]
    congr 1
    have hinv : (2 : ZMod r)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2ne
    calc
      (2 : ZMod r)⁻¹ * ((a + b) ^ 2 - a ^ 2 - b ^ 2)
          = ((2 : ZMod r)⁻¹ * 2) * (a * b) := by ring
      _ = 1 * (a * b) := by rw [hinv]
      _ = a * b := one_mul _
  · rw [hAB, hAsB, hsq (a + b), hsq (a - b), ← sub_smul, smul_smul]
    congr 1
    have hinv : (4 : ZMod r)⁻¹ * 4 = 1 := inv_mul_cancel₀ h4ne
    calc
      (4 : ZMod r)⁻¹ * ((a + b) ^ 2 - (a - b) ^ 2)
          = ((4 : ZMod r)⁻¹ * 4) * (a * b) := by ring
      _ = 1 * (a * b) := by rw [hinv]
      _ = a * b := one_mul _

end CDHPolarization

section EcdlpRandomSelfReducibility

/-- **ECDLP random self-reducibility**:
over any prime-order `ZMod r`-module `E`, for target `Q = d • G` and randomizer
`(u, v) : ZMod r × ZMod r` with `u ≠ 0`:
1. Rerandomized target satisfies `u • Q + v • G = (u * d + v) • G`;
2. Any solution `d' = u * d + v` unblinds uniquely to `u⁻¹ * (d' - v) = d`;
3. The affine scalar rerandomization `x ↦ u * x + v` is a bijection on `ZMod r`. -/
theorem ecdlp_random_self_reducible {r : ℕ} [Fact r.Prime]
    {E : Type*} [AddCommGroup E] [Module (ZMod r) E]
    (G : E) (d u v : ZMod r) (hu : u ≠ 0) :
    let Q := d • G
    u • Q + v • G = (u * d + v) • G ∧
    (∀ d' : ZMod r, d' = u * d + v → u⁻¹ * (d' - v) = d) ∧
    Function.Bijective (fun x : ZMod r => u * x + v) := by
  intro Q
  have hQ' : u • Q + v • G = (u * d + v) • G := by
    dsimp only [Q]
    rw [smul_smul, ← add_smul]
  have hunblind : ∀ d' : ZMod r, d' = u * d + v → u⁻¹ * (d' - v) = d := by
    intro d' hd'
    rw [hd']
    have hinv : u⁻¹ * u = 1 := inv_mul_cancel₀ hu
    calc
      u⁻¹ * (u * d + v - v) = (u⁻¹ * u) * d := by ring
      _ = 1 * d := by rw [hinv]
      _ = d := one_mul d
  have hbij : Function.Bijective (fun x : ZMod r => u * x + v) := by
    constructor
    · intro x y hxy
      dsimp only at hxy
      have hsub : u * (x - y) = 0 := by linear_combination hxy
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hu)
    · intro y
      refine ⟨u⁻¹ * (y - v), ?_⟩
      dsimp only
      have hinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
      calc
        u * (u⁻¹ * (y - v)) + v = (u * u⁻¹) * (y - v) + v := by ring
        _ = 1 * (y - v) + v := by rw [hinv]
        _ = y := by ring
  exact ⟨hQ', hunblind, hbij⟩

end EcdlpRandomSelfReducibility

end EcdhSelfRed

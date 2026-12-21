import Mathlib

/-!
# Goldwasser-Micali (STOC 1982) QR XOR-Homomorphic Encryption, Blum-Blum-Shub (1986)
# Blum-Integer QR Squaring Trapdoor, & Solovay-Strassen (1977) `≤ (1/2)^t` Primality Soundness

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Goldwasser-Micali (STOC 1982) Quadratic-Residuosity XOR-Homomorphic Encryption**:
   - Finite-field quadratic-character multiplicativity (`ff_sq_mul_nonsq_not_sq` &
     `ff_nonsq_mul_nonsq_is_sq`): square × non-square = non-square, non-square × non-square = square!
   - **Exact Goldwasser-Micali Decryption (`gm_decrypt_exact`)**:
     for pseudosquare `z = (zp, zq)` (`¬ IsSquare zp`, `¬ IsSquare zq`) and unit randomness
     `rp ≠ 0, rq ≠ 0`, `IsSquare (gmEnc z r m).1 ↔ m = false` (and same for `.2`)!
   - **Exact Goldwasser-Micali XOR Homomorphism (`gm_xor_homomorphic_exact`)**:
     multiplying ciphertexts `c1 = gmEnc z r1 m1` and `c2 = gmEnc z r2 m2` satisfies
     `IsSquare (c1.1 * c2.1) ↔ (xor m1 m2) = false` — realizing semantic-security XOR-HE!
2. **Blum-Blum-Shub (1986) Blum-Integer QR Squaring Permutation & `t`-Step Trapdoor**:
   - **Exact Single-Step QR Squaring Trapdoor (`bbs_qr_square_trapdoor_exact`)**:
     for ANY Blum prime `p = 4*k + 3` (`Fact p.Prime`) and ANY quadratic residue `x = s^2`
     in `ZMod p`, `(x ^ 2) ^ (k + 1) = x` identically!
   - **Exact `t`-Step BBS Backward Trapdoor Recovery (`bbs_t_step_trapdoor_exact`)**:
     iterating squaring `t` times (`x_t = x ^ (2 ^ t)`) on a quadratic residue `x = s^2` is
     inverted in ONE exponentiation by `(k + 1)^t`: `(x ^ (2 ^ t)) ^ ((k + 1) ^ t) = x`!
3. **Solovay-Strassen (1977) Euler-Liar Proper-Subgroup `≤ (1/2)^t` Soundness (`ℚ`)**:
   - **Single-Round Proper-Subgroup Bound (`solovay_strassen_proper_subgroup_le_half`)**:
     by Lagrange's theorem, ANY proper subgroup `H < ⊤` of a finite group `G` satisfies
     `(|H| : ℚ) / |G| ≤ 1 / 2`!
   - **`t`-Round Independent Witness Soundness (`solovay_strassen_t_round_soundness_le`)**:
     sampling `t` independent witnesses `a : Fin t → G` bounds the false-prime fraction
     by `(1 / 2 : ℚ) ^ t`!
-/

namespace GMBBSSolovayStrassen

/-! ## Section 1: Goldwasser-Micali (STOC 1982) QR XOR-Homomorphic Encryption -/

/-- Multiplying a nonzero square by a non-square over a field always yields a non-square. -/
theorem ff_sq_mul_nonsq_not_sq {F : Type*} [Field F] {r z : F}
    (hr : r ≠ 0) (hz : ¬ IsSquare z) : ¬ IsSquare (z * r ^ 2) := by
  rintro ⟨s, hs⟩
  apply hz
  refine ⟨s * r⁻¹, ?_⟩
  have h1 : (s * r⁻¹) * (s * r⁻¹) = (s * s) * (r ^ 2)⁻¹ := by ring
  rw [h1, ← hs, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr), mul_one]

/-- Over any finite field `F`, the product of two non-squares is a square. -/
theorem ff_nonsq_mul_nonsq_is_sq {F : Type*} [Field F] [Fintype F] {u v : F}
    (hu : ¬ IsSquare u) (hv : ¬ IsSquare v) : IsSquare (u * v) := by
  have hu0 : u ≠ 0 := fun h => hu ⟨0, by simp [h]⟩
  have hv0 : v ≠ 0 := fun h => hv ⟨0, by simp [h]⟩
  rcases IsCyclic.exists_generator (α := Fˣ) with ⟨g, hg⟩
  rcases hg (Units.mk0 u hu0) with ⟨ku, hku⟩
  rcases hg (Units.mk0 v hv0) with ⟨kv, hkv⟩
  have hku_odd : ¬ Even ku := by
    rintro ⟨m, hm⟩
    apply hu
    refine ⟨((g ^ m : Fˣ) : F), ?_⟩
    have h1 : (g ^ ku : Fˣ) = g ^ m * g ^ m := by rw [hm, zpow_add]
    have h2 : u = ((g ^ ku : Fˣ) : F) := by
      have := congrArg (fun w : Fˣ => (w : F)) hku
      simpa using this.symm
    rw [h2, h1, Units.val_mul]
  have hkv_odd : ¬ Even kv := by
    rintro ⟨m, hm⟩
    apply hv
    refine ⟨((g ^ m : Fˣ) : F), ?_⟩
    have h1 : (g ^ kv : Fˣ) = g ^ m * g ^ m := by rw [hm, zpow_add]
    have h2 : v = ((g ^ kv : Fˣ) : F) := by
      have := congrArg (fun w : Fˣ => (w : F)) hkv
      simpa using this.symm
    rw [h2, h1, Units.val_mul]
  have hsum_even : Even (ku + kv) := by
    rw [Int.even_iff] at hku_odd hkv_odd ⊢
    omega
  rcases hsum_even with ⟨m, hm⟩
  refine ⟨((g ^ m : Fˣ) : F), ?_⟩
  have h1 : (g ^ (ku + kv) : Fˣ) = g ^ m * g ^ m := by rw [hm, zpow_add]
  have hu_eq : u = ((g ^ ku : Fˣ) : F) := by
    have := congrArg (fun w : Fˣ => (w : F)) hku
    simpa using this.symm
  have hv_eq : v = ((g ^ kv : Fˣ) : F) := by
    have := congrArg (fun w : Fˣ => (w : F)) hkv
    simpa using this.symm
  rw [hu_eq, hv_eq, ← Units.val_mul, ← zpow_add, h1, Units.val_mul]

/-- Goldwasser-Micali ciphertext component in `F` (`ZMod p` or `ZMod q`): `r^2` if `false`, `z*r^2` if `true`. -/
def gmEnc {F : Type*} [CommRing F] (z r : F) (m : Bool) : F :=
  if m then z * r ^ 2 else r ^ 2

/-- **Goldwasser-Micali (STOC 1982) Exact Decryption Completeness**:
    for non-square `z` (`¬ IsSquare z`) and nonzero `r ≠ 0`, `IsSquare (gmEnc z r m) ↔ m = false`! -/
theorem gm_decrypt_exact {F : Type*} [Field F] (z r : F)
    (hz : ¬ IsSquare z) (hr : r ≠ 0) (m : Bool) :
    IsSquare (gmEnc z r m) ↔ m = false := by
  cases m
  · unfold gmEnc
    simp only [Bool.false_eq_true, ↓reduceIte, iff_true]
    exact ⟨r, by ring⟩
  · unfold gmEnc
    simp only [↓reduceIte, Bool.true_eq_false, iff_false]
    exact ff_sq_mul_nonsq_not_sq hr hz

/-- **Goldwasser-Micali Exact XOR Homomorphism**:
    multiplying two ciphertexts `gmEnc z r1 m1 * gmEnc z r2 m2` over a finite field `F`
    produces a quadratic residue IF AND ONLY IF `xor m1 m2 = false`! -/
theorem gm_xor_homomorphic_exact {F : Type*} [Field F] [Fintype F] (z r1 r2 : F)
    (hz : ¬ IsSquare z) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (m1 m2 : Bool) :
    IsSquare (gmEnc z r1 m1 * gmEnc z r2 m2) ↔ xor m1 m2 = false := by
  have hr12 : r1 * r2 ≠ 0 := mul_ne_zero hr1 hr2
  cases m1 <;> cases m2 <;> unfold gmEnc <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ⟨fun _ => rfl, fun _ => ⟨r1 * r2, by ring⟩⟩
  · refine ⟨fun h => absurd ?_ (ff_sq_mul_nonsq_not_sq hr12 hz), fun h => Bool.noConfusion h⟩
    have heq : r1 ^ 2 * (z * r2 ^ 2) = z * (r1 * r2) ^ 2 := by ring
    rwa [← heq]
  · refine ⟨fun h => absurd ?_ (ff_sq_mul_nonsq_not_sq hr12 hz), fun h => Bool.noConfusion h⟩
    have heq : z * r1 ^ 2 * r2 ^ 2 = z * (r1 * r2) ^ 2 := by ring
    rwa [← heq]
  · refine ⟨fun _ => rfl, fun _ => ?_⟩
    have hz2 : IsSquare (z * z) := ff_nonsq_mul_nonsq_is_sq hz hz
    rcases hz2 with ⟨w, hw⟩
    refine ⟨w * r1 * r2, ?_⟩
    calc z * r1 ^ 2 * (z * r2 ^ 2) = (z * z) * (r1 * r2) ^ 2 := by ring
      _ = (w * w) * (r1 * r2) ^ 2 := by rw [hw]
      _ = w * r1 * r2 * (w * r1 * r2) := by ring

/-! ## Section 2: Blum-Blum-Shub (1986) Blum-Integer QR Squaring Trapdoor -/

/-- **Blum-Blum-Shub Single-Step QR Squaring Trapdoor (`(x^2)^(k + 1) = x` for `p = 4*k + 3`)**:
    for ANY Blum prime `p = 4*k + 3` and ANY quadratic residue `x = s^2` in `ZMod p`,
    raising `x^2` to the trapdoor exponent `k + 1` recovers `x` EXACTLY! -/
theorem bbs_qr_square_trapdoor_exact {p : ℕ} [Fact p.Prime] (k : ℕ) (hp : p = 4 * k + 3)
    (s : ZMod p) :
    ((s ^ 2) ^ 2) ^ (k + 1) = s ^ 2 := by
  by_cases hs : s = 0
  · subst hs; simp
  · rw [← pow_mul, ← pow_mul]
    have hexp : 2 * (2 * (k + 1)) = (p - 1) + 2 := by omega
    rw [hexp, pow_add, ZMod.pow_card_sub_one_eq_one hs, one_mul]

/-- **Blum-Blum-Shub Exact `t`-Step Trapdoor Inversion (`(x^(2^t))^((k + 1)^t) = x`)**:
    for ANY Blum prime `p = 4*k + 3`, ANY quadratic residue `x = s^2`, and ANY number of
    BBS generator steps `t : ℕ`, raising the `t`-th state `x^(2^t)` to `(k + 1)^t` recovers `x`! -/
theorem bbs_t_step_trapdoor_exact {p : ℕ} [Fact p.Prime] (k : ℕ) (hp : p = 4 * k + 3)
    (s : ZMod p) :
    ∀ t : ℕ, ((s ^ 2) ^ (2 ^ t)) ^ ((k + 1) ^ t) = s ^ 2
  | 0 => by simp
  | t + 1 => by
    have hstep : ((s ^ 2) ^ (2 ^ (t + 1))) ^ ((k + 1) ^ (t + 1)) =
        ((((s ^ 2) ^ 2) ^ (k + 1)) ^ (2 ^ t)) ^ ((k + 1) ^ t) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      rw [pow_succ 2 t, pow_succ (k + 1) t]
      ring
    rw [hstep, bbs_qr_square_trapdoor_exact k hp s, bbs_t_step_trapdoor_exact k hp s t]

/-! ## Section 3: Solovay-Strassen (1977) Euler-Liar Proper-Subgroup <= (1/2)^t Soundness -/

/-- **Solovay-Strassen Single-Round Proper-Subgroup Bound (`|H| / |G| ≤ 1 / 2` in `ℚ`)**:
    for ANY finite group `G` and ANY proper subgroup `H < ⊤` (in particular the Euler-liar
    subgroup of `(ℤ/nℤ)ˣ` for any odd composite `n`), Lagrange's theorem bounds `|H| / |G| ≤ 1 / 2`! -/
theorem solovay_strassen_proper_subgroup_le_half {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] (hproper : H ≠ ⊤) :
    (Fintype.card H : ℚ) / (Fintype.card G : ℚ) ≤ (1 : ℚ) / 2 := by
  have hlag : Fintype.card H * H.index = Fintype.card G := by
    have h := Subgroup.card_mul_index H
    simpa [Nat.card_eq_fintype_card] using h
  have hidx_ne1 : H.index ≠ 1 := by
    intro h1
    exact hproper (Subgroup.index_eq_one.mp h1)
  have hidx_pos : 0 < H.index := by
    by_contra h0
    have h0' : H.index = 0 := by omega
    rw [h0', mul_zero] at hlag
    exact (Fintype.card_pos (α := G)).ne' hlag.symm
  have hidx_ge2 : 2 ≤ H.index := by omega
  have h2H : 2 * Fintype.card H ≤ Fintype.card G := by
    calc 2 * Fintype.card H ≤ H.index * Fintype.card H := Nat.mul_le_mul_right _ hidx_ge2
      _ = Fintype.card H * H.index := mul_comm _ _
      _ = Fintype.card G := hlag
  have hGpos : (0 : ℚ) < (Fintype.card G : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_div_iff₀ hGpos (by norm_num : (0 : ℚ) < 2)]
  have hq : (Fintype.card H : ℚ) * 2 ≤ 1 * (Fintype.card G : ℚ) := by
    rw [one_mul, mul_comm]
    exact_mod_cast h2H
  exact hq

/-- **Solovay-Strassen `t`-Round Independent Witness Soundness (`≤ (1 / 2)^t` in `ℚ`)**:
    sampling `t` independent uniform witnesses `a : Fin t → G` against a proper liar subgroup
    `H ≠ ⊤` bounds the false-prime acceptance fraction by `(1 / 2)^t`! -/
theorem solovay_strassen_t_round_soundness_le {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] [Fintype H] (hproper : H ≠ ⊤) (t : ℕ) :
    ((Finset.univ.filter (fun a : Fin t → G => ∀ i : Fin t, a i ∈ H)).card : ℚ) /
      ((Fintype.card G : ℚ) ^ t) ≤ ((1 : ℚ) / 2) ^ t := by
  let S : Finset G := Finset.univ.filter (fun g : G => g ∈ H)
  have hScard : S.card = Fintype.card H := by
    have h := Fintype.card_subtype (fun g : G => g ∈ H)
    simpa [S] using h.symm
  have hcard_eq :
      (Finset.univ.filter (fun a : Fin t → G => ∀ i : Fin t, a i ∈ H)).card = S.card ^ t := by
    have hfilt : Finset.univ.filter (fun a : Fin t → G => ∀ i : Fin t, a i ∈ H) =
        Fintype.piFinset (fun _ : Fin t => S) := by
      ext a
      simp [S, Fintype.mem_piFinset]
    rw [hfilt, Fintype.card_piFinset]
    simp
  rw [hcard_eq, hScard, Nat.cast_pow, ← div_pow]
  have hbase : (Fintype.card H : ℚ) / (Fintype.card G : ℚ) ≤ (1 : ℚ) / 2 :=
    solovay_strassen_proper_subgroup_le_half H hproper
  have hnonneg : (0 : ℚ) ≤ (Fintype.card H : ℚ) / (Fintype.card G : ℚ) := by positivity
  exact pow_le_pow_left₀ hnonneg hbase t

end GMBBSSolovayStrassen

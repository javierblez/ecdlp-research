import Mathlib

/-!
# T-2587: Antipa et al. (SAC 2005) Half-Size & 3D Simultaneous-Approximation
#         ECDSA / Schnorr Verification + Bellare-Garay-Rabin (EUROCRYPT 1998)
#         Small-Exponent EC Batch Verification

Standalone Lean 4 + Mathlib formalization over prime-order elliptic-curve groups `G`
(`r` prime, `r • P = 0`, `P ≠ 0`), using strictly core axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`:

1. **Prime-Order Elliptic-Curve Group Core (`Section 1`)**:
   - `ecMul` laws, `ecMul_eq_zero_iff`, `ecMul_injective`, `ecMul_cancel_left`.
2. **Thue's 2D Half-Size Existence & Antipa et al. (SAC 2005) Verification (`Section 2`)**:
   - Constructive Pigeonhole proof `thue_2d_existence`: for `2 ≤ r` and any `u : ℤ`,
     there exist `v₁ v₂ : ℤ` with `1 ≤ v₂ ≤ √r`, `|v₁| ≤ √r`, and `v₁ ≡ v₂ * u [ZMOD r]`.
   - Exact ECDSA half-size verification equivalence `antipa_ecdsa_half_size_equiv`
     and combined existence theorem `antipa_ecdsa_exists_half_size`.
   - Exact Schnorr half-size verification equivalence `antipa_schnorr_half_size_equiv`.
3. **3D Simultaneous Modular Approximation & Three-Scalar Verification (`Section 3`)**:
   - Constructive Pigeonhole proof `thue_3d_simultaneous_approx`: for `2 ≤ r`, `1 ≤ m`,
     `m^2 < r`, and `u₁ u₂ : ℤ`, there exist `v₀ v₁ v₂ : ℤ` with `1 ≤ v₀ ≤ m^2`,
     `|v₁| < ⌈r / m⌉`, `|v₂| < ⌈r / m⌉`, `v₁ ≡ v₀ * u₁ [ZMOD r]`, `v₂ ≡ v₀ * u₂ [ZMOD r]`.
   - Exact three-scalar verification equivalence `antipa_3d_three_scalar_equiv`
     and combined existence theorem `antipa_3d_exists_shrunk_equiv`.
4. **Bellare-Garay-Rabin (EUROCRYPT 1998) Small-Exponent EC Batch Verification (`Section 4`)**:
   - Batch completeness `bgr_batch_completeness`.
   - Unique bad-exponent lemma `bgr_unique_bad_exponent`.
   - Exact counting bound `bgr_bad_exponents_card_le` (`≤ B ^ (k - 1)`).
   - Exact rational soundness bounds in `ℚ`: `bgr_soundness_le_inv_B` (`≤ 1 / B`)
     and `bgr_soundness_le_inv_two_pow_l` (`≤ 1 / 2 ^ l`).
-/

namespace AntipaBGRBatching

-- ============================================================================
-- Section 1: Prime-Order Elliptic-Curve Group Core
-- ============================================================================

section GroupCore

variable {r : ℕ} [Fact r.Prime] {G : Type*} [AddCommGroup G]

/-- Scalar multiplication by `a : ZMod r` on an additive group `G`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  simp [ecMul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  simp [ecMul, ZMod.val_one]

omit [Fact r.Prime] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  have hdiv := Nat.div_add_mod m r
  calc (m % r) • Q = (r * (m / r)) • Q + (m % r) • Q := by
        rw [mul_nsmul, hord, nsmul_zero, zero_add]
    _ = (r * (m / r) + m % r) • Q := (add_nsmul _ _ _).symm
    _ = m • Q := by rw [hdiv]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  simp only [ecMul, ZMod.val_add]
  rw [nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  simp only [ecMul, ZMod.val_mul]
  rw [nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

theorem ecMul_neg (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -ecMul a Q := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ecMul_add Q hord (-a) a, neg_add_cancel, ecMul_zero]

theorem ecMul_sub (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hord, ecMul_neg Q hord, ← sub_eq_add_neg]

theorem ecMul_eq_zero_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (a : ZMod r) :
    ecMul a P = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
    have hlt : a.val < r := ZMod.val_lt a
    have hcop : Nat.Coprime a.val r :=
      ((Fact.out : r.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm
    have hbez := Nat.gcd_eq_gcd_ab a.val r
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hz1 : (a.val : ℤ) • P = 0 := by rw [natCast_zsmul]; exact h
    have hz2 : (r : ℤ) • P = 0 := by rw [natCast_zsmul]; exact hord
    have hP0 : P = 0 := by
      calc P = (1 : ℤ) • P := (one_zsmul P).symm
        _ = ((a.val : ℤ) * Nat.gcdA a.val r + (r : ℤ) * Nat.gcdB a.val r) • P := by rw [← hbez]
        _ = (Nat.gcdA a.val r) • ((a.val : ℤ) • P) + (Nat.gcdB a.val r) • ((r : ℤ) • P) := by
              rw [add_zsmul, mul_comm _ (Nat.gcdA _ _), mul_zsmul,
                  mul_comm _ (Nat.gcdB _ _), mul_zsmul]
        _ = 0 := by rw [hz1, hz2, smul_zero, smul_zero, add_zero]
    exact hP hP0
  · rintro rfl
    exact ecMul_zero P

theorem ecMul_injective (P : G) (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun a : ZMod r => ecMul a P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by
    rw [ecMul_sub P hord a b, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

omit [Fact r.Prime] in
theorem ecMul_add_point (A B : G) (a : ZMod r) :
    ecMul a (A + B) = ecMul a A + ecMul a B := by
  simp only [ecMul, smul_add]

omit [Fact r.Prime] in
theorem order_ecMul (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    r • ecMul a Q = 0 := by
  unfold ecMul
  rw [← mul_nsmul, mul_comm, mul_nsmul, hord, nsmul_zero]

omit [Fact r.Prime] in
theorem order_add (A B : G) (hA : r • A = 0) (hB : r • B = 0) :
    r • (A + B) = 0 := by
  rw [smul_add, hA, hB, add_zero]

/-- Left cancellation of a nonzero scalar `c : ZMod r` on `r`-torsion points. -/
theorem ecMul_cancel_left (A B : G) (hA : r • A = 0) (hB : r • B = 0)
    (c : ZMod r) (hc : c ≠ 0) :
    ecMul c A = ecMul c B ↔ A = B := by
  constructor
  · intro heq
    calc A = ecMul 1 A := (ecMul_one A).symm
      _ = ecMul (c⁻¹ * c) A := by rw [inv_mul_cancel₀ hc]
      _ = ecMul c⁻¹ (ecMul c A) := ecMul_mul A hA c⁻¹ c
      _ = ecMul c⁻¹ (ecMul c B) := by rw [heq]
      _ = ecMul (c⁻¹ * c) B := (ecMul_mul B hB c⁻¹ c).symm
      _ = ecMul 1 B := by rw [inv_mul_cancel₀ hc]
      _ = B := ecMul_one B
  · intro h; rw [h]

end GroupCore

-- ============================================================================
-- Section 2: Thue's 2D Half-Size Lattice Existence & Antipa et al. (SAC 2005)
--            Half-Size ECDSA / Schnorr Verification Equivalence
-- ============================================================================

section ThueAndAntipa2D

/-- **Constructive Pigeonhole proof of Thue's 2D half-size scalar existence**:
    for any modulus `r ≥ 2` and any integer `u : ℤ`, there exist integers `v₁, v₂`
    such that `1 ≤ v₂ ≤ √r`, `|v₁| ≤ √r`, and `v₁ ≡ v₂ * u [ZMOD r]`. -/
theorem thue_2d_existence (r : ℕ) (hr : 2 ≤ r) (u : ℤ) :
    ∃ v₁ v₂ : ℤ, 1 ≤ v₂ ∧ v₂ ≤ (Nat.sqrt r : ℤ) ∧ |v₁| ≤ (Nat.sqrt r : ℤ) ∧
      v₁ ≡ v₂ * u [ZMOD (r : ℤ)] := by
  set M : ℕ := Nat.sqrt r
  have hrpos : 0 < r := by omega
  have hMlt : M < r := by
    have hsq : M * M ≤ r := Nat.sqrt_le r
    have hM2 : M ≤ r := Nat.sqrt_le_self r
    by_contra hge
    have heq : M = r := by omega
    rw [heq] at hsq
    nlinarith
  have hcard : Fintype.card (Fin r) < Fintype.card (Fin (M + 1) × Fin (M + 1)) := by
    simp only [Fintype.card_fin, Fintype.card_prod]
    exact Nat.lt_succ_sqrt r
  -- Map (a, b) ∈ Fin (M+1) × Fin (M+1) to ((a - b * u) mod r) ∈ Fin r
  let f : Fin (M + 1) × Fin (M + 1) → Fin r := fun p =>
    ⟨(((p.1.val : ℤ) - (p.2.val : ℤ) * u) % (r : ℤ)).toNat, by
      have hpos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hrpos
      have hnn : 0 ≤ ((p.1.val : ℤ) - (p.2.val : ℤ) * u) % (r : ℤ) :=
        Int.emod_nonneg _ (ne_of_gt hpos)
      have hlt : ((p.1.val : ℤ) - (p.2.val : ℤ) * u) % (r : ℤ) < (r : ℤ) :=
        Int.emod_lt_of_pos _ hpos
      omega⟩
  obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hmod : (a₁.val : ℤ) - (b₁.val : ℤ) * u ≡ (a₂.val : ℤ) - (b₂.val : ℤ) * u [ZMOD (r : ℤ)] := by
    have hval : (f (a₁, b₁)).val = (f (a₂, b₂)).val := congrArg Fin.val hfeq
    have hpos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hrpos
    have hnn1 : 0 ≤ ((a₁.val : ℤ) - (b₁.val : ℤ) * u) % (r : ℤ) :=
      Int.emod_nonneg _ (ne_of_gt hpos)
    have hnn2 : 0 ≤ ((a₂.val : ℤ) - (b₂.val : ℤ) * u) % (r : ℤ) :=
      Int.emod_nonneg _ (ne_of_gt hpos)
    change (((a₁.val : ℤ) - (b₁.val : ℤ) * u) % (r : ℤ)).toNat =
      (((a₂.val : ℤ) - (b₂.val : ℤ) * u) % (r : ℤ)).toNat at hval
    rw [Int.ModEq]
    omega
  set da : ℤ := (a₁.val : ℤ) - (a₂.val : ℤ)
  set db : ℤ := (b₁.val : ℤ) - (b₂.val : ℤ)
  have hda_bd : |da| ≤ (M : ℤ) := by
    have ha1 : a₁.val ≤ M := Nat.lt_succ_iff.mp a₁.isLt
    have ha2 : a₂.val ≤ M := Nat.lt_succ_iff.mp a₂.isLt
    rw [abs_le]; omega
  have hdb_bd : |db| ≤ (M : ℤ) := by
    have hb1 : b₁.val ≤ M := Nat.lt_succ_iff.mp b₁.isLt
    have hb2 : b₂.val ≤ M := Nat.lt_succ_iff.mp b₂.isLt
    rw [abs_le]; omega
  have hcong : da ≡ db * u [ZMOD (r : ℤ)] := by
    rw [Int.modEq_iff_dvd] at hmod ⊢
    rcases hmod with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    linear_combination hq
  have hdb_ne : db ≠ 0 := by
    intro hdb0
    have hb_eq : b₁ = b₂ := Fin.ext (by omega)
    have ha_ne : a₁ ≠ a₂ := fun ha_eq => hne (Prod.ext ha_eq hb_eq)
    have hda_ne : da ≠ 0 := fun h0 => ha_ne (Fin.ext (by omega))
    rw [hdb0, zero_mul] at hcong
    have hdvd : (r : ℤ) ∣ da := Int.modEq_zero_iff_dvd.mp hcong
    have hdvd_abs : (r : ℤ) ∣ |da| := by
      rcases le_or_gt 0 da with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
    have hle : (r : ℤ) ≤ |da| := Int.le_of_dvd (abs_pos.mpr hda_ne) hdvd_abs
    omega
  rcases lt_or_gt_of_ne hdb_ne with hneg | hpos
  · refine ⟨-da, -db, by omega, by rw [abs_le] at hdb_bd; omega, by rw [abs_neg]; exact hda_bd, ?_⟩
    have hneg_cong := hcong.neg
    have hrhs : -(db * u) = (-db) * u := by ring
    rwa [hrhs] at hneg_cong
  · refine ⟨da, db, by omega, by rw [abs_le] at hdb_bd; omega, hda_bd, hcong⟩

section AntipaECDSA

variable {r : ℕ} [Fact r.Prime] {G : Type*} [AddCommGroup G]

/-- **Antipa et al. (SAC 2005) Half-Size ECDSA Verification Equivalence**:
    given `v₁ = v₂ * u₂` in `ZMod r` with `v₂ ≠ 0`, checking the shrunk verification
    equation `[v₂]R = [v₂ * u₁]P + [v₁]Q` is strictly equivalent to standard ECDSA
    verification `R = [u₁]P + [u₂]Q`. -/
theorem antipa_ecdsa_half_size_equiv (P Q R : G)
    (hordP : r • P = 0) (hordQ : r • Q = 0) (hordR : r • R = 0)
    (u₁ u₂ v₁ v₂ : ZMod r) (hv₂ : v₂ ≠ 0) (hrel : v₁ = v₂ * u₂) :
    ecMul v₂ R = ecMul (v₂ * u₁) P + ecMul v₁ Q ↔
      R = ecMul u₁ P + ecMul u₂ Q := by
  have hrhs : ecMul (v₂ * u₁) P + ecMul v₁ Q = ecMul v₂ (ecMul u₁ P + ecMul u₂ Q) := by
    rw [hrel, ecMul_add_point, ecMul_mul P hordP v₂ u₁, ecMul_mul Q hordQ v₂ u₂]
  rw [hrhs]
  exact ecMul_cancel_left R (ecMul u₁ P + ecMul u₂ Q) hordR
    (order_add _ _ (order_ecMul P hordP u₁) (order_ecMul Q hordQ u₂)) v₂ hv₂

/-- **Antipa et al. (SAC 2005) Half-Size Schnorr Verification Equivalence**:
    given `v₁ = v₂ * e` in `ZMod r` with `v₂ ≠ 0`, checking the shrunk Schnorr
    equation `[v₂]R + [v₁]Q = [v₂ * s]P` is strictly equivalent to `R + [e]Q = [s]P`. -/
theorem antipa_schnorr_half_size_equiv (P Q R : G)
    (hordP : r • P = 0) (hordQ : r • Q = 0) (hordR : r • R = 0)
    (s e v₁ v₂ : ZMod r) (hv₂ : v₂ ≠ 0) (hrel : v₁ = v₂ * e) :
    ecMul v₂ R + ecMul v₁ Q = ecMul (v₂ * s) P ↔
      R + ecMul e Q = ecMul s P := by
  have hlhs : ecMul v₂ R + ecMul v₁ Q = ecMul v₂ (R + ecMul e Q) := by
    rw [hrel, ecMul_add_point, ecMul_mul Q hordQ v₂ e]
  have hrhs : ecMul (v₂ * s) P = ecMul v₂ (ecMul s P) := ecMul_mul P hordP v₂ s
  rw [hlhs, hrhs]
  exact ecMul_cancel_left (R + ecMul e Q) (ecMul s P)
    (order_add _ _ hordR (order_ecMul Q hordQ e)) (order_ecMul P hordP s) v₂ hv₂

/-- **Combined Antipa et al. Existence + Equivalence Theorem**:
    for any prime `r` and any ECDSA scalars `u₁, u₂ : ZMod r`, there exist integer
    half-size scalars `v₁, v₂ : ℤ` (`1 ≤ v₂ ≤ √r`, `|v₁| ≤ √r`) such that
    `(v₂ : ZMod r) ≠ 0` and `[v₂]R = [v₂ * u₁]P + [v₁]Q ↔ R = [u₁]P + [u₂]Q`. -/
theorem antipa_ecdsa_exists_half_size (P Q R : G)
    (hordP : r • P = 0) (hordQ : r • Q = 0) (hordR : r • R = 0)
    (u₁ u₂ : ZMod r) :
    ∃ v₁ v₂ : ℤ,
      1 ≤ v₂ ∧ v₂ ≤ (Nat.sqrt r : ℤ) ∧ |v₁| ≤ (Nat.sqrt r : ℤ) ∧
      (v₂ : ZMod r) ≠ 0 ∧
      (ecMul (v₂ : ZMod r) R = ecMul ((v₂ : ZMod r) * u₁) P + ecMul (v₁ : ZMod r) Q ↔
        R = ecMul u₁ P + ecMul u₂ Q) := by
  have hr2 : 2 ≤ r := (Fact.out : r.Prime).two_le
  obtain ⟨v₁, v₂, hv2_ge, hv2_le, hv1_bd, hcong⟩ := thue_2d_existence r hr2 (u₂.val : ℤ)
  have hv2_lt : v₂ < (r : ℤ) := by
    have hsq : Nat.sqrt r * Nat.sqrt r ≤ r := Nat.sqrt_le r
    have hle : Nat.sqrt r ≤ r := Nat.sqrt_le_self r
    by_cases h : Nat.sqrt r < r
    · omega
    · have heq : Nat.sqrt r = r := by omega
      rw [heq] at hsq
      nlinarith
  have hv2_ne : (v₂ : ZMod r) ≠ 0 := by
    intro h0
    have hdvd : (r : ℤ) ∣ v₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd v₂ r).mp h0
    have hle : (r : ℤ) ≤ v₂ := Int.le_of_dvd (by omega) hdvd
    omega
  have hrel : (v₁ : ZMod r) = (v₂ : ZMod r) * u₂ := by
    have hz : (v₁ : ZMod r) = ((v₂ * (u₂.val : ℤ) : ℤ) : ZMod r) :=
      (ZMod.intCast_eq_intCast_iff v₁ (v₂ * (u₂.val : ℤ)) r).mpr hcong
    rw [hz, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact ⟨v₁, v₂, hv2_ge, hv2_le, hv1_bd, hv2_ne,
    antipa_ecdsa_half_size_equiv P Q R hordP hordQ hordR u₁ u₂ (v₁ : ZMod r) (v₂ : ZMod r)
      hv2_ne hrel⟩

end AntipaECDSA

end ThueAndAntipa2D

-- ============================================================================
-- Section 3: 3D Simultaneous Modular Approximation & Three-Scalar Verification
-- ============================================================================

section Simultaneous3D

/-- **Constructive Pigeonhole proof of 3D simultaneous modular approximation**:
    for `2 ≤ r`, `1 ≤ m`, and any `u₁ u₂ : ℤ`, with bucket width `q = ⌈r / m⌉ = (r + m - 1) / m`,
    there exist integers `v₀, v₁, v₂` such that `1 ≤ v₀ ≤ m^2`, `|v₁| < q`, `|v₂| < q`,
    `v₁ ≡ v₀ * u₁ [ZMOD r]`, and `v₂ ≡ v₀ * u₂ [ZMOD r]`. -/
theorem thue_3d_simultaneous_approx (r m : ℕ) (hr : 2 ≤ r) (hm : 1 ≤ m) (u₁ u₂ : ℤ) :
    let q : ℕ := (r + m - 1) / m
    ∃ v₀ v₁ v₂ : ℤ,
      1 ≤ v₀ ∧ v₀ ≤ (m ^ 2 : ℤ) ∧
      |v₁| < (q : ℤ) ∧ |v₂| < (q : ℤ) ∧
      v₁ ≡ v₀ * u₁ [ZMOD (r : ℤ)] ∧ v₂ ≡ v₀ * u₂ [ZMOD (r : ℤ)] := by
  intro q
  have hrpos : 0 < r := by omega
  have hmpos : 0 < m := by omega
  have hqpos : 0 < q := by
    change 0 < (r + m - 1) / m
    exact Nat.div_pos (by omega) hmpos
  have hmq : r ≤ m * q := by
    have hdiv := Nat.div_add_mod (r + m - 1) m
    have hmodlt : (r + m - 1) % m < m := Nat.mod_lt _ hmpos
    change r ≤ m * ((r + m - 1) / m)
    omega
  have hcard : Fintype.card (Fin m × Fin m) < Fintype.card (Fin (m ^ 2 + 1)) := by
    simp only [Fintype.card_fin, Fintype.card_prod]
    have : m * m = m ^ 2 := (sq m).symm
    omega
  -- Bucket helper: map integer x to ((x mod r).toNat / q) ∈ Fin m
  let bucket : ℤ → Fin m := fun x =>
    ⟨((x % (r : ℤ)).toNat) / q, by
      have hrp : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hrpos
      have hnn : 0 ≤ x % (r : ℤ) := Int.emod_nonneg _ (ne_of_gt hrp)
      have hlt : x % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos _ hrp
      have hnat_lt : (x % (r : ℤ)).toNat < m * q := by omega
      exact (Nat.div_lt_iff_lt_mul hqpos).mpr hnat_lt⟩
  let g : Fin (m ^ 2 + 1) → Fin m × Fin m := fun t =>
    (bucket ((t.val : ℤ) * u₁), bucket ((t.val : ℤ) * u₂))
  obtain ⟨t₁, t₂, hne, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  -- Helper proving that matching buckets yield |res(t_hi) - res(t_lo)| < q and congruence
  have bucket_diff : ∀ (tlo thi : Fin (m ^ 2 + 1)) (u : ℤ),
      bucket ((tlo.val : ℤ) * u) = bucket ((thi.val : ℤ) * u) →
      ∃ v : ℤ, |v| < (q : ℤ) ∧ v ≡ ((thi.val : ℤ) - (tlo.val : ℤ)) * u [ZMOD (r : ℤ)] := by
    intro tlo thi u hb
    have hrp : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hrpos
    set rlo : ℤ := ((tlo.val : ℤ) * u) % (r : ℤ)
    set rhi : ℤ := ((thi.val : ℤ) * u) % (r : ℤ)
    have hnn_lo : 0 ≤ rlo := Int.emod_nonneg _ (ne_of_gt hrp)
    have hnn_hi : 0 ≤ rhi := Int.emod_nonneg _ (ne_of_gt hrp)
    have hlo_eq : (rlo.toNat : ℤ) = rlo := Int.toNat_of_nonneg hnn_lo
    have hhi_eq : (rhi.toNat : ℤ) = rhi := Int.toNat_of_nonneg hnn_hi
    have hq_eq : rlo.toNat / q = rhi.toNat / q := congrArg Fin.val hb
    have hdiv_lo := Nat.div_add_mod rlo.toNat q
    have hdiv_hi := Nat.div_add_mod rhi.toNat q
    rw [← hq_eq] at hdiv_hi
    have hmod_lo : rlo.toNat % q < q := Nat.mod_lt _ hqpos
    have hmod_hi : rhi.toNat % q < q := Nat.mod_lt _ hqpos
    have hdiff_nat_lo : rhi.toNat < rlo.toNat + q := by omega
    have hdiff_nat_hi : rlo.toNat < rhi.toNat + q := by omega
    refine ⟨rhi - rlo, ?_, ?_⟩
    · rw [abs_lt]; omega
    · have hc1 : rhi ≡ (thi.val : ℤ) * u [ZMOD (r : ℤ)] := Int.mod_modEq _ _
      have hc2 : rlo ≡ (tlo.val : ℤ) * u [ZMOD (r : ℤ)] := Int.mod_modEq _ _
      have hsub := hc1.sub hc2
      have hrhs : (thi.val : ℤ) * u - (tlo.val : ℤ) * u = ((thi.val : ℤ) - (tlo.val : ℤ)) * u := by ring
      rwa [hrhs] at hsub
  have hb1 : bucket ((t₁.val : ℤ) * u₁) = bucket ((t₂.val : ℤ) * u₁) := congrArg Prod.fst hgeq
  have hb2 : bucket ((t₁.val : ℤ) * u₂) = bucket ((t₂.val : ℤ) * u₂) := congrArg Prod.snd hgeq
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · obtain ⟨v₁, hv1_bd, hv1_c⟩ := bucket_diff t₁ t₂ u₁ hb1
    obtain ⟨v₂, hv2_bd, hv2_c⟩ := bucket_diff t₁ t₂ u₂ hb2
    have ht2_le : t₂.val ≤ m ^ 2 := Nat.lt_succ_iff.mp t₂.isLt
    have ht2_z : (t₂.val : ℤ) ≤ (m : ℤ) ^ 2 := by exact_mod_cast ht2_le
    exact ⟨(t₂.val : ℤ) - (t₁.val : ℤ), v₁, v₂, by omega, by omega, hv1_bd, hv2_bd, hv1_c, hv2_c⟩
  · obtain ⟨v₁, hv1_bd, hv1_c⟩ := bucket_diff t₂ t₁ u₁ hb1.symm
    obtain ⟨v₂, hv2_bd, hv2_c⟩ := bucket_diff t₂ t₁ u₂ hb2.symm
    have ht1_le : t₁.val ≤ m ^ 2 := Nat.lt_succ_iff.mp t₁.isLt
    have ht1_z : (t₁.val : ℤ) ≤ (m : ℤ) ^ 2 := by exact_mod_cast ht1_le
    exact ⟨(t₁.val : ℤ) - (t₂.val : ℤ), v₁, v₂, by omega, by omega, hv1_bd, hv2_bd, hv1_c, hv2_c⟩

section Antipa3D

variable {r : ℕ} [Fact r.Prime] {G : Type*} [AddCommGroup G]

/-- **Exact 3D Three-Scalar Verification Equivalence**:
    given `v₀ ≠ 0`, `v₁ = v₀ * u₁`, `v₂ = v₀ * u₂` in `ZMod r`, checking the shrunk
    3-scalar equation `[v₀]R = [v₀ * u₀]P + [v₁]Q₁ + [v₂]Q₂` is strictly equivalent
    to `R = [u₀]P + [u₁]Q₁ + [u₂]Q₂`. -/
theorem antipa_3d_three_scalar_equiv (P Q₁ Q₂ R : G)
    (hordP : r • P = 0) (hordQ₁ : r • Q₁ = 0) (hordQ₂ : r • Q₂ = 0) (hordR : r • R = 0)
    (u₀ u₁ u₂ v₀ v₁ v₂ : ZMod r) (hv₀ : v₀ ≠ 0)
    (hrel₁ : v₁ = v₀ * u₁) (hrel₂ : v₂ = v₀ * u₂) :
    ecMul v₀ R = ecMul (v₀ * u₀) P + ecMul v₁ Q₁ + ecMul v₂ Q₂ ↔
      R = ecMul u₀ P + ecMul u₁ Q₁ + ecMul u₂ Q₂ := by
  have hrhs : ecMul (v₀ * u₀) P + ecMul v₁ Q₁ + ecMul v₂ Q₂ =
      ecMul v₀ (ecMul u₀ P + ecMul u₁ Q₁ + ecMul u₂ Q₂) := by
    rw [hrel₁, hrel₂, ecMul_add_point, ecMul_add_point,
        ecMul_mul P hordP v₀ u₀, ecMul_mul Q₁ hordQ₁ v₀ u₁, ecMul_mul Q₂ hordQ₂ v₀ u₂]
  rw [hrhs]
  exact ecMul_cancel_left R (ecMul u₀ P + ecMul u₁ Q₁ + ecMul u₂ Q₂) hordR
    (order_add _ _ (order_add _ _ (order_ecMul P hordP u₀) (order_ecMul Q₁ hordQ₁ u₁))
      (order_ecMul Q₂ hordQ₂ u₂)) v₀ hv₀

/-- **Combined 3D Simultaneous-Approximation Existence + Equivalence Theorem**:
    for prime `r`, `1 ≤ m`, `m^2 < r`, and any `u₀, u₁, u₂ : ZMod r`, there exist
    integers `v₀, v₁, v₂` with `1 ≤ v₀ ≤ m^2`, `|v₁|, |v₂| < ⌈r / m⌉`, `(v₀ : ZMod r) ≠ 0`,
    and exact three-scalar verification equivalence. -/
theorem antipa_3d_exists_shrunk_equiv (P Q₁ Q₂ R : G)
    (hordP : r • P = 0) (hordQ₁ : r • Q₁ = 0) (hordQ₂ : r • Q₂ = 0) (hordR : r • R = 0)
    (m : ℕ) (hm : 1 ≤ m) (hm2 : m ^ 2 < r) (u₀ u₁ u₂ : ZMod r) :
    let q : ℕ := (r + m - 1) / m
    ∃ v₀ v₁ v₂ : ℤ,
      1 ≤ v₀ ∧ v₀ ≤ (m ^ 2 : ℤ) ∧
      |v₁| < (q : ℤ) ∧ |v₂| < (q : ℤ) ∧
      (v₀ : ZMod r) ≠ 0 ∧
      (ecMul (v₀ : ZMod r) R =
          ecMul ((v₀ : ZMod r) * u₀) P + ecMul (v₁ : ZMod r) Q₁ + ecMul (v₂ : ZMod r) Q₂ ↔
        R = ecMul u₀ P + ecMul u₁ Q₁ + ecMul u₂ Q₂) := by
  intro q
  have hr2 : 2 ≤ r := (Fact.out : r.Prime).two_le
  obtain ⟨v₀, v₁, v₂, hv0_ge, hv0_le, hv1_bd, hv2_bd, hc1, hc2⟩ :=
    thue_3d_simultaneous_approx r m hr2 hm (u₁.val : ℤ) (u₂.val : ℤ)
  have hv0_lt : v₀ < (r : ℤ) := by
    have : (m ^ 2 : ℤ) < (r : ℤ) := by exact_mod_cast hm2
    omega
  have hv0_ne : (v₀ : ZMod r) ≠ 0 := by
    intro h0
    have hdvd : (r : ℤ) ∣ v₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd v₀ r).mp h0
    have hle : (r : ℤ) ≤ v₀ := Int.le_of_dvd (by omega) hdvd
    omega
  have hrel₁ : (v₁ : ZMod r) = (v₀ : ZMod r) * u₁ := by
    have hz : (v₁ : ZMod r) = ((v₀ * (u₁.val : ℤ) : ℤ) : ZMod r) :=
      (ZMod.intCast_eq_intCast_iff v₁ (v₀ * (u₁.val : ℤ)) r).mpr hc1
    rw [hz, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hrel₂ : (v₂ : ZMod r) = (v₀ : ZMod r) * u₂ := by
    have hz : (v₂ : ZMod r) = ((v₀ * (u₂.val : ℤ) : ℤ) : ZMod r) :=
      (ZMod.intCast_eq_intCast_iff v₂ (v₀ * (u₂.val : ℤ)) r).mpr hc2
    rw [hz, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact ⟨v₀, v₁, v₂, hv0_ge, hv0_le, hv1_bd, hv2_bd, hv0_ne,
    antipa_3d_three_scalar_equiv P Q₁ Q₂ R hordP hordQ₁ hordQ₂ hordR u₀ u₁ u₂
      (v₀ : ZMod r) (v₁ : ZMod r) (v₂ : ZMod r) hv0_ne hrel₁ hrel₂⟩

end Antipa3D

end Simultaneous3D

-- ============================================================================
-- Section 4: Bellare-Garay-Rabin (EUROCRYPT 1998) Small-Exponent EC Batching
-- ============================================================================

section BellareGarayRabin

variable {r : ℕ} [Fact r.Prime] {G : Type*} [AddCommGroup G]

/-- Small-exponent BGR batch verification predicate for `k` EC equation defects
    `D : Fin k → G` and small exponents `c : Fin k → Fin B`. -/
abbrev bgrBatchPass {k B : ℕ} (D : Fin k → G) (c : Fin k → Fin B) : Prop :=
  (∑ i : Fin k, ecMul ((c i).val : ZMod r) (D i)) = 0

/-- **BGR batch completeness**: if all `k` equations are valid (`∀ i, D i = 0`),
    then the small-exponent batch check passes for every exponent vector `c`. -/
theorem bgr_batch_completeness {k B : ℕ} (D : Fin k → G) (hvalid : ∀ i : Fin k, D i = 0)
    (c : Fin k → Fin B) :
    bgrBatchPass (r := r) (B := B) D c := by
  unfold bgrBatchPass
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      ecMul ((c i).val : ZMod r) (D i) = 0 := by
    intro i _
    rw [hvalid i]
    simp [ecMul]
  exact Finset.sum_eq_zero hzero

/-- **BGR unique bad-exponent lemma**:
    if equation `i₀` is invalid (`D i₀ ≠ 0`, `r • D i₀ = 0`) and `B ≤ r`, then any two
    passing exponent vectors `c₁, c₂ : Fin k → Fin B` that agree on all coordinates `j ≠ i₀`
    must also agree at `i₀` (so at most one exponent at `i₀` can cause a false accept). -/
theorem bgr_unique_bad_exponent {k B : ℕ} (D : Fin k → G) (i₀ : Fin k)
    (hord : r • D i₀ = 0) (hbad : D i₀ ≠ 0) (hBr : B ≤ r)
    (c₁ c₂ : Fin k → Fin B)
    (hagree : ∀ j : Fin k, j ≠ i₀ → c₁ j = c₂ j)
    (hp₁ : bgrBatchPass (r := r) (B := B) D c₁)
    (hp₂ : bgrBatchPass (r := r) (B := B) D c₂) :
    c₁ i₀ = c₂ i₀ := by
  unfold bgrBatchPass at hp₁ hp₂
  have hsplit₁ := Finset.add_sum_erase Finset.univ
    (fun i : Fin k => ecMul ((c₁ i).val : ZMod r) (D i)) (Finset.mem_univ i₀)
  have hsplit₂ := Finset.add_sum_erase Finset.univ
    (fun i : Fin k => ecMul ((c₂ i).val : ZMod r) (D i)) (Finset.mem_univ i₀)
  have hrest : ∑ x ∈ Finset.univ.erase i₀, ecMul ((c₁ x).val : ZMod r) (D x) =
      ∑ x ∈ Finset.univ.erase i₀, ecMul ((c₂ x).val : ZMod r) (D x) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hagree j (Finset.ne_of_mem_erase hj)]
  have heq_pt : ecMul ((c₁ i₀).val : ZMod r) (D i₀) = ecMul ((c₂ i₀).val : ZMod r) (D i₀) := by
    rw [hp₁] at hsplit₁
    rw [hp₂, ← hrest] at hsplit₂
    exact add_right_cancel (hsplit₁.trans hsplit₂.symm)
  have hz_eq : ((c₁ i₀).val : ZMod r) = ((c₂ i₀).val : ZMod r) :=
    ecMul_injective (D i₀) hord hbad heq_pt
  have hmod : (c₁ i₀).val ≡ (c₂ i₀).val [MOD r] := (ZMod.natCast_eq_natCast_iff _ _ r).mp hz_eq
  have hlt₁ : (c₁ i₀).val < r := lt_of_lt_of_le (c₁ i₀).isLt hBr
  have hlt₂ : (c₂ i₀).val < r := lt_of_lt_of_le (c₂ i₀).isLt hBr
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
  exact Fin.ext hmod

variable [DecidableEq G]

/-- **BGR counting bound (`≤ B ^ (k - 1)`)**:
    if at least one equation `i₀` is invalid (`D i₀ ≠ 0`, `r • D i₀ = 0`) and `B ≤ r`,
    then at most `B ^ (k - 1)` exponent vectors in `(Fin k → Fin B)` pass the batch test. -/
theorem bgr_bad_exponents_card_le {k B : ℕ} (D : Fin k → G) (i₀ : Fin k)
    (hord : r • D i₀ = 0) (hbad : D i₀ ≠ 0) (hBr : B ≤ r) :
    ((Finset.univ : Finset (Fin k → Fin B)).filter (bgrBatchPass (r := r) (B := B) D)).card ≤
      B ^ (k - 1) := by
  let proj : (Fin k → Fin B) → ({j : Fin k // j ≠ i₀} → Fin B) := fun c j => c j.1
  have hinj : Set.InjOn proj
      (((Finset.univ : Finset (Fin k → Fin B)).filter (bgrBatchPass (r := r) (B := B) D)) :
        Set (Fin k → Fin B)) := by
    intro c₁ hc₁ c₂ hc₂ hpeq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    have hagree : ∀ j : Fin k, j ≠ i₀ → c₁ j = c₂ j := fun j hj =>
      congrFun hpeq ⟨j, hj⟩
    have hi₀ : c₁ i₀ = c₂ i₀ :=
      bgr_unique_bad_exponent D i₀ hord hbad hBr c₁ c₂ hagree hc₁ hc₂
    funext j
    by_cases hj : j = i₀
    · rw [hj, hi₀]
    · exact hagree j hj
  have hle : ((Finset.univ : Finset (Fin k → Fin B)).filter (bgrBatchPass (r := r) (B := B) D)).card ≤
      (Finset.univ : Finset ({j : Fin k // j ≠ i₀} → Fin B)).card :=
    Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinj
  have hcard_sub : Fintype.card {j : Fin k // j ≠ i₀} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hcard_tgt : (Finset.univ : Finset ({j : Fin k // j ≠ i₀} → Fin B)).card = B ^ (k - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard_sub]
  rwa [hcard_tgt] at hle

/-- Exact rational BGR false-acceptance probability in `ℚ`. -/
def bgrSoundnessProb {k : ℕ} (B : ℕ) (D : Fin k → G) : ℚ :=
  (((Finset.univ : Finset (Fin k → Fin B)).filter (bgrBatchPass (r := r) (B := B) D)).card : ℚ) /
    ((B ^ k : ℕ) : ℚ)

/-- **Exact BGR Soundness Bound (`≤ 1 / B` in `ℚ`)**:
    when `0 < B ≤ r`, `1 ≤ k`, and any equation `i₀` is invalid (`D i₀ ≠ 0`),
    the false-acceptance probability over uniform `(Fin k → Fin B)` is at most `1 / B`. -/
theorem bgr_soundness_le_inv_B {k B : ℕ} (D : Fin k → G) (i₀ : Fin k)
    (hord : r • D i₀ = 0) (hbad : D i₀ ≠ 0) (hBpos : 0 < B) (hBr : B ≤ r) :
    bgrSoundnessProb (r := r) B D ≤ 1 / (B : ℚ) := by
  have hkpos : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le i₀.val) i₀.isLt)
  have hcard_le := bgr_bad_exponents_card_le (r := r) (B := B) D i₀ hord hbad hBr
  unfold bgrSoundnessProb
  have hBq : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hBpos
  have hBk_pos : (0 : ℚ) < ((B ^ k : ℕ) : ℚ) := by
    exact_mod_cast Nat.pow_pos hBpos
  rw [div_le_div_iff₀ hBk_pos hBq, one_mul]
  have hpow : B ^ (k - 1) * B = B ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hkpos, pow_succ]
  have hnat :
      ((Finset.univ : Finset (Fin k → Fin B)).filter (bgrBatchPass (r := r) (B := B) D)).card * B ≤
        B ^ k := by
    calc ((Finset.univ : Finset (Fin k → Fin B)).filter (bgrBatchPass (r := r) (B := B) D)).card * B
        ≤ B ^ (k - 1) * B := Nat.mul_le_mul_right B hcard_le
      _ = B ^ k := hpow
  exact_mod_cast hnat

/-- **Exact BGR `l`-Bit Small-Exponent Soundness Bound (`≤ 1 / 2^l` in `ℚ`)**:
    instantiating `B = 2^l ≤ r`, any batch containing at least one invalid equation
    passes with probability at most `1 / 2^l` in `ℚ`. -/
theorem bgr_soundness_le_inv_two_pow_l {k l : ℕ} (D : Fin k → G) (i₀ : Fin k)
    (hord : r • D i₀ = 0) (hbad : D i₀ ≠ 0) (hlr : 2 ^ l ≤ r) :
    bgrSoundnessProb (r := r) (2 ^ l) D ≤ 1 / ((2 ^ l : ℕ) : ℚ) :=
  bgr_soundness_le_inv_B (r := r) (B := 2 ^ l) D i₀ hord hbad (Nat.pow_pos (by decide : 0 < 2)) hlr

end BellareGarayRabin

end AntipaBGRBatching

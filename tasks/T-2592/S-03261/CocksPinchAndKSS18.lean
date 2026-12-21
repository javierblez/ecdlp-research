import Mathlib

/-!
# General Pairing-Friendly Curve Construction: Cocks-Pinch (2001), `KSS18` (`j = 0, k = 18`),
# `BLS48` (`j = 0, k = 48`), & `MNT4` / `MNT6` (`k = 4, 6`) Families

Standalone Lean 4 + Mathlib formalization of general pairing-friendly `j = 0` (`D = 3`) and
prime-order `MNT` curve constructions with exact cyclotomic embedding-degree proofs:

1. **Cocks-Pinch (2001) Universal `D = 3` (`j = 0`) Pairing-Friendly Construction**:
   - Given ANY odd prime `r > 3`, ANY root `z : ZMod r` (`Φ_k(z) = 0`), and ANY `s : ZMod r`
     with `s^2 = -3`, lifting `t ≡ z + 1 (mod r)` and `y ≡ (z - 1) / s (mod r)` with matching
     parity (`t ≡ y (mod 2)` so `4 ∣ t^2 + 3 y^2`) produces `p = (t^2 + 3 y^2) / 4` satisfying:
     - Exact `j = 0` (`D = 3`) CM discriminant `4 p - t^2 = 3 y^2`.
     - Exact prime-subgroup order divisibility `r ∣ (p + 1 - t)`.
     - Exact Frobenius target congruence `p ≡ z [ZMOD r]` (inheriting embedding degree `k`!).
2. **Kachisa-Schaefer-Scott `KSS18` (Pairing 2008, `j = 0, D = 3, k = 18`) Polynomial Family**:
   - Pure integer parameterization `v = 3k + 2` (`x = 7 v = 21k + 14`):
     `r(v) = 343 v^6 + 37 v^3 + 1`, `t(v) = 343 v^4 + 16 v + 1`, `h(k) = 343 (21 k^2 + 33 k + 13)`,
     `p(k) = h(k) r(v) + t(v) - 1`, `y(k) = 46305 k^4 + 129654 k^3 + 135828 k^2 + 63206 k + 11051`.
   - Proves exact Hasse order `p + 1 - t = h r`, exact `j = 0` (`D = 3`) CM discriminant
     `4 p - t^2 = 3 y^2`, cyclotomic embedding `r ∣ Φ_18(p) = p^6 - p^3 + 1`, `r ∣ p^9 + 1`,
     `r ∣ p^18 - 1`, and exact `j = 0` GLV eigenvalue `r ∣ (p^3 - 1)^2 + (p^3 - 1) + 1`!
3. **Barreto-Lynn-Scott `BLS48` (2002, `j = 0, D = 3, k = 48`, 256-bit security)**:
   - `u = 3k + 1`, `r(u) = Φ_48(u) = u^16 - u^8 + 1`, `h(k) = 3 k^2`, `p(k) = h(k) r(u) + u`,
     `t(k) = u + 1`, `y(k) = k (2 u^8 - 1)`, `λ(u) = u^8 - 1`.
   - Proves exact Hasse, exact CM `4 p - t^2 = 3 y^2`, exact GLV equality `λ^2 + λ + 1 = r`,
     `r ∣ Φ_48(p) = p^16 - p^8 + 1`, `r ∣ p^24 + 1`, and `r ∣ p^48 - 1`.
4. **Miyaji-Nakabayashi-Takano `MNT4` (`k = 4`) & `MNT6` (`k = 6`) Cofactor-1 Families**:
   - `MNT4`: `p = u^2 + u + 1`, `t = u + 1`, `r = u^2 + 1` (`p + 1 - t = r`, `r ∣ p^2 + 1`, `r ∣ p^4 - 1`).
   - `MNT6`: `p = 4 u^2 + 1`, `t = 1 - 2 u`, `r = 4 u^2 + 2 u + 1` (`p + 1 - t = r`, `r ∣ p^2 - p + 1`, `r ∣ p^6 - 1`).
5. **Exact `ZMod r` Embedding-Degree Orders (`k ∈ {4, 18, 48}`)**:
   - `phi4_implies_exact_order_4`: `p^2 + 1 = 0` (`r > 2` prime) `→ orderOf p = 4`.
   - `phi18_implies_exact_order_18`: `p^6 - p^3 + 1 = 0` (`r > 3` prime) `→ orderOf p = 18`.
   - `phi48_implies_exact_order_48`: `p^16 - p^8 + 1 = 0` (`r > 3` prime) `→ orderOf p = 48`.

Zero `sorry`, zero custom axioms, strictly core axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace CocksPinchAndKSS18

/-! ## Section 1: Cocks-Pinch (2001) Universal `D = 3` (`j = 0`) Pairing-Friendly Construction -/

/-- **Parity-Matched Norm Divisibility**: whenever `t ≡ y (mod 2)` (`2 ∣ t - y`),
    `4 ∣ (t^2 + 3 * y^2)` unconditionally over `ℤ`. -/
theorem four_dvd_norm_of_same_parity (t y : ℤ) (hpar : 2 ∣ t - y) :
    4 ∣ t ^ 2 + 3 * y ^ 2 := by
  rcases hpar with ⟨d, hd⟩
  have ht : t = y + 2 * d := by linarith
  rw [ht]
  exact ⟨y ^ 2 + y * d + d ^ 2, by ring⟩

/-- **Cocks-Pinch (2001) Universal `j = 0` (`D = 3`) Pairing-Friendly Theorem**:
    for ANY odd prime `r`, ANY target residue `z : ZMod r`, ANY `s : ZMod r` with `s^2 = -3`,
    and ANY integer lifts `t, y : ℤ` with `t ≡ y (mod 2)`, `(t : ZMod r) = z + 1`, and
    `(y : ZMod r) * s = z - 1`, setting `p = (t^2 + 3 * y^2) / 4` guarantees:
    1. Exact `j = 0` (`D = 3`) CM discriminant `4 * p - t^2 = 3 * y^2`;
    2. Exact prime-subgroup order divisibility `(r : ℤ) ∣ (p + 1 - t)`;
    3. Exact Frobenius target congruence `(p : ZMod r) = z` (inheriting exact embedding degree `k`!). -/
theorem cocks_pinch_j0_universal {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (z s : ZMod r) (hs : s ^ 2 = -3)
    (t y : ℤ) (hpar : 2 ∣ t - y)
    (ht : (t : ZMod r) = z + 1)
    (hy : (y : ZMod r) * s = z - 1) :
    let p := (t ^ 2 + 3 * y ^ 2) / 4
    4 * p - t ^ 2 = 3 * y ^ 2 ∧
    (r : ℤ) ∣ (p + 1 - t) ∧
    (p : ZMod r) = z := by
  dsimp only
  set p := (t ^ 2 + 3 * y ^ 2) / 4
  have h4dvd : 4 ∣ t ^ 2 + 3 * y ^ 2 := four_dvd_norm_of_same_parity t y hpar
  have h4p : 4 * p = t ^ 2 + 3 * y ^ 2 := Int.mul_ediv_cancel' h4dvd
  have hcm : 4 * p - t ^ 2 = 3 * y ^ 2 := by linarith
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h
    have hdiv : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have hle : r ≤ 2 := Nat.le_of_dvd (by norm_num) hdiv
    have hge : 2 ≤ r := (Fact.out : r.Prime).two_le
    omega
  have h4ne : (4 : ZMod r) ≠ 0 := by
    have : (4 : ZMod r) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2ne h2ne
  have h4pZ : (4 : ZMod r) * (p : ZMod r) = (t : ZMod r) ^ 2 + 3 * (y : ZMod r) ^ 2 := by
    have hcast := congrArg (fun x : ℤ => (x : ZMod r)) h4p
    simpa [Int.cast_mul, Int.cast_add, Int.cast_pow] using hcast
  have h3y2 : 3 * (y : ZMod r) ^ 2 = -((z - 1) ^ 2) := by
    have h1 : (y : ZMod r) ^ 2 * s ^ 2 = (z - 1) ^ 2 := by
      rw [← mul_pow, hy]
    rw [hs] at h1
    linear_combination -h1
  have hp_eq_z : (p : ZMod r) = z := by
    have h4eq : (4 : ZMod r) * (p : ZMod r) = (4 : ZMod r) * z := by
      rw [h4pZ, ht, h3y2]
      ring
    exact mul_left_cancel₀ h4ne h4eq
  have hordZ : ((p + 1 - t : ℤ) : ZMod r) = 0 := by
    push_cast
    rw [hp_eq_z, ht]
    ring
  have hdvd : (r : ℤ) ∣ (p + 1 - t) := (ZMod.intCast_zmod_eq_zero_iff_dvd (p + 1 - t) r).mp hordZ
  exact ⟨hcm, hdvd, hp_eq_z⟩

/-! ## Section 2: Kachisa-Schaefer-Scott `KSS18` (Pairing 2008, `j = 0, D = 3, k = 18`) -/

/-- `KSS18` integral parameter `v = 3k + 2` (corresponding to `x = 7v = 21k + 14`). -/
def kss18V (k : ℤ) : ℤ := 3 * k + 2

/-- `KSS18` prime subgroup order polynomial `r(v) = 343 v^6 + 37 v^3 + 1`. -/
def kss18R (v : ℤ) : ℤ := 343 * v ^ 6 + 37 * v ^ 3 + 1

/-- `KSS18` Frobenius trace polynomial `t(v) = 343 v^4 + 16 v + 1`. -/
def kss18T (v : ℤ) : ℤ := 343 * v ^ 4 + 16 * v + 1

/-- `KSS18` `G_1` cofactor polynomial `h(k) = 343 (21 k^2 + 33 k + 13)`. -/
def kss18H (k : ℤ) : ℤ := 343 * (21 * k ^ 2 + 33 * k + 13)

/-- `KSS18` base-field prime polynomial `p(k) = h(k) r(v) + t(v) - 1`. -/
def kss18P (k : ℤ) : ℤ := kss18H k * kss18R (kss18V k) + kss18T (kss18V k) - 1

/-- `KSS18` `j = 0` (`D = 3`) CM witness polynomial `y(k)`. -/
def kss18Y (k : ℤ) : ℤ := 46305 * k ^ 4 + 129654 * k ^ 3 + 135828 * k ^ 2 + 63206 * k + 11051

/-- `KSS18` exact Hasse group order: `p + 1 - t = h * r`. -/
theorem kss18_hasse_exact (k : ℤ) :
    kss18P k + 1 - kss18T (kss18V k) = kss18H k * kss18R (kss18V k) := by
  unfold kss18P; ring

/-- `KSS18` exact `j = 0` (`D = 3`) CM discriminant equation: `4 p - t^2 = 3 y^2`. -/
theorem kss18_cm_discriminant_three (k : ℤ) :
    4 * kss18P k - (kss18T (kss18V k)) ^ 2 = 3 * (kss18Y k) ^ 2 := by
  unfold kss18P kss18H kss18R kss18T kss18Y kss18V; ring

/-- `KSS18` exact `k = 18` cyclotomic embedding & GLV eigenvalue:
    `r ∣ Φ_18(p) = p^6 - p^3 + 1`, `r ∣ p^9 + 1`, `r ∣ p^18 - 1`, and
    `r ∣ (p^3 - 1)^2 + (p^3 - 1) + 1`. -/
theorem kss18_embedding_degree_18_and_glv (k : ℤ) :
    let v := kss18V k
    let r := kss18R v
    let p := kss18P k
    r ∣ p ^ 6 - p ^ 3 + 1 ∧ r ∣ p ^ 9 + 1 ∧ r ∣ p ^ 18 - 1 ∧
    r ∣ (p ^ 3 - 1) ^ 2 + (p ^ 3 - 1) + 1 := by
  dsimp only
  set v := kss18V k
  set r := kss18R v
  set p := kss18P k
  have hp_t : p ≡ 343 * v ^ 4 + 16 * v [ZMOD r] := by
    rw [Int.modEq_iff_dvd]
    have hrew : 343 * v ^ 4 + 16 * v - p = -(kss18H k) * r := by
      dsimp only [p, r, v, kss18P, kss18T]; ring
    rw [hrew]; exact dvd_mul_left _ _
  have ht3 : (343 * v ^ 4 + 16 * v) ^ 3 ≡ -(343 * v ^ 3 + 18) [ZMOD r] := by
    rw [Int.modEq_iff_dvd]
    have hfac : -(343 * v ^ 3 + 18) - (343 * v ^ 4 + 16 * v) ^ 3 =
        -(117649 * v ^ 6 + 3773 * v ^ 3 + 18) * r := by
      dsimp only [r, kss18R]; ring
    rw [hfac]
    exact dvd_mul_left _ _
  have hp3 : p ^ 3 ≡ -(343 * v ^ 3 + 18) [ZMOD r] := (hp_t.pow 3).trans ht3
  have hphi_congr : p ^ 6 - p ^ 3 + 1 ≡ (-(343 * v ^ 3 + 18)) ^ 2 - (-(343 * v ^ 3 + 18)) + 1 [ZMOD r] := by
    have hp6 : p ^ 6 = (p ^ 3) ^ 2 := by ring
    rw [hp6]
    exact ((hp3.pow 2).sub hp3).add_right 1
  have hphi_fac : (-(343 * v ^ 3 + 18)) ^ 2 - (-(343 * v ^ 3 + 18)) + 1 = 343 * r := by
    dsimp only [r, kss18R]; ring
  have hphi : r ∣ p ^ 6 - p ^ 3 + 1 := by
    apply Int.modEq_zero_iff_dvd.mp
    refine hphi_congr.trans ?_
    rw [hphi_fac, Int.modEq_zero_iff_dvd]
    exact dvd_mul_left _ _
  have h9 : p ^ 9 + 1 = (p ^ 3 + 1) * (p ^ 6 - p ^ 3 + 1) := by ring
  have h18 : p ^ 18 - 1 = (p ^ 9 - 1) * (p ^ 9 + 1) := by ring
  have hglv : (p ^ 3 - 1) ^ 2 + (p ^ 3 - 1) + 1 = p ^ 6 - p ^ 3 + 1 := by ring
  refine ⟨hphi, ?_, ?_, ?_⟩
  · rw [h9]; exact dvd_mul_of_dvd_right hphi _
  · rw [h18, h9]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hphi _) _
  · rw [hglv]; exact hphi

/-! ## Section 3: Barreto-Lynn-Scott `BLS48` (`j = 0, D = 3, k = 48`) -/

/-- `BLS48` integral seed `u = 3k + 1` and subgroup order `r(u) = Φ_48(u) = u^16 - u^8 + 1`. -/
def bls48U (k : ℤ) : ℤ := 3 * k + 1
def bls48R (u : ℤ) : ℤ := u ^ 16 - u ^ 8 + 1
def bls48H (k : ℤ) : ℤ := 3 * k ^ 2
def bls48P (k : ℤ) : ℤ := bls48H k * bls48R (bls48U k) + bls48U k
def bls48T (k : ℤ) : ℤ := bls48U k + 1
def bls48Y (k : ℤ) : ℤ := k * (2 * (bls48U k) ^ 8 - 1)
def bls48Lam (u : ℤ) : ℤ := u ^ 8 - 1

/-- `BLS48` exact Hasse group order: `p + 1 - t = 3 k^2 r`. -/
theorem bls48_hasse_exact (k : ℤ) :
    bls48P k + 1 - bls48T k = bls48H k * bls48R (bls48U k) := by
  unfold bls48P bls48T; ring

/-- `BLS48` exact `j = 0` (`D = 3`) CM discriminant equation: `4 p - t^2 = 3 y^2`. -/
theorem bls48_cm_discriminant_three (k : ℤ) :
    4 * bls48P k - (bls48T k) ^ 2 = 3 * (bls48Y k) ^ 2 := by
  unfold bls48P bls48H bls48R bls48T bls48Y bls48U; ring

/-- `BLS48` exact GLV eigenvalue equality: `λ(u)^2 + λ(u) + 1 = r(u)` and `r(u) ∣ λ(u)^3 - 1`. -/
theorem bls48_glv_eigenvalue_exact (u : ℤ) :
    (bls48Lam u) ^ 2 + bls48Lam u + 1 = bls48R u ∧ bls48R u ∣ (bls48Lam u) ^ 3 - 1 := by
  have h1 : (bls48Lam u) ^ 2 + bls48Lam u + 1 = bls48R u := by unfold bls48Lam bls48R; ring
  refine ⟨h1, ?_⟩
  have hcube : (bls48Lam u) ^ 3 - 1 = (bls48Lam u - 1) * ((bls48Lam u) ^ 2 + bls48Lam u + 1) := by ring
  rw [hcube, h1]
  exact dvd_mul_left _ _

/-- `BLS48` exact `k = 48` cyclotomic embedding: `r ∣ Φ_48(p)`, `r ∣ p^24 + 1`, and `r ∣ p^48 - 1`. -/
theorem bls48_embedding_degree_48 (k : ℤ) :
    bls48R (bls48U k) ∣ (bls48P k) ^ 16 - (bls48P k) ^ 8 + 1 ∧
    bls48R (bls48U k) ∣ (bls48P k) ^ 24 + 1 ∧
    bls48R (bls48U k) ∣ (bls48P k) ^ 48 - 1 := by
  have hp : bls48P k ≡ bls48U k [ZMOD bls48R (bls48U k)] := by
    rw [Int.modEq_iff_dvd]
    have hrew : bls48U k - bls48P k = -(bls48H k) * bls48R (bls48U k) := by unfold bls48P; ring
    rw [hrew]; exact dvd_mul_left _ _
  have hphi : bls48R (bls48U k) ∣ (bls48P k) ^ 16 - (bls48P k) ^ 8 + 1 := by
    apply Int.modEq_zero_iff_dvd.mp
    have h1 : (bls48P k) ^ 16 - (bls48P k) ^ 8 + 1 ≡
        (bls48U k) ^ 16 - (bls48U k) ^ 8 + 1 [ZMOD bls48R (bls48U k)] :=
      ((hp.pow 16).sub (hp.pow 8)).add_right 1
    exact h1.trans (Int.modEq_zero_iff_dvd.mpr (dvd_refl _))
  have h24 : (bls48P k) ^ 24 + 1 = ((bls48P k) ^ 8 + 1) * ((bls48P k) ^ 16 - (bls48P k) ^ 8 + 1) := by ring
  have h48 : (bls48P k) ^ 48 - 1 = ((bls48P k) ^ 24 - 1) * ((bls48P k) ^ 24 + 1) := by ring
  refine ⟨hphi, ?_, ?_⟩
  · rw [h24]; exact dvd_mul_of_dvd_right hphi _
  · rw [h48, h24]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hphi _) _

/-! ## Section 4: Miyaji-Nakabayashi-Takano `MNT4` (`k = 4`) & `MNT6` (`k = 6`) Families -/

/-- `MNT4` (`k = 4`, cofactor `1`): `p = u^2 + u + 1`, `t = u + 1`, `r = u^2 + 1`. -/
theorem mnt4_hasse_and_embedding_4 (u : ℤ) :
    let p := u ^ 2 + u + 1
    let t := u + 1
    let r := u ^ 2 + 1
    p + 1 - t = r ∧ r ∣ p ^ 2 + 1 ∧ r ∣ p ^ 4 - 1 := by
  dsimp only
  refine ⟨by ring, ⟨u ^ 2 + 2 * u + 2, by ring⟩, ?_⟩
  have h4 : (u ^ 2 + u + 1) ^ 4 - 1 = ((u ^ 2 + u + 1) ^ 2 - 1) * ((u ^ 2 + u + 1) ^ 2 + 1) := by ring
  rw [h4]
  exact dvd_mul_of_dvd_right ⟨u ^ 2 + 2 * u + 2, by ring⟩ _

/-- `MNT6` (`k = 6`, cofactor `1`): `p = 4 u^2 + 1`, `t = 1 - 2 u`, `r = 4 u^2 + 2 u + 1`. -/
theorem mnt6_hasse_and_embedding_6 (u : ℤ) :
    let p := 4 * u ^ 2 + 1
    let t := 1 - 2 * u
    let r := 4 * u ^ 2 + 2 * u + 1
    p + 1 - t = r ∧ r ∣ p ^ 2 - p + 1 ∧ r ∣ p ^ 6 - 1 := by
  dsimp only
  have hphi : (4 * u ^ 2 + 1) ^ 2 - (4 * u ^ 2 + 1) + 1 =
      (4 * u ^ 2 + 2 * u + 1) * (4 * u ^ 2 - 2 * u + 1) := by ring
  refine ⟨by ring, ⟨4 * u ^ 2 - 2 * u + 1, hphi⟩, ?_⟩
  have h6 : (4 * u ^ 2 + 1) ^ 6 - 1 =
      ((4 * u ^ 2 + 1) ^ 3 - 1) * ((4 * u ^ 2 + 1) + 1) * ((4 * u ^ 2 + 1) ^ 2 - (4 * u ^ 2 + 1) + 1) := by ring
  rw [h6]
  exact dvd_mul_of_dvd_right ⟨4 * u ^ 2 - 2 * u + 1, hphi⟩ _

/-! ## Section 5: Exact Embedding-Degree Orders (`k ∈ {4, 18, 48}`) in `ZMod r` -/

private theorem zmod_two_three_ne_zero {r : ℕ} [Fact r.Prime] (hr3 : 3 < r) :
    (2 : ZMod r) ≠ 0 ∧ (3 : ZMod r) ≠ 0 := by
  constructor
  · intro h
    have h2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have : r ≤ 2 := Nat.le_of_dvd (by norm_num) h2
    omega
  · intro h
    have h3 : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using h)
    have : r ≤ 3 := Nat.le_of_dvd (by norm_num) h3
    omega

/-- **Exact Embedding Degree `k = 4`** (`MNT4`): `p^2 + 1 = 0` in `ZMod r` (`r > 2` prime) `→ orderOf p = 4`. -/
theorem phi4_implies_exact_order_4 {r : ℕ} [Fact r.Prime] (hr2 : 2 < r)
    (p : ZMod r) (hphi : p ^ 2 + 1 = 0) :
    orderOf p = 4 := by
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h
    have h2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have : r ≤ 2 := Nat.le_of_dvd (by norm_num) h2
    omega
  have hp2 : p ^ 2 = -1 := eq_neg_of_add_eq_zero_left hphi
  have hp4 : p ^ 4 = 1 := by
    calc p ^ 4 = (p ^ 2) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [hp2]
    _ = 1 := by ring
  have hne2 : p ^ 2 ≠ 1 := by
    rw [hp2]; intro h; apply h2ne; linear_combination -h
  have hdvd : orderOf p ∣ 4 := orderOf_dvd_of_pow_eq_one hp4
  have hpos : 0 < orderOf p := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, hp4⟩)
  have hle : orderOf p ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hnot2 : ¬ orderOf p ∣ 2 := fun h => hne2 (orderOf_dvd_iff_pow_eq_one.mp h)
  interval_cases d : orderOf p <;> simp_all

/-- **Exact Embedding Degree `k = 18`** (`KSS18`): `p^6 - p^3 + 1 = 0` in `ZMod r` (`r > 3` prime)
    `→ orderOf p = 18`. -/
theorem phi18_implies_exact_order_18 {r : ℕ} [Fact r.Prime] (hr3 : 3 < r)
    (p : ZMod r) (hphi : p ^ 6 - p ^ 3 + 1 = 0) :
    orderOf p = 18 := by
  have ⟨h2ne, h3ne⟩ := zmod_two_three_ne_zero hr3
  have hp9 : p ^ 9 = -1 := by
    have : p ^ 9 + 1 = (p ^ 3 + 1) * (p ^ 6 - p ^ 3 + 1) := by ring
    rw [hphi, mul_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  have hp18 : p ^ 18 = 1 := by
    calc p ^ 18 = (p ^ 9) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [hp9]
    _ = 1 := by ring
  have hne9 : p ^ 9 ≠ 1 := by
    rw [hp9]; intro h; apply h2ne; linear_combination -h
  have hne6 : p ^ 6 ≠ 1 := by
    intro h
    have hp3 : p ^ 3 = 2 := by linear_combination h - hphi
    have : (3 : ZMod r) = 0 := by
      have hsq : p ^ 6 = (p ^ 3) ^ 2 := by ring
      rw [hp3] at hsq
      linear_combination h - hsq
    exact h3ne this
  have hdvd : orderOf p ∣ 18 := orderOf_dvd_of_pow_eq_one hp18
  have hpos : 0 < orderOf p := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨18, by norm_num, hp18⟩)
  have hle : orderOf p ≤ 18 := Nat.le_of_dvd (by norm_num) hdvd
  have hnot9 : ¬ orderOf p ∣ 9 := fun h => hne9 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hnot6 : ¬ orderOf p ∣ 6 := fun h => hne6 (orderOf_dvd_iff_pow_eq_one.mp h)
  interval_cases d : orderOf p <;> simp_all

/-- **Exact Embedding Degree `k = 48`** (`BLS48`): `p^16 - p^8 + 1 = 0` in `ZMod r` (`r > 3` prime)
    `→ orderOf p = 48`. -/
theorem phi48_implies_exact_order_48 {r : ℕ} [Fact r.Prime] (hr3 : 3 < r)
    (p : ZMod r) (hphi : p ^ 16 - p ^ 8 + 1 = 0) :
    orderOf p = 48 := by
  have ⟨h2ne, h3ne⟩ := zmod_two_three_ne_zero hr3
  have hp24 : p ^ 24 = -1 := by
    have : p ^ 24 + 1 = (p ^ 8 + 1) * (p ^ 16 - p ^ 8 + 1) := by ring
    rw [hphi, mul_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  have hp48 : p ^ 48 = 1 := by
    calc p ^ 48 = (p ^ 24) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [hp24]
    _ = 1 := by ring
  have hne24 : p ^ 24 ≠ 1 := by
    rw [hp24]; intro h; apply h2ne; linear_combination -h
  have hne16 : p ^ 16 ≠ 1 := by
    intro h
    have hp8 : p ^ 8 = 2 := by linear_combination h - hphi
    have : (3 : ZMod r) = 0 := by
      have hsq : p ^ 16 = (p ^ 8) ^ 2 := by ring
      rw [hp8] at hsq
      linear_combination h - hsq
    exact h3ne this
  have hdvd : orderOf p ∣ 48 := orderOf_dvd_of_pow_eq_one hp48
  have hpos : 0 < orderOf p := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨48, by norm_num, hp48⟩)
  have hle : orderOf p ≤ 48 := Nat.le_of_dvd (by norm_num) hdvd
  have hnot24 : ¬ orderOf p ∣ 24 := fun h => hne24 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hnot16 : ¬ orderOf p ∣ 16 := fun h => hne16 (orderOf_dvd_iff_pow_eq_one.mp h)
  interval_cases d : orderOf p <;> simp_all

end CocksPinchAndKSS18

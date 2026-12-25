import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace PhiCrandallReduction

/-- Pseudo-Mersenne / Crandall modulus `p = 2^k - c` over `ℤ`. -/
def crandallMod (k : ℕ) (c : ℤ) : ℤ := (2 : ℤ) ^ k - c

/-- One Crandall/Solinas folding step: replace `t = 2^k * q + r` with `r + c * q`. -/
def crandallFold (k : ℕ) (c t : ℤ) : ℤ :=
  t % ((2 : ℤ) ^ k) + c * (t / ((2 : ℤ) ^ k))

/-- Canonical Crandall reduction: two Crandall folds followed by canonicalization modulo `p = 2^k - c`. -/
def crandallReduce (k : ℕ) (c t : ℤ) : ℤ :=
  crandallFold k c (crandallFold k c t) % crandallMod k c

/-- Single-subtraction canonicalizer for a near-reduced residue `u ∈ [0, 2p)`. -/
def crandallCanon (p u : ℤ) : ℤ :=
  if u < p then u else u - p

/-- Combined order-3 endomorphism `phi(x, y) = (beta * x, y)` followed by canonical Crandall reduction. -/
def phiCrandall (k : ℕ) (c β x y : ℤ) : ℤ × ℤ :=
  (crandallReduce k c (β * x), crandallReduce k c y)

/-- Fundamental Crandall congruence: one folding step preserves residues modulo `p = 2^k - c`. -/
theorem crandallFold_modEq (k : ℕ) (c t : ℤ) :
    crandallFold k c t ≡ t [ZMOD crandallMod k c] := by
  rw [Int.modEq_iff_dvd]
  have hdiv : t % ((2 : ℤ) ^ k) + (2 : ℤ) ^ k * (t / ((2 : ℤ) ^ k)) = t :=
    Int.emod_add_mul_ediv t ((2 : ℤ) ^ k)
  refine ⟨t / ((2 : ℤ) ^ k), ?_⟩
  dsimp only [crandallFold, crandallMod]
  linarith

/-- Full Crandall reduction preserves residues modulo `p = 2^k - c`. -/
theorem crandallReduce_modEq (k : ℕ) (c t : ℤ) :
    crandallReduce k c t ≡ t [ZMOD crandallMod k c] := by
  have h1 : crandallFold k c (crandallFold k c t) ≡ crandallFold k c t [ZMOD crandallMod k c] :=
    crandallFold_modEq k c (crandallFold k c t)
  have h2 : crandallFold k c t ≡ t [ZMOD crandallMod k c] :=
    crandallFold_modEq k c t
  have hmod : crandallReduce k c t ≡ crandallFold k c (crandallFold k c t) [ZMOD crandallMod k c] :=
    Int.mod_modEq _ _
  exact hmod.trans (h1.trans h2)

/-- Full Crandall reduction equals the exact Euclidean remainder `t % (2^k - c)`. -/
theorem crandallReduce_eq_emod (k : ℕ) (c t : ℤ) :
    crandallReduce k c t = t % crandallMod k c := by
  have h := crandallReduce_modEq k c t
  have h1 : crandallFold k c (crandallFold k c t) % crandallMod k c = t % crandallMod k c := by
    have hc : crandallFold k c (crandallFold k c t) ≡ t [ZMOD crandallMod k c] :=
      (crandallFold_modEq k c (crandallFold k c t)).trans (crandallFold_modEq k c t)
    exact hc
  exact h1

/-- Canonical residue bounds `0 ≤ crandallReduce k c t < p` whenever `p = 2^k - c > 0`. -/
theorem crandallReduce_bounds (k : ℕ) (c t : ℤ) (hp : 0 < crandallMod k c) :
    0 ≤ crandallReduce k c t ∧ crandallReduce k c t < crandallMod k c := by
  rw [crandallReduce_eq_emod]
  exact ⟨Int.emod_nonneg t (ne_of_gt hp), Int.emod_lt_of_pos t hp⟩

/-- Single conditional subtraction canonicalizes any `u ∈ [0, 2p)` to `u % p ∈ [0, p)`. -/
theorem crandallCanon_spec (p u : ℤ) (_hp : 0 < p) (hlo : 0 ≤ u) (hhi : u < 2 * p) :
    0 ≤ crandallCanon p u ∧ crandallCanon p u < p ∧ crandallCanon p u = u % p := by
  dsimp only [crandallCanon]
  split_ifs with hlt
  · refine ⟨hlo, hlt, ?_⟩
    exact (Int.emod_eq_of_lt hlo hlt).symm
  · have hge : p ≤ u := le_of_not_gt hlt
    have hlo' : 0 ≤ u - p := by linarith
    have hlt' : u - p < p := by linarith
    refine ⟨hlo', hlt', ?_⟩
    have hmod : u % p = (u - p) % p := by
      have hsub : u = (u - p) + p := by ring
      conv_lhs => rw [hsub]
      rw [Int.add_emod_right]
    rw [hmod, Int.emod_eq_of_lt hlo' hlt']

/-- Canonical residue bounds and congruence for `phiCrandall(x, y)`. -/
theorem phiCrandall_spec (k : ℕ) (c β x y : ℤ) (hp : 0 < crandallMod k c) :
    let r := phiCrandall k c β x y
    0 ≤ r.1 ∧ r.1 < crandallMod k c ∧
    0 ≤ r.2 ∧ r.2 < crandallMod k c ∧
    r.1 ≡ β * x [ZMOD crandallMod k c] ∧
    r.2 ≡ y [ZMOD crandallMod k c] := by
  dsimp only [phiCrandall]
  rcases crandallReduce_bounds k c (β * x) hp with ⟨h1, h2⟩
  rcases crandallReduce_bounds k c y hp with ⟨h3, h4⟩
  exact ⟨h1, h2, h3, h4, crandallReduce_modEq k c (β * x), crandallReduce_modEq k c y⟩

/-- Curve preservation under `phiCrandall`: if `β^3 ≡ 1 (mod p)` and `y^2 ≡ x^3 + b (mod p)`,
    then the Crandall-reduced image `(s, y') = phiCrandall(x, y)` lies on `y'^2 ≡ s^3 + b (mod p)`. -/
theorem phiCrandall_curve_preserve (k : ℕ) (c β b x y : ℤ)
    (hβ3 : β ^ 3 ≡ 1 [ZMOD crandallMod k c])
    (hcurve : y ^ 2 ≡ x ^ 3 + b [ZMOD crandallMod k c]) :
    let r := phiCrandall k c β x y
    r.2 ^ 2 ≡ r.1 ^ 3 + b [ZMOD crandallMod k c] := by
  dsimp only [phiCrandall]
  have hs : crandallReduce k c (β * x) ≡ β * x [ZMOD crandallMod k c] :=
    crandallReduce_modEq k c (β * x)
  have hy : crandallReduce k c y ≡ y [ZMOD crandallMod k c] :=
    crandallReduce_modEq k c y
  have hs3 : (crandallReduce k c (β * x)) ^ 3 ≡ (β * x) ^ 3 [ZMOD crandallMod k c] := hs.pow 3
  have hbx : (β * x) ^ 3 ≡ x ^ 3 [ZMOD crandallMod k c] := by
    rw [mul_pow]
    simpa using hβ3.mul_right (x ^ 3)
  have hrhs : (crandallReduce k c (β * x)) ^ 3 + b ≡ x ^ 3 + b [ZMOD crandallMod k c] :=
    (hs3.trans hbx).add_right b
  exact (hy.pow 2).trans (hcurve.trans hrhs.symm)

/-- Order-3 periodicity of `phiCrandall` on canonical residues `[0, p)`. -/
theorem phiCrandall_order3 (k : ℕ) (c β x y : ℤ)
    (_hp : 0 < crandallMod k c)
    (hβ3 : β ^ 3 ≡ 1 [ZMOD crandallMod k c])
    (hx0 : 0 ≤ x) (hxp : x < crandallMod k c)
    (hy0 : 0 ≤ y) (hyp : y < crandallMod k c) :
    let p1 := phiCrandall k c β x y
    let p2 := phiCrandall k c β p1.1 p1.2
    let p3 := phiCrandall k c β p2.1 p2.2
    p3 = (x, y) := by
  dsimp only [phiCrandall]
  apply Prod.ext
  · have h1 : crandallReduce k c (β * x) ≡ β * x [ZMOD crandallMod k c] :=
      crandallReduce_modEq k c (β * x)
    have h2 : crandallReduce k c (β * crandallReduce k c (β * x)) ≡ β ^ 2 * x [ZMOD crandallMod k c] := by
      have hm := (crandallReduce_modEq k c (β * crandallReduce k c (β * x))).trans (h1.mul_left β)
      simpa [pow_two, mul_assoc] using hm
    have h3 : crandallReduce k c (β * crandallReduce k c (β * crandallReduce k c (β * x))) ≡
        β ^ 3 * x [ZMOD crandallMod k c] := by
      have hm := (crandallReduce_modEq k c _).trans (h2.mul_left β)
      simpa [pow_succ, pow_two, mul_assoc, mul_comm, mul_left_comm] using hm
    have h3x : crandallReduce k c (β * crandallReduce k c (β * crandallReduce k c (β * x))) ≡
        x [ZMOD crandallMod k c] := by
      exact h3.trans (by simpa using hβ3.mul_right x)
    have hmod : crandallReduce k c (β * crandallReduce k c (β * crandallReduce k c (β * x))) % crandallMod k c =
        x % crandallMod k c := h3x
    have hcanon : crandallReduce k c (β * crandallReduce k c (β * crandallReduce k c (β * x))) % crandallMod k c =
        crandallReduce k c (β * crandallReduce k c (β * crandallReduce k c (β * x))) := by
      rw [crandallReduce_eq_emod, Int.emod_emod]
    rw [← hcanon, hmod, Int.emod_eq_of_lt hx0 hxp]
  · have hy1 : crandallReduce k c y = y := by
      rw [crandallReduce_eq_emod, Int.emod_eq_of_lt hy0 hyp]
    rw [hy1, hy1, hy1]

/-- Exact field-level chord-addition homomorphism `phi(P + Q) = phi(P) + phi(Q)` on `E_b : y^2 = x^3 + b`
    whenever `β^3 = 1` (and `β ≠ 0`, `x1 ≠ x2`). -/
theorem phi_add_hom_field {K : Type*} [Field K] (β x1 y1 x2 y2 : K)
    (hβ3 : β ^ 3 = 1) (hx : x1 ≠ x2) :
    let lam : K := (y2 - y1) / (x2 - x1)
    let x3 : K := lam ^ 2 - x1 - x2
    let y3 : K := lam * (x1 - x3) - y1
    let lam' : K := (y2 - y1) / (β * x2 - β * x1)
    let x3' : K := lam' ^ 2 - β * x1 - β * x2
    let y3' : K := lam' * (β * x1 - x3') - y1
    x3' = β * x3 ∧ y3' = y3 := by
  intro lam x3 y3 lam' x3' y3'
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0] at hβ3
    norm_num at hβ3
  have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx.symm
  have hlam' : lam' = β ^ 2 * lam := by
    dsimp only [lam', lam]
    have hfac : β * x2 - β * x1 = β * (x2 - x1) := by ring
    rw [hfac]
    field_simp [hβ0, hdx]
    linear_combination (y2 - y1) * hβ3.symm
  have hx3' : x3' = β * x3 := by
    dsimp only [x3', x3]
    rw [hlam']
    have hβ4 : (β ^ 2) ^ 2 = β := by
      calc
        (β ^ 2) ^ 2 = β ^ 3 * β := by ring
        _ = 1 * β := by rw [hβ3]
        _ = β := one_mul β
    calc
      (β ^ 2 * lam) ^ 2 - β * x1 - β * x2
          = (β ^ 2) ^ 2 * lam ^ 2 - β * x1 - β * x2 := by ring
      _ = β * lam ^ 2 - β * x1 - β * x2 := by rw [hβ4]
      _ = β * (lam ^ 2 - x1 - x2) := by ring
  have hy3' : y3' = y3 := by
    dsimp only [y3', y3]
    rw [hlam', hx3']
    calc
      β ^ 2 * lam * (β * x1 - β * x3) - y1
          = β ^ 3 * (lam * (x1 - x3)) - y1 := by ring
      _ = 1 * (lam * (x1 - x3)) - y1 := by rw [hβ3]
      _ = lam * (x1 - x3) - y1 := by ring
  exact ⟨hx3', hy3'⟩

/-- Exact field-level tangent-doubling homomorphism `phi([2]P) = [2]phi(P)` on `E_b : y^2 = x^3 + b`
    whenever `β^3 = 1` (and `2 ≠ 0`, `y1 ≠ 0`). -/
theorem phi_dbl_hom_field {K : Type*} [Field K] (β x1 y1 : K)
    (hβ3 : β ^ 3 = 1) (h2 : (2 : K) ≠ 0) (hy : y1 ≠ 0) :
    let lam : K := (3 * x1 ^ 2) / (2 * y1)
    let x3 : K := lam ^ 2 - 2 * x1
    let y3 : K := lam * (x1 - x3) - y1
    let lam' : K := (3 * (β * x1) ^ 2) / (2 * y1)
    let x3' : K := lam' ^ 2 - 2 * (β * x1)
    let y3' : K := lam' * (β * x1 - x3') - y1
    x3' = β * x3 ∧ y3' = y3 := by
  intro lam x3 y3 lam' x3' y3'
  have h2y : 2 * y1 ≠ 0 := mul_ne_zero h2 hy
  have hlam' : lam' = β ^ 2 * lam := by
    dsimp only [lam', lam]
    field_simp [h2y]
  have hx3' : x3' = β * x3 := by
    dsimp only [x3', x3]
    rw [hlam']
    have hβ4 : (β ^ 2) ^ 2 = β := by
      calc
        (β ^ 2) ^ 2 = β ^ 3 * β := by ring
        _ = 1 * β := by rw [hβ3]
        _ = β := one_mul β
    calc
      (β ^ 2 * lam) ^ 2 - 2 * (β * x1)
          = (β ^ 2) ^ 2 * lam ^ 2 - 2 * (β * x1) := by ring
      _ = β * lam ^ 2 - 2 * (β * x1) := by rw [hβ4]
      _ = β * (lam ^ 2 - 2 * x1) := by ring
  have hy3' : y3' = y3 := by
    dsimp only [y3', y3]
    rw [hlam', hx3']
    calc
      β ^ 2 * lam * (β * x1 - β * x3) - y1
          = β ^ 3 * (lam * (x1 - x3)) - y1 := by ring
      _ = 1 * (lam * (x1 - x3)) - y1 := by rw [hβ3]
      _ = lam * (x1 - x3) - y1 := by ring
  exact ⟨hx3', hy3'⟩

/-- Main combined theorem: for prime `p = 2^k - c`, integer representatives of `P + Q` and
    `phi(P) + phi(Q)` reduce via `crandallReduce` to IDENTICAL canonical integers in `[0, p)`,
    so `phiCrandall(P + Q) = crandallReduce(phi(P) + phi(Q))`. -/
theorem phiCrandall_add_identical {p : ℕ} [Fact p.Prime] (k : ℕ) (c β x1 y1 x2 y2 : ℤ)
    (hp_eq : crandallMod k c = (p : ℤ))
    (hβ3 : (β : ZMod p) ^ 3 = 1)
    (hx_ne : (x1 : ZMod p) ≠ (x2 : ZMod p))
    (x3 y3 x3' y3' : ℤ)
    (hPQ : ((x3 : ZMod p) = ((y2 - y1 : ZMod p) / (x2 - x1 : ZMod p)) ^ 2 - x1 - x2) ∧
           ((y3 : ZMod p) = ((y2 - y1 : ZMod p) / (x2 - x1 : ZMod p)) * (x1 - x3) - y1))
    (hPhiPQ : ((x3' : ZMod p) = ((y2 - y1 : ZMod p) / (β * x2 - β * x1 : ZMod p)) ^ 2 - β * x1 - β * x2) ∧
              ((y3' : ZMod p) = ((y2 - y1 : ZMod p) / (β * x2 - β * x1 : ZMod p)) * (β * x1 - x3') - y1)) :
    phiCrandall k c β x3 y3 = (crandallReduce k c x3', crandallReduce k c y3') ∧
    0 ≤ (phiCrandall k c β x3 y3).1 ∧ (phiCrandall k c β x3 y3).1 < (p : ℤ) ∧
    0 ≤ (phiCrandall k c β x3 y3).2 ∧ (phiCrandall k c β x3 y3).2 < (p : ℤ) := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (Fact.out : p.Prime).pos
  have hcm_pos : 0 < crandallMod k c := by rw [hp_eq]; exact hp_pos
  have hhom := phi_add_hom_field (β : ZMod p) (x1 : ZMod p) (y1 : ZMod p)
    (x2 : ZMod p) (y2 : ZMod p) hβ3 hx_ne
  rcases hhom with ⟨hx_hom, hy_hom⟩
  have hx_zmod : ((β * x3 : ℤ) : ZMod p) = (x3' : ZMod p) := by
    push_cast
    rw [hPQ.1, hPhiPQ.1]
    exact hx_hom.symm
  have hy_zmod : (y3 : ZMod p) = (y3' : ZMod p) := by
    rw [hPQ.2, hPhiPQ.2, hPQ.1, hPhiPQ.1]
    exact hy_hom.symm
  have hx_modEq : β * x3 ≡ x3' [ZMOD (p : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff (β * x3) x3' p).mp hx_zmod
  have hy_modEq : y3 ≡ y3' [ZMOD (p : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff y3 y3' p).mp hy_zmod
  have hxeq : crandallReduce k c (β * x3) = crandallReduce k c x3' := by
    rw [crandallReduce_eq_emod, crandallReduce_eq_emod, hp_eq]
    exact hx_modEq
  have hyeq : crandallReduce k c y3 = crandallReduce k c y3' := by
    rw [crandallReduce_eq_emod, crandallReduce_eq_emod, hp_eq]
    exact hy_modEq
  rcases crandallReduce_bounds k c (β * x3) hcm_pos with ⟨hb1, hb2⟩
  rcases crandallReduce_bounds k c y3 hcm_pos with ⟨hb3, hb4⟩
  rw [hp_eq] at hb2 hb4
  refine ⟨?_, hb1, hb2, hb3, hb4⟩
  dsimp only [phiCrandall]
  exact Prod.ext hxeq hyeq

end PhiCrandallReduction

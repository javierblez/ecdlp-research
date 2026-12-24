import Mathlib

/-!
# T-7829: Frobenius Endomorphism `φ_p` on Mathlib `WeierstrassCurve.Affine.Point`
and Exact Eigenspace Isomorphisms `ker(φ_p - 1) ≃+ E(F_p)`, `ker(φ_p + 1) ≃+ E^d(F_p)`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) for a nonsingular short
Weierstrass curve `W : y² = x³ + a x + b` over `ZMod p` (odd prime `p`) base-changed
to any field `K` of characteristic `p` via `ι := ZMod.castHom (dvd_refl p) K`:

1. **Field-homomorphism functoriality & Frobenius endomorphism**:
   - `pointMapHom f`: explicit injective `AddMonoidHom` `(shortW a b).Point →+ (shortW (f a) (f b)).Point`
     for any field homomorphism `f : F₁ →+* F₂`.
   - `embedHom`: canonical embedding `W.Point →+ (W_K).Point`.
   - `frobEndo`: Frobenius endomorphism `(W_K).Point →+ (W_K).Point` sending `0 ↦ 0` and
     `(x, y) ↦ (x^p, y^p)`, proved injective and commuting with `zsmul`.
2. **Exact `+1` eigenspace isomorphism (`ker(φ_p - 1) ≃+ E(F_p)`)**:
   - `eq_pow_prime_iff_mem_prime_subfield`: `x ^ p = x ↔ ∃ c : ZMod p, ι c = x`.
   - `frobPosEquiv`: explicit `AddEquiv` between `frobPosSubgroup` (`{P | frobEndo P = P}`)
     and `W.Point`.
3. **Exact `-1` eigenspace isomorphism (`ker(φ_p + 1) ≃+ E^d(F_p)`)**:
   - `nonsquare_pow_half_eq_neg_one`: Euler's criterion `d ^ ((p - 1) / 2) = -1` for
     non-square `d : ZMod p`.
   - `delta_pow_prime_eq_neg`: `δ ^ p = -δ` in `K` whenever `δ ^ 2 = ι d`.
   - `frobNegEquiv`: explicit `AddEquiv` between `frobNegSubgroup` (`{P | frobEndo P = -P}`)
     and `(shortW (d² a) (d³ b)).Point`.
4. **Intersection and `F_{p²}` eigenspace decomposition**:
   - `frob_pos_and_neg_iff`: `frobEndo P = P ∧ frobEndo P = -P ↔ ∃ P₀, embedHom P₀ = P ∧ 2 • P₀ = 0`.
   - Assuming `∀ x : K, x ^ (p ^ 2) = x`: `frobEndo (frobEndo Q) = Q`,
     `Q + frobEndo Q ∈ frobPosSubgroup`, `Q - frobEndo Q ∈ frobNegSubgroup`, and
     `(2 : ℕ) • Q = (Q + frobEndo Q) + (Q - frobEndo Q)`.
-/

open WeierstrassCurve
open WeierstrassCurve.Affine (Point)
open Polynomial

namespace FrobeniusEigenspaces

section ShortWeierstrassFunctoriality

variable {F₁ F₂ : Type*} [Field F₁] [DecidableEq F₁] [Field F₂] [DecidableEq F₂]

/-- Short Weierstrass affine curve `y² = x³ + a x + b`. -/
def shortW {F : Type*} [Field F] (a b : F) : WeierstrassCurve.Affine F where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

lemma shortW_equation {F : Type*} [Field F] (a b x y : F) :
    (shortW a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [Affine.equation_iff]
  simp only [shortW]
  constructor <;> intro h <;> linear_combination h

lemma shortW_negY {F : Type*} [Field F] (a b x y : F) : (shortW a b).negY x y = -y := by
  simp [Affine.negY, shortW]

lemma point_some_ext {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} {x1 y1 x2 y2 : F}
    {h1 : W.Nonsingular x1 y1} {h2 : W.Nonsingular x2 y2}
    (hx : x1 = x2) (hy : y1 = y2) :
    (Point.some x1 y1 h1 : W.Point) = Point.some x2 y2 h2 :=
  (Point.some.injEq _ _ _ _ _ _).mpr ⟨hx, hy⟩

lemma shortW_nonsingular_iff {F : Type*} [Field F] (a b x y : F) :
    (shortW a b).Nonsingular x y ↔
      y ^ 2 = x ^ 3 + a * x + b ∧ (3 * x ^ 2 + a ≠ 0 ∨ 2 * y ≠ 0) := by
  rw [Affine.nonsingular_iff, shortW_equation]
  simp only [shortW, zero_mul, mul_zero, add_zero, sub_zero]
  constructor
  · rintro ⟨heq, hX | hY⟩
    · exact ⟨heq, Or.inl hX.symm⟩
    · exact ⟨heq, Or.inr (fun hc => hY (by linear_combination hc))⟩
  · rintro ⟨heq, hX | hY⟩
    · exact ⟨heq, Or.inl hX.symm⟩
    · exact ⟨heq, Or.inr (fun hc => hY (by linear_combination hc))⟩

omit [DecidableEq F₁] [DecidableEq F₂] in
lemma shortW_nonsingular_map (f : F₁ →+* F₂) {a b x y : F₁}
    (h : (shortW a b).Nonsingular x y) :
    (shortW (f a) (f b)).Nonsingular (f x) (f y) := by
  rw [shortW_nonsingular_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · have hf := congrArg f h.1
    simpa only [map_pow, map_add, map_mul] using hf
  · rcases h.2 with hX | hY
    · left
      intro hc
      apply hX
      apply f.injective
      simpa only [map_add, map_mul, map_pow, map_ofNat, map_zero] using hc
    · right
      intro hc
      apply hY
      apply f.injective
      simpa only [map_mul, map_ofNat, map_zero] using hc

/-- Coordinate-wise map on `WeierstrassCurve.Affine.Point` induced by a field homomorphism `f`. -/
def pointMap (f : F₁ →+* F₂) {a b : F₁} :
    (shortW a b).Point → (shortW (f a) (f b)).Point
  | Point.zero => Point.zero
  | Point.some x y h => Point.some (f x) (f y) (shortW_nonsingular_map f h)

omit [DecidableEq F₁] [DecidableEq F₂] in
lemma pointMap_injective (f : F₁ →+* F₂) {a b : F₁} :
    Function.Injective (pointMap f (a := a) (b := b)) := by
  intro P Q hPQ
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some _ _ _ => simp [pointMap] at hPQ
  | some x1 y1 h1 =>
    cases Q with
    | zero => simp [pointMap] at hPQ
    | some x2 y2 h2 =>
      simp only [pointMap, Point.some.injEq] at hPQ
      exact point_some_ext (f.injective hPQ.1) (f.injective hPQ.2)

lemma pointMap_add (f : F₁ →+* F₂) {a b : F₁} (P Q : (shortW a b).Point) :
    pointMap f (P + Q) = pointMap f P + pointMap f Q := by
  cases P with
  | zero => simp [pointMap, ← Point.zero_def]
  | some x1 y1 h1 =>
    cases Q with
    | zero => simp [pointMap, ← Point.zero_def]
    | some x2 y2 h2 =>
      by_cases hx : x1 = x2
      · subst hx
        by_cases hy : y1 = (shortW a b).negY x1 y2
        · have hy' : f y1 = (shortW (f a) (f b)).negY (f x1) (f y2) := by
            rw [shortW_negY] at hy ⊢; rw [hy, map_neg]
          rw [Point.add_of_Y_eq rfl hy]
          simp only [pointMap]
          rw [Point.add_of_Y_eq rfl hy', ← Point.zero_def]
        · have hy' : f y1 ≠ (shortW (f a) (f b)).negY (f x1) (f y2) := by
            rw [shortW_negY] at hy ⊢
            intro hc
            apply hy
            apply f.injective
            rwa [map_neg]
          rw [Point.add_of_Y_ne hy]
          simp only [pointMap]
          rw [Point.add_of_Y_ne hy']
          have hsl : (shortW (f a) (f b)).slope (f x1) (f x1) (f y1) (f y2) =
              f ((shortW a b).slope x1 x1 y1 y2) := by
            rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy, shortW_negY, shortW_negY]
            simp only [shortW, map_div₀, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat,
              map_zero]
          apply point_some_ext
          · rw [Affine.addX, Affine.addX, hsl]
            simp only [shortW, map_sub, map_add, map_mul, map_pow, map_zero]
          · rw [Affine.addY, Affine.addY, Affine.negAddY, Affine.negAddY, Affine.addX, Affine.addX,
                shortW_negY, shortW_negY, hsl]
            simp only [shortW, map_neg, map_sub, map_add, map_mul, map_pow, map_zero]
      · have hx' : f x1 ≠ f x2 := fun hc => hx (f.injective hc)
        rw [Point.add_of_X_ne hx]
        simp only [pointMap]
        rw [Point.add_of_X_ne hx']
        have hsl : (shortW (f a) (f b)).slope (f x1) (f x2) (f y1) (f y2) =
            f ((shortW a b).slope x1 x2 y1 y2) := by
          rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
          simp only [map_div₀, map_sub]
        apply point_some_ext
        · rw [Affine.addX, Affine.addX, hsl]
          simp only [shortW, map_sub, map_add, map_mul, map_pow, map_zero]
        · rw [Affine.addY, Affine.addY, Affine.negAddY, Affine.negAddY, Affine.addX, Affine.addX,
              shortW_negY, shortW_negY, hsl]
          simp only [shortW, map_neg, map_sub, map_add, map_mul, map_pow, map_zero]

/-- Injective `AddMonoidHom` on `WeierstrassCurve.Affine.Point` induced by a field hom `f`. -/
def pointMapHom (f : F₁ →+* F₂) {a b : F₁} :
    (shortW a b).Point →+ (shortW (f a) (f b)).Point where
  toFun := pointMap f
  map_zero' := rfl
  map_add' := pointMap_add f

/-- Transport `AddEquiv` between `shortW a1 b1` and `shortW a2 b2` given `a1 = a2`, `b1 = b2`. -/
def shortWCastEquiv {F : Type*} [Field F] [DecidableEq F] {a1 b1 a2 b2 : F}
    (ha : a1 = a2) (hb : b1 = b2) :
    (shortW a1 b1).Point ≃+ (shortW a2 b2).Point := by
  subst ha; subst hb; exact AddEquiv.refl _

/-- Scaling `AddMonoidHom` `(x, y) ↦ (u² x, u³ y)` on `shortW a b` for `u : Fˣ`. -/
def scaleMap {F : Type*} [Field F] [DecidableEq F] {a b : F} (u : Fˣ) :
    (shortW a b).Point → (shortW ((u : F) ^ 4 * a) ((u : F) ^ 6 * b)).Point
  | Point.zero => Point.zero
  | Point.some x y h => Point.some ((u : F) ^ 2 * x) ((u : F) ^ 3 * y) (by
      rw [Affine.nonsingular_iff] at h ⊢
      refine ⟨?_, ?_⟩
      · rw [shortW_equation] at h ⊢; linear_combination (u : F) ^ 6 * h.1
      · rcases h.2 with hX | hY
        · left; intro hc; apply hX
          simp only [shortW] at hc ⊢
          have hrel : (u : F) ^ 4 * (-(3 * x ^ 2) - a) = 0 := by linear_combination hc
          have h0 := (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 4 u.ne_zero)
          linear_combination h0
        · right; intro hc; apply hY
          simp only [shortW] at hc ⊢
          have hrel : (u : F) ^ 3 * (2 * y) = 0 := by linear_combination hc
          have h0 := (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 3 u.ne_zero)
          linear_combination h0)

lemma scaleMap_add {F : Type*} [Field F] [DecidableEq F] {a b : F} (u : Fˣ)
    (P Q : (shortW a b).Point) :
    scaleMap u (P + Q) = scaleMap u P + scaleMap u Q := by
  have hu : (u : F) ≠ 0 := u.ne_zero
  have hu2 : (u : F) ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : (u : F) ^ 3 ≠ 0 := pow_ne_zero 3 hu
  cases P with
  | zero => simp [scaleMap, ← Point.zero_def]
  | some x1 y1 h1 =>
    cases Q with
    | zero => simp [scaleMap, ← Point.zero_def]
    | some x2 y2 h2 =>
      by_cases hx : x1 = x2
      · subst hx
        by_cases hy : y1 = (shortW a b).negY x1 y2
        · have hy' : (u : F) ^ 3 * y1 =
              (shortW ((u : F) ^ 4 * a) ((u : F) ^ 6 * b)).negY ((u : F) ^ 2 * x1) ((u : F) ^ 3 * y2) := by
            rw [shortW_negY] at hy ⊢; rw [hy]; ring
          rw [Point.add_of_Y_eq rfl hy]
          simp only [scaleMap]
          rw [Point.add_of_Y_eq rfl hy', ← Point.zero_def]
        · have hy' : (u : F) ^ 3 * y1 ≠
              (shortW ((u : F) ^ 4 * a) ((u : F) ^ 6 * b)).negY ((u : F) ^ 2 * x1) ((u : F) ^ 3 * y2) := by
            rw [shortW_negY] at hy ⊢
            intro hc; apply hy
            have h0 := (mul_eq_zero.mp (show (u : F) ^ 3 * (y1 + y2) = 0 by linear_combination hc)).resolve_left hu3
            linear_combination h0
          rw [Point.add_of_Y_ne hy]
          simp only [scaleMap]
          rw [Point.add_of_Y_ne hy']
          have hsl : (shortW ((u : F) ^ 4 * a) ((u : F) ^ 6 * b)).slope
              ((u : F) ^ 2 * x1) ((u : F) ^ 2 * x1) ((u : F) ^ 3 * y1) ((u : F) ^ 3 * y2) =
              (u : F) * (shortW a b).slope x1 x1 y1 y2 := by
            rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy, shortW_negY, shortW_negY]
            simp only [shortW]
            have hden : y1 - -y2 ≠ 0 := by rw [shortW_negY] at hy; intro hc; exact hy (by linear_combination hc)
            have hden' : (u : F) ^ 3 * y1 - -((u : F) ^ 3 * y2) ≠ 0 := by
              rw [show (u : F) ^ 3 * y1 - -((u : F) ^ 3 * y2) = (u : F) ^ 3 * (y1 - -y2) by ring]
              exact mul_ne_zero hu3 hden
            field_simp [hu, hden, hden']
            ring
          apply point_some_ext
          · rw [Affine.addX, Affine.addX, hsl]; simp only [shortW]; ring
          · rw [Affine.addY, Affine.addY, Affine.negAddY, Affine.negAddY, Affine.addX, Affine.addX,
                shortW_negY, shortW_negY, hsl]
            simp only [shortW]; ring
      · have hx' : (u : F) ^ 2 * x1 ≠ (u : F) ^ 2 * x2 := fun hc => hx (mul_left_cancel₀ hu2 hc)
        rw [Point.add_of_X_ne hx]
        simp only [scaleMap]
        rw [Point.add_of_X_ne hx']
        have hsl : (shortW ((u : F) ^ 4 * a) ((u : F) ^ 6 * b)).slope
            ((u : F) ^ 2 * x1) ((u : F) ^ 2 * x2) ((u : F) ^ 3 * y1) ((u : F) ^ 3 * y2) =
            (u : F) * (shortW a b).slope x1 x2 y1 y2 := by
          rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
          have hden : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
          have hden' : (u : F) ^ 2 * x1 - (u : F) ^ 2 * x2 ≠ 0 := sub_ne_zero.mpr hx'
          field_simp [hu, hden, hden']
        apply point_some_ext
        · rw [Affine.addX, Affine.addX, hsl]; simp only [shortW]; ring
        · rw [Affine.addY, Affine.addY, Affine.negAddY, Affine.negAddY, Affine.addX, Affine.addX,
              shortW_negY, shortW_negY, hsl]
          simp only [shortW]; ring

def scaleHom {F : Type*} [Field F] [DecidableEq F] {a b : F} (u : Fˣ) :
    (shortW a b).Point →+ (shortW ((u : F) ^ 4 * a) ((u : F) ^ 6 * b)).Point where
  toFun := scaleMap u
  map_zero' := rfl
  map_add' := scaleMap_add u

end ShortWeierstrassFunctoriality

section FiniteFieldAlgebra

/-- Canonical prime-subfield inclusion `ZMod p →+* K` for any field `K` of characteristic `p`. -/
def primeIncl (p : ℕ) [Fact (Nat.Prime p)] (K : Type*) [Field K] [CharP K p] : ZMod p →+* K :=
  ZMod.castHom (dvd_refl p) K

lemma primeIncl_pow_p (p : ℕ) [Fact (Nat.Prime p)] {K : Type*} [Field K] [CharP K p] (c : ZMod p) :
    (primeIncl p K c) ^ p = primeIncl p K c := by
  rw [← map_pow, ZMod.pow_card]

/-- Exact prime-subfield characterization: in any field `K` of characteristic `p`,
`x ^ p = x` if and only if `x` lies in the image of `ZMod p →+* K`. -/
theorem pow_prime_eq_self_iff (p : ℕ) [Fact (Nat.Prime p)] {K : Type*} [Field K] [DecidableEq K]
    [CharP K p] (x : K) :
    x ^ p = x ↔ ∃ c : ZMod p, primeIncl p K c = x := by
  constructor
  · intro hxp
    let P : K[X] := X ^ p - X
    have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    have hdeg_lt : (X : K[X]).degree < (X ^ p : K[X]).degree := by
      rw [degree_X, degree_X_pow]
      exact_mod_cast (show 1 < p by omega)
    have hnatDeg : P.natDegree = p := by
      dsimp only [P]
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by rwa [degree_neg]), natDegree_X_pow]
    have hPne : P ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hnatDeg
      omega
    let S : Finset K := Finset.univ.image (primeIncl p K)
    have hScard : S.card = p := by
      rw [Finset.card_image_of_injective _ (primeIncl p K).injective, Finset.card_univ, ZMod.card]
    have hsub : S ⊆ P.roots.toFinset := by
      intro y hy
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot]
      simp only [P, eval_sub, eval_pow, eval_X, primeIncl_pow_p, sub_self]
    have hcard_le : P.roots.toFinset.card ≤ S.card := by
      calc
        P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' _
        _ = p := hnatDeg
        _ = S.card := hScard.symm
    have heq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hsub hcard_le
    have hx_mem : x ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot]
      simp only [P, eval_sub, eval_pow, eval_X, hxp, sub_self]
    rw [← heq] at hx_mem
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hx_mem
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩
    exact primeIncl_pow_p p c

/-- Euler's criterion for non-squares in `ZMod p` (odd prime `p`):
if `¬ IsSquare d` in `ZMod p`, then `d ^ ((p - 1) / 2) = -1`. -/
theorem nonsquare_pow_half_eq_neg_one {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    {d : ZMod p} (hnsq : ¬ IsSquare d) :
    d ^ ((p - 1) / 2) = -1 := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_odd : p % 2 = 1 := Nat.Prime.eq_two_or_odd hp_prime |>.resolve_left hp2
  have h2k : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hk_pos : 0 < (p - 1) / 2 := by
    have := hp_prime.two_le; omega
  have hd0 : d ≠ 0 := fun h0 => hnsq (by rw [h0]; exact ⟨0, by simp⟩)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro hc
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hc)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have := hp_prime.two_le; omega
  have hsq1 : (d ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, h2k]
    exact ZMod.pow_card_sub_one_eq_one hd0
  rcases sq_eq_one_iff.mp hsq1 with hpos | hneg
  · exfalso
    -- Show every root of X^k - 1 in ZMod p is a nonzero square, contradicting hnsq
    set k := (p - 1) / 2
    let Q : (ZMod p)[X] := X ^ k - 1
    have hdeg_lt : (1 : (ZMod p)[X]).degree < (X ^ k : (ZMod p)[X]).degree := by
      rw [degree_one, degree_X_pow]
      exact_mod_cast hk_pos
    have hnatDeg : Q.natDegree = k := by
      dsimp only [Q]
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by rwa [degree_neg]), natDegree_X_pow]
    have hQne : Q ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hnatDeg; omega
    let U : Finset (ZMod p) := Finset.univ.filter (fun u : ZMod p => u ≠ 0)
    let Sq : Finset (ZMod p) := U.image (fun u => u ^ 2)
    -- Every nonzero element has exactly 2 preimages {u, -u} under squaring
    have hUcard : U.card = p - 1 := by
      have h : U = Finset.univ.erase (0 : ZMod p) := by
        ext u; simp [U]
      rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have hfib : ∀ y ∈ Sq, (U.filter (fun u => u ^ 2 = y)).card = 2 := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
      have hset : U.filter (fun v => v ^ 2 = u ^ 2) = {u, -u} := by
        ext v
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hsq⟩
          exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
        · rintro (rfl | rfl)
          · exact ⟨hu0, rfl⟩
          · exact ⟨neg_ne_zero.mpr hu0, by ring⟩
      rw [hset]
      apply Finset.card_pair
      intro hc
      exact hu0 ((mul_eq_zero.mp (show 2 * u = 0 by linear_combination hc)).resolve_left h2ne)
    have h2Sq : 2 * Sq.card = p - 1 := by
      have hsum : U.card = ∑ y ∈ Sq, (U.filter (fun u => u ^ 2 = y)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext u
          simp only [Finset.mem_biUnion, Finset.mem_filter, Sq, Finset.mem_image]
          constructor
          · intro hu; exact ⟨u ^ 2, ⟨u, hu, rfl⟩, hu, rfl⟩
          · rintro ⟨_, _, hu, _⟩; exact hu
        · intro y1 _ y2 _ hne
          exact Finset.disjoint_left.mpr fun u h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
      omega
    have hSq_card : Sq.card = k := by omega
    have hsub : Sq ⊆ Q.roots.toFinset := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
      rw [Multiset.mem_toFinset, mem_roots hQne, IsRoot]
      simp only [Q, eval_sub, eval_pow, eval_X, eval_one]
      rw [← pow_mul, h2k, ZMod.pow_card_sub_one_eq_one hu0, sub_self]
    have hcard_le : Q.roots.toFinset.card ≤ Sq.card := by
      calc
        Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le _
        _ ≤ Q.natDegree := card_roots' _
        _ = k := hnatDeg
        _ = Sq.card := hSq_card.symm
    have heq : Sq = Q.roots.toFinset := Finset.eq_of_subset_of_card_le hsub hcard_le
    have hd_mem : d ∈ Q.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hQne, IsRoot]
      simp only [Q, eval_sub, eval_pow, eval_X, eval_one, hpos, sub_self]
    rw [← heq] at hd_mem
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hd_mem
    exact hnsq ⟨u, by linear_combination -hu⟩
  · exact hneg

/-- For a non-square `d : ZMod p` (`p ≠ 2`) and `δ : K` with `δ² = primeIncl p K d`,
we have `δ ^ p = -δ` in `K`. -/
theorem delta_pow_prime_eq_neg {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [CharP K p] {d : ZMod p} (hnsq : ¬ IsSquare d)
    {delta : K} (hdelta : delta ^ 2 = primeIncl p K d) :
    delta ^ p = -delta := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_odd : p % 2 = 1 := Nat.Prime.eq_two_or_odd hp_prime |>.resolve_left hp2
  have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by omega
  calc
    delta ^ p = delta ^ (2 * ((p - 1) / 2) + 1) := by rw [← hp_eq]
    _ = (delta ^ 2) ^ ((p - 1) / 2) * delta := by rw [pow_succ, pow_mul]
    _ = (primeIncl p K d) ^ ((p - 1) / 2) * delta := by rw [hdelta]
    _ = primeIncl p K (d ^ ((p - 1) / 2)) * delta := by rw [map_pow]
    _ = primeIncl p K (-1) * delta := by rw [nonsquare_pow_half_eq_neg_one hp2 hnsq]
    _ = -delta := by rw [map_neg, map_one, neg_one_mul]

end FiniteFieldAlgebra

section FrobeniusAndEigenspaces

variable {p : ℕ} [Fact (Nat.Prime p)] {K : Type*} [Field K] [DecidableEq K] [CharP K p]

/-- Base-changed curve `W_K` over `K` from `shortW a b` over `ZMod p`. -/
abbrev baseCurve (p : ℕ) [Fact (Nat.Prime p)] (K : Type*) [Field K] [CharP K p] (a b : ZMod p) :
    WeierstrassCurve.Affine K :=
  shortW (primeIncl p K a) (primeIncl p K b)

/-- Canonical embedding `E(F_p) →+ E(K)` induced by `primeIncl p K`. -/
def embedHom (a b : ZMod p) :
    (shortW a b).Point →+ (baseCurve p K a b).Point :=
  pointMapHom (primeIncl p K)

lemma embedHom_injective (a b : ZMod p) :
    Function.Injective (embedHom (p := p) (K := K) a b) :=
  pointMap_injective (primeIncl p K)

/-- Part (1): `p`-power Frobenius endomorphism `φ_p : E(K) →+ E(K)` sending
`0 ↦ 0` and `(x, y) ↦ (x^p, y^p)` directly on Mathlib `WeierstrassCurve.Affine.Point`. -/
def frobEndo (a b : ZMod p) :
    (baseCurve p K a b).Point →+ (baseCurve p K a b).Point :=
  (shortWCastEquiv (primeIncl_pow_p p a) (primeIncl_pow_p p b)).toAddMonoidHom.comp
    (pointMapHom (frobenius K p))

lemma frobEndo_zero (a b : ZMod p) : frobEndo (p := p) (K := K) a b 0 = 0 :=
  map_zero _

lemma frobEndo_some (a b : ZMod p) (x y : K) (h : (baseCurve p K a b).Nonsingular x y) :
    ∃ h' : (baseCurve p K a b).Nonsingular (x ^ p) (y ^ p),
      frobEndo (p := p) (K := K) a b (Point.some x y h) = Point.some (x ^ p) (y ^ p) h' := by
  have hcast : ∀ {a' b' : K} (ha : a' = primeIncl p K a) (hb : b' = primeIncl p K b)
      (x' y' : K) (hns : (shortW a' b').Nonsingular x' y'),
      ∃ hns' : (baseCurve p K a b).Nonsingular x' y',
        shortWCastEquiv ha hb (Point.some x' y' hns) = Point.some x' y' hns' := by
    intro _ _ ha hb x' y' hns
    subst ha; subst hb
    exact ⟨hns, rfl⟩
  exact hcast (primeIncl_pow_p p a) (primeIncl_pow_p p b) (x ^ p) (y ^ p) _

/-- `frobEndo` is injective on `E(K)`. -/
theorem frobEndo_injective (a b : ZMod p) :
    Function.Injective (frobEndo (p := p) (K := K) a b) :=
  (shortWCastEquiv _ _).injective.comp (pointMap_injective (frobenius K p))

/-- `frobEndo` commutes with integer scalar multiplication `[m]` for all `m : ℤ`. -/
theorem frobEndo_zsmul (a b : ZMod p) (m : ℤ) (P : (baseCurve p K a b).Point) :
    frobEndo (p := p) (K := K) a b (m • P) = m • frobEndo (p := p) (K := K) a b P :=
  map_zsmul (frobEndo (p := p) (K := K) a b) m P

/-- `+1` Frobenius eigenspace subgroup `ker(φ_p - 1) = {P ∈ E(K) | φ_p(P) = P}`. -/
def frobPosSubgroup (a b : ZMod p) : AddSubgroup (baseCurve p K a b).Point where
  carrier := {P | frobEndo (p := p) (K := K) a b P = P}
  zero_mem' := map_zero _
  add_mem' {P Q} hP hQ := by
    change frobEndo (p := p) (K := K) a b (P + Q) = P + Q
    rw [map_add, hP, hQ]
  neg_mem' {P} hP := by
    change frobEndo (p := p) (K := K) a b (-P) = -P
    rw [map_neg, hP]

/-- `-1` Frobenius eigenspace subgroup `ker(φ_p + 1) = {P ∈ E(K) | φ_p(P) = -P}`. -/
def frobNegSubgroup (a b : ZMod p) : AddSubgroup (baseCurve p K a b).Point where
  carrier := {P | frobEndo (p := p) (K := K) a b P = -P}
  zero_mem' := by change frobEndo (p := p) (K := K) a b 0 = -0; simp
  add_mem' {P Q} hP hQ := by
    change frobEndo (p := p) (K := K) a b (P + Q) = -(P + Q)
    rw [map_add, hP, hQ, neg_add]
  neg_mem' {P} hP := by
    change frobEndo (p := p) (K := K) a b (-P) = - -P
    rw [map_neg, hP]

lemma frobEndo_embedHom (a b : ZMod p) (P : (shortW a b).Point) :
    frobEndo (p := p) (K := K) a b (embedHom (p := p) (K := K) a b P) =
      embedHom (p := p) (K := K) a b P := by
  cases P with
  | zero => exact map_zero _
  | some x y h =>
    change frobEndo (p := p) (K := K) a b (Point.some (primeIncl p K x) (primeIncl p K y) _) =
      Point.some (primeIncl p K x) (primeIncl p K y) _
    obtain ⟨h', heq⟩ := frobEndo_some (p := p) (K := K) a b (primeIncl p K x) (primeIncl p K y) _
    rw [heq]
    exact point_some_ext (primeIncl_pow_p p x) (primeIncl_pow_p p y)

/-- Pointwise characterization of the `+1` eigenspace: `φ_p(P) = P ↔ P ∈ range(embedHom)`. -/
theorem frobEndo_eq_self_iff (a b : ZMod p) (P : (baseCurve p K a b).Point) :
    frobEndo (p := p) (K := K) a b P = P ↔
      ∃ P₀ : (shortW a b).Point, embedHom (p := p) (K := K) a b P₀ = P := by
  constructor
  · intro hfix
    cases P with
    | zero => exact ⟨Point.zero, rfl⟩
    | some x y h =>
      obtain ⟨h', heq⟩ := frobEndo_some (p := p) (K := K) a b x y h
      rw [heq, Point.some.injEq] at hfix
      obtain ⟨x₀, hx₀⟩ := (pow_prime_eq_self_iff p x).mp hfix.1
      obtain ⟨y₀, hy₀⟩ := (pow_prime_eq_self_iff p y).mp hfix.2
      have hns₀ : (shortW a b).Nonsingular x₀ y₀ := by
        rw [shortW_nonsingular_iff] at h ⊢
        refine ⟨?_, ?_⟩
        · apply (primeIncl p K).injective
          simpa only [map_pow, map_add, map_mul, hx₀, hy₀] using h.1
        · rcases h.2 with hX | hY
          · left; intro hc; apply hX
            rw [← hx₀]
            have hf := congrArg (primeIncl p K) hc
            simpa only [map_add, map_mul, map_pow, map_ofNat, map_zero] using hf
          · right; intro hc; apply hY
            rw [← hy₀]
            have hf := congrArg (primeIncl p K) hc
            simpa only [map_mul, map_ofNat, map_zero] using hf
      exact ⟨Point.some x₀ y₀ hns₀, point_some_ext hx₀ hy₀⟩
  · rintro ⟨P₀, rfl⟩
    exact frobEndo_embedHom a b P₀

/-- Part (2): Explicit `AddEquiv` group isomorphism `ker(φ_p - 1) ≃+ E(F_p)`. -/
noncomputable def frobPosEquiv (a b : ZMod p) :
    frobPosSubgroup (p := p) (K := K) a b ≃+ (shortW a b).Point :=
  (AddEquiv.ofBijective
    ({ toFun := fun P₀ => ⟨embedHom (p := p) (K := K) a b P₀, frobEndo_embedHom a b P₀⟩
       map_zero' := Subtype.ext rfl
       map_add' := fun P Q => Subtype.ext (map_add _ P Q) } :
      (shortW a b).Point →+ frobPosSubgroup (p := p) (K := K) a b)
    ⟨fun _ _ h => embedHom_injective a b (congrArg Subtype.val h),
     fun ⟨P, hP⟩ => by
       obtain ⟨P₀, hP₀⟩ := (frobEndo_eq_self_iff a b P).mp hP
       exact ⟨P₀, Subtype.ext hP₀⟩⟩).symm

/-- Short Weierstrass quadratic twist `W_d : y² = x³ + d² a x + d³ b` over `ZMod p`. -/
abbrev twistCurve (d a b : ZMod p) : WeierstrassCurve.Affine (ZMod p) :=
  shortW (d ^ 2 * a) (d ^ 3 * b)

/-- Explicit injective `AddMonoidHom` `E^d(F_p) →+ E(K)` sending `(x, y) ↦ (x / d, y / (d δ))`
into the `-1` Frobenius eigenspace `ker(φ_p + 1)`. -/
def twistEmbedHom (hp2 : p ≠ 2) (a b : ZMod p) {d : ZMod p} (hnsq : ¬ IsSquare d)
    {delta : K} (hdelta : delta ^ 2 = primeIncl p K d) :
    (twistCurve d a b).Point →+ (baseCurve p K a b).Point := by
  have hd0 : d ≠ 0 := fun h0 => hnsq (by rw [h0]; exact ⟨0, by simp⟩)
  have hdel0 : delta ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hdelta
    exact hd0 ((primeIncl p K).injective (by rw [map_zero]; exact hdelta.symm))
  let uinv : Kˣ := (Units.mk0 delta hdel0)⁻¹
  have ha_eq : (uinv : K) ^ 4 * primeIncl p K (d ^ 2 * a) = primeIncl p K a := by
    have h4 : (delta ^ 2) ^ 2 = primeIncl p K (d ^ 2) := by rw [hdelta, map_pow]
    change (delta⁻¹) ^ 4 * primeIncl p K (d ^ 2 * a) = primeIncl p K a
    rw [map_mul, ← h4]
    field_simp [hdel0]
  have hb_eq : (uinv : K) ^ 6 * primeIncl p K (d ^ 3 * b) = primeIncl p K b := by
    have h6 : (delta ^ 2) ^ 3 = primeIncl p K (d ^ 3) := by rw [hdelta, map_pow]
    change (delta⁻¹) ^ 6 * primeIncl p K (d ^ 3 * b) = primeIncl p K b
    rw [map_mul, ← h6]
    field_simp [hdel0]
  exact (shortWCastEquiv ha_eq hb_eq).toAddMonoidHom.comp
    ((scaleHom uinv).comp (pointMapHom (primeIncl p K)))

lemma twistEmbedHom_some (hp2 : p ≠ 2) (a b : ZMod p) {d : ZMod p} (hnsq : ¬ IsSquare d)
    {delta : K} (hdelta : delta ^ 2 = primeIncl p K d)
    (x y : ZMod p) (h : (twistCurve d a b).Nonsingular x y) :
    ∃ h' : (baseCurve p K a b).Nonsingular ((delta⁻¹) ^ 2 * primeIncl p K x)
        ((delta⁻¹) ^ 3 * primeIncl p K y),
      twistEmbedHom (p := p) (K := K) hp2 a b hnsq hdelta (Point.some x y h) =
        Point.some ((delta⁻¹) ^ 2 * primeIncl p K x) ((delta⁻¹) ^ 3 * primeIncl p K y) h' := by
  have hcast : ∀ {a' b' : K} (ha : a' = primeIncl p K a) (hb : b' = primeIncl p K b)
      (x' y' : K) (hns : (shortW a' b').Nonsingular x' y'),
      ∃ hns' : (baseCurve p K a b).Nonsingular x' y',
        shortWCastEquiv ha hb (Point.some x' y' hns) = Point.some x' y' hns' := by
    intro _ _ ha hb x' y' hns
    subst ha; subst hb
    exact ⟨hns, rfl⟩
  exact hcast _ _ _ _ _

lemma twistEmbedHom_injective (hp2 : p ≠ 2) (a b : ZMod p) {d : ZMod p} (hnsq : ¬ IsSquare d)
    {delta : K} (hdelta : delta ^ 2 = primeIncl p K d) :
    Function.Injective (twistEmbedHom (p := p) (K := K) hp2 a b hnsq hdelta) := by
  have hd0 : d ≠ 0 := fun h0 => hnsq (by rw [h0]; exact ⟨0, by simp⟩)
  have hdel0 : delta ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hdelta
    exact hd0 ((primeIncl p K).injective (by rw [map_zero]; exact hdelta.symm))
  intro P Q hPQ
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x2 y2 h2 =>
      obtain ⟨h', hQ⟩ := twistEmbedHom_some hp2 a b hnsq hdelta x2 y2 h2
      rw [← Point.zero_def, map_zero, hQ, Point.zero_def] at hPQ
      cases hPQ
  | some x1 y1 h1 =>
    cases Q with
    | zero =>
      obtain ⟨h', hP⟩ := twistEmbedHom_some hp2 a b hnsq hdelta x1 y1 h1
      rw [hP, ← Point.zero_def, map_zero, Point.zero_def] at hPQ
      cases hPQ
    | some x2 y2 h2 =>
      obtain ⟨_, hP⟩ := twistEmbedHom_some hp2 a b hnsq hdelta x1 y1 h1
      obtain ⟨_, hQ⟩ := twistEmbedHom_some hp2 a b hnsq hdelta x2 y2 h2
      rw [hP, hQ, Point.some.injEq] at hPQ
      have hx : x1 = x2 := (primeIncl p K).injective
        (mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero hdel0)) hPQ.1)
      have hy : y1 = y2 := (primeIncl p K).injective
        (mul_left_cancel₀ (pow_ne_zero 3 (inv_ne_zero hdel0)) hPQ.2)
      exact point_some_ext hx hy

lemma frobEndo_twistEmbedHom (hp2 : p ≠ 2) (a b : ZMod p) {d : ZMod p} (hnsq : ¬ IsSquare d)
    {delta : K} (hdelta : delta ^ 2 = primeIncl p K d) (P : (twistCurve d a b).Point) :
    frobEndo (p := p) (K := K) a b (twistEmbedHom (p := p) (K := K) hp2 a b hnsq hdelta P) =
      -(twistEmbedHom (p := p) (K := K) hp2 a b hnsq hdelta P) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_odd : p % 2 = 1 := Nat.Prime.eq_two_or_odd hp_prime |>.resolve_left hp2
  have hdp : delta ^ p = -delta := delta_pow_prime_eq_neg hp2 hnsq hdelta
  cases P with
  | zero => rw [← Point.zero_def]; simp
  | some x y h =>
    obtain ⟨h', hT⟩ := twistEmbedHom_some hp2 a b hnsq hdelta x y h
    rw [hT, Point.neg_some]
    obtain ⟨h'', hF⟩ := frobEndo_some (p := p) (K := K) a b _ _ h'
    rw [hF]
    apply point_some_ext
    · rw [mul_pow, primeIncl_pow_p, ← pow_mul, mul_comm 2 p, pow_mul, inv_pow, hdp, inv_neg]
      ring
    · rw [shortW_negY, mul_pow, primeIncl_pow_p, ← pow_mul, mul_comm 3 p, pow_mul, inv_pow, hdp,
          inv_neg]
      ring

/-- Pointwise characterization of the `-1` eigenspace: `φ_p(P) = -P ↔ P ∈ range(twistEmbedHom)`. -/
theorem frobEndo_eq_neg_self_iff (hp2 : p ≠ 2) (a b : ZMod p) {d : ZMod p} (hnsq : ¬ IsSquare d)
    {delta : K} (hdelta : delta ^ 2 = primeIncl p K d) (P : (baseCurve p K a b).Point) :
    frobEndo (p := p) (K := K) a b P = -P ↔
      ∃ P₀ : (twistCurve d a b).Point,
        twistEmbedHom (p := p) (K := K) hp2 a b hnsq hdelta P₀ = P := by
  have hd0 : d ≠ 0 := fun h0 => hnsq (by rw [h0]; exact ⟨0, by simp⟩)
  have hdel0 : delta ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hdelta
    exact hd0 ((primeIncl p K).injective (by rw [map_zero]; exact hdelta.symm))
  have hdp : delta ^ p = -delta := delta_pow_prime_eq_neg hp2 hnsq hdelta
  constructor
  · intro hneg
    cases P with
    | zero => exact ⟨Point.zero, map_zero _⟩
    | some X Y h =>
      obtain ⟨h', hF⟩ := frobEndo_some (p := p) (K := K) a b X Y h
      rw [hF, Point.neg_some, Point.some.injEq, shortW_negY] at hneg
      obtain ⟨x₀, hx₀⟩ := (pow_prime_eq_self_iff p X).mp hneg.1
      have hYdel_p : (Y * delta) ^ p = Y * delta := by
        rw [mul_pow, hneg.2, hdp]; ring
      obtain ⟨y₁, hy₁⟩ := (pow_prime_eq_self_iff p (Y * delta)).mp hYdel_p
      let x : ZMod p := d * x₀
      let y : ZMod p := d * y₁
      have hx_K : primeIncl p K x = delta ^ 2 * X := by
        simp only [x, map_mul, ← hdelta, hx₀]
      have hy_K : primeIncl p K y = delta ^ 3 * Y := by
        simp only [y, map_mul, ← hdelta, hy₁]; ring
      have hns₀ : (twistCurve d a b).Nonsingular x y := by
        rw [shortW_nonsingular_iff] at h ⊢
        refine ⟨?_, ?_⟩
        · apply (primeIncl p K).injective
          simp only [map_pow, map_add, map_mul, hx_K, hy_K, ← hdelta]
          linear_combination delta ^ 6 * h.1
        · rcases h.2 with hX | hY
          · left; intro hc; apply hX
            have hf := congrArg (primeIncl p K) hc
            simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, hx_K, ← hdelta] at hf
            have hfac : delta ^ 4 * (3 * X ^ 2 + primeIncl p K a) = 0 := by linear_combination hf
            exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 4 hdel0)
          · right; intro hc; apply hY
            have hf := congrArg (primeIncl p K) hc
            simp only [map_mul, map_ofNat, map_zero, hy_K] at hf
            have hfac : delta ^ 3 * (2 * Y) = 0 := by linear_combination hf
            exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 3 hdel0)
      refine ⟨Point.some x y hns₀, ?_⟩
      obtain ⟨_, hT⟩ := twistEmbedHom_some hp2 a b hnsq hdelta x y hns₀
      rw [hT]
      apply point_some_ext
      · rw [hx_K]; field_simp [hdel0]
      · rw [hy_K]; field_simp [hdel0]
  · rintro ⟨P₀, rfl⟩
    exact frobEndo_twistEmbedHom hp2 a b hnsq hdelta P₀

/-- Part (3): Explicit `AddEquiv` group isomorphism `ker(φ_p + 1) ≃+ E^d(F_p)`. -/
noncomputable def frobNegEquiv (hp2 : p ≠ 2) (a b : ZMod p) {d : ZMod p} (hnsq : ¬ IsSquare d)
    {delta : K} (hdelta : delta ^ 2 = primeIncl p K d) :
    frobNegSubgroup (p := p) (K := K) a b ≃+ (twistCurve d a b).Point :=
  (AddEquiv.ofBijective
    ({ toFun := fun P₀ =>
         ⟨twistEmbedHom (p := p) (K := K) hp2 a b hnsq hdelta P₀,
          frobEndo_twistEmbedHom hp2 a b hnsq hdelta P₀⟩
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun P Q => Subtype.ext (map_add _ P Q) } :
      (twistCurve d a b).Point →+ frobNegSubgroup (p := p) (K := K) a b)
    ⟨fun _ _ h => twistEmbedHom_injective hp2 a b hnsq hdelta (congrArg Subtype.val h),
     fun ⟨P, hP⟩ => by
       obtain ⟨P₀, hP₀⟩ := (frobEndo_eq_neg_self_iff hp2 a b hnsq hdelta P).mp hP
       exact ⟨P₀, Subtype.ext hP₀⟩⟩).symm

/-- Part (4a): Intersection of the `+1` and `-1` Frobenius eigenspaces equals `E[2](F_p)`. -/
theorem frob_pos_and_neg_iff (a b : ZMod p) (P : (baseCurve p K a b).Point) :
    (frobEndo (p := p) (K := K) a b P = P ∧ frobEndo (p := p) (K := K) a b P = -P) ↔
      ∃ P₀ : (shortW a b).Point, embedHom (p := p) (K := K) a b P₀ = P ∧ (2 : ℕ) • P₀ = 0 := by
  constructor
  · rintro ⟨hpos, hneg⟩
    obtain ⟨P₀, rfl⟩ := (frobEndo_eq_self_iff a b P).mp hpos
    refine ⟨P₀, rfl, ?_⟩
    apply embedHom_injective (p := p) (K := K) a b
    rw [map_nsmul, map_zero, two_nsmul]
    have heq : embedHom (p := p) (K := K) a b P₀ = -(embedHom (p := p) (K := K) a b P₀) :=
      hpos.symm.trans hneg
    calc
      embedHom (p := p) (K := K) a b P₀ + embedHom (p := p) (K := K) a b P₀
          = embedHom (p := p) (K := K) a b P₀ + -(embedHom (p := p) (K := K) a b P₀) := by
              conv_rhs => rw [← heq]
      _ = 0 := add_neg_cancel _
  · rintro ⟨P₀, rfl, h2⟩
    have hpos := frobEndo_embedHom (p := p) (K := K) a b P₀
    refine ⟨hpos, ?_⟩
    rw [hpos]
    have hsum : embedHom (p := p) (K := K) a b P₀ + embedHom (p := p) (K := K) a b P₀ = 0 := by
      rw [← two_nsmul, ← map_nsmul, h2, map_zero]
    exact eq_neg_of_add_eq_zero_left hsum

/-- Part (4b): Over a quadratic extension `K` (`∀ x : K, x^(p^2) = x`), `φ_p² = id` on `E(K)`. -/
theorem frobEndo_sq_eq_id (a b : ZMod p) (hquad : ∀ x : K, x ^ (p ^ 2) = x)
    (Q : (baseCurve p K a b).Point) :
    frobEndo (p := p) (K := K) a b (frobEndo (p := p) (K := K) a b Q) = Q := by
  cases Q with
  | zero => rw [← Point.zero_def]; simp
  | some X Y h =>
    obtain ⟨h1, hF1⟩ := frobEndo_some (p := p) (K := K) a b X Y h
    rw [hF1]
    obtain ⟨h2, hF2⟩ := frobEndo_some (p := p) (K := K) a b (X ^ p) (Y ^ p) h1
    rw [hF2]
    apply point_some_ext
    · rw [← pow_mul, ← sq]; exact hquad X
    · rw [← pow_mul, ← sq]; exact hquad Y

/-- Part (4c): Exact `F_{p²}` eigenspace decomposition `2 • Q = (Q + φ_p Q) + (Q - φ_p Q)`
with `Q + φ_p Q ∈ ker(φ_p - 1)` and `Q - φ_p Q ∈ ker(φ_p + 1)`. -/
theorem two_smul_frob_decomp (a b : ZMod p) (hquad : ∀ x : K, x ^ (p ^ 2) = x)
    (Q : (baseCurve p K a b).Point) :
    (Q + frobEndo (p := p) (K := K) a b Q) ∈ frobPosSubgroup (p := p) (K := K) a b ∧
      (Q - frobEndo (p := p) (K := K) a b Q) ∈ frobNegSubgroup (p := p) (K := K) a b ∧
      (2 : ℕ) • Q =
        (Q + frobEndo (p := p) (K := K) a b Q) + (Q - frobEndo (p := p) (K := K) a b Q) := by
  have hsq := frobEndo_sq_eq_id a b hquad Q
  refine ⟨?_, ?_, ?_⟩
  · change frobEndo (p := p) (K := K) a b (Q + frobEndo (p := p) (K := K) a b Q) =
      Q + frobEndo (p := p) (K := K) a b Q
    rw [map_add, hsq, add_comm]
  · change frobEndo (p := p) (K := K) a b (Q - frobEndo (p := p) (K := K) a b Q) =
      -(Q - frobEndo (p := p) (K := K) a b Q)
    rw [map_sub, hsq, neg_sub]
  · rw [two_nsmul]; abel

end FrobeniusAndEigenspaces

end FrobeniusEigenspaces

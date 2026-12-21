import Mathlib

/-!
# Generic norm-1 torus and Dickson smooth-divisor checklist layer

This standalone Lean 4 + Mathlib file develops the curve-agnostic certificate
layer for the `p + 1` norm-1 torus precondition:

* Dickson polynomials `D_n(x, 1)` with the trace, converse, composition, and
  ring-homomorphism laws;
* the norm-1 subgroup of `F_{p²}ˣ` for an odd prime field `F_p`, with exact
  order `p + 1`, cyclicity, and elements of every order `d ∣ p + 1`;
* the trace map `x ↦ x + x⁻¹`, its fibers (at most two-to-one), and the exact
  image cardinality `d/2 + 1` on a cyclic norm-1 subgroup of order `d`;
* the equivalence between base-field roots of `D_d(x) = 2` and trace values on
  that subgroup, giving exact root count `d/2 + 1`;
* the iterated-power smooth-divisor PKM chain identity and a proof-carrying
  `TorusSmoothDivisorCertificate` bundling the divisor, factor list, exact
  trace/root count, and chain root set.

These are structural certificate interfaces only; they assert no attack or
security conclusion.
-/

namespace ECDLPTorusChecklist

open Polynomial FiniteField

/-! ## 1. Dickson-polynomial core -/

section Dickson

variable {R : Type*} [CommRing R]

/-- Auxiliary pair `(D_n(x), D_{n+1}(x))`. -/
def dicksonPair (x : R) : ℕ → R × R
  | 0 => (2, x)
  | n + 1 =>
      let p := dicksonPair x n
      (p.2, x * p.2 - p.1)

/-- The Dickson polynomial `D_n(x, 1)`. -/
def dickson (n : ℕ) (x : R) : R :=
  (dicksonPair x n).1

@[simp] theorem dickson_zero (x : R) : dickson 0 x = 2 := rfl
@[simp] theorem dickson_one (x : R) : dickson 1 x = x := rfl

theorem dickson_add_two (n : ℕ) (x : R) :
    dickson (n + 2) x = x * dickson (n + 1) x - dickson n x := by
  simp [dickson, dicksonPair]

theorem dickson_shift (n : ℕ) (x : R) :
    dickson n x = x * dickson (n + 1) x - dickson (n + 2) x := by
  rw [dickson_add_two]
  ring

@[simp] theorem dickson_two (x : R) : dickson 2 x = x ^ 2 - 2 := by
  rw [dickson_add_two 0, dickson_one, dickson_zero]
  ring

/-- The addition formula: `D_{a+b} + D_{a-b} = D_a D_b` for `b ≤ a`. -/
theorem dickson_add_sub (a b : ℕ) (x : R) (hb : b ≤ a) :
    dickson (a + b) x + dickson (a - b) x = dickson a x * dickson b x := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rcases b with _ | _ | b
    · simp only [dickson_zero, Nat.add_zero, Nat.sub_zero]
      ring
    · rcases a with _ | a'
      · omega
      · rw [dickson_one]
        rw [show a' + 1 + 1 = a' + 2 by omega,
          show a' + 1 - 1 = a' by omega]
        rw [dickson_add_two]
        ring
    · have hb2 : b + 2 ≤ a := hb
      have ihb : dickson (a + b) x + dickson (a - b) x =
          dickson a x * dickson b x :=
        ih b (by omega) (by omega)
      have ihb1 : dickson (a + (b + 1)) x + dickson (a - (b + 1)) x =
          dickson a x * dickson (b + 1) x :=
        ih (b + 1) (by omega) (by omega)
      have hDa : dickson (a + (b + 2)) x =
          x * dickson (a + (b + 1)) x - dickson (a + b) x := by
        rw [show a + (b + 2) = (a + b) + 2 by omega,
          show a + (b + 1) = (a + b) + 1 by omega]
        exact dickson_add_two (a + b) x
      have hDb : dickson (a - (b + 2)) x =
          x * dickson (a - (b + 1)) x - dickson (a - b) x := by
        rw [show a - (b + 2) = a - b - 2 by omega,
          show a - (b + 1) = a - b - 1 by omega]
        rw [dickson_shift (a - b - 2)]
        rw [show a - b - 2 + 1 = a - b - 1 by omega,
          show a - b - 2 + 2 = a - b by omega]
      rw [hDa, hDb]
      have hsum : x * dickson (a + (b + 1)) x - dickson (a + b) x +
            (x * dickson (a - (b + 1)) x - dickson (a - b) x) =
          x * (dickson (a + (b + 1)) x + dickson (a - (b + 1)) x) -
            (dickson (a + b) x + dickson (a - b) x) := by
        ring
      rw [hsum, ihb, ihb1, dickson_add_two]
      ring

/-- Composition: `D_{mn}(x) = D_m(D_n(x))`. -/
theorem dickson_comp (m n : ℕ) (x : R) :
    dickson (m * n) x = dickson m (dickson n x) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m
    · simp
    · simp
    · have hle : n ≤ (m + 1) * n := by
        calc n = 1 * n := (one_mul n).symm
          _ ≤ (m + 1) * n := Nat.mul_le_mul_right n (by omega)
      have hadd := dickson_add_sub ((m + 1) * n) n x hle
      rw [show (m + 1) * n + n = (m + 2) * n by ring,
        show (m + 1) * n - n = m * n by
          rw [Nat.succ_mul, Nat.add_sub_cancel]] at hadd
      have hsub : dickson ((m + 2) * n) x =
          dickson ((m + 1) * n) x * dickson n x - dickson (m * n) x := by
        rw [eq_sub_iff_add_eq]
        exact hadd
      rw [hsub, ih (m + 1) (by omega), ih m (by omega), dickson_add_two]
      ring

/-- Dickson polynomials commute with ring homomorphisms. -/
theorem dickson_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (x : R) :
    f (dickson n x) = dickson n (f x) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simpa using map_ofNat f 2
    | 1 => simp
    | (m + 2) =>
      rw [dickson_add_two m (f x), dickson_add_two m x,
        map_sub, map_mul, ih (m + 1) (by omega), ih m (by omega)]

end Dickson

section DicksonField

variable {K : Type*} [Field K]

/-- `D_n(α + α⁻¹) = α^n + α^{-n}`. -/
theorem dickson_trace (α : K) (hα : α ≠ 0) (n : ℕ) :
    dickson n (α + α⁻¹) = α ^ n + (α⁻¹) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · norm_num
    · simp
    · rw [dickson_add_two, ih (n + 1) (by omega), ih n (by omega)]
      rw [show (α⁻¹ : K) ^ (n + 1) = (α ^ (n + 1))⁻¹ by rw [inv_pow],
        show (α⁻¹ : K) ^ n = (α ^ n)⁻¹ by rw [inv_pow],
        show (α⁻¹ : K) ^ (n + 2) = (α ^ (n + 2))⁻¹ by rw [inv_pow]]
      field_simp [hα]
      ring

/-- If `α^d = 1`, then `D_d(α + α⁻¹) = 2`. -/
theorem dickson_trace_eq_two_of_pow_eq_one {α : K} (hα : α ≠ 0) {d : ℕ}
    (hd : α ^ d = 1) : dickson d (α + α⁻¹) = 2 := by
  rw [dickson_trace α hα d, hd, inv_pow, hd, inv_one]
  norm_num

/-- `D_n(2) = 2` for every `n`. -/
theorem dickson_two_eq_two (n : ℕ) : dickson n (2 : K) = 2 := by
  have h : (1 : K) + (1 : K)⁻¹ = 2 := by norm_num
  rw [← h, dickson_trace (1 : K) one_ne_zero n]
  simp

/-- Converse trace form: `D_d(α + α⁻¹) = 2` for `α ≠ 0` implies `α^d = 1`. -/
theorem pow_eq_one_of_dickson_trace_eq_two {α : K} (hα : α ≠ 0) {d : ℕ}
    (h : dickson d (α + α⁻¹) = 2) : α ^ d = 1 := by
  have htr := dickson_trace α hα d
  rw [h] at htr
  have hdne : α ^ d ≠ 0 := pow_ne_zero d hα
  have hinv : (α⁻¹) ^ d = (α ^ d)⁻¹ := by rw [inv_pow]
  rw [hinv] at htr
  have hmul : α ^ d * (α ^ d + (α ^ d)⁻¹) = α ^ d * 2 := by
    rw [htr]
  rw [mul_add, mul_inv_cancel₀ hdne, mul_two] at hmul
  have hquad : (α ^ d - 1) ^ 2 = 0 := by
    linear_combination hmul
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hquad)

end DicksonField

/-! ## 2. Norm-1 torus and trace map over an odd prime field -/

section TorusCore

variable {p : ℕ} [Fact p.Prime]

/-- The quadratic extension `F_{p²}` used as the norm-1 torus ambient field. -/
abbrev Torus (p : ℕ) [Fact p.Prime] := GaloisField p 2

noncomputable instance torusFintype : Fintype (Torus p) := Fintype.ofFinite _

theorem card_torus : Nat.card (Torus p) = p ^ 2 :=
  GaloisField.card p 2 (by norm_num)

theorem card_torus_units : Nat.card (Torus p)ˣ = p ^ 2 - 1 := by
  rw [Nat.card_units, card_torus]

theorem card_zmod_units : Nat.card (ZMod p)ˣ = p - 1 := by
  rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]

noncomputable def normUnits : (Torus p)ˣ →* (ZMod p)ˣ :=
  Units.map (Algebra.norm (ZMod p))

theorem normUnits_surjective : Function.Surjective (normUnits (p := p)) :=
  unitsMap_norm_surjective (ZMod p) (Torus p)

theorem card_normUnits_ker : Nat.card (normUnits (p := p)).ker = p + 1 := by
  have h := Subgroup.card_ker_mul_card_of_surjective
    (normUnits_surjective (p := p))
  rw [card_zmod_units, card_torus_units] at h
  have hd : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    rw [pow_two]
    exact mul_self_tsub_one p
  have hp : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have h' : Nat.card (normUnits (p := p)).ker * (p - 1) =
      (p + 1) * (p - 1) := by
    rw [← hd]
    exact h
  exact Nat.eq_of_mul_eq_mul_right hp h'

noncomputable def normOneEquivKer :
    {x : Torus p // Algebra.norm (ZMod p) x = 1} ≃ (normUnits (p := p)).ker where
  toFun x := by
    have hx0 : x.1 ≠ 0 := by
      intro h
      have h1 := x.2
      rw [h] at h1
      simp at h1
    refine ⟨Units.mk0 x.1 hx0, ?_⟩
    exact (MonoidHom.mem_ker).mpr (by
      ext
      simp [normUnits, x.2])
  invFun u := ⟨(u.1 : Torus p), by
    have hu : (normUnits (p := p)) u = 1 := (MonoidHom.mem_ker).mp u.2
    have hval := congrArg (fun w : (ZMod p)ˣ => (w : ZMod p)) hu
    simpa [normUnits] using hval⟩
  left_inv := by intro x; ext; simp
  right_inv := by intro u; ext; simp

theorem card_norm_one :
    Nat.card {x : Torus p // Algebra.norm (ZMod p) x = 1} = p + 1 := by
  rw [Nat.card_congr normOneEquivKer]
  exact card_normUnits_ker

theorem norm_pow_exponent :
    (Nat.card (Torus p) - 1) / (Nat.card (ZMod p) - 1) = p + 1 := by
  rw [card_torus, Nat.card_eq_fintype_card, ZMod.card]
  have hd : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    rw [pow_two]
    exact mul_self_tsub_one p
  rw [hd, Nat.mul_comm (p + 1) (p - 1)]
  exact Nat.mul_div_right _ (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)

theorem norm_eq_one_iff_pow (x : Torus p) :
    Algebra.norm (ZMod p) x = 1 ↔ x ^ (p + 1) = 1 := by
  have h := FiniteField.algebraMap_norm_eq_pow (K := ZMod p) (K' := Torus p) (x := x)
  rw [norm_pow_exponent] at h
  constructor
  · intro hx
    simp only [hx, map_one] at h
    exact h.symm
  · intro hx
    simp only [hx] at h
    exact (algebraMap (ZMod p) (Torus p)).injective h

theorem norm_one_ne_zero {x : Torus p} (hx : Algebra.norm (ZMod p) x = 1) : x ≠ 0 := by
  intro h
  rw [h] at hx
  have h0 : Algebra.norm (ZMod p) (0 : Torus p) = 0 := by simp
  rw [h0] at hx
  exact zero_ne_one hx

theorem trace_eq_iff (x y : Torus p) (hx : x ≠ 0) (hy : y ≠ 0) :
    x + x⁻¹ = y + y⁻¹ ↔ x = y ∨ x * y = 1 := by
  constructor
  · intro h
    have hzero : (x - y) * (x * y - 1) = 0 := by
      have h' := h
      field_simp [hx, hy] at h'
      linear_combination h'
    rcases mul_eq_zero.mp hzero with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  · rintro (rfl | hxy)
    · rfl
    · have hyx : y = x⁻¹ := by
        calc y = 1 * y := by rw [one_mul]
          _ = (x⁻¹ * x) * y := by rw [inv_mul_cancel₀ hx]
          _ = x⁻¹ * (x * y) := by ring
          _ = x⁻¹ * 1 := by rw [hxy]
          _ = x⁻¹ := by rw [mul_one]
      rw [hyx, inv_inv]
      ring

theorem norm_one_trace_eq_iff (x y : Torus p)
    (hx : Algebra.norm (ZMod p) x = 1) (hy : Algebra.norm (ZMod p) y = 1) :
    x + x⁻¹ = y + y⁻¹ ↔ x = y ∨ x = y⁻¹ := by
  rw [trace_eq_iff x y (norm_one_ne_zero hx) (norm_one_ne_zero hy)]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      calc x = x * 1 := by rw [mul_one]
        _ = x * (y * y⁻¹) := by rw [mul_inv_cancel₀ (norm_one_ne_zero hy)]
        _ = (x * y) * y⁻¹ := by ring
        _ = 1 * y⁻¹ := by rw [h]
        _ = y⁻¹ := by rw [one_mul]
  · rintro (h | h)
    · exact Or.inl h
    · right
      rw [h, inv_mul_cancel₀ (norm_one_ne_zero hy)]

theorem norm_one_pow_p_eq_inv (x : Torus p) (hx : Algebra.norm (ZMod p) x = 1) :
    x ^ p = x⁻¹ := by
  have h := (norm_eq_one_iff_pow x).mp hx
  rw [pow_succ] at h
  have hx0 : x ≠ 0 := norm_one_ne_zero hx
  calc x ^ p = x ^ p * 1 := by rw [mul_one]
    _ = x ^ p * (x * x⁻¹) := by rw [mul_inv_cancel₀ hx0]
    _ = (x ^ p * x) * x⁻¹ := by ring
    _ = 1 * x⁻¹ := by rw [h]
    _ = x⁻¹ := by rw [one_mul]

theorem norm_one_trace_mem_base (x : Torus p) (hx : Algebra.norm (ZMod p) x = 1) :
    ∃ c : ZMod p, algebraMap (ZMod p) (Torus p) c = x + x⁻¹ := by
  let σ : Gal(Torus p / ZMod p) := frobeniusAlgEquivOfAlgebraic (ZMod p) (Torus p)
  have hσ : σ (x + x⁻¹) = x + x⁻¹ := by
    have hcoe : ⇑σ = fun y : Torus p => y ^ Fintype.card (ZMod p) :=
      coe_frobeniusAlgEquivOfAlgebraic (ZMod p) (Torus p)
    change (frobeniusAlgEquivOfAlgebraic (ZMod p) (Torus p)) (x + x⁻¹) = x + x⁻¹
    rw [show (frobeniusAlgEquivOfAlgebraic (ZMod p) (Torus p)) (x + x⁻¹)
        = (x + x⁻¹) ^ Fintype.card (ZMod p) by rw [hcoe],
      ZMod.card, add_pow_char, norm_one_pow_p_eq_inv x hx,
      inv_pow, norm_one_pow_p_eq_inv x hx, inv_inv]
    ring
  have hmem : x + x⁻¹ ∈ IntermediateField.fixedField
      (⊤ : Subgroup Gal(Torus p / ZMod p)) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro τ _
    have hfr : Module.finrank (ZMod p) (Torus p) = 2 := by
      have h := GaloisField.finrank p (n := 2) (by norm_num)
      simpa using h
    obtain ⟨n, hn⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) (Torus p)).2 τ
    rw [← hn]
    change (σ ^ (n : ℕ)) (x + x⁻¹) = x + x⁻¹
    have hn2 : (n : ℕ) < 2 := by
      have := n.isLt
      simpa [hfr] using this
    rcases (show (n : ℕ) = 0 ∨ (n : ℕ) = 1 by omega) with h | h
    · rw [h]; simp
    · rw [h]; simpa using hσ
  rw [IsGalois.fixedField_top] at hmem
  rw [IntermediateField.mem_bot] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, hc⟩

theorem norm_one_sq_eq_one {x : Torus p} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have hfac : (x - 1) * (x + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

theorem normUnits_eq_one_iff (u : (Torus p)ˣ) :
    (normUnits (p := p)) u = 1 ↔ Algebra.norm (ZMod p) (u : Torus p) = 1 := by
  constructor
  · intro h
    exact congrArg (fun w : (ZMod p)ˣ => (w : ZMod p)) h
  · intro h
    ext
    simpa [normUnits] using h

/-- The trace map from norm-1 units to the base field. -/
noncomputable def traceToBase (x : (normUnits (p := p)).ker) : ZMod p :=
  Classical.choose (norm_one_trace_mem_base (x.1 : Torus p)
    ((normUnits_eq_one_iff (p := p) x.1).mp (MonoidHom.mem_ker.mp x.2)))

theorem traceToBase_spec (x : (normUnits (p := p)).ker) :
    algebraMap (ZMod p) (Torus p) (traceToBase x) =
      (x.1 : Torus p) + ((x.1 : Torus p))⁻¹ :=
  Classical.choose_spec (norm_one_trace_mem_base (x.1 : Torus p)
    ((normUnits_eq_one_iff (p := p) x.1).mp (MonoidHom.mem_ker.mp x.2)))

theorem traceToBase_eq_iff {x y : (normUnits (p := p)).ker} :
    traceToBase x = traceToBase y ↔ x = y ∨ x = y⁻¹ := by
  constructor
  · intro h
    have hxy : (x.1 : Torus p) + ((x.1 : Torus p))⁻¹ =
        (y.1 : Torus p) + ((y.1 : Torus p))⁻¹ := by
      rw [← traceToBase_spec x, ← traceToBase_spec y, h]
    have hx := (normUnits_eq_one_iff (p := p) x.1).mp (MonoidHom.mem_ker.mp x.2)
    have hy := (normUnits_eq_one_iff (p := p) y.1).mp (MonoidHom.mem_ker.mp y.2)
    rcases (norm_one_trace_eq_iff (x.1 : Torus p) (y.1 : Torus p) hx hy).mp hxy with h' | h'
    · left; exact Subtype.ext (Units.ext (by simpa using h'))
    · right; refine Subtype.ext (Units.ext ?_); simpa using h'
  · rintro (rfl | h)
    · rfl
    · have hx := (normUnits_eq_one_iff (p := p) x.1).mp (MonoidHom.mem_ker.mp x.2)
      have hy := (normUnits_eq_one_iff (p := p) y.1).mp (MonoidHom.mem_ker.mp y.2)
      have hxy : (x.1 : Torus p) + ((x.1 : Torus p))⁻¹ =
          (y.1 : Torus p) + ((y.1 : Torus p))⁻¹ := by
        have : (x.1 : Torus p) = ((y.1 : Torus p))⁻¹ := by
          simpa using congrArg (fun u : (Torus p)ˣ => (u : Torus p))
            (congrArg Subtype.val h)
        rw [this, inv_inv]; ring
      exact (algebraMap (ZMod p) (Torus p)).injective (by
        rw [traceToBase_spec, traceToBase_spec]
        exact hxy)

theorem norm_neg_one (hp : p ≠ 2) : Algebra.norm (ZMod p) (-1 : Torus p) = 1 := by
  rw [norm_eq_one_iff_pow]
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  obtain ⟨k, hk⟩ := hodd
  exact Even.neg_one_pow ⟨k + 1, by omega⟩

theorem char_ne_two_torus (hp : p ≠ 2) : (2 : Torus p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (Torus p) p 2).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact hp (le_antisymm hle hp2)

theorem neg_one_ne_one_torus (hp : p ≠ 2) : (-1 : Torus p) ≠ 1 := by
  intro h
  have h0 : (-1 : Torus p) + 1 = 0 := by ring
  rw [h] at h0
  have h2 : (2 : Torus p) = 0 := by simpa [← two_mul] using h0
  exact char_ne_two_torus hp h2

theorem neg_one_mem_ker (hp : p ≠ 2) :
    (-1 : (Torus p)ˣ) ∈ (normUnits (p := p)).ker := by
  rw [MonoidHom.mem_ker]
  ext
  simpa [normUnits] using norm_neg_one (p := p) hp

theorem two_ne_neg_two (hp : p ≠ 2) : (2 : ZMod p) ≠ -2 := by
  intro h
  have h4 : (4 : ZMod p) = 0 := by linear_combination h
  have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h4)
  have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h4' : p ∣ 2 * 2 := by simpa using hdvd
  have hp_ne_one : p ≠ 1 := (Fact.out : p.Prime).ne_one
  rcases (Fact.out : p.Prime).dvd_mul.mp h4' with h' | h'
  · rcases (Nat.dvd_prime Nat.prime_two).mp h' with h1 | h2
    · exact hp_ne_one h1
    · exact hp h2
  · rcases (Nat.dvd_prime Nat.prime_two).mp h' with h1 | h2
    · exact hp_ne_one h1
    · exact hp h2

theorem traceToBase_one : traceToBase (1 : (normUnits (p := p)).ker) = 2 := by
  refine (algebraMap (ZMod p) (Torus p)).injective ?_
  rw [traceToBase_spec]
  rw [show (((1 : (normUnits (p := p)).ker).1 : (Torus p)ˣ) : Torus p) = 1 from rfl]
  simp only [inv_one]
  rw [show (1 : Torus p) + 1 = 2 by norm_num]
  exact (map_ofNat (algebraMap (ZMod p) (Torus p)) 2).symm

theorem traceToBase_inv (x : (normUnits (p := p)).ker) :
    traceToBase x⁻¹ = traceToBase x := by
  rw [eq_comm]
  exact traceToBase_eq_iff.mpr (Or.inr rfl)

theorem traceToBase_fixed (hp : p ≠ 2) (x : (normUnits (p := p)).ker)
    (hx : x = x⁻¹) :
    x = 1 ∨ x = ⟨(-1 : (Torus p)ˣ), neg_one_mem_ker (p := p) hp⟩ := by
  have h1 : ((x.1 : (Torus p)ˣ) : Torus p) =
      (((x.1 : (Torus p)ˣ))⁻¹ : Torus p) := by
    have := congrArg (fun u : (normUnits (p := p)).ker => ((u.1 : (Torus p)ˣ) : Torus p)) hx
    simpa using this
  have hsq : ((x.1 : (Torus p)ˣ) : Torus p) ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 2 [h1]
    simp
  rcases norm_one_sq_eq_one hsq with h | h
  · left
    exact Subtype.ext (Units.ext (by simpa using h))
  · right
    exact Subtype.ext (Units.ext (by simpa using h))

theorem traceToBase_neg_one (hp : p ≠ 2) :
    traceToBase (p := p) ⟨(-1 : (Torus p)ˣ), neg_one_mem_ker (p := p) hp⟩ = -2 := by
  refine (algebraMap (ZMod p) (Torus p)).injective ?_
  rw [traceToBase_spec]
  rw [show (((⟨(-1 : (Torus p)ˣ), neg_one_mem_ker (p := p) hp⟩ :
      (normUnits (p := p)).ker).1 : (Torus p)ˣ) : Torus p) = -1 from rfl]
  simp only [inv_neg, inv_one]
  rw [show (-1 : Torus p) + -1 = -2 by norm_num]
  have h : (algebraMap (ZMod p) (Torus p)) (-2) = -2 := by
    rw [map_neg, map_ofNat]
  exact h.symm

end TorusCore

section TorusSubgroups

open scoped Classical
variable {p : ℕ} [Fact p.Prime]

/-- The trace of an element of a subgroup of the norm-1 torus. -/
noncomputable def traceH (H : Subgroup (Torus p)ˣ)
    (hH : H ≤ (normUnits (p := p)).ker) (x : H) : ZMod p :=
  traceToBase (p := p) ⟨x.1, hH x.2⟩

lemma traceH_eq_iff (H : Subgroup (Torus p)ˣ)
    (hH : H ≤ (normUnits (p := p)).ker) {x y : H} :
    traceH H hH x = traceH H hH y ↔ x = y ∨ x = y⁻¹ := by
  have h := traceToBase_eq_iff (p := p)
    (x := ⟨x.1, hH x.2⟩) (y := ⟨y.1, hH y.2⟩)
  simp only [traceH]
  rw [h]
  constructor
  · rintro (h' | h')
    · left
      exact Subtype.ext (congrArg (fun z : (normUnits (p := p)).ker => z.1) h')
    · right
      exact Subtype.ext (by
        have := congrArg (fun z : (normUnits (p := p)).ker => (z.1 : (Torus p)ˣ)) h'
        simpa using this)
  · rintro (h' | h')
    · left
      exact Subtype.ext (congrArg (fun z : H => z.1) h')
    · right
      exact Subtype.ext (by
        have := congrArg (fun z : H => (z.1 : (Torus p)ˣ)) h'
        simpa using this)

lemma traceH_inv (H : Subgroup (Torus p)ˣ)
    (hH : H ≤ (normUnits (p := p)).ker) (x : H) :
    traceH H hH x⁻¹ = traceH H hH x :=
  (traceH_eq_iff H hH).mpr (Or.inr rfl)

lemma traceH_one (H : Subgroup (Torus p)ˣ)
    (hH : H ≤ (normUnits (p := p)).ker) :
    traceH H hH 1 = 2 := by
  simp only [traceH]
  exact traceToBase_one

lemma traceH_neg_one (hp : p ≠ 2) (H : Subgroup (Torus p)ˣ)
    (hH : H ≤ (normUnits (p := p)).ker)
    (hm : (-1 : (Torus p)ˣ) ∈ H) :
    traceH H hH ⟨(-1 : (Torus p)ˣ), hm⟩ = -2 := by
  simp only [traceH]
  have hval : (⟨(-1 : (Torus p)ˣ), hH hm⟩ : (normUnits (p := p)).ker) =
      ⟨(-1 : (Torus p)ˣ), neg_one_mem_ker (p := p) hp⟩ := rfl
  rw [hval]
  exact traceToBase_neg_one hp

lemma traceH_fiber_card_le (H : Subgroup (Torus p)ˣ) [Fintype H]
    (hH : H ≤ (normUnits (p := p)).ker) (c : ZMod p) :
    Nat.card {x : H // traceH H hH x = c} ≤ 2 := by
  classical
  by_cases h : ∃ x : H, traceH H hH x = c
  · obtain ⟨x₀, hx₀⟩ := h
    have hfib : ∀ x : H, traceH H hH x = c → x = x₀ ∨ x = x₀⁻¹ := by
      intro x hx
      exact (traceH_eq_iff H hH).mp (by rw [hx, hx₀])
    have hf : Function.Injective (fun x : {x : H // traceH H hH x = c} =>
        if (x.1 : H) = x₀ then (0 : Fin 2) else 1) := by
      intro a b hab
      beta_reduce at hab
      have ha := hfib a.1 a.2
      have hb := hfib b.1 b.2
      by_cases h1 : (a.1 : H) = x₀ <;> by_cases h2 : (b.1 : H) = x₀
      · exact Subtype.ext (h1.trans h2.symm)
      · rw [ite_eq_left h1, ite_eq_right h2] at hab; exact absurd hab (by decide)
      · rw [ite_eq_right h1, ite_eq_left h2] at hab; exact absurd hab (by decide)
      · rw [ite_eq_right h1, ite_eq_right h2] at hab
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact absurd ha h1
        · exact absurd ha h1
        · exact absurd hb h2
        · exact Subtype.ext (ha.trans hb.symm)
    simpa using Nat.card_le_card_of_injective _ hf
  · have hI : IsEmpty {x : H // traceH H hH x = c} := ⟨fun x => h ⟨x.1, x.2⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le 2

lemma traceH_filter_card_le (H : Subgroup (Torus p)ˣ) [Fintype H]
    (hH : H ≤ (normUnits (p := p)).ker) (c : ZMod p) :
    (Finset.univ.filter (fun x : H => traceH H hH x = c)).card ≤ 2 := by
  have h := traceH_fiber_card_le H hH c
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h

lemma traceH_fiber_card_pos (H : Subgroup (Torus p)ˣ) [Fintype H]
    (hH : H ≤ (normUnits (p := p)).ker) {c : ZMod p}
    (hc : c ∈ Finset.univ.image (traceH H hH)) :
    0 < (Finset.univ.filter (fun x : H => traceH H hH x = c)).card := by
  classical
  rw [Finset.mem_image] at hc
  obtain ⟨x, -, hx⟩ := hc
  rw [Finset.card_pos]
  exact ⟨x, by simp [hx]⟩

lemma traceH_fiber_card_eq_one_iff (hp : p ≠ 2)
    (H : Subgroup (Torus p)ˣ) [Fintype H]
    (hH : H ≤ (normUnits (p := p)).ker)
    (hm : (-1 : (Torus p)ˣ) ∈ H) {c : ZMod p}
    (hc : c ∈ Finset.univ.image (traceH H hH)) :
    (Finset.univ.filter (fun x : H => traceH H hH x = c)).card = 1 ↔
      c = 2 ∨ c = -2 := by
  classical
  constructor
  · intro h1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have hxf : traceH H hH x = c := by
      have : x ∈ Finset.univ.filter (fun x : H => traceH H hH x = c) := by
        rw [hx]; simp
      simpa using this
    have hinv : x⁻¹ = x := by
      have hmem : x⁻¹ ∈ Finset.univ.filter (fun x : H => traceH H hH x = c) := by
        simp [traceH_inv H hH, hxf]
      rw [hx] at hmem
      simpa using hmem
    have hinv' : (⟨x.1, hH x.2⟩ : (normUnits (p := p)).ker) =
        (⟨x.1, hH x.2⟩ : (normUnits (p := p)).ker)⁻¹ := by
      apply Subtype.ext
      have h' := congrArg (fun z : H => (z.1 : (Torus p)ˣ)) hinv
      simpa using h'.symm
    have hfixed := traceToBase_fixed hp ⟨x.1, hH x.2⟩ hinv'
    rcases hfixed with h' | h'
    · left
      have hx1 : x = 1 := Subtype.ext (by
        have := congrArg (fun z : (normUnits (p := p)).ker => z.1) h'
        simpa using this)
      rw [← hxf, hx1, traceH_one]
    · right
      have hxm : x = ⟨(-1 : (Torus p)ˣ), hm⟩ := Subtype.ext (by
        have := congrArg (fun z : (normUnits (p := p)).ker => z.1) h'
        simpa using this)
      rw [← hxf, hxm, traceH_neg_one hp H hH hm]
  · rintro (rfl | rfl)
    · rw [Finset.card_eq_one]
      refine ⟨1, ?_⟩
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hy
        have h := (traceH_eq_iff H hH (x := y) (y := 1)).mp
          (by rw [hy, traceH_one H hH])
        rcases h with h | h
        · exact h
        · rw [h, inv_one]
      · intro hy; rw [hy, traceH_one H hH]
    · rw [Finset.card_eq_one]
      refine ⟨⟨(-1 : (Torus p)ˣ), hm⟩, ?_⟩
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hy
        have h := (traceH_eq_iff H hH (x := y) (y := ⟨(-1 : (Torus p)ˣ), hm⟩)).mp
          (by rw [hy, traceH_neg_one hp H hH hm])
        rcases h with h | h
        · exact h
        · rw [h]
          exact Subtype.ext rfl
      · intro hy; rw [hy, traceH_neg_one hp H hH hm]

lemma traceH_fiber_card_eq_one_iff_of_not_mem_neg_one (hp : p ≠ 2)
    (H : Subgroup (Torus p)ˣ) [Fintype H]
    (hH : H ≤ (normUnits (p := p)).ker)
    (hm : (-1 : (Torus p)ˣ) ∉ H) {c : ZMod p}
    (hc : c ∈ Finset.univ.image (traceH H hH)) :
    (Finset.univ.filter (fun x : H => traceH H hH x = c)).card = 1 ↔
      c = 2 := by
  classical
  constructor
  · intro h1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have hxf : traceH H hH x = c := by
      have : x ∈ Finset.univ.filter (fun x : H => traceH H hH x = c) := by
        rw [hx]; simp
      simpa using this
    have hinv : x⁻¹ = x := by
      have hmem : x⁻¹ ∈ Finset.univ.filter (fun x : H => traceH H hH x = c) := by
        simp [traceH_inv H hH, hxf]
      rw [hx] at hmem
      simpa using hmem
    have hinv' : (⟨x.1, hH x.2⟩ : (normUnits (p := p)).ker) =
        (⟨x.1, hH x.2⟩ : (normUnits (p := p)).ker)⁻¹ := by
      apply Subtype.ext
      have h' := congrArg (fun z : H => (z.1 : (Torus p)ˣ)) hinv
      simpa using h'.symm
    have hfixed := traceToBase_fixed hp ⟨x.1, hH x.2⟩ hinv'
    rcases hfixed with h' | h'
    · have hx1 : x = 1 := Subtype.ext (by
        have := congrArg (fun z : (normUnits (p := p)).ker => z.1) h'
        simpa using this)
      rw [← hxf, hx1, traceH_one]
    · exfalso
      apply hm
      have hval := congrArg (fun z : (normUnits (p := p)).ker => z.1) h'
      have hxneg : (x : (Torus p)ˣ) = (-1 : (Torus p)ˣ) := by
        simpa using hval
      rw [← hxneg]
      exact x.2
  · intro hc2
    subst hc2
    rw [Finset.card_eq_one]
    refine ⟨1, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hy
      have h := (traceH_eq_iff H hH (x := y) (y := 1)).mp
        (by rw [hy, traceH_one H hH])
      rcases h with h | h
      · exact h
      · rw [h, inv_one]
    · intro hy; rw [hy, traceH_one H hH]

lemma traceH_image_card (hp : p ≠ 2) (H : Subgroup (Torus p)ˣ) [Fintype H]
    (hH : H ≤ (normUnits (p := p)).ker)
    (hm : (-1 : (Torus p)ˣ) ∈ H) :
    (Finset.univ.image (traceH H hH)).card = (Nat.card H + 2) / 2 := by
  classical
  set I := Finset.univ.image (traceH H hH) with hI
  have hsum : (Finset.univ : Finset H).card
      = ∑ c ∈ I, (Finset.univ.filter (fun x : H => traceH H hH x = c)).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))
  rw [Finset.card_univ] at hsum
  have hcard : Fintype.card H = Nat.card H := Nat.card_eq_fintype_card.symm
  rw [hcard] at hsum
  have hfib : ∀ c ∈ I,
      (Finset.univ.filter (fun x : H => traceH H hH x = c)).card
        = if c = 2 ∨ c = -2 then 1 else 2 := by
    intro c hc
    by_cases h : c = 2 ∨ c = -2
    · rw [ite_eq_left h]
      exact (traceH_fiber_card_eq_one_iff hp H hH hm hc).mpr h
    · rw [ite_eq_right h]
      have hle := traceH_filter_card_le H hH c
      have hpos := traceH_fiber_card_pos H hH hc
      have hne : (Finset.univ.filter (fun x : H => traceH H hH x = c)).card ≠ 1 :=
        fun h1 => h ((traceH_fiber_card_eq_one_iff hp H hH hm hc).mp h1)
      omega
  rw [Finset.sum_congr rfl hfib] at hsum
  have h2mem : (2 : ZMod p) ∈ I := by
    rw [hI]
    have h := Finset.mem_image_of_mem (traceH H hH) (Finset.mem_univ (1 : H))
    rwa [traceH_one] at h
  have hm2mem : (-2 : ZMod p) ∈ I := by
    rw [hI]
    have h := Finset.mem_image_of_mem (traceH H hH)
      (Finset.mem_univ (⟨(-1 : (Torus p)ˣ), hm⟩ : H))
    rwa [traceH_neg_one hp H hH hm] at h
  have h2ne : (2 : ZMod p) ≠ -2 := two_ne_neg_two hp
  set K := (I.erase 2).erase (-2) with hK
  have hm2mem' : (-2 : ZMod p) ∈ I.erase 2 :=
    Finset.mem_erase.mpr ⟨h2ne.symm, hm2mem⟩
  have hins : I = insert (2 : ZMod p) (insert (-2) K) := by
    ext c
    simp only [hK, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hc
      by_cases h1 : c = 2
      · exact Or.inl h1
      · by_cases h2' : c = -2
        · exact Or.inr (Or.inl h2')
        · exact Or.inr (Or.inr ⟨h2', h1, hc⟩)
    · rintro (rfl | rfl | ⟨-, -, hc⟩)
      · exact h2mem
      · exact hm2mem
      · exact hc
  have hK2 : (2 : ZMod p) ∉ K := by
    rw [hK]; simp [h2ne]
  have hKm2 : (-2 : ZMod p) ∉ K := by
    rw [hK]; exact Finset.notMem_erase (-2) _
  have h2notin : (2 : ZMod p) ∉ insert (-2) K := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨h2ne, hK2⟩
  rw [hins, Finset.sum_insert h2notin, Finset.sum_insert hKm2] at hsum
  rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)] at hsum
  have hKsum : ∑ c ∈ K, (if c = 2 ∨ c = -2 then (1 : ℕ) else 2) = K.card * 2 := by
    have hstep :
        ∑ c ∈ K, (if c = 2 ∨ c = -2 then (1 : ℕ) else 2) = ∑ c ∈ K, 2 := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [ite_eq_right]
      simp only [not_or]
      exact ⟨fun h => hK2 (h ▸ hc), fun h => hKm2 (h ▸ hc)⟩
    rw [hstep, Finset.sum_const, smul_eq_mul]
  rw [hKsum] at hsum
  have hKcard : K.card = I.card - 2 := by
    rw [hK]
    rw [Finset.card_erase_of_mem hm2mem', Finset.card_erase_of_mem h2mem]
    omega
  rw [hKcard] at hsum
  have hI2 : 2 ≤ I.card := by
    have h : ({2, -2} : Finset (ZMod p)) ⊆ I := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact h2mem
      · exact hm2mem
    calc 2 = ({2, -2} : Finset (ZMod p)).card := by simp [h2ne]
      _ ≤ I.card := Finset.card_le_card h
  omega

lemma traceH_image_card_of_not_mem_neg_one (hp : p ≠ 2)
    (H : Subgroup (Torus p)ˣ) [Fintype H]
    (hH : H ≤ (normUnits (p := p)).ker)
    (hm : (-1 : (Torus p)ˣ) ∉ H) :
    (Finset.univ.image (traceH H hH)).card = (Nat.card H + 1) / 2 := by
  classical
  set I := Finset.univ.image (traceH H hH) with hI
  have hsum : (Finset.univ : Finset H).card
      = ∑ c ∈ I, (Finset.univ.filter (fun x : H => traceH H hH x = c)).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))
  rw [Finset.card_univ] at hsum
  have hcard : Fintype.card H = Nat.card H := Nat.card_eq_fintype_card.symm
  rw [hcard] at hsum
  have hfib : ∀ c ∈ I,
      (Finset.univ.filter (fun x : H => traceH H hH x = c)).card
        = if c = 2 then 1 else 2 := by
    intro c hc
    by_cases h : c = 2
    · rw [ite_eq_left h]
      exact (traceH_fiber_card_eq_one_iff_of_not_mem_neg_one hp H hH hm hc).mpr h
    · rw [ite_eq_right h]
      have hle := traceH_filter_card_le H hH c
      have hpos := traceH_fiber_card_pos H hH hc
      have hne : (Finset.univ.filter (fun x : H => traceH H hH x = c)).card ≠ 1 :=
        fun h1 => h ((traceH_fiber_card_eq_one_iff_of_not_mem_neg_one hp H hH hm hc).mp h1)
      omega
  rw [Finset.sum_congr rfl hfib] at hsum
  have h2mem : (2 : ZMod p) ∈ I := by
    rw [hI]
    have h := Finset.mem_image_of_mem (traceH H hH) (Finset.mem_univ (1 : H))
    rwa [traceH_one] at h
  set K := I.erase 2 with hK
  have hins : I = insert (2 : ZMod p) K := by
    ext c
    simp only [hK, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hc
      by_cases h1 : c = 2
      · exact Or.inl h1
      · exact Or.inr ⟨h1, hc⟩
    · rintro (rfl | ⟨-, hc⟩)
      · exact h2mem
      · exact hc
  have h2notin : (2 : ZMod p) ∉ K := Finset.notMem_erase 2 I
  rw [hins, Finset.sum_insert h2notin] at hsum
  rw [ite_eq_left rfl] at hsum
  have hKsum : ∑ c ∈ K, (if c = 2 then (1 : ℕ) else 2) = K.card * 2 := by
    have hstep : ∑ c ∈ K, (if c = 2 then (1 : ℕ) else 2) = ∑ c ∈ K, 2 := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [ite_eq_right]
      intro h; exact h2notin (h ▸ hc)
    rw [hstep, Finset.sum_const, smul_eq_mul]
  rw [hKsum] at hsum
  have hKcard : K.card = I.card - 1 := by
    rw [hK, Finset.card_erase_of_mem h2mem]
  rw [hKcard] at hsum
  have hIpos : 0 < I.card := Finset.card_pos.mpr ⟨2, h2mem⟩
  have hmul : Nat.card H + 1 = 2 * I.card := by omega
  rw [hmul, Nat.mul_div_right _ (by norm_num : 0 < 2)]

lemma traceH_image_card_general (hp : p ≠ 2) (H : Subgroup (Torus p)ˣ)
    [Fintype H] (hH : H ≤ (normUnits (p := p)).ker) :
    (((-1 : (Torus p)ˣ) ∈ H ∧
        (Finset.univ.image (traceH H hH)).card = (Nat.card H + 2) / 2) ∨
      ((-1 : (Torus p)ˣ) ∉ H ∧
        (Finset.univ.image (traceH H hH)).card = (Nat.card H + 1) / 2)) := by
  by_cases hm : (-1 : (Torus p)ˣ) ∈ H
  · exact Or.inl ⟨hm, traceH_image_card hp H hH hm⟩
  · exact Or.inr ⟨hm, traceH_image_card_of_not_mem_neg_one hp H hH hm⟩

end TorusSubgroups

section TorusGenerator

variable {p : ℕ} [Fact p.Prime]

theorem p_mod_two_eq_one (hp : p ≠ 2) : p % 2 = 1 := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  obtain ⟨k, hk⟩ := hodd
  omega

lemma odd_sq_div_two (p : ℕ) (hodd : p % 2 = 1) :
    p ^ 2 / 2 = (p - 1) * ((p + 1) / 2) := by
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
  subst hm
  have h1 : (2 * m + 1) ^ 2 = 2 * (2 * m * m + 2 * m) + 1 := by ring
  have h3 : (2 * (2 * m * m + 2 * m) + 1) / 2 = 2 * m * m + 2 * m := by omega
  have h2 : (2 * m + 2) / 2 = m + 1 := by omega
  rw [h1, h3, h2]
  have hs : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hs]
  ring

lemma isSquare_algebraMap (hp : p ≠ 2) (a : ZMod p) :
    IsSquare (algebraMap (ZMod p) (Torus p) a) := by
  have hchar : ringChar (Torus p) ≠ 2 := by
    rw [ringChar.eq (Torus p) p]
    exact hp
  rcases eq_or_ne a 0 with h0 | ha
  · subst h0
    exact ⟨0, by simp⟩
  · have ha' : (algebraMap (ZMod p) (Torus p) a) ≠ 0 := by
      intro h
      apply ha
      exact (algebraMap (ZMod p) (Torus p)).injective (by simpa using h)
    rw [FiniteField.isSquare_iff hchar ha']
    have hcard : Fintype.card (Torus p) = p ^ 2 := by
      rw [← Nat.card_eq_fintype_card]; exact card_torus (p := p)
    rw [hcard, odd_sq_div_two p (p_mod_two_eq_one hp), pow_mul]
    have hbase : (algebraMap (ZMod p) (Torus p) a) ^ (p - 1) = 1 := by
      rw [← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one]
    rw [hbase, one_pow]

theorem exists_traceToBase_eq (hp : p ≠ 2) {c : ZMod p}
    (hc : dickson (p + 1) c = 2) :
    ∃ x : (normUnits (p := p)).ker, traceToBase x = c := by
  obtain ⟨s, hs⟩ := isSquare_algebraMap (p := p) hp (c ^ 2 - 4)
  have h2 : (2 : Torus p) ≠ 0 := char_ne_two_torus hp
  set α : Torus p := (algebraMap (ZMod p) (Torus p) c + s) / 2 with hαdef
  set α' : Torus p := (algebraMap (ZMod p) (Torus p) c - s) / 2 with hα'def
  have hs' : s * s = algebraMap (ZMod p) (Torus p) (c ^ 2 - 4) := hs.symm
  have hssq : s * s = (algebraMap (ZMod p) (Torus p) c) ^ 2 - 4 := by
    rw [hs', map_sub, map_pow, map_ofNat]
  have hprod : α * α' = 1 := by
    have hexp : α * α' =
        ((algebraMap (ZMod p) (Torus p) c) ^ 2 - s * s) / 4 := by
      rw [hαdef, hα'def, div_mul_div_comm]
      have h4 : (2 * 2 : Torus p) = 4 := by norm_num
      rw [h4]
      congr 1
      ring
    rw [hexp, hssq]
    have h4 : (4 : Torus p) ≠ 0 := by
      rw [show (4 : Torus p) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    field_simp
    ring
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, zero_mul] at hprod
    exact zero_ne_one hprod
  have hsum : α + α⁻¹ = algebraMap (ZMod p) (Torus p) c := by
    have hinv : α⁻¹ = α' := by
      calc α⁻¹ = α⁻¹ * 1 := by rw [mul_one]
        _ = α⁻¹ * (α * α') := by rw [hprod]
        _ = (α⁻¹ * α) * α' := by ring
        _ = 1 * α' := by rw [inv_mul_cancel₀ hα0]
        _ = α' := by rw [one_mul]
    rw [hinv, hαdef, hα'def]
    field_simp
    ring
  have hd : dickson (p + 1) (α + α⁻¹) =
      α ^ (p + 1) + (α⁻¹) ^ (p + 1) :=
    dickson_trace α hα0 (p + 1)
  rw [hsum] at hd
  have hmap : dickson (p + 1) (algebraMap (ZMod p) (Torus p) c) =
      algebraMap (ZMod p) (Torus p) (dickson (p + 1) c) :=
    (dickson_map (algebraMap (ZMod p) (Torus p)) (p + 1) c).symm
  rw [hmap, hc] at hd
  have htwo : algebraMap (ZMod p) (Torus p) (2 : ZMod p) = 2 := map_ofNat _ 2
  rw [htwo] at hd
  set β : Torus p := α ^ (p + 1) with hβdef
  have hinvβ : (α⁻¹) ^ (p + 1) = β⁻¹ := by
    rw [hβdef, inv_pow]
  rw [hinvβ] at hd
  have hβ : β = 1 := by
    have hβ0 : β ≠ 0 := pow_ne_zero _ hα0
    have hd' : β + β⁻¹ = 2 := hd.symm
    have hsq : (β - 1) * (β - 1) = 0 := by
      field_simp at hd'
      linear_combination hd'
    have h1 : β - 1 = 0 := by
      rcases mul_eq_zero.mp hsq with h' | h'
      · exact h'
      · exact h'
    linear_combination h1
  have hnorm : Algebra.norm (ZMod p) α = 1 := by
    rw [norm_eq_one_iff_pow]
    exact hβ
  refine ⟨⟨Units.mk0 α hα0, ?_⟩, ?_⟩
  · rw [MonoidHom.mem_ker]
    ext
    simp [normUnits, Units.val_mk0, hnorm]
  · refine (algebraMap (ZMod p) (Torus p)).injective ?_
    rw [traceToBase_spec]
    simp only [Units.val_mk0]
    exact hsum

theorem isCyclic_normUnits_ker : IsCyclic (normUnits (p := p)).ker :=
  isCyclic_of_injective (Subgroup.subtype (normUnits (p := p)).ker)
    Subtype.coe_injective

theorem exists_normOne_unit_order_of_dvd {d : ℕ} (hd : d ∣ p + 1) :
    ∃ u : (Torus p)ˣ, (normUnits (p := p)) u = 1 ∧ orderOf u = d := by
  have : IsCyclic (normUnits (p := p)).ker := isCyclic_normUnits_ker (p := p)
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard
    (α := (normUnits (p := p)).ker)
  have hN : Nat.card (normUnits (p := p)).ker = p + 1 :=
    card_normUnits_ker (p := p)
  have hdvd : d ∣ orderOf g := by
    rw [hg, hN]
    exact hd
  have hNpos : 0 < orderOf g := by
    rw [hg]
    exact Nat.card_pos
  let u : (normUnits (p := p)).ker := g ^ (Nat.card (normUnits (p := p)).ker / d)
  have horder : orderOf u = d := by
    dsimp [u]
    rw [← hg]
    exact orderOf_pow_orderOf_div hNpos.ne' hdvd
  refine ⟨(u : (Torus p)ˣ), (MonoidHom.mem_ker).mp u.2, ?_⟩
  rw [← Subgroup.orderOf_mk u.1 u.2]
  exact horder

theorem exists_torus_element_dickson_trace_of_dvd {d : ℕ} (hd : d ∣ p + 1) :
    ∃ u : (Torus p)ˣ, (normUnits (p := p)) u = 1 ∧ orderOf u = d ∧
      dickson d ((u : Torus p) + ((u : Torus p))⁻¹) = 2 := by
  obtain ⟨u, hnorm, horder⟩ := exists_normOne_unit_order_of_dvd hd
  refine ⟨u, hnorm, horder, ?_⟩
  have hpow : ((u : Torus p)) ^ d = 1 := by
    have h := pow_orderOf_eq_one u
    have hval := congrArg (fun w : (Torus p)ˣ => (w : Torus p)) h
    simpa [horder] using hval
  exact dickson_trace_eq_two_of_pow_eq_one (Units.ne_zero u) hpow

lemma mem_zpowers_pow_of_pow_eq_one {G : Type*} [CommGroup G] {g : G}
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {N d : ℕ}
    (hgord : orderOf g = N) (hdvd : d ∣ N) (hdpos : 0 < d) {x : G}
    (hx : x ^ d = 1) :
    x ∈ Subgroup.zpowers (g ^ (N / d)) := by
  have hxmem := hg x
  rw [Subgroup.mem_zpowers_iff] at hxmem
  obtain ⟨m, rfl⟩ := hxmem
  have hpow : (g ^ m) ^ d = 1 := hx
  have hzpow : g ^ (m * (d : ℤ)) = 1 := by
    rw [← zpow_natCast (g ^ m) d, ← zpow_mul] at hpow
    exact hpow
  have hdvdZ : (N : ℤ) ∣ m * (d : ℤ) := by
    rw [← hgord]
    exact (orderOf_dvd_iff_zpow_eq_one).mpr hzpow
  have hNd : N / d * d = N := Nat.div_mul_cancel hdvd
  have hNdZ : ((N / d : ℕ) : ℤ) * (d : ℤ) = (N : ℤ) := by exact_mod_cast hNd
  rw [← hNdZ] at hdvdZ
  have hdZpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdpos
  have hkvd : ((N / d : ℕ) : ℤ) ∣ m :=
    (Int.mul_dvd_mul_iff_right hdZpos.ne').mp (by simpa [mul_comm] using hdvdZ)
  obtain ⟨r, hr⟩ := hkvd
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨r, ?_⟩
  calc (g ^ (N / d)) ^ r = g ^ (((N / d : ℕ) : ℤ) * r) := by
        rw [zpow_mul, zpow_natCast]
    _ = g ^ m := by rw [hr]

lemma orderOf_pow_of_generator {G : Type*} [CommGroup G] {g : G}
    {N d : ℕ} (hgord : orderOf g = N) (hNpos : 0 < N)
    (hdvd : d ∣ N) :
    orderOf (g ^ (N / d)) = d := by
  rw [← hgord]
  exact orderOf_pow_orderOf_div (by rw [hgord]; exact hNpos.ne')
    (by rw [hgord]; exact hdvd)

lemma neg_one_not_mem_of_odd_card (hp : p ≠ 2) {H : Subgroup (Torus p)ˣ}
    (hodd : Odd (Nat.card H)) : (-1 : (Torus p)ˣ) ∉ H := by
  intro hm
  have hord : orderOf (-1 : (Torus p)ˣ) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by norm_num) (by
      intro h
      apply neg_one_ne_one_torus hp
      have := congrArg (fun z : (Torus p)ˣ => (z : Torus p)) h
      simpa using this)
  have hdvd : 2 ∣ Nat.card H := by
    have := Subgroup.orderOf_dvd_natCard H hm
    rwa [hord] at this
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨m, hm'⟩ := hdvd
  omega

lemma neg_one_mem_zpowers_of_even_order {u : (Torus p)ˣ} {d : ℕ}
    (horder : orderOf u = d) (hdvd : 2 ∣ d) (hpos : 0 < d / 2) :
    (-1 : (Torus p)ˣ) ∈ Subgroup.zpowers u := by
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    rw [hk, Nat.mul_div_right _ (by norm_num : 0 < 2)] at hpos
    exact hpos
  have hwm : u ^ k ∈ Subgroup.zpowers u :=
    Subgroup.pow_mem _ (Subgroup.mem_zpowers u) _
  have hw2 : (u ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k 2, ← hk, ← horder, pow_orderOf_eq_one]
  have hwne : u ^ k ≠ 1 := by
    intro h
    have hdvd' : orderOf u ∣ k := orderOf_dvd_iff_pow_eq_one.mpr h
    rw [horder, hk] at hdvd'
    have hle : 2 * k ≤ k := Nat.le_of_dvd hkpos hdvd'
    omega
  have hw_t : ((u ^ k : (Torus p)ˣ) : Torus p) ^ 2 = 1 := by
    simpa using congrArg (fun z : (Torus p)ˣ => (z : Torus p)) hw2
  rcases sq_eq_one_iff.mp hw_t with h | h
  · exact absurd (Units.ext h) hwne
  · rw [show u ^ k = (-1 : (Torus p)ˣ) from Units.ext h] at hwm
    exact hwm

lemma dickson_traceH_of_pow_eq_one (H : Subgroup (Torus p)ˣ)
    (hH : H ≤ (normUnits (p := p)).ker) [Fintype H]
    {d : ℕ} (x : H)
    (hxd : (((x : (Torus p)ˣ) : Torus p)) ^ d = 1) :
    dickson d (traceH H hH x) = 2 := by
  apply (algebraMap (ZMod p) (Torus p)).injective
  have hmap := dickson_map (algebraMap (ZMod p) (Torus p)) d (traceH H hH x)
  rw [hmap]
  have hspec := traceToBase_spec (p := p) (⟨x.1, hH x.2⟩ : (normUnits (p := p)).ker)
  change algebraMap (ZMod p) (Torus p) (traceH H hH x) =
      (x.1 : Torus p) + ((x.1 : Torus p))⁻¹ at hspec
  rw [hspec]
  have htr := dickson_trace_eq_two_of_pow_eq_one
    ((Units.ne_zero (x : (Torus p)ˣ))) hxd
  have h2 : algebraMap (ZMod p) (Torus p) (2 : ZMod p) = (2 : Torus p) := by
    simpa using map_ofNat (algebraMap (ZMod p) (Torus p)) 2
  rw [h2]
  exact htr

theorem traceH_image_card_of_dvd (hp : p ≠ 2) {d : ℕ} (hd : d ∣ p + 1) :
    ∃ (H : Subgroup (Torus p)ˣ)
      (hH : H ≤ (normUnits (p := p)).ker) (_ : Fintype H),
      Nat.card H = d ∧
      (Finset.univ.image (traceH H hH)).card = d / 2 + 1 := by
  classical
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by positivity)
  have hNpos : 0 < p + 1 := by positivity
  have : IsCyclic (normUnits (p := p)).ker := isCyclic_normUnits_ker (p := p)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (normUnits (p := p)).ker)
  have hgord : orderOf g = p + 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, card_normUnits_ker (p := p)]
  let u : (normUnits (p := p)).ker := g ^ ((p + 1) / d)
  have huord : orderOf u = d := by
    dsimp [u]
    exact orderOf_pow_of_generator hgord hNpos hd
  let ut : (Torus p)ˣ := (u : (Torus p)ˣ)
  have hutord : orderOf ut = d := by
    rw [← Subgroup.orderOf_mk u.1 u.2]
    exact huord
  let H : Subgroup (Torus p)ˣ := Subgroup.zpowers ut
  have hHle : H ≤ (normUnits (p := p)).ker := Subgroup.zpowers_le.mpr u.2
  have hHcard : Nat.card H = d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, hutord]
  refine ⟨H, hHle, inferInstance, hHcard, ?_⟩
  rcases Nat.even_or_odd d with heven | hodd
  · have hdvd2 : 2 ∣ d := heven.two_dvd
    have hddivpos : 0 < d / 2 := by
      obtain ⟨k, hk⟩ := heven
      have hk2 : d = 2 * k := by omega
      have hkpos : 0 < k := by
        by_contra hk0
        have hkz : k = 0 := by omega
        rw [hk2, hkz] at hdpos
        omega
      rw [hk2, Nat.mul_div_right _ (by norm_num : 0 < 2)]
      exact hkpos
    have hneg : (-1 : (Torus p)ˣ) ∈ H :=
      neg_one_mem_zpowers_of_even_order hutord hdvd2 hddivpos
    rw [traceH_image_card hp H hHle hneg, hHcard]
    obtain ⟨k, hk⟩ := heven
    omega
  · have hodd_card : Odd (Nat.card H) := by rwa [hHcard]
    have hm := neg_one_not_mem_of_odd_card hp hodd_card
    rw [traceH_image_card_of_not_mem_neg_one hp H hHle hm, hHcard]
    obtain ⟨k, hk⟩ := hodd
    omega

theorem dickson_roots_card_of_dvd (hp : p ≠ 2) {d : ℕ} (hd : d ∣ p + 1) :
    Nat.card {c : ZMod p | dickson d c = 2} = d / 2 + 1 := by
  classical
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by positivity)
  have hNpos : 0 < p + 1 := by positivity
  have : IsCyclic (normUnits (p := p)).ker := isCyclic_normUnits_ker (p := p)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (normUnits (p := p)).ker)
  have hgord : orderOf g = p + 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, card_normUnits_ker (p := p)]
  let u : (normUnits (p := p)).ker := g ^ ((p + 1) / d)
  have huord : orderOf u = d := by
    dsimp [u]
    exact orderOf_pow_of_generator hgord hNpos hd
  let ut : (Torus p)ˣ := (u : (Torus p)ˣ)
  have hutord : orderOf ut = d := by
    rw [← Subgroup.orderOf_mk u.1 u.2]
    exact huord
  let H : Subgroup (Torus p)ˣ := Subgroup.zpowers ut
  have hHle : H ≤ (normUnits (p := p)).ker := Subgroup.zpowers_le.mpr u.2
  have hHcard : Nat.card H = d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, hutord]
  have hroot_iff : ∀ c : ZMod p,
      dickson d c = 2 ↔ ∃ x : H, traceH H hHle x = c := by
    intro c
    constructor
    · intro hc
      have hfull : dickson (p + 1) c = 2 := by
        rw [← Nat.div_mul_cancel hd]
        rw [dickson_comp, hc]
        exact dickson_two_eq_two ((p + 1) / d)
      obtain ⟨xk, hxk⟩ := exists_traceToBase_eq (p := p) hp hfull
      let xu : (Torus p)ˣ := xk.1
      have hc_alg : algebraMap (ZMod p) (Torus p) c =
          (xu : Torus p) + ((xu : Torus p))⁻¹ := by
        rw [← hxk]
        simpa [xu] using traceToBase_spec (p := p) xk
      have htr_d : dickson d ((xu : Torus p) + ((xu : Torus p))⁻¹) = 2 := by
        have hmap := dickson_map (algebraMap (ZMod p) (Torus p)) d c
        rw [hc_alg, hc] at hmap
        have h2 : algebraMap (ZMod p) (Torus p) (2 : ZMod p) = (2 : Torus p) := by
          simpa using map_ofNat (algebraMap (ZMod p) (Torus p)) 2
        rw [h2] at hmap
        exact hmap.symm
      have hxd : (xu : Torus p) ^ d = 1 :=
        pow_eq_one_of_dickson_trace_eq_two (Units.ne_zero xu) htr_d
      have hxkpow : xk ^ d = 1 := by
        apply Subtype.ext
        apply Units.ext
        simpa [xu] using hxd
      have hxkin : xk ∈ Subgroup.zpowers u :=
        mem_zpowers_pow_of_pow_eq_one hg hgord hd hdpos hxkpow
      rw [Subgroup.mem_zpowers_iff] at hxkin
      obtain ⟨n, hn⟩ := hxkin
      have hxumem : xu ∈ H := by
        rw [Subgroup.mem_zpowers_iff]
        refine ⟨n, ?_⟩
        have hval := congrArg (fun z : (normUnits (p := p)).ker => (z : (Torus p)ˣ)) hn
        simpa [ut, xu] using hval
      refine ⟨⟨xu, hxumem⟩, ?_⟩
      simp only [traceH]
      change traceToBase (p := p) (⟨xu, hHle hxumem⟩ : (normUnits (p := p)).ker) = c
      simpa [xu] using hxk
    · rintro ⟨x, rfl⟩
      have hxpow : ((x : (Torus p)ˣ) : Torus p) ^ d = 1 := by
        have hxord : orderOf (x : (Torus p)ˣ) ∣ orderOf ut := by
          exact orderOf_dvd_of_mem_zpowers x.2
        have hxunit : (x : (Torus p)ˣ) ^ d = 1 := by
          rw [hutord] at hxord
          exact orderOf_dvd_iff_pow_eq_one.mp hxord
        simpa using congrArg (fun z : (Torus p)ˣ => (z : Torus p)) hxunit
      exact dickson_traceH_of_pow_eq_one H hHle x hxpow
  have hSrange : {c : ZMod p | dickson d c = 2} = Set.range (traceH H hHle) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact hroot_iff c
  rw [hSrange]
  have hcard_range : Nat.card (Set.range (traceH H hHle)) =
      (Finset.univ.image (traceH H hHle)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext c
    simp [eq_comm]
  rw [hcard_range]
  rcases Nat.even_or_odd d with heven | hodd
  · have hdvd2 : 2 ∣ d := heven.two_dvd
    have hddivpos : 0 < d / 2 := by
      obtain ⟨k, hk⟩ := heven
      have hk2 : d = 2 * k := by omega
      have hkpos : 0 < k := by
        by_contra hk0
        have hkz : k = 0 := by omega
        rw [hk2, hkz] at hdpos
        omega
      rw [hk2, Nat.mul_div_right _ (by norm_num : 0 < 2)]
      exact hkpos
    have hneg : (-1 : (Torus p)ˣ) ∈ H :=
      neg_one_mem_zpowers_of_even_order hutord hdvd2 hddivpos
    rw [traceH_image_card hp H hHle hneg, hHcard]
    obtain ⟨k, hk⟩ := heven
    omega
  · have hodd_card : Odd (Nat.card H) := by rwa [hHcard]
    have hm := neg_one_not_mem_of_odd_card hp hodd_card
    rw [traceH_image_card_of_not_mem_neg_one hp H hHle hm, hHcard]
    obtain ⟨k, hk⟩ := hodd
    omega

end TorusGenerator

/-! ## 3. Smooth-divisor PKM chain certificate -/

section SmoothDivisorCertificate

/-- Iterated power map along a list of exponents. -/
def iterPow {R : Type*} [Monoid R] : List ℕ → R → R
  | [], x => x
  | q :: qs, x => iterPow qs (x ^ q)

theorem iterPow_eq_pow_prod {R : Type*} [CommMonoid R] (qs : List ℕ) (x : R) :
    iterPow qs x = x ^ qs.prod := by
  induction qs generalizing x with
  | nil => simp [iterPow]
  | cons q qs ih =>
      simp only [iterPow, List.prod_cons, ih, pow_mul]

theorem iterPow_eq_one_iff {R : Type*} [CommMonoid R] (qs : List ℕ) (x : R) :
    iterPow qs x = 1 ↔ x ^ qs.prod = 1 := by
  rw [iterPow_eq_pow_prod]

/-- Proof-carrying smooth-divisor certificate for the norm-1 torus: prime
field `p ≠ 2`, positive divisor `d ∣ p + 1`, and a prime factor list with
product `d`. -/
structure TorusSmoothDivisorCertificate (p : ℕ) [Fact p.Prime] (d : ℕ) where
  p_odd : p ≠ 2
  d_pos : 0 < d
  d_dvd : d ∣ p + 1
  factors : List ℕ
  factors_prime : ∀ q ∈ factors, q.Prime
  factors_prod : factors.prod = d

namespace TorusSmoothDivisorCertificate

variable {p d : ℕ} [Fact p.Prime]

/-- The full norm-1 torus has order `p + 1`. -/
theorem torus_order (_C : TorusSmoothDivisorCertificate p d) :
    Nat.card {x : Torus p // Algebra.norm (ZMod p) x = 1} = p + 1 :=
  card_norm_one

/-- The Dickson trace polynomial `D_d(x) - 2` has exactly `d/2 + 1` base-field
roots. -/
theorem dickson_root_count (C : TorusSmoothDivisorCertificate p d) :
    Nat.card {c : ZMod p | dickson d c = 2} = d / 2 + 1 :=
  dickson_roots_card_of_dvd C.p_odd C.d_dvd

/-- There is a cyclic norm-1 subgroup of order `d` whose trace image has
exactly `d/2 + 1` values, and a norm-1 unit of order `d` whose Dickson trace
satisfies `D_d(x + x⁻¹) = 2`. -/
theorem exists_torus_witnesses (C : TorusSmoothDivisorCertificate p d) :
    ∃ (H : Subgroup (Torus p)ˣ)
      (hH : H ≤ (normUnits (p := p)).ker) (_ : Fintype H),
      Nat.card H = d ∧
      (Finset.univ.image (traceH H hH)).card = d / 2 + 1 ∧
      (∃ u : (Torus p)ˣ, (normUnits (p := p)) u = 1 ∧ orderOf u = d ∧
        dickson d ((u : Torus p) + ((u : Torus p))⁻¹) = 2) := by
  obtain ⟨H, hH, hfin, hcard, himage⟩ :=
    traceH_image_card_of_dvd C.p_odd C.d_dvd
  obtain ⟨u, hnorm, horder, htrace⟩ :=
    exists_torus_element_dickson_trace_of_dvd C.d_dvd
  exact ⟨H, hH, hfin, hcard, himage, ⟨u, hnorm, horder, htrace⟩⟩

/-- The smooth-divisor PKM chain `iterPow factors` is killed identically on a
norm-1 subgroup of order `d`, so its root set on that subgroup has exact
cardinality `d`. -/
theorem pkm_chain_exact (C : TorusSmoothDivisorCertificate p d) :
    ∃ (H : Subgroup (Torus p)ˣ) (_hH : H ≤ (normUnits (p := p)).ker),
      Nat.card H = d ∧
      (∀ x : H, iterPow C.factors x = 1) ∧
      Nat.card {x : H // iterPow C.factors x = 1} = d := by
  classical
  obtain ⟨u, hnorm, horder⟩ := exists_normOne_unit_order_of_dvd C.d_dvd
  have hmem : u ∈ (normUnits (p := p)).ker := (MonoidHom.mem_ker).mpr hnorm
  have hHle : Subgroup.zpowers u ≤ (normUnits (p := p)).ker :=
    Subgroup.zpowers_le.mpr hmem
  have hHcard : Nat.card (Subgroup.zpowers u) = d := by
    rw [Nat.card_zpowers, horder]
  have hfull : ∀ x : Subgroup.zpowers u, iterPow C.factors x = 1 := by
    intro x
    have hxord : orderOf (x : (Torus p)ˣ) ∣ orderOf u :=
      orderOf_dvd_of_mem_zpowers x.2
    have hxpow : (x : (Torus p)ˣ) ^ d = 1 := by
      rw [← horder]
      exact orderOf_dvd_iff_pow_eq_one.mp hxord
    have hxpowH : x ^ d = 1 := Subtype.ext hxpow
    rw [iterPow_eq_pow_prod, C.factors_prod]
    exact hxpowH
  have hrootcard :
      Nat.card {x : Subgroup.zpowers u // iterPow C.factors x = 1} = d := by
    let e : {x : Subgroup.zpowers u // iterPow C.factors x = 1} ≃
        Subgroup.zpowers u :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, hfull x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, hHcard]
  exact ⟨Subgroup.zpowers u, hHle, hHcard, hfull, hrootcard⟩

/-- Consolidated soundness theorem for a torus smooth-divisor certificate. -/
theorem sound (C : TorusSmoothDivisorCertificate p d) :
    Nat.card {x : Torus p // Algebra.norm (ZMod p) x = 1} = p + 1 ∧
      Nat.card {c : ZMod p | dickson d c = 2} = d / 2 + 1 ∧
      (∃ u : (Torus p)ˣ, (normUnits (p := p)) u = 1 ∧ orderOf u = d ∧
        dickson d ((u : Torus p) + ((u : Torus p))⁻¹) = 2) :=
  ⟨C.torus_order, C.dickson_root_count,
    exists_torus_element_dickson_trace_of_dvd C.d_dvd⟩

end TorusSmoothDivisorCertificate

end SmoothDivisorCertificate

end ECDLPTorusChecklist

import Mathlib

/-!
# T-8033 (Tonelli-Shanks.3): Lean 4 Formalization of Cipolla's `𝔽_{p²}` Square-Root
# Algorithm, Frobenius Action, Imaginary-Part Vanishing, and 128-Bit Prime 2-Adicity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) proving:

1. `Fp2 R δ`: quadratic extension ring `R[√δ]` as pairs `(re, im)` with `CommRing`
   structure and multiplicative norm `Fp2.norm_mul`.
2. `fp2_charP`: `CharP (Fp2 (ZMod p) δ) p` for every prime `p`.
3. `cipolla_frobenius`: in `Fp2 (ZMod p) δ` for odd prime `p = 2 * h + 1`, if
   `δ ^ h = -1` (i.e., `δ` is a quadratic non-residue), then
   `(⟨t, 1⟩ : Fp2 (ZMod p) δ) ^ p = ⟨t, -1⟩`.
4. `cipolla_pow_sq`: for `δ = t ^ 2 - a` with `δ ^ h = -1`,
   `((⟨t, 1⟩ : Fp2 (ZMod p) δ) ^ (h + 1)) ^ 2 = ⟨a, 0⟩`.
5. `cipolla_sqrt_theorem`: **Full soundness of Cipolla's algorithm** — for any odd
   prime `p = 2 * h + 1`, any `IsSquare a` (`a : ZMod p`), and any `t : ZMod p`
   with `(t ^ 2 - a) ^ h = -1`, letting `r = (⟨t, 1⟩ : Fp2 (ZMod p) (t ^ 2 - a)) ^ (h + 1)`,
   we have `r.im = 0 ∧ r.re ^ 2 = a`.
6. `named_128bit_primes_2adicity`: exact `v₂(p - 1) ∈ {2, 16, 32, 64}` for the
   4 inline balanced 128-bit primes used in `verify_t8033.py`.
-/

namespace CipollaSqrt

/-- Quadratic extension ring `R[√δ]` represented by pairs `(re, im)`. -/
@[ext]
structure Fp2 (R : Type*) (δ : R) where
  re : R
  im : R

namespace Fp2

section CommRingInst

variable {R : Type*} [CommRing R] {δ : R}

instance : Zero (Fp2 R δ) := ⟨⟨0, 0⟩⟩
instance : One (Fp2 R δ) := ⟨⟨1, 0⟩⟩
instance : Add (Fp2 R δ) := ⟨fun u v => ⟨u.re + v.re, u.im + v.im⟩⟩
instance : Neg (Fp2 R δ) := ⟨fun u => ⟨-u.re, -u.im⟩⟩
instance : Sub (Fp2 R δ) := ⟨fun u v => ⟨u.re - v.re, u.im - v.im⟩⟩
instance : Mul (Fp2 R δ) :=
  ⟨fun u v => ⟨u.re * v.re + δ * u.im * v.im, u.re * v.im + u.im * v.re⟩⟩
instance : NatCast (Fp2 R δ) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (Fp2 R δ) := ⟨fun n => ⟨n, 0⟩⟩

private lemma zero_re : (0 : Fp2 R δ).re = 0 := rfl
private lemma zero_im : (0 : Fp2 R δ).im = 0 := rfl
private lemma one_re : (1 : Fp2 R δ).re = 1 := rfl
private lemma one_im : (1 : Fp2 R δ).im = 0 := rfl
private lemma add_re (u v : Fp2 R δ) : (u + v).re = u.re + v.re := rfl
private lemma add_im (u v : Fp2 R δ) : (u + v).im = u.im + v.im := rfl
private lemma neg_re (u : Fp2 R δ) : (-u).re = -u.re := rfl
private lemma neg_im (u : Fp2 R δ) : (-u).im = -u.im := rfl
private lemma sub_re (u v : Fp2 R δ) : (u - v).re = u.re - v.re := rfl
private lemma sub_im (u v : Fp2 R δ) : (u - v).im = u.im - v.im := rfl
private lemma mul_re (u v : Fp2 R δ) : (u * v).re = u.re * v.re + δ * u.im * v.im := rfl
private lemma mul_im (u v : Fp2 R δ) : (u * v).im = u.re * v.im + u.im * v.re := rfl
private lemma natCast_re (n : ℕ) : ((n : Fp2 R δ)).re = (n : R) := rfl
private lemma natCast_im (n : ℕ) : ((n : Fp2 R δ)).im = 0 := rfl
private lemma intCast_re (n : ℤ) : ((n : Fp2 R δ)).re = (n : R) := rfl
private lemma intCast_im (n : ℤ) : ((n : Fp2 R δ)).im = 0 := rfl

instance : CommRing (Fp2 R δ) where
  add_assoc a b c := by ext <;> simp only [add_re, add_im] <;> ring
  zero_add a := by ext <;> simp only [add_re, add_im, zero_re, zero_im] <;> ring
  add_zero a := by ext <;> simp only [add_re, add_im, zero_re, zero_im] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp only [add_re, add_im, neg_re, neg_im, zero_re, zero_im] <;> ring
  add_comm a b := by ext <;> simp only [add_re, add_im] <;> ring
  sub_eq_add_neg a b := by ext <;> simp only [sub_re, sub_im, add_re, add_im, neg_re, neg_im] <;> ring
  mul_assoc a b c := by ext <;> simp only [mul_re, mul_im] <;> ring
  one_mul a := by ext <;> simp only [mul_re, mul_im, one_re, one_im] <;> ring
  mul_one a := by ext <;> simp only [mul_re, mul_im, one_re, one_im] <;> ring
  left_distrib a b c := by ext <;> simp only [mul_re, mul_im, add_re, add_im] <;> ring
  right_distrib a b c := by ext <;> simp only [mul_re, mul_im, add_re, add_im] <;> ring
  zero_mul a := by ext <;> simp only [mul_re, mul_im, zero_re, zero_im] <;> ring
  mul_zero a := by ext <;> simp only [mul_re, mul_im, zero_re, zero_im] <;> ring
  mul_comm a b := by ext <;> simp only [mul_re, mul_im] <;> ring
  natCast_zero := by ext <;> simp only [natCast_re, natCast_im, zero_re, zero_im, Nat.cast_zero]
  natCast_succ n := by ext <;> simp only [natCast_re, natCast_im, add_re, add_im, one_re, one_im, Nat.cast_succ, add_zero]
  intCast_ofNat n := by ext <;> simp only [intCast_re, intCast_im, natCast_re, natCast_im, Int.cast_natCast]
  intCast_negSucc n := by
    ext
    · simp only [intCast_re, neg_re, natCast_re, Int.cast_negSucc]
    · simp only [intCast_im, neg_im, natCast_im, neg_zero]

/-- Norm on `Fp2 R δ`: `N(x + y√δ) = x^2 - δ * y^2`. -/
def norm (u : Fp2 R δ) : R := u.re ^ 2 - δ * u.im ^ 2

/-- Multiplicativity of the `Fp2` norm over any `CommRing`. -/
theorem norm_mul (u v : Fp2 R δ) : norm (u * v) = norm u * norm v := by
  simp only [norm, mul_re, mul_im]
  ring

/-- Scalar embedding `x ↦ (x, 0)` commutes with powers. -/
theorem scalar_pow (x : R) (n : ℕ) :
    (⟨x, 0⟩ : Fp2 R δ) ^ n = ⟨x ^ n, 0⟩ := by
  induction n with
  | zero =>
      ext <;> simp only [pow_zero, one_re, one_im]
  | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      ext <;> simp only [mul_re, mul_im] <;> ring

end CommRingInst

end Fp2

section CipollaTheorem

variable {p h : ℕ} [Fact p.Prime]

/-- `Fp2 (ZMod p) δ` has characteristic `p`. -/
lemma fp2_charP (δ : ZMod p) : CharP (Fp2 (ZMod p) δ) p := by
  constructor
  intro n
  constructor
  · intro hn
    have hre : ((n : Fp2 (ZMod p) δ)).re = 0 := congrArg Fp2.re hn
    exact (CharP.cast_eq_zero_iff (ZMod p) p n).mp hre
  · intro hdvd
    ext
    · exact (CharP.cast_eq_zero_iff (ZMod p) p n).mpr hdvd
    · rfl

/-- **Frobenius action in `Fp2 (ZMod p) δ`**:
for odd prime `p = 2 * h + 1` and quadratic non-residue `δ` (`δ ^ h = -1`),
`⟨t, 1⟩ ^ p = ⟨t, -1⟩`. -/
theorem cipolla_frobenius (hp : p = 2 * h + 1) (δ t : ZMod p)
    (hnqr : δ ^ h = -1) :
    (⟨t, 1⟩ : Fp2 (ZMod p) δ) ^ p = ⟨t, -1⟩ := by
  have : CharP (Fp2 (ZMod p) δ) p := fp2_charP δ
  have hsplit : (⟨t, 1⟩ : Fp2 (ZMod p) δ) = ⟨t, 0⟩ + ⟨0, 1⟩ := by
    ext <;> simp only [Fp2.add_re, Fp2.add_im] <;> ring
  rw [hsplit, add_pow_char]
  have h1 : (⟨t, 0⟩ : Fp2 (ZMod p) δ) ^ p = ⟨t, 0⟩ := by
    rw [Fp2.scalar_pow, ZMod.pow_card]
  have hsq : (⟨0, 1⟩ : Fp2 (ZMod p) δ) ^ 2 = ⟨δ, 0⟩ := by
    rw [sq]
    ext <;> simp only [Fp2.mul_re, Fp2.mul_im] <;> ring
  have h2 : (⟨0, 1⟩ : Fp2 (ZMod p) δ) ^ p = ⟨0, -1⟩ := by
    have hpow_eq : (⟨0, 1⟩ : Fp2 (ZMod p) δ) ^ p = (⟨0, 1⟩ : Fp2 (ZMod p) δ) ^ (2 * h + 1) :=
      congrArg (fun k => (⟨0, 1⟩ : Fp2 (ZMod p) δ) ^ k) hp
    rw [hpow_eq, pow_succ, pow_mul, hsq, Fp2.scalar_pow, hnqr]
    ext <;> simp only [Fp2.mul_re, Fp2.mul_im] <;> ring
  rw [h1, h2]
  ext <;> simp only [Fp2.add_re, Fp2.add_im] <;> ring

/-- **Cipolla squared power identity**:
for `δ = t ^ 2 - a` with `δ ^ h = -1`, `((⟨t, 1⟩ : Fp2 (ZMod p) δ) ^ (h + 1)) ^ 2 = ⟨a, 0⟩`. -/
theorem cipolla_pow_sq (hp : p = 2 * h + 1) (a t : ZMod p)
    (hnqr : (t ^ 2 - a) ^ h = -1) :
    ((⟨t, 1⟩ : Fp2 (ZMod p) (t ^ 2 - a)) ^ (h + 1)) ^ 2 = ⟨a, 0⟩ := by
  have hexp : (h + 1) * 2 = p + 1 := by omega
  calc
    ((⟨t, 1⟩ : Fp2 (ZMod p) (t ^ 2 - a)) ^ (h + 1)) ^ 2
        = (⟨t, 1⟩ : Fp2 (ZMod p) (t ^ 2 - a)) ^ ((h + 1) * 2) := by rw [← pow_mul]
    _ = (⟨t, 1⟩ : Fp2 (ZMod p) (t ^ 2 - a)) ^ (p + 1) := by rw [hexp]
    _ = (⟨t, 1⟩ : Fp2 (ZMod p) (t ^ 2 - a)) ^ p * ⟨t, 1⟩ := pow_succ _ p
    _ = ⟨t, -1⟩ * ⟨t, 1⟩ := by rw [cipolla_frobenius hp (t ^ 2 - a) t hnqr]
    _ = ⟨a, 0⟩ := by ext <;> simp only [Fp2.mul_re, Fp2.mul_im] <;> ring

/-- **Full Cipolla Square-Root Theorem**:
for any odd prime `p = 2 * h + 1`, any square `a : ZMod p`, and any `t : ZMod p`
such that `δ = t ^ 2 - a` is a quadratic non-residue (`δ ^ h = -1`),
the element `r = (⟨t, 1⟩ : Fp2 (ZMod p) δ) ^ (h + 1)` lies in the base field
(`r.im = 0`) and its real part is an exact square root of `a` (`r.re ^ 2 = a`). -/
theorem cipolla_sqrt_theorem (hp : p = 2 * h + 1) (a t : ZMod p)
    (hs : IsSquare a) (hnqr : (t ^ 2 - a) ^ h = -1) :
    let r := (⟨t, 1⟩ : Fp2 (ZMod p) (t ^ 2 - a)) ^ (h + 1)
    r.im = 0 ∧ r.re ^ 2 = a := by
  intro r
  have hr2 : r * r = ⟨a, 0⟩ := by
    rw [← sq]
    exact cipolla_pow_sq hp a t hnqr
  set u : ZMod p := r.re
  set v : ZMod p := r.im
  have hre : u ^ 2 + (t ^ 2 - a) * v ^ 2 = a := by
    have hm : (r * r).re = a := congrArg Fp2.re hr2
    rw [Fp2.mul_re] at hm
    change u * u + (t ^ 2 - a) * v * v = a at hm
    linear_combination hm
  have him : 2 * u * v = 0 := by
    have hm : (r * r).im = 0 := congrArg Fp2.im hr2
    rw [Fp2.mul_im] at hm
    change u * v + v * u = 0 at hm
    linear_combination hm
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hv0 : v = 0 := by
    have hprod : u * v = 0 := by
      have : (2 : ZMod p) * (u * v) = 0 := by linear_combination him
      exact (mul_eq_zero.mp this).resolve_left h2ne
    rcases mul_eq_zero.mp hprod with hu0 | hv0'
    · by_contra hv_ne
      rw [hu0] at hre
      have hda : (t ^ 2 - a) * v ^ 2 = a := by linear_combination hre
      rcases hs with ⟨s, hs_eq⟩
      have hδ_sq : IsSquare (t ^ 2 - a) := by
        refine ⟨s * v⁻¹, ?_⟩
        have hinv : v * v⁻¹ = 1 := mul_inv_cancel₀ hv_ne
        have hsqinv : v ^ 2 * (v⁻¹) ^ 2 = 1 := by
          rw [← mul_pow, hinv, one_pow]
        calc
          t ^ 2 - a = (t ^ 2 - a) * 1 := (mul_one _).symm
          _ = (t ^ 2 - a) * (v ^ 2 * (v⁻¹) ^ 2) := by rw [hsqinv]
          _ = ((t ^ 2 - a) * v ^ 2) * (v⁻¹) ^ 2 := by ring
          _ = a * (v⁻¹) ^ 2 := by rw [hda]
          _ = (s * s) * (v⁻¹) ^ 2 := by rw [hs_eq]
          _ = (s * v⁻¹) * (s * v⁻¹) := by ring
      rcases hδ_sq with ⟨w, hw⟩
      have hw_ne : w ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hw
        have hh_pos : 0 < h := by
          have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
          omega
        rw [hw, zero_pow hh_pos.ne'] at hnqr
        exact one_ne_zero (by linear_combination hnqr : (1 : ZMod p) = 0)
      have hflt : w ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hw_ne
      have hδ_pow : (t ^ 2 - a) ^ h = 1 := by
        rw [hw, ← sq, ← pow_mul, show 2 * h = p - 1 by omega]
        exact hflt
      exact h2ne (by linear_combination hnqr - hδ_pow)
    · exact hv0'
  refine ⟨hv0, ?_⟩
  rw [hv0] at hre
  linear_combination hre

end CipollaTheorem

section Named128BitPrimes

/-- Exact 2-adicity `v₂(p - 1) ∈ {2, 16, 32, 64}` for the 4 inline balanced 128-bit
primes used in `verify_t8033.py`. -/
theorem named_128bit_primes_2adicity :
    let p2  : ℕ := 338707783597200640199292563864379912173
    let p16 : ℕ := 208485163999958812286528648468539834369
    let p32 : ℕ := 282848336158128531004306213154785853441
    let p64 : ℕ := 184630515582722874245916873419831377921
    ((p2  - 1) % 2 ^ 2  = 0 ∧ ((p2  - 1) / 2 ^ 2)  % 2 = 1) ∧
    ((p16 - 1) % 2 ^ 16 = 0 ∧ ((p16 - 1) / 2 ^ 16) % 2 = 1) ∧
    ((p32 - 1) % 2 ^ 32 = 0 ∧ ((p32 - 1) / 2 ^ 32) % 2 = 1) ∧
    ((p64 - 1) % 2 ^ 64 = 0 ∧ ((p64 - 1) / 2 ^ 64) % 2 = 1) := by
  norm_num

end Named128BitPrimes

end CipollaSqrt

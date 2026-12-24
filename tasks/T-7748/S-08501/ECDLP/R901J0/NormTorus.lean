import Mathlib

/-!
# T-7748 (R901): Norm-Torus Cube-Root Identities & Homomorphism Obstruction on j = 0 Curves

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R901J0`:
For prime `p ≡ 1 (mod 3)`, non-square `b : ZMod p`, explicit quadratic extension
`Fp2 p b = F_p[s] / (s^2 - b)`, and `j = 0` curve `E_b : y^2 = x^3 + b`:

- **(i)** Explicit `Field (Fp2 p b)` of cardinality `p^2` and characteristic `p`; quadratic
  Frobenius `z ↦ z^p` fixes `F_p`, sends `s ↦ -s`, equals conjugation `⟨z.re, -z.im⟩`;
  multiplicative norm `N(z) = z * z^p` satisfies `N(y + s) = y^2 - s^2 = x^3`.
- **(ii)** For every affine `(x, y)` on `y^2 = x^3 + b`, `x ≠ 0`, `y + s` and `y - s` are
  nonzero and distinct, and `y + s` (and `y - s`) are cubes in `(Fp2 p b)ˣ`, proved via the
  explicit quotient-kernel argument using `N(y + s) = x^3` and `gcd(3, p + 1) = 1`.
- **(iii)** Exact six-root factorization of `T^6 - 2*y*T^3 + x^3` over `Fp2 p b`: its roots
  are precisely `{w, ζ*w, ζ^2*w, w', ζ*w', ζ^2*w'}` (all 6 pairwise distinct) where `w^3 = y + s`,
  `(w')^3 = y - s`, and `ζ` is a primitive cube root of unity (`ζ^2 + ζ + 1 = 0`).
- **(iv)** Exact Hasse coprimality theorem: for prime `p ≡ 1 (mod 3)` and prime `r > 3` with
  `r = p + 1 - t` and `t^2 ≤ 4*p`, `Nat.Coprime r (p^2 - 1)` holds whenever `13 < p` (and in
  fact iff `¬(p = 13 ∧ r = 7)`, where `p = 13, b = 6, t = 7, r = 7` is the unique small exception
  with `7 ∣ 13 + 1`); consequently every group homomorphism from any finite group `E` of order `r`
  into `(Fp2 p b)ˣ`, into the norm-one torus `normOneTorus p b`, or into `(Fp2 p b)ˣ ⧸ mu3Subgroup p b`
  is identically trivial.
-/

namespace ECDLP.R901J0

open Polynomial

/-- Explicit quadratic extension `F_p[s] / (s^2 - b)` represented as pairs `(re, im)` for
`re + im * s`. -/
@[ext]
structure Fp2 (p : ℕ) (b : ZMod p) where
  re : ZMod p
  im : ZMod p
deriving DecidableEq

namespace Fp2

variable {p : ℕ} {b : ZMod p}

/-- Canonical embedding `F_p → Fp2 p b`. -/
def embed (a : ZMod p) : Fp2 p b := ⟨a, 0⟩

/-- Generator `s` satisfying `s^2 = embed b`. -/
def s : Fp2 p b := ⟨0, 1⟩

/-- Algebraic conjugation `a + c*s ↦ a - c*s`. -/
def conj (z : Fp2 p b) : Fp2 p b := ⟨z.re, -z.im⟩

/-- Base-field norm value `a^2 - b*c^2 ∈ ZMod p`. -/
def normVal (z : Fp2 p b) : ZMod p := z.re ^ 2 - b * z.im ^ 2

instance : Zero (Fp2 p b) := ⟨⟨0, 0⟩⟩
instance : One (Fp2 p b) := ⟨⟨1, 0⟩⟩
instance : Add (Fp2 p b) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg (Fp2 p b) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub (Fp2 p b) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul (Fp2 p b) :=
  ⟨fun z w => ⟨z.re * w.re + b * z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
instance : NatCast (Fp2 p b) := ⟨fun n => ⟨(n : ZMod p), 0⟩⟩
instance : IntCast (Fp2 p b) := ⟨fun n => ⟨(n : ZMod p), 0⟩⟩

@[simp] lemma zero_re : (0 : Fp2 p b).re = 0 := rfl
@[simp] lemma zero_im : (0 : Fp2 p b).im = 0 := rfl
@[simp] lemma one_re : (1 : Fp2 p b).re = 1 := rfl
@[simp] lemma one_im : (1 : Fp2 p b).im = 0 := rfl
@[simp] lemma add_re (z w : Fp2 p b) : (z + w).re = z.re + w.re := rfl
@[simp] lemma add_im (z w : Fp2 p b) : (z + w).im = z.im + w.im := rfl
@[simp] lemma neg_re (z : Fp2 p b) : (-z).re = -z.re := rfl
@[simp] lemma neg_im (z : Fp2 p b) : (-z).im = -z.im := rfl
@[simp] lemma sub_re (z w : Fp2 p b) : (z - w).re = z.re - w.re := rfl
@[simp] lemma sub_im (z w : Fp2 p b) : (z - w).im = z.im - w.im := rfl
@[simp] lemma mul_re (z w : Fp2 p b) : (z * w).re = z.re * w.re + b * z.im * w.im := rfl
@[simp] lemma mul_im (z w : Fp2 p b) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] lemma natCast_re (n : ℕ) : ((n : Fp2 p b)).re = (n : ZMod p) := rfl
@[simp] lemma natCast_im (n : ℕ) : ((n : Fp2 p b)).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : ((n : Fp2 p b)).re = (n : ZMod p) := rfl
@[simp] lemma intCast_im (n : ℤ) : ((n : Fp2 p b)).im = 0 := rfl
@[simp] lemma embed_re (a : ZMod p) : (embed (b := b) a).re = a := rfl
@[simp] lemma embed_im (a : ZMod p) : (embed (b := b) a).im = 0 := rfl
@[simp] lemma s_re : (s (p := p) (b := b)).re = 0 := rfl
@[simp] lemma s_im : (s (p := p) (b := b)).im = 1 := rfl
@[simp] lemma conj_re (z : Fp2 p b) : (conj z).re = z.re := rfl
@[simp] lemma conj_im (z : Fp2 p b) : (conj z).im = -z.im := rfl

instance instCommRing : CommRing (Fp2 p b) where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

/-- `embed` as a ring homomorphism `ZMod p →+* Fp2 p b`. -/
def embedHom : ZMod p →+* Fp2 p b where
  toFun := embed
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

lemma s_sq : (s (p := p) (b := b)) ^ 2 = embed b := by
  rw [sq]
  ext <;> simp

lemma decomp (z : Fp2 p b) : z = embed z.re + embed z.im * s := by
  ext <;> simp

lemma mul_conj (z : Fp2 p b) : z * conj z = embed (normVal z) := by
  ext <;> simp [normVal] <;> ring

lemma embed_pow (a : ZMod p) (n : ℕ) : (embed (b := b) a) ^ n = embed (a ^ n) := by
  change (embedHom (b := b) a) ^ n = embedHom (b := b) (a ^ n)
  exact ((embedHom (b := b)).map_pow a n).symm

lemma embed_add (a c : ZMod p) : embed (b := b) (a + c) = embed a + embed c :=
  (embedHom (b := b)).map_add a c

lemma embed_mul (a c : ZMod p) : embed (b := b) (a * c) = embed a * embed c :=
  (embedHom (b := b)).map_mul a c

lemma embed_sub (a c : ZMod p) : embed (b := b) (a - c) = embed a - embed c :=
  (embedHom (b := b)).map_sub a c

lemma embed_neg (a : ZMod p) : embed (b := b) (-a) = -embed a :=
  (embedHom (b := b)).map_neg a

lemma embed_zero : embed (b := b) (0 : ZMod p) = 0 :=
  (embedHom (b := b)).map_zero

lemma embed_one : embed (b := b) (1 : ZMod p) = 1 :=
  (embedHom (b := b)).map_one

/-- Explicit equivalence `Fp2 p b ≃ ZMod p × ZMod p`. -/
def equivProd : Fp2 p b ≃ ZMod p × ZMod p where
  toFun z := (z.re, z.im)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype [NeZero p] : Fintype (Fp2 p b) :=
  Fintype.ofEquiv (ZMod p × ZMod p) equivProd.symm

lemma card_fp2 [NeZero p] : Fintype.card (Fp2 p b) = p ^ 2 := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, ZMod.card, sq]

lemma charP_fp2 [Fact (Nat.Prime p)] : CharP (Fp2 p b) p := by
  constructor
  intro n
  constructor
  · intro hn
    have hre : ((n : Fp2 p b)).re = 0 := congrArg Fp2.re hn
    simp only [natCast_re] at hre
    exact (ZMod.natCast_eq_zero_iff n p).mp hre
  · intro hd
    ext
    · simp only [natCast_re, zero_re]
      exact (ZMod.natCast_eq_zero_iff n p).mpr hd
    · simp

/-- Non-square `b : ZMod p` implies `normVal z ≠ 0` for every `z ≠ 0`. -/
lemma normVal_ne_zero [Fact (Nat.Prime p)] (hb : ∀ u : ZMod p, u ^ 2 ≠ b)
    {z : Fp2 p b} (hz : z ≠ 0) : normVal z ≠ 0 := by
  intro h0
  by_cases him : z.im = 0
  · have hre : z.re ≠ 0 := by
      intro hr
      apply hz
      ext <;> simp [hr, him]
    have hre2 : z.re ^ 2 = 0 := by
      simpa [normVal, him] using h0
    rw [sq] at hre2
    exact hre (mul_self_eq_zero.mp hre2)
  · have hsq : (z.re * z.im⁻¹) ^ 2 = b := by
      have heq : z.re ^ 2 = b * z.im ^ 2 := sub_eq_zero.mp h0
      rw [mul_pow, heq]
      field_simp [him]
    exact hb (z.re * z.im⁻¹) hsq

/-- Canonical `Field (Fp2 p b)` instance extending `instCommRing` (zero diamond!) whenever
`p` is prime and `b` is a non-square in `ZMod p`. -/
noncomputable instance instField [Fact (Nat.Prime p)] [hb : Fact (∀ u : ZMod p, u ^ 2 ≠ b)] :
    Field (Fp2 p b) :=
  letI : Inv (Fp2 p b) := ⟨fun z => ⟨z.re * (normVal z)⁻¹, -z.im * (normVal z)⁻¹⟩⟩
  { instCommRing with
    inv := Inv.inv
    exists_pair_ne := ⟨0, 1, fun h => by
      have := congrArg Fp2.re h
      simp at this⟩
    mul_inv_cancel := fun z hz => by
      have hn : normVal z ≠ 0 := normVal_ne_zero hb.out hz
      ext
      · change z.re * (z.re * (normVal z)⁻¹) + b * z.im * (-z.im * (normVal z)⁻¹) = 1
        have h : z.re * (z.re * (normVal z)⁻¹) + b * z.im * (-z.im * (normVal z)⁻¹) =
            normVal z * (normVal z)⁻¹ := by
          simp only [normVal]; ring
        rw [h, mul_inv_cancel₀ hn]
      · change z.re * (-z.im * (normVal z)⁻¹) + z.im * (z.re * (normVal z)⁻¹) = 0
        ring
    inv_zero := by
      ext
      · change (0 : ZMod p) * (normVal (0 : Fp2 p b))⁻¹ = 0; simp
      · change -(0 : ZMod p) * (normVal (0 : Fp2 p b))⁻¹ = 0; simp
    nnqsmul := _
    qsmul := _ }

lemma card_units_fp2 [Fact (Nat.Prime p)] [Fact (∀ u : ZMod p, u ^ 2 ≠ b)] :
    Nat.card (Fp2 p b)ˣ = p ^ 2 - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_units, card_fp2]

end Fp2

/-! ### Part (i): Euler criterion, Frobenius conjugation `z ↦ z^p`, and norm `N(y+s) = x^3` -/

/-- Any prime `p ≡ 1 (mod 3)` satisfies `p ≥ 7` and `p` is odd. -/
lemma prime_ge_seven_of_mod3 (p : ℕ) (hp : Nat.Prime p) (hp3 : p % 3 = 1) :
    7 ≤ p ∧ p % 2 = 1 := by
  have h2 : p ≠ 2 := by intro h; subst h; norm_num at hp3
  have h3 : p ≠ 3 := by intro h; subst h; norm_num at hp3
  have h5 : p ≠ 5 := by intro h; subst h; norm_num at hp3
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl h2
    · exact h
  have hge2 : 2 ≤ p := hp.two_le
  omega

/-- Non-square `b : ZMod p` is nonzero. -/
lemma nonsquare_ne_zero {p : ℕ} {b : ZMod p} (hb : ∀ u : ZMod p, u ^ 2 ≠ b) : b ≠ 0 := by
  intro h0
  exact hb 0 (by simp [h0])

/-- Euler's criterion for non-squares: if `p` is an odd prime and `b : ZMod p` is a non-square,
then `b ^ ((p - 1) / 2) = -1`. -/
theorem euler_nonsquare_eq_neg_one (p : ℕ) [Fact (Nat.Prime p)] (hodd : p % 2 = 1)
    {b : ZMod p} (hb : ∀ u : ZMod p, u ^ 2 ≠ b) :
    b ^ ((p - 1) / 2) = -1 := by
  have hb0 : b ≠ 0 := nonsquare_ne_zero hb
  have hsq : (b ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    have hmul : (p - 1) / 2 * 2 = p - 1 := by omega
    rw [hmul]
    exact ZMod.pow_card_sub_one_eq_one hb0
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exfalso
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    let ub : (ZMod p)ˣ := Units.mk0 b hb0
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg ub)
    have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units]
    have hord_g : orderOf g = p - 1 := by
      rw [← hcard, orderOf_eq_card_of_forall_mem_zpowers hg]
    let m : ℕ := (k % ((p - 1 : ℕ) : ℤ)).toNat
    have hp1 : 0 < p - 1 := by
      have := (Fact.out : Nat.Prime p).two_le
      omega
    have hm_eq : g ^ m = ub := by
      have hmod_nn : 0 ≤ k % ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg k (by positivity)
      have hzk : g ^ k = g ^ (k % ((p - 1 : ℕ) : ℤ)) := by
        rw [← hord_g, zpow_mod_orderOf]
      rw [← hk, hzk, ← zpow_natCast]
      congr 1
      exact Int.toNat_of_nonneg hmod_nn
    have hpow1 : (g ^ m) ^ ((p - 1) / 2) = 1 := by
      ext
      simp only [hm_eq, Units.val_pow_eq_pow_val, Units.val_one]
      exact h1
    rw [← pow_mul] at hpow1
    have hdvd0 : orderOf g ∣ m * ((p - 1) / 2) := orderOf_dvd_of_pow_eq_one hpow1
    have hdvd : p - 1 ∣ m * ((p - 1) / 2) := by rwa [hord_g] at hdvd0
    have heven : 2 ∣ m := by
      obtain ⟨q, hq⟩ := hdvd
      have h2k : p - 1 = 2 * ((p - 1) / 2) := by omega
      have hq' : m * ((p - 1) / 2) = (2 * q) * ((p - 1) / 2) := by nlinarith [hq, h2k]
      have hpos : 0 < (p - 1) / 2 := by
        have := (Fact.out : Nat.Prime p).two_le
        omega
      exact ⟨q, Nat.eq_of_mul_eq_mul_right hpos hq'⟩
    obtain ⟨j, hj⟩ := heven
    rw [hj] at hm_eq
    apply hb ((g ^ j : (ZMod p)ˣ) : ZMod p)
    have hval : ((g ^ (2 * j) : (ZMod p)ˣ) : ZMod p) = b := by
      simpa [ub] using congrArg Units.val hm_eq
    rw [← hval]
    simp only [Units.val_pow_eq_pow_val]
    rw [mul_comm, pow_mul]
  · exact hm1

/-- Frobenius sends `s` to `-s` in `Fp2 p b`. -/
theorem frobenius_s_eq_neg_s (p : ℕ) [Fact (Nat.Prime p)] (hodd : p % 2 = 1)
    {b : ZMod p} (hb : ∀ u : ZMod p, u ^ 2 ≠ b) :
    (Fp2.s (p := p) (b := b)) ^ p = -Fp2.s := by
  have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by omega
  calc
    (Fp2.s (p := p) (b := b)) ^ p
        = (Fp2.s (p := p) (b := b)) ^ (2 * ((p - 1) / 2) + 1) :=
          congrArg ((Fp2.s (p := p) (b := b)) ^ ·) hp_eq
    _ = ((Fp2.s (p := p) (b := b)) ^ 2) ^ ((p - 1) / 2) * Fp2.s := by
          rw [pow_succ, pow_mul]
    _ = Fp2.embed (b ^ ((p - 1) / 2)) * Fp2.s := by
          rw [Fp2.s_sq, Fp2.embed_pow]
    _ = Fp2.embed (-1) * Fp2.s := by
          rw [euler_nonsquare_eq_neg_one p hodd hb]
    _ = -Fp2.s := by ext <;> simp

/-- Frobenius fixes the base field `F_p ↪ Fp2 p b`. -/
theorem frobenius_embed_eq_self (p : ℕ) [Fact (Nat.Prime p)] {b : ZMod p} (a : ZMod p) :
    (Fp2.embed (b := b) a) ^ p = Fp2.embed a := by
  rw [Fp2.embed_pow, ZMod.pow_card]

/-- Quadratic Frobenius `z ↦ z^p` equals algebraic conjugation `conj z = ⟨z.re, -z.im⟩` on all
of `Fp2 p b`. -/
theorem frobenius_eq_conj (p : ℕ) [Fact (Nat.Prime p)] (hodd : p % 2 = 1)
    {b : ZMod p} (hb : ∀ u : ZMod p, u ^ 2 ≠ b) (z : Fp2 p b) :
    z ^ p = Fp2.conj z := by
  have : CharP (Fp2 p b) p := Fp2.charP_fp2
  calc
    z ^ p = (Fp2.embed z.re + Fp2.embed z.im * Fp2.s) ^ p :=
        congrArg (· ^ p) (Fp2.decomp z)
    _ = (Fp2.embed z.re) ^ p + (Fp2.embed z.im * Fp2.s) ^ p := add_pow_char _ _ p
    _ = Fp2.embed z.re + Fp2.embed z.im * (-Fp2.s) := by
        rw [mul_pow, frobenius_embed_eq_self, frobenius_embed_eq_self,
            frobenius_s_eq_neg_s p hodd hb]
    _ = Fp2.conj z := by ext <;> simp

/-- Norm map `N(z) = z * z^p` in `Fp2 p b`. -/
def quadNorm (p : ℕ) {b : ZMod p} (z : Fp2 p b) : Fp2 p b := z * z ^ p

theorem quadNorm_mul (p : ℕ) {b : ZMod p} (z w : Fp2 p b) :
    quadNorm p (z * w) = quadNorm p z * quadNorm p w := by
  unfold quadNorm
  rw [mul_pow]
  ring

theorem quadNorm_eq_pow_succ (p : ℕ) {b : ZMod p} (z : Fp2 p b) :
    quadNorm p z = z ^ (p + 1) := by
  unfold quadNorm
  rw [pow_succ']

theorem quadNorm_eq_embed_normVal (p : ℕ) [Fact (Nat.Prime p)] (hodd : p % 2 = 1)
    {b : ZMod p} (hb : ∀ u : ZMod p, u ^ 2 ≠ b) (z : Fp2 p b) :
    quadNorm p z = Fp2.embed (Fp2.normVal z) := by
  unfold quadNorm
  rw [frobenius_eq_conj p hodd hb, Fp2.mul_conj]

/-- **Part (i) curve identity**: for `(x, y)` on `y^2 = x^3 + b`, `N(y + s) = y^2 - s^2 = x^3`
(and similarly `N(y - s) = x^3`). -/
theorem norm_y_add_s_eq_x_cube (p : ℕ) [Fact (Nat.Prime p)] (hodd : p % 2 = 1)
    {b : ZMod p} (hb : ∀ u : ZMod p, u ^ 2 ≠ b) {x y : ZMod p}
    (hcurve : y ^ 2 = x ^ 3 + b) :
    quadNorm p (Fp2.embed y + Fp2.s (b := b)) = (Fp2.embed x) ^ 3 ∧
    quadNorm p (Fp2.embed y - Fp2.s (b := b)) = (Fp2.embed x) ^ 3 := by
  have hyb : y ^ 2 - b = x ^ 3 := by linear_combination hcurve
  constructor
  · rw [quadNorm_eq_embed_normVal p hodd hb, Fp2.embed_pow]
    congr 1
    simp only [Fp2.normVal, Fp2.add_re, Fp2.embed_re, Fp2.s_re, add_zero,
               Fp2.add_im, Fp2.embed_im, Fp2.s_im, zero_add, one_pow, mul_one]
    exact hyb
  · rw [quadNorm_eq_embed_normVal p hodd hb, Fp2.embed_pow]
    congr 1
    simp only [Fp2.normVal, Fp2.sub_re, Fp2.embed_re, Fp2.s_re, sub_zero,
               Fp2.sub_im, Fp2.embed_im, Fp2.s_im, zero_sub, neg_sq, one_pow, mul_one]
    exact hyb

/-! ### Part (ii): Nonzero/distinctness and explicit quotient-kernel cube criterion -/

/-- On `y^2 = x^3 + b` with non-square `b`, every affine point has `x ≠ 0`. -/
lemma x_ne_zero_on_curve {p : ℕ} {b : ZMod p} (hb : ∀ u : ZMod p, u ^ 2 ≠ b)
    {x y : ZMod p} (hcurve : y ^ 2 = x ^ 3 + b) : x ≠ 0 := by
  intro hx
  subst hx
  apply hb y
  simpa using hcurve

/-- For every affine `(x, y)` with `p ≥ 7`, `y + s` and `y - s` are nonzero and distinct. -/
theorem y_pm_s_nonzero_and_distinct (p : ℕ) [Fact (Nat.Prime p)] (hp3 : p % 3 = 1)
    {b : ZMod p} (y : ZMod p) :
    Fp2.embed y + Fp2.s (b := b) ≠ 0 ∧
    Fp2.embed y - Fp2.s (b := b) ≠ 0 ∧
    Fp2.embed y + Fp2.s (b := b) ≠ Fp2.embed y - Fp2.s (b := b) := by
  have hge := (prime_ge_seven_of_mod3 p Fact.out hp3).1
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have him := congrArg Fp2.im h
    simp at him
  · intro h
    have him := congrArg Fp2.im h
    simp at him
  · intro h
    have him := congrArg Fp2.im h
    simp only [Fp2.add_im, Fp2.sub_im, Fp2.embed_im, Fp2.s_im, zero_add, zero_sub] at him
    have h2 : (2 : ZMod p) = 0 := by linear_combination him
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega

/-- **Abstract quotient-kernel cube theorem**: in any commutative group `G`, let `C` be the cube
subgroup `{g^3 : g ∈ G}`. If `p ≡ 1 (mod 3)` (so `gcd(3, p + 1) = 1` with `2*(p+1) = 3*k + 1`)
and `u ^ (p + 1) ∈ C`, then the coset `uC ∈ G ⧸ C` satisfies `(uC)^3 = 1` and `(uC)^(p+1) = 1`,
forcing `uC = 1` and hence `u ∈ C`. -/
theorem mem_cubes_of_pow_succ_mem_cubes {G : Type*} [CommGroup G] (p : ℕ) (hp3 : p % 3 = 1)
    (u : G) (h : ∃ v : G, u ^ (p + 1) = v ^ 3) :
    ∃ w : G, u = w ^ 3 := by
  let C : Subgroup G := (powMonoidHom (α := G) 3).range
  let q : G ⧸ C := (u : G ⧸ C)
  have hq3 : q ^ 3 = 1 := by
    change ((u ^ 3 : G) : G ⧸ C) = 1
    rw [QuotientGroup.eq_one_iff]
    exact ⟨u, rfl⟩
  have hqp1 : q ^ (p + 1) = 1 := by
    change ((u ^ (p + 1) : G) : G ⧸ C) = 1
    rw [QuotientGroup.eq_one_iff]
    obtain ⟨v, hv⟩ := h
    exact ⟨v, hv.symm⟩
  -- Explicit Bezout relation from gcd(3, p + 1) = 1: 2 * (p + 1) = 3 * k + 1
  let k : ℕ := (2 * p + 1) / 3
  have hbez : 2 * (p + 1) = 3 * k + 1 := by omega
  have hq1 : q = 1 := by
    calc
      q = 1 * q := (one_mul q).symm
      _ = (q ^ 3) ^ k * q := by rw [hq3, one_pow]
      _ = q ^ (3 * k + 1) := by rw [← pow_mul, ← pow_succ]
      _ = q ^ (2 * (p + 1)) := by rw [← hbez]
      _ = (q ^ (p + 1)) ^ 2 := by rw [mul_comm, pow_mul]
      _ = 1 := by rw [hqp1, one_pow]
  have huC : u ∈ C := (QuotientGroup.eq_one_iff u).mp hq1
  obtain ⟨w, hw⟩ := huC
  exact ⟨w, hw.symm⟩

/-- **Part (ii) cube existence in `(Fp2 p b)ˣ`**: for every affine `(x, y)` on `y^2 = x^3 + b`
with prime `p ≡ 1 (mod 3)` and non-square `b`, both `y + s` and `y - s` are cubes in `(Fp2 p b)ˣ`. -/
theorem y_pm_s_is_cube (p : ℕ) [Fact (Nat.Prime p)] (hp3 : p % 3 = 1)
    {b : ZMod p} [hb : Fact (∀ u : ZMod p, u ^ 2 ≠ b)] {x y : ZMod p}
    (hcurve : y ^ 2 = x ^ 3 + b) :
    (∃ w : (Fp2 p b)ˣ, (w : Fp2 p b) ^ 3 = Fp2.embed y + Fp2.s (b := b)) ∧
    (∃ w' : (Fp2 p b)ˣ, (w' : Fp2 p b) ^ 3 = Fp2.embed y - Fp2.s (b := b)) := by
  have hodd := (prime_ge_seven_of_mod3 p Fact.out hp3).2
  have hx0 : x ≠ 0 := x_ne_zero_on_curve hb.out hcurve
  have hxF0 : Fp2.embed (b := b) x ≠ 0 := by
    intro h
    exact hx0 (by simpa using congrArg Fp2.re h)
  obtain ⟨hp_nz, hm_nz, _⟩ := y_pm_s_nonzero_and_distinct p hp3 (b := b) y
  obtain ⟨hnorm_p, hnorm_m⟩ := norm_y_add_s_eq_x_cube p hodd hb.out hcurve
  let ux : (Fp2 p b)ˣ := Units.mk0 (Fp2.embed x) hxF0
  let up : (Fp2 p b)ˣ := Units.mk0 (Fp2.embed y + Fp2.s) hp_nz
  let um : (Fp2 p b)ˣ := Units.mk0 (Fp2.embed y - Fp2.s) hm_nz
  have hup : up ^ (p + 1) = ux ^ 3 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, up, ux, Units.val_mk0]
    rw [← quadNorm_eq_pow_succ]
    exact hnorm_p
  have hum : um ^ (p + 1) = ux ^ 3 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, um, ux, Units.val_mk0]
    rw [← quadNorm_eq_pow_succ]
    exact hnorm_m
  obtain ⟨wp, hwp⟩ := mem_cubes_of_pow_succ_mem_cubes p hp3 up ⟨ux, hup⟩
  obtain ⟨wm, hwm⟩ := mem_cubes_of_pow_succ_mem_cubes p hp3 um ⟨ux, hum⟩
  refine ⟨⟨wp, ?_⟩, ⟨wm, ?_⟩⟩
  · have := congrArg Units.val hwp
    simpa [up, Units.val_pow_eq_pow_val] using this.symm
  · have := congrArg Units.val hwm
    simpa [um, Units.val_pow_eq_pow_val] using this.symm

/-! ### Part (iii): Exact six-root factorization of `T^6 - 2*y*T^3 + x^3` -/

/-- Existence of a primitive cube root of unity `ζ ∈ ZMod p` (`ζ^2 + ζ + 1 = 0`, `ζ^3 = 1`,
`ζ ≠ 1`) for every prime `p ≡ 1 (mod 3)`. -/
theorem exists_prim_cube_root (p : ℕ) [Fact (Nat.Prime p)] (hp3 : p % 3 = 1) :
    ∃ ζ : ZMod p, ζ ^ 2 + ζ + 1 = 0 ∧ ζ ^ 3 = 1 ∧ ζ ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hord_g : orderOf g = p - 1 := by
    rw [← hcard, orderOf_eq_card_of_forall_mem_zpowers hg]
  let k : ℕ := (p - 1) / 3
  have h3k : 3 * k = p - 1 := by omega
  have hge := (prime_ge_seven_of_mod3 p Fact.out hp3).1
  let z : (ZMod p)ˣ := g ^ k
  have hz3 : z ^ 3 = 1 := by
    change (g ^ k) ^ 3 = 1
    rw [← pow_mul, mul_comm, h3k, ← hord_g, pow_orderOf_eq_one]
  have hz1 : z ≠ 1 := by
    intro h1
    have hdvd : p - 1 ∣ k := by
      rw [← hord_g]
      exact orderOf_dvd_of_pow_eq_one h1
    have hle : p - 1 ≤ k := Nat.le_of_dvd (by omega) hdvd
    omega
  have hz3_val : (z : ZMod p) ^ 3 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hz3
  refine ⟨(z : ZMod p), ?_, hz3_val, ?_⟩
  · have hcube : ((z : ZMod p) - 1) * ((z : ZMod p) ^ 2 + (z : ZMod p) + 1) = 0 := by
      linear_combination hz3_val
    have hne : (z : ZMod p) - 1 ≠ 0 := by
      intro h
      apply hz1
      apply Units.ext
      exact sub_eq_zero.mp h
    exact (mul_eq_zero.mp hcube).resolve_left hne
  · intro h
    apply hz1
    apply Units.ext
    exact h

/-- **Part (iii) exact six-root factorization**: over `Fp2 p b`, the sextic
`T^6 - 2*y*T^3 + x^3` splits completely into six linear factors corresponding to
`ζ^j * w` and `ζ^j * w'` (`j ∈ {0, 1, 2}`), characterizing its roots as exactly those 6
pairwise-distinct elements. -/
theorem sextic_six_roots (p : ℕ) [Fact (Nat.Prime p)] (hp3 : p % 3 = 1)
    {b : ZMod p} [hb : Fact (∀ u : ZMod p, u ^ 2 ≠ b)] {x y : ZMod p}
    (hcurve : y ^ 2 = x ^ 3 + b)
    {ζ₀ : ZMod p} (hζ0 : ζ₀ ^ 2 + ζ₀ + 1 = 0) (hζ1 : ζ₀ ≠ 1)
    {w w' : Fp2 p b}
    (hw : w ^ 3 = Fp2.embed y + Fp2.s (b := b))
    (hw' : w' ^ 3 = Fp2.embed y - Fp2.s (b := b)) :
    let ζ : Fp2 p b := Fp2.embed ζ₀
    let f : Polynomial (Fp2 p b) :=
      X ^ 6 - C (Fp2.embed (2 * y)) * X ^ 3 + C (Fp2.embed (x ^ 3))
    (f = (X - C w) * (X - C (ζ * w)) * (X - C (ζ ^ 2 * w)) *
         ((X - C w') * (X - C (ζ * w')) * (X - C (ζ ^ 2 * w')))) ∧
    (∀ t : Fp2 p b, f.eval t = 0 ↔
      t = w ∨ t = ζ * w ∨ t = ζ ^ 2 * w ∨ t = w' ∨ t = ζ * w' ∨ t = ζ ^ 2 * w') ∧
    ([w, ζ * w, ζ ^ 2 * w, w', ζ * w', ζ ^ 2 * w'].Nodup) := by
  intro ζ f
  have hζ_poly : ζ ^ 2 + ζ + 1 = 0 := by
    calc
      ζ ^ 2 + ζ + 1 = Fp2.embed (ζ₀ ^ 2) + Fp2.embed ζ₀ + Fp2.embed 1 := by
          rw [Fp2.embed_pow, Fp2.embed_one]
      _ = Fp2.embed (ζ₀ ^ 2 + ζ₀ + 1) := by
          rw [Fp2.embed_add, Fp2.embed_add]
      _ = Fp2.embed 0 := by rw [hζ0]
      _ = 0 := Fp2.embed_zero
  have hζ_cube : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ_poly
  have hζ_ne1 : ζ ≠ 1 := by
    intro h
    exact hζ1 (by simpa [ζ] using congrArg Fp2.re h)
  have hζ_ne0 : ζ ≠ 0 := by
    intro h
    simp [h] at hζ_poly
  have hζ2_ne1 : ζ ^ 2 ≠ 1 := by
    intro h
    have hζ_eq : ζ = -2 := by linear_combination hζ_poly - h
    have h3 : (3 : Fp2 p b) = 0 := by
      have : (-2 : Fp2 p b) ^ 2 = 1 := by simpa [hζ_eq] using h
      linear_combination this
    have hre : (3 : ZMod p) = 0 := by
      have hre' := congrArg Fp2.re h3
      change (3 : ZMod p) = 0 at hre'
      exact hre'
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp hre
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hge := (prime_ge_seven_of_mod3 p Fact.out hp3).1
    omega
  have hζ_ne_ζ2 : ζ ≠ ζ ^ 2 := by
    intro h
    have : ζ * (1 - ζ) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h1
    · exact hζ_ne0 h0
    · exact hζ_ne1 (sub_eq_zero.mp h1).symm
  -- Step 1: exact polynomial factorization
  have hcube_fac : ∀ u : Fp2 p b,
      X ^ 3 - C (u ^ 3) = (X - C u) * (X - C (ζ * u)) * (X - C (ζ ^ 2 * u)) := by
    intro u
    have h1 : (X - C u) * (X - C (ζ * u)) * (X - C (ζ ^ 2 * u)) =
        X ^ 3 - C ((1 + ζ + ζ ^ 2) * u) * X ^ 2 +
        C ((ζ + ζ ^ 2 + ζ ^ 3) * u ^ 2) * X - C (ζ ^ 3 * u ^ 3) := by
      simp only [map_add, map_mul, map_pow, map_one]
      ring
    rw [h1]
    have hs1 : 1 + ζ + ζ ^ 2 = 0 := by linear_combination hζ_poly
    have hs2 : ζ + ζ ^ 2 + ζ ^ 3 = 0 := by linear_combination hζ_poly + hζ_cube
    rw [hs1, hs2, hζ_cube]
    simp
  have hquad_fac : f = (X ^ 3 - C (Fp2.embed y + Fp2.s)) * (X ^ 3 - C (Fp2.embed y - Fp2.s)) := by
    have hsum : (Fp2.embed y + Fp2.s (b := b)) + (Fp2.embed y - Fp2.s) = Fp2.embed (2 * y) := by
      ext <;> simp; ring
    have hprod : (Fp2.embed y + Fp2.s (b := b)) * (Fp2.embed y - Fp2.s) = Fp2.embed (x ^ 3) := by
      ext
      · simp only [Fp2.mul_re, Fp2.add_re, Fp2.sub_re, Fp2.embed_re, Fp2.s_re,
                   Fp2.add_im, Fp2.sub_im, Fp2.embed_im, Fp2.s_im]
        linear_combination hcurve
      · simp only [Fp2.mul_im, Fp2.add_re, Fp2.sub_re, Fp2.embed_re, Fp2.s_re,
                   Fp2.add_im, Fp2.sub_im, Fp2.embed_im, Fp2.s_im]
        ring
    simp only [f, ← hsum, ← hprod, map_add, map_mul]
    ring
  have hfac : f = (X - C w) * (X - C (ζ * w)) * (X - C (ζ ^ 2 * w)) *
      ((X - C w') * (X - C (ζ * w')) * (X - C (ζ ^ 2 * w'))) := by
    rw [hquad_fac, ← hw, ← hw', hcube_fac w, hcube_fac w']
  -- Step 2: root characterization
  have hroots : ∀ t : Fp2 p b, f.eval t = 0 ↔
      t = w ∨ t = ζ * w ∨ t = ζ ^ 2 * w ∨ t = w' ∨ t = ζ * w' ∨ t = ζ ^ 2 * w' := by
    intro t
    rw [hfac]
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
    tauto
  -- Step 3: pairwise distinctness of all 6 roots
  obtain ⟨hp_nz, hm_nz, hpm_ne⟩ := y_pm_s_nonzero_and_distinct p hp3 (b := b) y
  have hw_nz : w ≠ 0 := by intro h; apply hp_nz; rw [← hw, h]; simp
  have hw'_nz : w' ≠ 0 := by intro h; apply hm_nz; rw [← hw', h]; simp
  have hcross : ∀ a c : Fp2 p b, a ^ 3 = 1 → c ^ 3 = 1 → a * w ≠ c * w' := by
    intro a c ha hc heq
    have h3 : (a * w) ^ 3 = (c * w') ^ 3 := congrArg (· ^ 3) heq
    rw [mul_pow, mul_pow, ha, hc, one_mul, one_mul, hw, hw'] at h3
    exact hpm_ne h3
  have h1c : (1 : Fp2 p b) ^ 3 = 1 := one_pow 3
  have hζ2c : (ζ ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ_cube, one_pow]
  have hnodup : [w, ζ * w, ζ ^ 2 * w, w', ζ * w', ζ ^ 2 * w'].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
               and_true, not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h; exact hζ_ne1 (mul_right_cancel₀ hw_nz (by simpa using h.symm))
    · intro h; exact hζ2_ne1 (mul_right_cancel₀ hw_nz (by simpa using h.symm))
    · simpa using hcross 1 1 h1c h1c
    · simpa using hcross 1 ζ h1c hζ_cube
    · simpa using hcross 1 (ζ ^ 2) h1c hζ2c
    · intro h; exact hζ_ne_ζ2 (mul_right_cancel₀ hw_nz h)
    · simpa using hcross ζ 1 hζ_cube h1c
    · exact hcross ζ ζ hζ_cube hζ_cube
    · exact hcross ζ (ζ ^ 2) hζ_cube hζ2c
    · simpa using hcross (ζ ^ 2) 1 hζ2c h1c
    · exact hcross (ζ ^ 2) ζ hζ2c hζ_cube
    · exact hcross (ζ ^ 2) (ζ ^ 2) hζ2c hζ2c
    · intro h; exact hζ_ne1 (mul_right_cancel₀ hw'_nz (by simpa using h.symm))
    · intro h; exact hζ2_ne1 (mul_right_cancel₀ hw'_nz (by simpa using h.symm))
    · intro h; exact hζ_ne_ζ2 (mul_right_cancel₀ hw'_nz h)
  exact ⟨hfac, hroots, hnodup⟩

/-! ### Part (iv): Coprimality `gcd(r, p^2 - 1) = 1` and homomorphism obstruction -/

/-- **Exact Hasse coprimality theorem**: for prime `p ≡ 1 (mod 3)`, prime `r > 3`, and integer
trace `t` with `(r : ℤ) = (p : ℤ) + 1 - t` and `t^2 ≤ 4 * p`:
`Nat.Coprime r (p^2 - 1)` holds for every `p > 13` (and in fact for every `p ≡ 1 (mod 3)`
except the unique small case `p = 13, r = 7, t = 7` where `7 ∣ 13 + 1`). -/
theorem coprime_r_p_sq_sub_one (p r : ℕ) (hp : Nat.Prime p) (hp3 : p % 3 = 1)
    (hr : Nat.Prime r) (hr3 : 3 < r) (t : ℤ)
    (hord : (r : ℤ) = (p : ℤ) + 1 - t) (hhasse : t ^ 2 ≤ 4 * (p : ℤ))
    (hnot13 : p ≠ 13 ∨ r ≠ 7) :
    Nat.Coprime r (p ^ 2 - 1) := by
  have hge7 : 7 ≤ p := (prime_ge_seven_of_mod3 p hp hp3).1
  have hodd_p : p % 2 = 1 := (prime_ge_seven_of_mod3 p hp hp3).2
  have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]
    ring
  rw [hfac, Nat.coprime_mul_iff_right]
  constructor
  · rw [hr.coprime_iff_not_dvd]
    intro hdvd
    have hdvdZ : (r : ℤ) ∣ ((p : ℤ) - 1) := by
      have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [← this]
      exact Int.ofNat_dvd.mpr hdvd
    have hdvd_t2 : (r : ℤ) ∣ (t - 2) := by
      have heq : t - 2 = ((p : ℤ) - 1) - (r : ℤ) := by omega
      rw [heq]
      exact dvd_sub hdvdZ (dvd_refl _)
    by_cases ht2 : t = 2
    · have hr_eq : r = p - 1 := by omega
      have h2r : 2 ∣ r := by omega
      have hr2 : r = 2 := (hr.eq_one_or_self_of_dvd 2 h2r).resolve_left (by decide) |>.symm
      omega
    · by_cases hgt : 2 < t
      · have hle_abs : (r : ℤ) ≤ t - 2 := Int.le_of_dvd (by omega) hdvd_t2
        have h2t : (p : ℤ) + 3 ≤ 2 * t := by omega
        have hsq : ((p : ℤ) + 3) ^ 2 ≤ 16 * (p : ℤ) := by nlinarith
        have hp9 : p ≤ 9 := by nlinarith
        have hp7 : p = 7 := by omega
        subst hp7
        have hle6 : r ≤ 6 := Nat.le_of_dvd (by decide) hdvd
        have hr5 : r = 5 := by
          have : r ≠ 4 := fun h => by subst h; exact absurd hr (by decide)
          have : r ≠ 6 := fun h => by subst h; exact absurd hr (by decide)
          omega
        subst hr5
        norm_num at hdvd
      · have hdvd_neg : (r : ℤ) ∣ (2 - t) := by
          have : 2 - t = -(t - 2) := by ring
          rw [this]
          exact dvd_neg.mpr hdvd_t2
        have hle_abs : (r : ℤ) ≤ 2 - t := Int.le_of_dvd (by omega) hdvd_neg
        omega
  · rw [hr.coprime_iff_not_dvd]
    intro hdvd
    have hdvdZ : (r : ℤ) ∣ ((p : ℤ) + 1) := by
      have : ((p + 1 : ℕ) : ℤ) = (p : ℤ) + 1 := by omega
      rw [← this]
      exact Int.ofNat_dvd.mpr hdvd
    have hdvd_t : (r : ℤ) ∣ t := by
      have heq : t = ((p : ℤ) + 1) - (r : ℤ) := by omega
      rw [heq]
      exact dvd_sub hdvdZ (dvd_refl _)
    by_cases ht0 : t = 0
    · have hr_eq : r = p + 1 := by omega
      have h2r : 2 ∣ r := by omega
      have hr2 : r = 2 := (hr.eq_one_or_self_of_dvd 2 h2r).resolve_left (by decide) |>.symm
      omega
    · by_cases htpos : 0 < t
      · have hle_abs : (r : ℤ) ≤ t := Int.le_of_dvd htpos hdvd_t
        have h2t : (p : ℤ) + 1 ≤ 2 * t := by omega
        have hsq : ((p : ℤ) + 1) ^ 2 ≤ 16 * (p : ℤ) := by nlinarith
        have hp13 : p ≤ 13 := by nlinarith
        have hp_cases : p = 7 ∨ p = 13 := by
          have : p ≠ 10 := fun h => by subst h; exact absurd hp (by decide)
          omega
        rcases hp_cases with rfl | rfl
        · have hle8 : r ≤ 8 := Nat.le_of_dvd (by decide) hdvd
          have : r = 5 ∨ r = 7 := by
            have h4 : r ≠ 4 := fun h => by subst h; exact absurd hr (by decide)
            have h6 : r ≠ 6 := fun h => by subst h; exact absurd hr (by decide)
            have h8 : r ≠ 8 := fun h => by subst h; exact absurd hr (by decide)
            omega
          rcases this with rfl | rfl <;> norm_num at hdvd
        · have hle14 : r ≤ 14 := Nat.le_of_dvd (by decide) hdvd
          have hr7 : r = 7 := by
            have hcases : r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 := by
              have h4 : r ≠ 4 := fun h => by subst h; exact absurd hr (by decide)
              have h6 : r ≠ 6 := fun h => by subst h; exact absurd hr (by decide)
              have h8 : r ≠ 8 := fun h => by subst h; exact absurd hr (by decide)
              have h9 : r ≠ 9 := fun h => by subst h; exact absurd hr (by decide)
              have h10 : r ≠ 10 := fun h => by subst h; exact absurd hr (by decide)
              have h12 : r ≠ 12 := fun h => by subst h; exact absurd hr (by decide)
              have h14 : r ≠ 14 := fun h => by subst h; exact absurd hr (by decide)
              omega
            rcases hcases with rfl | rfl | rfl | rfl
            · norm_num at hdvd
            · rfl
            · norm_num at hdvd
            · norm_num at hdvd
          rcases hnot13 with hpne | hrne
          · exact hpne rfl
          · exact hrne hr7
      · have hle_abs : (r : ℤ) ≤ -t := Int.le_of_dvd (by omega) (dvd_neg.mpr hdvd_t)
        omega

/-- Clean corollary: for every prime `p > 13` with `p ≡ 1 (mod 3)`, `Nat.Coprime r (p^2 - 1)`
holds unconditionally for every prime `r = p + 1 - t > 3` satisfying Hasse's bound. -/
theorem coprime_r_p_sq_sub_one_of_gt_13 (p r : ℕ) (hp : Nat.Prime p) (hp3 : p % 3 = 1)
    (hp13 : 13 < p) (hr : Nat.Prime r) (hr3 : 3 < r) (t : ℤ)
    (hord : (r : ℤ) = (p : ℤ) + 1 - t) (hhasse : t ^ 2 ≤ 4 * (p : ℤ)) :
    Nat.Coprime r (p ^ 2 - 1) :=
  coprime_r_p_sq_sub_one p r hp hp3 hr hr3 t hord hhasse (Or.inl (by omega))

/-- General finite-group homomorphism triviality via `Nat.card`: if `gcd(|E|, |H|) = 1`,
every group homomorphism `φ : E →* H` is identically trivial. -/
theorem hom_trivial_of_coprime_natCard {E H : Type*} [Group E] [Group H] [Finite E] [Finite H]
    (hcop : Nat.Coprime (Nat.card E) (Nat.card H)) (φ : E →* H) (x : E) :
    φ x = 1 := by
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype H := Fintype.ofFinite H
  have hE : (φ x) ^ (Nat.card E) = 1 := by
    rw [Nat.card_eq_fintype_card, ← map_pow, pow_card_eq_one, map_one]
  have hH : (φ x) ^ (Nat.card H) = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hdE : orderOf (φ x) ∣ Nat.card E := orderOf_dvd_of_pow_eq_one hE
  have hdH : orderOf (φ x) ∣ Nat.card H := orderOf_dvd_of_pow_eq_one hH
  have h1 : orderOf (φ x) = 1 :=
    Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdE hdH)
  exact orderOf_eq_one_iff.mp h1

/-- Norm homomorphism `z ↦ z^(p+1)` on `(Fp2 p b)ˣ`. -/
noncomputable def unitNormHom (p : ℕ) [Fact (Nat.Prime p)] (b : ZMod p)
    [Fact (∀ u : ZMod p, u ^ 2 ≠ b)] :
    (Fp2 p b)ˣ →* (Fp2 p b)ˣ :=
  powMonoidHom (p + 1)

/-- The norm-one torus `T_2(F_p) = ker(N) ≤ (Fp2 p b)ˣ`. -/
noncomputable def normOneTorus (p : ℕ) [Fact (Nat.Prime p)] (b : ZMod p)
    [Fact (∀ u : ZMod p, u ^ 2 ≠ b)] :
    Subgroup (Fp2 p b)ˣ :=
  (unitNormHom p b).ker

/-- The cube-roots-of-unity subgroup `mu_3 = {z ∈ (Fp2 p b)ˣ : z^3 = 1}`. -/
noncomputable def mu3Subgroup (p : ℕ) [Fact (Nat.Prime p)] (b : ZMod p)
    [Fact (∀ u : ZMod p, u ^ 2 ≠ b)] :
    Subgroup (Fp2 p b)ˣ :=
  (powMonoidHom (α := (Fp2 p b)ˣ) 3).ker

/-- **Part (iv) homomorphism obstruction**: for any finite group `E` of prime order `r`
coprime to `p^2 - 1` (in particular, `E = E_b(F_p)` for prime `p > 13` with `p ≡ 1 (mod 3)`),
every group homomorphism from `E` into `(Fp2 p b)ˣ`, into `normOneTorus p b`, or into the
quotient `(Fp2 p b)ˣ ⧸ mu3Subgroup p b` is identically trivial. -/
theorem hom_obstruction_all_three (p r : ℕ) [Fact (Nat.Prime p)] (b : ZMod p)
    [Fact (∀ u : ZMod p, u ^ 2 ≠ b)]
    {E : Type*} [Group E] [Finite E] (hcardE : Nat.card E = r)
    (hcop : Nat.Coprime r (p ^ 2 - 1)) :
    (∀ φ : E →* (Fp2 p b)ˣ, ∀ x : E, φ x = 1) ∧
    (∀ φ : E →* normOneTorus p b, ∀ x : E, φ x = 1) ∧
    (∀ φ : E →* ((Fp2 p b)ˣ ⧸ mu3Subgroup p b), ∀ x : E, φ x = 1) := by
  have hcopU : Nat.Coprime (Nat.card E) (Nat.card (Fp2 p b)ˣ) := by
    rw [hcardE, Fp2.card_units_fp2]; exact hcop
  refine ⟨?_, ?_, ?_⟩
  · intro φ x
    exact hom_trivial_of_coprime_natCard hcopU φ x
  · intro φ x
    have hdvd : Nat.card (normOneTorus p b) ∣ Nat.card (Fp2 p b)ˣ :=
      Subgroup.card_subgroup_dvd_card (normOneTorus p b)
    have hcopT : Nat.Coprime (Nat.card E) (Nat.card (normOneTorus p b)) :=
      Nat.Coprime.coprime_dvd_right hdvd hcopU
    exact hom_trivial_of_coprime_natCard hcopT φ x
  · intro φ x
    have hdvd : Nat.card ((Fp2 p b)ˣ ⧸ mu3Subgroup p b) ∣ Nat.card (Fp2 p b)ˣ := by
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (mu3Subgroup p b)
      exact ⟨Nat.card (mu3Subgroup p b), hlag⟩
    have hcopQ : Nat.Coprime (Nat.card E) (Nat.card ((Fp2 p b)ˣ ⧸ mu3Subgroup p b)) :=
      Nat.Coprime.coprime_dvd_right hdvd hcopU
    exact hom_trivial_of_coprime_natCard hcopQ φ x

/-- **Packaged T-7748 main theorem**: combines parts (i)–(iv) for prime `p > 13` with
`p ≡ 1 (mod 3)`, non-square `b : ZMod p`, affine point `(x, y)` on `E_b : y^2 = x^3 + b`,
and prime curve order `r = p + 1 - t > 3` satisfying Hasse's bound. -/
theorem main (p r : ℕ) [Fact (Nat.Prime p)] (hp3 : p % 3 = 1) (hp13 : 13 < p)
    (hr : Nat.Prime r) (hr3 : 3 < r) (t : ℤ)
    (hord : (r : ℤ) = (p : ℤ) + 1 - t) (hhasse : t ^ 2 ≤ 4 * (p : ℤ))
    (b : ZMod p) [hb : Fact (∀ u : ZMod p, u ^ 2 ≠ b)]
    {x y : ZMod p} (hcurve : y ^ 2 = x ^ 3 + b)
    {E : Type*} [Group E] [Finite E] (hcardE : Nat.card E = r) :
    -- (i) Frobenius conjugation & norm identity N(y+s) = x^3
    (∀ z : Fp2 p b, z ^ p = Fp2.conj z) ∧
    (quadNorm p (Fp2.embed y + Fp2.s (b := b)) = (Fp2.embed x) ^ 3) ∧
    -- (ii) y+s, y-s nonzero, distinct, and cubes in (Fp2 p b)ˣ
    (Fp2.embed y + Fp2.s (b := b) ≠ 0 ∧ Fp2.embed y - Fp2.s (b := b) ≠ 0 ∧
      Fp2.embed y + Fp2.s (b := b) ≠ Fp2.embed y - Fp2.s (b := b)) ∧
    (∃ w : (Fp2 p b)ˣ, (w : Fp2 p b) ^ 3 = Fp2.embed y + Fp2.s (b := b)) ∧
    (∃ w' : (Fp2 p b)ˣ, (w' : Fp2 p b) ^ 3 = Fp2.embed y - Fp2.s (b := b)) ∧
    -- (iii) Existence of primitive cube root & exact 6-root factorization
    (∃ ζ₀ : ZMod p, ζ₀ ^ 2 + ζ₀ + 1 = 0 ∧ ζ₀ ≠ 1 ∧
      ∀ w w' : Fp2 p b,
        w ^ 3 = Fp2.embed y + Fp2.s (b := b) →
        w' ^ 3 = Fp2.embed y - Fp2.s (b := b) →
        let ζ : Fp2 p b := Fp2.embed ζ₀
        let f : Polynomial (Fp2 p b) :=
          X ^ 6 - C (Fp2.embed (2 * y)) * X ^ 3 + C (Fp2.embed (x ^ 3))
        (∀ u : Fp2 p b, f.eval u = 0 ↔
          u = w ∨ u = ζ * w ∨ u = ζ ^ 2 * w ∨ u = w' ∨ u = ζ * w' ∨ u = ζ ^ 2 * w') ∧
        ([w, ζ * w, ζ ^ 2 * w, w', ζ * w', ζ ^ 2 * w'].Nodup)) ∧
    -- (iv) Coprimality gcd(r, p^2 - 1) = 1 and triviality of all homomorphisms
    (Nat.Coprime r (p ^ 2 - 1) ∧
      (∀ φ : E →* (Fp2 p b)ˣ, ∀ g : E, φ g = 1) ∧
      (∀ φ : E →* normOneTorus p b, ∀ g : E, φ g = 1) ∧
      (∀ φ : E →* ((Fp2 p b)ˣ ⧸ mu3Subgroup p b), ∀ g : E, φ g = 1)) := by
  have hodd := (prime_ge_seven_of_mod3 p Fact.out hp3).2
  have hcop := coprime_r_p_sq_sub_one_of_gt_13 p r Fact.out hp3 hp13 hr hr3 t hord hhasse
  obtain ⟨hw, hw'⟩ := y_pm_s_is_cube p hp3 hcurve
  obtain ⟨ζ₀, hζ0, _, hζ1⟩ := exists_prim_cube_root p hp3
  obtain ⟨h1, h2, h3⟩ := hom_obstruction_all_three p r b hcardE hcop
  refine ⟨fun z => frobenius_eq_conj p hodd hb.out z,
          (norm_y_add_s_eq_x_cube p hodd hb.out hcurve).1,
          y_pm_s_nonzero_and_distinct p hp3 y,
          hw, hw',
          ⟨ζ₀, hζ0, hζ1, fun w w' hwe hw'e =>
            let h := sextic_six_roots p hp3 hcurve hζ0 hζ1 hwe hw'e
            ⟨h.2.1, h.2.2⟩⟩,
          ⟨hcop, h1, h2, h3⟩⟩

end ECDLP.R901J0

import Mathlib.Tactic

/-!
# R996-2: the order-3 CM endomorphism on `j = 0` curves

Standalone zero-sorry Lean 4 module for the curve-level part of reduction R996.

We work over a field `K` of characteristic not 2 or 3, with `b ≠ 0` and a primitive
cube root of unity `beta` (`beta^2 + beta + 1 = 0`, `beta ≠ 1`).  The curve is
`E_b : y^2 = x^3 + b` and the endomorphism is `phi(x,y) = (beta*x, y)`.

The file proves:
* `beta^3 = 1`, hence `phi^3 = 1` on affine points;
* every affine fixed point of `phi` lies on `x = 0` and satisfies `y^2 = b`;
* over an algebraically closed field of characteristic not 2 or 3, with `b ≠ 0`, the
  kernel of `phi - 1` (including the point at infinity `O`) consists of exactly
  `O`, `(0, sqrt b)`, `(0, -sqrt b)`;
* consequently `phi` is not the identity (there is a point with `x ≠ 0`), and the
  affine fixed-point set has exactly two points over the algebraic closure.

The group-theoretic consequence (order-3 scalar action on a cyclic prime-order
subgroup and `r ≡ 1 mod 6`) is developed in the `GroupTheory` section below from
the same `beta`/`m` data, independently of any external reduction.
-/

namespace ECDLP.R996.Curve

variable {K : Type*} [Field K]

/-- Affine point condition on the short Weierstrass curve `E_b : y^2 = x^3 + b`. -/
def OnCurve (b x y : K) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- The order-3 endomorphism `phi(x,y) = (beta*x, y)` on affine points. -/
def phi (beta : K) (p : K × K) : K × K :=
  (beta * p.1, p.2)

lemma beta_cube_eq_one {beta : K} (hbeta : beta ^ 2 + beta + 1 = 0) : beta ^ 3 = 1 := by
  have h : beta ^ 3 - 1 = 0 := by
    calc
      beta ^ 3 - 1 = (beta - 1) * (beta ^ 2 + beta + 1) := by ring
      _ = (beta - 1) * 0 := by rw [hbeta]
      _ = 0 := by ring
  exact sub_eq_zero.mp h

lemma beta_ne_zero {beta : K} (hbeta : beta ^ 2 + beta + 1 = 0) : beta ≠ 0 := by
  intro h
  rw [h] at hbeta
  norm_num at hbeta

lemma phi_preserves_curve {b beta x y : K} (h : OnCurve b x y)
    (hbeta : beta ^ 2 + beta + 1 = 0) : OnCurve b (beta * x) y := by
  have h1 := beta_cube_eq_one hbeta
  unfold OnCurve at *
  have hx : (beta * x) ^ 3 = x ^ 3 := by
    rw [mul_pow, h1, one_mul]
  rw [hx]
  exact h

lemma phi_cube {beta : K} (_hbeta : beta ^ 2 + beta + 1 = 0) (x y : K) :
    phi beta (phi beta (phi beta (x, y))) = (x, y) := by
  have h1 := beta_cube_eq_one _hbeta
  ext <;> simp [phi]
  · rw [show beta * (beta * (beta * x)) = beta ^ 3 * x by ring]
    rw [h1, one_mul]

lemma phi_fixed_affine {beta x : K} (hbeta1 : beta ≠ 1)
    (hfix : beta * x = x) : x = 0 := by
  have hbm1 : beta - 1 ≠ 0 := sub_ne_zero.mpr hbeta1
  have h' : (beta - 1) * x = 0 := by
    calc
      (beta - 1) * x = beta * x - x := by ring
      _ = 0 := by rw [hfix]; ring
  exact (mul_eq_zero.mp h').resolve_left hbm1

lemma fixed_affine_eq {b beta x y : K}
    (hbeta1 : beta ≠ 1) (h : OnCurve b x y) (hfix : beta * x = x) :
    x = 0 ∧ y ^ 2 = b := by
  constructor
  · exact phi_fixed_affine hbeta1 hfix
  · have hx : x = 0 := phi_fixed_affine hbeta1 hfix
    rw [hx] at h
    have h' : y ^ 2 = b := by simpa [OnCurve] using h
    exact h'

lemma phi_ne_id_of_x_ne_zero {b beta x y : K}
    (hbeta1 : beta ≠ 1) (hx : x ≠ 0) (_h : OnCurve b x y) :
    phi beta (x, y) ≠ (x, y) := by
  intro hEq
  have hfix : beta * x = x := by simpa [phi] using hEq
  have hx0 : x = 0 := phi_fixed_affine hbeta1 hfix
  exact hx hx0

section GenericField

variable {L : Type*} [Field L]

/-- A nonzero square root of `b` is nonzero. -/
lemma y0_ne_zero {b y0 : L} (hb : b ≠ 0) (hy0 : y0 ^ 2 = b) : y0 ≠ 0 := by
  intro hy00
  have hb0 : b = 0 := by simpa [hy00] using hy0.symm
  exact hb hb0

/-- The two square roots of `b` are distinct in characteristic not 2. -/
lemma y0_ne_neg {b y0 : L} (h2 : (2 : L) ≠ 0) (hb : b ≠ 0) (hy0 : y0 ^ 2 = b) :
    y0 ≠ -y0 := by
  intro h
  have hsum : y0 + y0 = 0 := by nth_rewrite 1 [h]; abel
  have h2y : (2 : L) * y0 = 0 := by rw [two_mul]; exact hsum
  exact y0_ne_zero hb hy0 ((mul_eq_zero.mp h2y).resolve_left h2)

/-- Two square roots of the same nonzero element are equal or opposite. -/
lemma sq_eq_sq_eq_or_neg {b y y0 : L} (hy : y ^ 2 = b) (hy0 : y0 ^ 2 = b) :
    y = y0 ∨ y = -y0 := by
  have h : (y - y0) * (y + y0) = 0 := by
    calc
      (y - y0) * (y + y0) = y ^ 2 - y0 ^ 2 := by ring
      _ = b - b := by rw [hy, hy0]
      _ = 0 := by ring
  have h' : y - y0 = 0 ∨ y + y0 = 0 := mul_eq_zero.mp h
  rcases h' with h1 | h2
  · left; exact sub_eq_zero.mp h1
  · right; exact eq_neg_of_add_eq_zero_left h2

/-- Affine fixed points of `phi` are exactly `(0,y)` with `y^2 = b`. -/
def IsFixedAffine (b beta : L) (p : L × L) : Prop :=
  OnCurve b p.1 p.2 ∧ beta * p.1 = p.1

/-- Kernel of `phi - 1`, including the point at infinity `O`. -/
def IsKernel (b beta : L) (p : Option (L × L)) : Prop :=
  p = none ∨ ∃ x y : L, p = some (x, y) ∧ IsFixedAffine b beta (x, y)

/-- The kernel of `phi - 1` is exactly `{O, (0, sqrt b), (0, -sqrt b)}`. -/
theorem kernel_classification (b beta : L) (_h2 : (2 : L) ≠ 0) (_hb : b ≠ 0)
    (hbeta1 : beta ≠ 1)
    (y0 : L) (hy0 : y0 ^ 2 = b) :
    ∀ p : Option (L × L), IsKernel b beta p →
      p = none ∨ p = some (0, y0) ∨ p = some (0, -y0) := by
  intro p hp
  cases p with
  | none =>
    left; rfl
  | some q =>
    rcases hp with hp | hp
    · contradiction
    · rcases hp with ⟨x, y, hxy, hfix⟩
      injection hxy with hq
      subst hq
      have hx : x = 0 := phi_fixed_affine hbeta1 hfix.2
      have hsq : y ^ 2 = b := by
        have honc : OnCurve b x y := hfix.1
        rw [hx] at honc
        simpa [OnCurve] using honc
      rcases sq_eq_sq_eq_or_neg hsq hy0 with h | h
      · right; left; simp [h, hx]
      · right; right; simp [h, hx]

end GenericField

/-- `X^2 - C a` has degree 2. -/
theorem deg_X2_sub_C (K : Type*) [Field K] (a : K) :
    ((Polynomial.X : Polynomial K) ^ 2 - Polynomial.C a).degree = 2 := by
  rw [Polynomial.degree_X_pow_sub_C]
  · norm_num
  · norm_num

/-- `X^2 - C a` has natDegree 2. -/
theorem nat_deg_X2_sub_C (K : Type*) [Field K] (a : K) :
    ((Polynomial.X : Polynomial K) ^ 2 - Polynomial.C a).natDegree = 2 := by
  rw [Polynomial.natDegree_X_pow_sub_C]

/-- `X^2 - C a` is nonconstant. -/
theorem deg_ne_zero_X2_sub_C (K : Type*) [Field K] (a : K) :
    ((Polynomial.X : Polynomial K) ^ 2 - Polynomial.C a).degree ≠ 0 := by
  rw [deg_X2_sub_C K a]
  norm_num

/-- Every element of an algebraically closed field is a square. -/
theorem exists_sq_eq (K : Type*) [Field K] [IsAlgClosed K] (a : K) :
    ∃ x : K, x ^ 2 = a := by
  obtain ⟨x, hx⟩ :=
    IsAlgClosed.exists_root ((Polynomial.X : Polynomial K) ^ 2 - Polynomial.C a)
      (deg_ne_zero_X2_sub_C K a)
  refine ⟨x, ?_⟩
  have hx' : x * x - a = 0 := by
    simpa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, pow_two] using hx
  have hx'' : x * x = a := sub_eq_zero.mp hx'
  simpa [pow_two] using hx''

section AlgebraicallyClosed

variable {L : Type*} [Field L] [IsAlgClosed L]

/-- Existence of an affine point with nonzero x-coordinate over an algebraically
closed field, witnessing `phi ≠ 1`. -/
theorem exists_x_ne_zero_on_curve (b : L) (_hb : b ≠ 0) :
    ∃ x y : L, OnCurve b x y ∧ x ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_sq_eq L (1 + b)
  refine ⟨1, y, ?_, by norm_num⟩
  simpa [OnCurve] using hy

/-- `phi` is not the identity on the curve over an algebraically closed field. -/
theorem phi_ne_id_exists (b beta : L) (_h2 : (2 : L) ≠ 0) (_hb : b ≠ 0)
    (_hbeta : beta ^ 2 + beta + 1 = 0) (hbeta1 : beta ≠ 1) :
    ∃ x y : L, OnCurve b x y ∧ phi beta (x, y) ≠ (x, y) := by
  obtain ⟨x, y, honc, hxne⟩ := exists_x_ne_zero_on_curve b _hb
  exact ⟨x, y, honc, phi_ne_id_of_x_ne_zero hbeta1 hxne honc⟩

end AlgebraicallyClosed

section GroupTheory

open scoped Nat

variable {G : Type*} [Group G] [Fintype G]

/-- A nontrivial cube root of unity in `ZMod r` satisfies `m^2 + m + 1 = 0`. -/
lemma zmod_cube_eq_one_add {r : ℕ} (hr : Nat.Prime r) {m : ZMod r}
    (hm3 : m ^ 3 = 1) (hm1 : m ≠ 1) : m ^ 2 + m + 1 = 0 := by
  haveI : Fact (Nat.Prime r) := ⟨hr⟩
  have hmul : (m - 1) * (m ^ 2 + m + 1) = 0 := by
    calc
      (m - 1) * (m ^ 2 + m + 1) = m ^ 3 - 1 := by ring
      _ = 0 := by rw [hm3]; ring
  have hm1' : m - 1 ≠ 0 := sub_ne_zero.mpr hm1
  exact (mul_eq_zero.mp hmul).resolve_left hm1'

/-- Abstract R996 group theory: an order-3 automorphism of a cyclic group of prime order
`r > 3` forces `r = 1 mod 6`, and the automorphism is multiplication by a scalar `m`
with `m^3 = 1`, `m ≠ 1`, and `m^2 + m + 1 = 0`. -/
theorem exists_scalar_order_three
    (G : Type*) [Group G] [Fintype G] [hG : IsCyclic G]
    (hr : Nat.Prime (Nat.card G)) (hr3 : 3 < Nat.card G)
    (phi : MulAut G) (hphi3 : phi ^ 3 = 1) (hphine : phi ≠ 1) :
    Nat.card G ≡ 1 [MOD 6] ∧
      ∃ m : ZMod (Nat.card G), m ^ 3 = 1 ∧ m ≠ 1 ∧ m ^ 2 + m + 1 = 0 ∧
        ((IsCyclic.mulAutMulEquiv G) phi).val = m := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let e : MulAut G ≃* (ZMod (Nat.card G))ˣ := IsCyclic.mulAutMulEquiv G
  let m : ZMod (Nat.card G) := (e phi).val
  have hpow : (e phi) ^ 3 = 1 := by
    calc (e phi) ^ 3 = e (phi ^ 3) := by simp
    _ = e 1 := by rw [hphi3]
    _ = 1 := by simp
  have hm3 : m ^ 3 = 1 := by
    simpa [m] using congrArg (fun u : (ZMod (Nat.card G))ˣ => (u : ZMod (Nat.card G))) hpow
  have hm1 : m ≠ 1 := by
    intro hm
    apply hphine
    apply e.injective
    have hval : (e phi : ZMod (Nat.card G)) = 1 := by simpa [m] using hm
    simpa using (Units.val_eq_one.mp hval)
  have hephi_ne : e phi ≠ 1 := by
    intro heq
    apply hm1
    simp [m, heq]
  have hord : orderOf (e phi) = 3 := by
    rw [orderOf_eq_prime_iff]
    exact ⟨hpow, hephi_ne⟩
  have hdvd : orderOf (e phi) ∣ Nat.card (ZMod (Nat.card G))ˣ :=
    orderOf_dvd_natCard (e phi)
  have hcardu : Nat.card (ZMod (Nat.card G))ˣ = Nat.card G - 1 := by
    rw [Nat.card_eq_fintype_card]
    rw [ZMod.card_units_eq_totient (Nat.card G), Nat.totient_prime hr]
  have hdvd' : 3 ∣ Nat.card G - 1 := by
    rw [hord, hcardu] at hdvd
    exact hdvd
  have hodd : Odd (Nat.card G) := (hr.eq_two_or_odd').resolve_left (by omega)
  have h2 : 2 ∣ Nat.card G - 1 := by
    obtain ⟨k, hk⟩ := hodd
    refine ⟨k, ?_⟩
    omega
  have h3 : 3 ∣ Nat.card G - 1 := hdvd'
  have h32 : Nat.Coprime 3 2 := by norm_num
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h3
  have h3a : 3 ∣ a := h32.dvd_of_dvd_mul_left (by
    rw [← ha, hb]
    exact dvd_mul_right 3 b)
  obtain ⟨c, hc⟩ := h3a
  have h6 : 6 ∣ Nat.card G - 1 := by
    refine ⟨c, ?_⟩
    omega
  have hmod : Nat.card G ≡ 1 [MOD 6] := by
    exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ Nat.card G)).2 h6).symm
  refine ⟨hmod, m, hm3, hm1, ?_, rfl⟩
  · exact zmod_cube_eq_one_add hr hm3 hm1

/-- An automorphism with `phi^3 = 1` and `phi != 1` has order exactly 3. -/
theorem orderOf_mulAut_eq_three
    (G : Type*) [Group G] (phi : MulAut G) (h3 : phi ^ 3 = 1) (hne : phi ≠ 1) :
    orderOf phi = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [orderOf_eq_prime_iff]
  exact ⟨h3, hne⟩

/-- Same statement with the order of the cyclic group named explicitly as `r`. -/
theorem exists_scalar_order_three_of_prime_card
    (r : ℕ) (hr : Nat.Prime r) (hr3 : 3 < r)
    (G : Type*) [Group G] [Fintype G] [hG : IsCyclic G] (hcard : Nat.card G = r)
    (phi : MulAut G) (hphi3 : phi ^ 3 = 1) (hphine : phi ≠ 1) :
    r ≡ 1 [MOD 6] ∧
      ∃ m : ZMod r, m ^ 3 = 1 ∧ m ≠ 1 ∧ m ^ 2 + m + 1 = 0 ∧
        (hcard ▸ ((IsCyclic.mulAutMulEquiv G) phi).val) = m := by
  subst r
  exact exists_scalar_order_three G hr hr3 phi hphi3 hphine

end GroupTheory

section AlgebraicallyClosedKernel

variable {L : Type*} [Field L] [IsAlgClosed L]

/-- Over an algebraically closed field (with `char != 2` and `b != 0`), the kernel of
`phi - 1` is exactly `{O, (0, sqrt b), (0, -sqrt b)}`. -/
theorem kernel_classification_algClosed
    (b beta : L) (h2 : (2 : L) ≠ 0) (hb : b ≠ 0) (hbeta1 : beta ≠ 1) :
    ∃ y0 : L, y0 ^ 2 = b ∧
      ∀ p : Option (L × L), IsKernel b beta p ↔
        p = none ∨ p = some (0, y0) ∨ p = some (0, -y0) := by
  obtain ⟨y0, hy0⟩ := exists_sq_eq L b
  refine ⟨y0, hy0, ?_⟩
  intro p
  constructor
  · intro hp
    exact kernel_classification b beta h2 hb hbeta1 y0 hy0 p hp
  · rintro (rfl | rfl | rfl)
    · dsimp [IsKernel]
      exact Or.inl rfl
    · dsimp [IsKernel]
      refine Or.inr ?_
      refine Exists.intro 0 (Exists.intro y0 ?_)
      constructor
      · rfl
      · constructor
        · simpa [OnCurve] using hy0
        · ring
    · dsimp [IsKernel]
      refine Or.inr ?_
      refine Exists.intro 0 (Exists.intro (-y0) ?_)
      constructor
      · rfl
      · constructor
        · simpa [OnCurve] using hy0
        · ring

/-- The algebraically closed kernel consists of three distinct points:
`O`, `(0, sqrt b)` and `(0, -sqrt b)`. -/
theorem kernel_classification_algClosed_three
    (b beta : L) (h2 : (2 : L) ≠ 0) (hb : b ≠ 0) (hbeta1 : beta ≠ 1) :
    ∃ y0 : L, y0 ^ 2 = b ∧ y0 ≠ 0 ∧ y0 ≠ -y0 ∧
      ∀ p : Option (L × L), IsKernel b beta p ↔
        p = none ∨ p = some (0, y0) ∨ p = some (0, -y0) := by
  obtain ⟨y0, hy0, hkernel⟩ := kernel_classification_algClosed b beta h2 hb hbeta1
  refine ⟨y0, hy0, y0_ne_zero hb hy0, y0_ne_neg h2 hb hy0, hkernel⟩

end AlgebraicallyClosedKernel

end ECDLP.R996.Curve

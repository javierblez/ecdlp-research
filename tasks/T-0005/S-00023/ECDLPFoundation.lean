import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

namespace ECDLPFoundation

section ShortWeierstrass

/-- A non-singular short Weierstrass elliptic curve `y^2 = x^3 + a*x + b` over the prime field `F_p = ZMod p`. -/
structure ShortWeierstrassCurve (p : ℕ) [Fact p.Prime] where
  a : ZMod p
  b : ZMod p
  nonsingular : (4 : ZMod p) * a ^ 3 + (27 : ZMod p) * b ^ 2 ≠ 0

/-- An affine rational point `(x, y) ∈ F_p × F_p` on `E : y^2 = x^3 + a*x + b`. -/
structure AffinePoint {p : ℕ} [Fact p.Prime] (E : ShortWeierstrassCurve p) where
  x : ZMod p
  y : ZMod p
  on_curve : y ^ 2 = x ^ 3 + E.a * x + E.b

/-- The set of `F_p`-rational points `E(F_p) = {O} ∪ {(x, y) : y^2 = x^3 + a*x + b}`. -/
inductive CurvePoint {p : ℕ} [Fact p.Prime] (E : ShortWeierstrassCurve p) where
  | zero : CurvePoint E
  | affine : AffinePoint E → CurvePoint E

/-- The affine negation map `(x, y) ↦ (x, -y)` on a short Weierstrass curve over `F_p`. -/
def negAffinePoint {p : ℕ} [Fact p.Prime] {E : ShortWeierstrassCurve p}
    (P : AffinePoint E) : AffinePoint E where
  x := P.x
  y := -P.y
  on_curve := by
    calc
      (-P.y) ^ 2 = P.y ^ 2 := by ring
      _ = P.x ^ 3 + E.a * P.x + E.b := P.on_curve

/-- The negation map on `E(F_p)` fixing the point at infinity and sending `(x, y) ↦ (x, -y)`. -/
def negCurvePoint {p : ℕ} [Fact p.Prime] {E : ShortWeierstrassCurve p} :
    CurvePoint E → CurvePoint E
  | .zero => .zero
  | .affine P => .affine (negAffinePoint P)

theorem negAffinePoint_involutive {p : ℕ} [Fact p.Prime] {E : ShortWeierstrassCurve p}
    (P : AffinePoint E) : negAffinePoint (negAffinePoint P) = P := by
  cases P
  simp [negAffinePoint]

theorem negCurvePoint_involutive {p : ℕ} [Fact p.Prime] {E : ShortWeierstrassCurve p}
    (P : CurvePoint E) : negCurvePoint (negCurvePoint P) = P := by
  cases P with
  | zero => rfl
  | affine Q =>
    simp [negCurvePoint, negAffinePoint_involutive]

/-- A short Weierstrass curve over `F_p` equipped with an abelian group `G` of rational points. -/
structure PrimeFieldCurveGroup (p : ℕ) [Fact p.Prime] (G : Type*) [AddCommGroup G] where
  curve : ShortWeierstrassCurve p

end ShortWeierstrass

section AbstractGroupECDLP

variable {G : Type*} [AddGroup G]

/-- Integer scalar multiplication `k ↦ k • P` as an additive group homomorphism `ℤ →+ G`. -/
def scalarMulHom (P : G) : ℤ →+ G where
  toFun := fun k => k • P
  map_zero' := by simp
  map_add' := fun a b => add_zsmul P a b

theorem scalarMulHom_apply (P : G) (k : ℤ) : scalarMulHom P k = k • P := rfl

theorem scalar_mul_add (P : G) (a b : ℤ) : (a + b) • P = a • P + b • P :=
  add_zsmul P a b

theorem scalar_mul_sub (P : G) (a b : ℤ) : (a - b) • P = a • P - b • P := by
  rw [sub_zsmul, sub_eq_add_neg]

theorem scalar_mul_neg (P : G) (a : ℤ) : (-a) • P = -(a • P) :=
  neg_zsmul P a

/-- If `r` is prime, `P ≠ 0`, and `r • P = 0`, then `P` has exact additive order `r`. -/
theorem order_eq_of_prime (P : G) (r : ℕ) (hr : r.Prime)
    (hP : P ≠ 0) (hmul : r • P = 0) : addOrderOf P = r := by
  have hdvd : addOrderOf P ∣ r := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hmul
  rcases hr.eq_one_or_self_of_dvd (addOrderOf P) hdvd with h1 | hself
  · have hzero : (1 : ℕ) • P = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (by simp [h1])
    simp at hzero
    exact absurd hzero hP
  · exact hself

/-- Two integer scalar multiples coincide iff their difference annihilates `P`. -/
theorem zsmul_eq_iff_sub_zsmul_eq_zero (P : G) (k₁ k₂ : ℤ) :
    k₁ • P = k₂ • P ↔ (k₂ - k₁) • P = 0 := by
  constructor
  · intro h
    rw [sub_zsmul, h]
    simp
  · intro h
    rw [sub_zsmul] at h
    symm
    calc
      k₂ • P = k₂ • P + (-(k₁ • P) + k₁ • P) := by simp
      _ = (k₂ • P + -(k₁ • P)) + k₁ • P := by rw [add_assoc]
      _ = 0 + k₁ • P := by rw [h]
      _ = k₁ • P := by simp

/-- Exact uniqueness of integer discrete logarithms modulo the order `r = addOrderOf P`. -/
theorem dlog_unique_mod_order (P : G) (r : ℕ) (hord : addOrderOf P = r) (k₁ k₂ : ℤ) :
    k₁ • P = k₂ • P ↔ (k₁ : ZMod r) = (k₂ : ZMod r) := by
  rw [zsmul_eq_iff_sub_zsmul_eq_zero, ← addOrderOf_dvd_iff_zsmul_eq_zero, hord,
    ← ZMod.intCast_eq_intCast_iff_dvd_sub]

theorem nsmul_mul_assoc (P : G) (m n : ℕ) : (m * n) • P = m • (n • P) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, add_nsmul, add_nsmul, ih, one_nsmul]

theorem zmod_val_nsmul_add (P : G) (r : ℕ) [NeZero r] (hord : addOrderOf P = r)
    (m n : ZMod r) : (m + n).val • P = m.val • P + n.val • P := by
  have hcast : (((m + n).val : ℤ) : ZMod r) = (((m.val + n.val : ℕ) : ℤ) : ZMod r) := by
    simp
  have hz : ((m + n).val : ℤ) • P = ((m.val + n.val : ℕ) : ℤ) • P :=
    (dlog_unique_mod_order P r hord _ _).mpr hcast
  have hn : (m + n).val • P = (m.val + n.val) • P := by
    simpa only [natCast_zsmul] using hz
  rw [hn, add_nsmul]

theorem zmod_val_nsmul_mul (P : G) (r : ℕ) [NeZero r] (hord : addOrderOf P = r)
    (a b : ZMod r) : (a * b).val • P = a.val • (b.val • P) := by
  have hcast : (((a * b).val : ℤ) : ZMod r) = (((a.val * b.val : ℕ) : ℤ) : ZMod r) := by
    simp
  have hz : ((a * b).val : ℤ) • P = ((a.val * b.val : ℕ) : ℤ) • P :=
    (dlog_unique_mod_order P r hord _ _).mpr hcast
  have hn : (a * b).val • P = (a.val * b.val) • P := by
    simpa only [natCast_zsmul] using hz
  rw [hn, nsmul_mul_assoc]

/-- The induced scalar-multiplication homomorphism `ZMod r →+ G` for a base point of order `r`. -/
def zmodScalarMulHom (P : G) (r : ℕ) [NeZero r] (hord : addOrderOf P = r) : ZMod r →+ G where
  toFun := fun n => n.val • P
  map_zero' := by simp
  map_add' := fun m n => zmod_val_nsmul_add P r hord m n

theorem zmodScalarMulHom_apply (P : G) (r : ℕ) [NeZero r] (hord : addOrderOf P = r)
    (n : ZMod r) : zmodScalarMulHom P r hord n = n.val • P := rfl

theorem zmodScalarMulHom_injective (P : G) (r : ℕ) [NeZero r] (hord : addOrderOf P = r) :
    Function.Injective (zmodScalarMulHom P r hord) := by
  intro n₁ n₂ h
  have hz : (n₁.val : ℤ) • P = (n₂.val : ℤ) • P := by
    simpa only [zmodScalarMulHom_apply, natCast_zsmul] using h
  have hcast : ((n₁.val : ℤ) : ZMod r) = ((n₂.val : ℤ) : ZMod r) :=
    (dlog_unique_mod_order P r hord _ _).mp hz
  simpa [ZMod.natCast_zmod_val] using hcast

/-- Abstract ECDLP relation: `n ∈ ZMod r` is the discrete logarithm of `Q` to base `P`. -/
def IsDiscreteLog (P Q : G) (r : ℕ) (n : ZMod r) : Prop :=
  n.val • P = Q

/-- Uniqueness of the discrete logarithm in `ZMod r` when `addOrderOf P = r`. -/
theorem isDiscreteLog_unique (P Q : G) (r : ℕ) [NeZero r] (hord : addOrderOf P = r)
    {n₁ n₂ : ZMod r} (h₁ : IsDiscreteLog P Q r n₁) (h₂ : IsDiscreteLog P Q r n₂) :
    n₁ = n₂ := by
  unfold IsDiscreteLog at h₁ h₂
  exact zmodScalarMulHom_injective P r hord (h₁.trans h₂.symm)

theorem isDiscreteLog_zero (P : G) (r : ℕ) [NeZero r] : IsDiscreteLog P 0 r 0 := by
  unfold IsDiscreteLog
  simp

theorem isDiscreteLog_add (P Q₁ Q₂ : G) (r : ℕ) [NeZero r] (hord : addOrderOf P = r)
    {n₁ n₂ : ZMod r} (h₁ : IsDiscreteLog P Q₁ r n₁) (h₂ : IsDiscreteLog P Q₂ r n₂) :
    IsDiscreteLog P (Q₁ + Q₂) r (n₁ + n₂) := by
  unfold IsDiscreteLog at h₁ h₂
  change zmodScalarMulHom P r hord (n₁ + n₂) = Q₁ + Q₂
  rw [map_add, zmodScalarMulHom_apply, zmodScalarMulHom_apply, h₁, h₂]

theorem isDiscreteLog_neg (P Q : G) (r : ℕ) [NeZero r] (hord : addOrderOf P = r)
    {n : ZMod r} (hn : IsDiscreteLog P Q r n) :
    IsDiscreteLog P (-Q) r (-n) := by
  unfold IsDiscreteLog at hn
  change zmodScalarMulHom P r hord (-n) = -Q
  rw [map_neg, zmodScalarMulHom_apply, hn]

theorem isDiscreteLog_sub (P Q₁ Q₂ : G) (r : ℕ) [NeZero r] (hord : addOrderOf P = r)
    {n₁ n₂ : ZMod r} (h₁ : IsDiscreteLog P Q₁ r n₁) (h₂ : IsDiscreteLog P Q₂ r n₂) :
    IsDiscreteLog P (Q₁ - Q₂) r (n₁ - n₂) := by
  unfold IsDiscreteLog at h₁ h₂
  change zmodScalarMulHom P r hord (n₁ - n₂) = Q₁ - Q₂
  rw [map_sub, zmodScalarMulHom_apply, zmodScalarMulHom_apply, h₁, h₂]

theorem isDiscreteLog_smul (P Q : G) (r : ℕ) [NeZero r] (hord : addOrderOf P = r)
    (k : ZMod r) {n : ZMod r} (hn : IsDiscreteLog P Q r n) :
    IsDiscreteLog P (k.val • Q) r (k * n) := by
  unfold IsDiscreteLog at hn ⊢
  rw [zmod_val_nsmul_mul P r hord k n, hn]

/-- Collision-to-DLog extraction (Pollard rho / BSGS / R3 foundation):
a nontrivial collision `u₁ • P + v₁ • Q = u₂ • P + v₂ • Q` with `v₁ ≠ v₂` determines `n` uniquely in `ZMod r`. -/
theorem dlog_of_collision (P Q : G) (r : ℕ) [Fact r.Prime]
    (hord : addOrderOf P = r) {n u₁ v₁ u₂ v₂ : ZMod r}
    (hn : IsDiscreteLog P Q r n)
    (hcoll : u₁.val • P + v₁.val • Q = u₂.val • P + v₂.val • Q)
    (hv : v₁ ≠ v₂) :
    n = (u₁ - u₂) * (v₂ - v₁)⁻¹ := by
  unfold IsDiscreteLog at hn
  have : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  have hL : u₁.val • P + v₁.val • Q = zmodScalarMulHom P r hord (u₁ + v₁ * n) := by
    rw [map_add, zmodScalarMulHom_apply, zmodScalarMulHom_apply,
      zmod_val_nsmul_mul P r hord v₁ n, hn]
  have hR : u₂.val • P + v₂.val • Q = zmodScalarMulHom P r hord (u₂ + v₂ * n) := by
    rw [map_add, zmodScalarMulHom_apply, zmodScalarMulHom_apply,
      zmod_val_nsmul_mul P r hord v₂ n, hn]
  have heq : u₁ + v₁ * n = u₂ + v₂ * n :=
    zmodScalarMulHom_injective P r hord (hL.symm.trans (hcoll.trans hR))
  have hlin : (v₂ - v₁) * n = u₁ - u₂ := by
    have hsub : (u₁ + v₁ * n) - (u₂ + v₁ * n) = (u₂ + v₂ * n) - (u₂ + v₁ * n) :=
      congrArg (· - (u₂ + v₁ * n)) heq
    have hl : (u₁ + v₁ * n) - (u₂ + v₁ * n) = u₁ - u₂ := by ring
    have hr : (u₂ + v₂ * n) - (u₂ + v₁ * n) = (v₂ - v₁) * n := by ring
    exact hr.symm.trans (hsub.symm.trans hl)
  have hne : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr hv.symm
  have hinv : (v₂ - v₁) * (v₂ - v₁)⁻¹ = 1 := mul_inv_cancel₀ hne
  calc
    n = n * 1 := (mul_one n).symm
    _ = n * ((v₂ - v₁) * (v₂ - v₁)⁻¹) := by rw [hinv]
    _ = ((v₂ - v₁) * n) * (v₂ - v₁)⁻¹ := by ring
    _ = (u₁ - u₂) * (v₂ - v₁)⁻¹ := by rw [hlin]

/-- Homomorphism / isogeny transfer (R2 foundation): any additive group homomorphism preserves `IsDiscreteLog`. -/
theorem isDiscreteLog_map {H : Type*} [AddGroup H]
    (φ : G →+ H) (P Q : G) (r : ℕ) (n : ZMod r)
    (hn : IsDiscreteLog P Q r n) :
    IsDiscreteLog (φ P) (φ Q) r n := by
  unfold IsDiscreteLog at hn ⊢
  rw [← map_nsmul, hn]

/-- Exact equivalence of ECDLP across any homomorphism `φ : G →+ H` (e.g., an `ℓ`-isogeny with `ℓ ≠ r`)
that does not kill the prime-order base point `P`. -/
theorem isDiscreteLog_transfer_iff {H : Type*} [AddGroup H]
    (φ : G →+ H) (P Q : G) (r : ℕ) [NeZero r] (hr : r.Prime)
    (hmul : r • P = 0) (hφP : φ P ≠ 0)
    (hQ : ∃ m : ZMod r, IsDiscreteLog P Q r m) (n : ZMod r) :
    IsDiscreteLog P Q r n ↔ IsDiscreteLog (φ P) (φ Q) r n := by
  constructor
  · exact isDiscreteLog_map φ P Q r n
  · intro hφn
    rcases hQ with ⟨m, hm⟩
    have hφm : IsDiscreteLog (φ P) (φ Q) r m := isDiscreteLog_map φ P Q r m hm
    have hφmul : r • (φ P) = 0 := by
      rw [← map_nsmul, hmul, map_zero]
    have hordφ : addOrderOf (φ P) = r := order_eq_of_prime (φ P) r hr hφP hφmul
    have hmn : m = n := isDiscreteLog_unique (φ P) (φ Q) r hordφ hφm hφn
    rwa [← hmn]

end AbstractGroupECDLP

section PrimeFieldECDLPInstance

/-- A general prime-field ECDLP instance on a short Weierstrass curve `E / F_p` with prime-order base point `P`. -/
structure PrimeFieldECDLP (p : ℕ) [Fact p.Prime] {G : Type*} [AddCommGroup G]
    (E : PrimeFieldCurveGroup p G) where
  r : ℕ
  r_prime : r.Prime
  base : G
  base_ne_zero : base ≠ 0
  base_order_mul : r • base = 0
  target : G
  target_in_subgroup : ∃ n : ZMod r, IsDiscreteLog base target r n

/-- Every general prime-field ECDLP instance has a unique solution `n ∈ ZMod r`. -/
theorem PrimeFieldECDLP.exists_unique_dlog {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G]
    {E : PrimeFieldCurveGroup p G} (inst : PrimeFieldECDLP p E) :
    ∃! n : ZMod inst.r, IsDiscreteLog inst.base inst.target inst.r n := by
  have : NeZero inst.r := ⟨inst.r_prime.ne_zero⟩
  have hord : addOrderOf inst.base = inst.r :=
    order_eq_of_prime inst.base inst.r inst.r_prime inst.base_ne_zero inst.base_order_mul
  rcases inst.target_in_subgroup with ⟨n, hn⟩
  exact ⟨n, hn, fun m hm => isDiscreteLog_unique inst.base inst.target inst.r hord hm hn⟩

end PrimeFieldECDLPInstance

end ECDLPFoundation

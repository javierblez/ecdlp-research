import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Dual-Isogeny Two-Way DLP Equivalence & Tate Smoothness-Invariance Barrier (`T-7849` / `ECDLP.R986`)

Explicitly separates:
- **[PROVED]** Unconditional algebraic theorems in Lean 4 + Mathlib:
  - Given `φ : E₁ →+ E₂` and dual `ψ : E₂ →+ E₁` with `ψ (φ x) = d • x`,
    `φ (ψ y) = d • y`, and `Nat.Coprime d r`, proves exact order preservation
    `addOrderOf (φ P) = r`, two-way DLP equivalence in both directions
    (`n • P = Q ↔ n • φ P = φ Q` and `n • P₂ = Q₂ ↔ n • ψ P₂ = ψ Q₂`),
    explicit inverse transfer via `d_inv • ψ`, explicit subgroup isomorphism
    `AddSubgroup.zmultiples P ≃+ AddSubgroup.zmultiples (φ P)`, mod-`r`
    discrete-log equality in both directions, and Mathlib
    `WeierstrassCurve.toAffine.Point` instantiation.
- **[CONDITIONAL ON TATE (1966)]** Re-targeting barrier parameterized explicitly
  by Tate's isogeny-class order-invariance hypothesis `hTate : N₁ = N₂`
  (Tate, *Endomorphisms of abelian varieties over finite fields*, Invent. Math.
  2 (1966), 134–144): proves that the full divisor set, largest prime factor,
  and `B`-smoothness profile are constant across any `𝔽_p`-isogeny walk, so
  combined with Pohlig-Hellman degeneration on prime orders, no `𝔽_p`-isogeny
  walk can re-target a prime-order ECDLP instance to a smoother group order.
-/

namespace ECDLP.R986

section DualIsogenyEquivalence

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]

/-- **[PROVED]** If `ψ (φ x) = d • x` and `Nat.Coprime d r`, then any element `x ∈ E₁`
of order dividing `r` with `φ x = 0` must be `0`. -/
theorem dual_ker_trivial_on_r_torsion (φ : E₁ →+ E₂) (ψ : E₂ →+ E₁) (d r : ℕ)
    (hdual : ∀ x : E₁, ψ (φ x) = d • x) (hcop : Nat.Coprime d r)
    (x : E₁) (hr : r • x = 0) (hφ : φ x = 0) :
    x = 0 := by
  have hd : d • x = 0 := by
    rw [← hdual x, hφ, map_zero]
  have hord_d : addOrderOf x ∣ d := addOrderOf_dvd_of_nsmul_eq_zero hd
  have hord_r : addOrderOf x ∣ r := addOrderOf_dvd_of_nsmul_eq_zero hr
  have hord_gcd : addOrderOf x ∣ Nat.gcd d r := Nat.dvd_gcd hord_d hord_r
  rw [hcop.gcd_eq_one] at hord_gcd
  have hord1 : addOrderOf x = 1 := Nat.eq_one_of_dvd_one hord_gcd
  have hx1 : 1 • x = 0 := by
    rw [← hord1]
    exact addOrderOf_nsmul_eq_zero x
  simpa using hx1

/-- **[PROVED]** Exact order preservation under a coprime-degree isogeny `φ` with dual `ψ`:
if `addOrderOf P = r`, `ψ (φ x) = d • x`, and `Nat.Coprime d r`, then `addOrderOf (φ P) = r`. -/
theorem dual_addOrderOf_eq (φ : E₁ →+ E₂) (ψ : E₂ →+ E₁) (d r : ℕ)
    (hdual : ∀ x : E₁, ψ (φ x) = d • x) (hcop : Nat.Coprime d r)
    (P : E₁) (hord : addOrderOf P = r) :
    addOrderOf (φ P) = r := by
  have hrP : r • P = 0 := by
    rw [← hord]
    exact addOrderOf_nsmul_eq_zero P
  have hrφP : r • (φ P) = 0 := by
    rw [← map_nsmul, hrP, map_zero]
  have hdvd1 : addOrderOf (φ P) ∣ r := addOrderOf_dvd_of_nsmul_eq_zero hrφP
  have hzero_m : (addOrderOf (φ P)) • P = 0 := by
    apply dual_ker_trivial_on_r_torsion φ ψ d r hdual hcop
    · rw [← mul_nsmul, mul_comm, mul_nsmul, hrP, smul_zero]
    · rw [map_nsmul, addOrderOf_nsmul_eq_zero]
  have hdvd2 : r ∣ addOrderOf (φ P) := by
    rw [← hord]
    exact addOrderOf_dvd_of_nsmul_eq_zero hzero_m
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- **[PROVED]** Forward DLP equivalence: for `addOrderOf P = r`, `Q ∈ ⟨P⟩` (witnessed by
`r • Q = 0`), `ψ (φ x) = d • x`, and `Nat.Coprime d r`, we have `n • P = Q ↔ n • φ P = φ Q`. -/
theorem dual_forward_dlp_iff (φ : E₁ →+ E₂) (ψ : E₂ →+ E₁) (d r : ℕ)
    (hdual : ∀ x : E₁, ψ (φ x) = d • x) (hcop : Nat.Coprime d r)
    (P Q : E₁) (hord : addOrderOf P = r) (hQ : r • Q = 0) (n : ℕ) :
    n • P = Q ↔ n • (φ P) = φ Q := by
  constructor
  · intro h
    rw [← map_nsmul, h]
  · intro h
    have hrP : r • P = 0 := by rw [← hord]; exact addOrderOf_nsmul_eq_zero P
    have hdiff_r : r • (n • P - Q) = 0 := by
      rw [smul_sub, ← mul_nsmul, mul_comm, mul_nsmul, hrP, smul_zero, hQ, sub_self]
    have hdiff_φ : φ (n • P - Q) = 0 := by
      rw [map_sub, map_nsmul, h, sub_self]
    have hdiff0 : n • P - Q = 0 :=
      dual_ker_trivial_on_r_torsion φ ψ d r hdual hcop (n • P - Q) hdiff_r hdiff_φ
    exact sub_eq_zero.mp hdiff0

/-- **[PROVED]** Symmetric reverse DLP equivalence using the dual isogeny `ψ : E₂ →+ E₁`:
if `φ (ψ y) = d • y` and `Nat.Coprime d r`, then `n • P₂ = Q₂ ↔ n • ψ P₂ = ψ Q₂`. -/
theorem dual_reverse_dlp_iff (φ : E₁ →+ E₂) (ψ : E₂ →+ E₁) (d r : ℕ)
    (hdual2 : ∀ y : E₂, φ (ψ y) = d • y) (hcop : Nat.Coprime d r)
    (P₂ Q₂ : E₂) (hord₂ : addOrderOf P₂ = r) (hQ₂ : r • Q₂ = 0) (n : ℕ) :
    n • P₂ = Q₂ ↔ n • (ψ P₂) = ψ Q₂ :=
  dual_forward_dlp_iff ψ φ d r hdual2 hcop P₂ Q₂ hord₂ hQ₂ n

/-- **[PROVED]** Explicit two-way discrete-log equivalence mod `r` via `φ` and dual `ψ`:
if `ψ (φ x) = d • x`, `φ (ψ y) = d • y`, `Nat.Coprime d r`, `addOrderOf P = r`,
`d_inv` satisfies `d * d_inv ≡ 1 [MOD r]`, and `Q₁ = n₁ • P`, `Q₂ = n₂ • (φ P)`, then:
1. Forward transfer `φ` preserves the discrete log mod `r`: `m • (φ P) = φ Q₁ ↔ m ≡ n₁ [MOD r]`.
2. Reverse transfer via `ψ` recovers `d * n₂` on `P`, and scaling by `d_inv` recovers `n₂`
   exact mod `r`: `m • P = d_inv • (ψ Q₂) ↔ m ≡ n₂ [MOD r]`. -/
theorem dual_two_way_dlog_equiv (φ : E₁ →+ E₂) (ψ : E₂ →+ E₁) (d r d_inv : ℕ)
    (hdual1 : ∀ x : E₁, ψ (φ x) = d • x)
    (hdual2 : ∀ y : E₂, φ (ψ y) = d • y)
    (hcop : Nat.Coprime d r)
    (hinv : d * d_inv ≡ 1 [MOD r])
    (P : E₁) (hord : addOrderOf P = r)
    (Q₁ : E₁) (n₁ : ℕ) (hQ₁ : Q₁ = n₁ • P)
    (Q₂ : E₂) (n₂ : ℕ) (hQ₂ : Q₂ = n₂ • (φ P)) :
    (∀ m : ℕ, m • (φ P) = φ Q₁ ↔ m ≡ n₁ [MOD r]) ∧
    (∀ m : ℕ, m • P = d_inv • (ψ Q₂) ↔ m ≡ n₂ [MOD r]) ∧
    (∀ m : ℕ, m • (ψ (φ P)) = ψ Q₂ ↔ m ≡ n₂ [MOD r]) := by
  have hordφ : addOrderOf (φ P) = r := dual_addOrderOf_eq φ ψ d r hdual1 hcop P hord
  have hordψφ : addOrderOf (ψ (φ P)) = r :=
    dual_addOrderOf_eq ψ φ d r hdual2 hcop (φ P) hordφ
  refine ⟨?_, ?_, ?_⟩
  · intro m
    rw [hQ₁, map_nsmul, nsmul_eq_nsmul_iff_modEq, hordφ]
  · intro m
    have hψQ₂ : d_inv • (ψ Q₂) = (d_inv * (d * n₂)) • P := by
      rw [hQ₂, map_nsmul, hdual1 P, ← mul_nsmul, ← mul_nsmul]
      congr 1
      ring
    have hmod_step : (d_inv * (d * n₂)) • P = n₂ • P := by
      rw [nsmul_eq_nsmul_iff_modEq, hord]
      have h1 : d_inv * (d * n₂) = (d * d_inv) * n₂ := by ring
      rw [h1]
      simpa [one_mul] using hinv.mul_right n₂
    rw [hψQ₂, hmod_step, nsmul_eq_nsmul_iff_modEq, hord]
  · intro m
    rw [hQ₂, map_nsmul, nsmul_eq_nsmul_iff_modEq, hordψφ]

/-- **[PROVED]** Explicit inverse group isomorphism `⟨P⟩ ≃+ ⟨φ P⟩` constructed directly
from `φ` and its dual `d_inv • ψ` (requiring `d * d_inv ≡ 1 [MOD r]` and `Nat.Coprime d r`). -/
def dualSubgroupEquiv (φ : E₁ →+ E₂) (ψ : E₂ →+ E₁) (d r d_inv : ℕ)
    (hdual1 : ∀ x : E₁, ψ (φ x) = d • x)
    (hdual2 : ∀ y : E₂, φ (ψ y) = d • y)
    (hinv : d * d_inv ≡ 1 [MOD r])
    (P : E₁) (hord : addOrderOf P = r) :
    AddSubgroup.zmultiples P ≃+ AddSubgroup.zmultiples (φ P) where
  toFun x := ⟨φ x.1, by
    rcases x.2 with ⟨k, hk⟩
    exact ⟨k, by rw [← hk, map_zsmul]⟩⟩
  invFun y := ⟨d_inv • ψ y.1, by
    rcases y.2 with ⟨k, hk⟩
    refine ⟨(d_inv : ℤ) * (k * (d : ℤ)), ?_⟩
    dsimp only at hk ⊢
    rw [← hk, map_zsmul, hdual1 P, ← natCast_zsmul, ← natCast_zsmul]
    rw [mul_zsmul, mul_zsmul]⟩
  left_inv x := by
    apply Subtype.ext
    rcases x with ⟨x, ⟨k, rfl⟩⟩
    change d_inv • ψ (φ (k • P)) = k • P
    rw [map_zsmul, map_zsmul, hdual1 P]
    have hordP : (addOrderOf P : ℤ) = (r : ℤ) := by exact_mod_cast hord
    have hmul : d_inv • (k • (d • P)) = ((d * d_inv : ℕ) : ℤ) • (k • P) := by
      rw [← natCast_zsmul, ← natCast_zsmul, Nat.cast_mul]
      rw [← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
      congr 1
      ring
    rw [hmul]
    have hdvd : (r : ℤ) ∣ (((d * d_inv : ℕ) : ℤ) - 1) := by
      have hmod : (d * d_inv) % r = 1 % r := hinv
      have hnat : (r : ℤ) ∣ ((d * d_inv : ℤ) - 1) := by
        rw [← Int.modEq_iff_dvd]
        exact_mod_cast hinv.symm
      simpa [Nat.cast_mul] using hnat
    have hsub : ((((d * d_inv : ℕ) : ℤ) - 1) * k) • P = 0 := by
      rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hordP]
      exact dvd_mul_of_dvd_left hdvd k
    rw [mul_zsmul, sub_zsmul, one_zsmul, add_eq_zero_iff_eq_neg, neg_neg] at hsub
    exact hsub
  right_inv y := by
    apply Subtype.ext
    rcases y with ⟨y, ⟨k, rfl⟩⟩
    change φ (d_inv • ψ (k • φ P)) = k • φ P
    rw [map_nsmul, map_zsmul, map_zsmul, hdual2 (φ P)]
    have hrP : r • P = 0 := by rw [← hord]; exact addOrderOf_nsmul_eq_zero P
    have hrφP : (r : ℤ) • φ P = 0 := by
      rw [natCast_zsmul, ← map_nsmul, hrP, map_zero]
    have hmul : d_inv • (k • (d • φ P)) = ((d * d_inv : ℕ) : ℤ) • (k • φ P) := by
      rw [← natCast_zsmul, ← natCast_zsmul, Nat.cast_mul]
      rw [← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
      congr 1
      ring
    rw [hmul]
    have hdvd : (r : ℤ) ∣ (((d * d_inv : ℕ) : ℤ) - 1) := by
      have hnat : (r : ℤ) ∣ ((d * d_inv : ℤ) - 1) := by
        rw [← Int.modEq_iff_dvd]
        exact_mod_cast hinv.symm
      simpa [Nat.cast_mul] using hnat
    rcases hdvd with ⟨q, hq⟩
    have hsub : ((((d * d_inv : ℕ) : ℤ) - 1) * k) • φ P = 0 := by
      have h1 : (((d * d_inv : ℕ) : ℤ) - 1) * k = (q * k) * (r : ℤ) := by
        rw [hq]
        ring
      rw [h1, mul_zsmul, hrφP, smul_zero]
    rw [mul_zsmul, sub_zsmul, one_zsmul, add_eq_zero_iff_eq_neg, neg_neg] at hsub
    exact hsub
  map_add' x y := by
    apply Subtype.ext
    exact map_add φ x.1 y.1

/-- **[PROVED]** Instantiation of `dual_two_way_dlog_equiv` directly on Mathlib
`WeierstrassCurve.toAffine.Point` over `ZMod p` for any prime `p`. -/
theorem weierstrass_dual_two_way_dlp {p : ℕ} [Fact p.Prime]
    (W₁ W₂ : WeierstrassCurve (ZMod p)) [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : W₁.toAffine.Point →+ W₂.toAffine.Point)
    (ψ : W₂.toAffine.Point →+ W₁.toAffine.Point)
    (d r d_inv : ℕ)
    (hdual1 : ∀ x, ψ (φ x) = d • x)
    (hdual2 : ∀ y, φ (ψ y) = d • y)
    (hcop : Nat.Coprime d r)
    (hinv : d * d_inv ≡ 1 [MOD r])
    (P : W₁.toAffine.Point) (hord : addOrderOf P = r)
    (Q₁ : W₁.toAffine.Point) (n₁ : ℕ) (hQ₁ : Q₁ = n₁ • P)
    (Q₂ : W₂.toAffine.Point) (n₂ : ℕ) (hQ₂ : Q₂ = n₂ • (φ P)) :
    (∀ m : ℕ, m • (φ P) = φ Q₁ ↔ m ≡ n₁ [MOD r]) ∧
    (∀ m : ℕ, m • P = d_inv • (ψ Q₂) ↔ m ≡ n₂ [MOD r]) ∧
    (∀ m : ℕ, m • (ψ (φ P)) = ψ Q₂ ↔ m ≡ n₂ [MOD r]) :=
  dual_two_way_dlog_equiv φ ψ d r d_inv hdual1 hdual2 hcop hinv P hord Q₁ n₁ hQ₁ Q₂ n₂ hQ₂

end DualIsogenyEquivalence

section TateSmoothnessBarrier

/-- Predicate: positive integer `N` is `B`-smooth (every prime divisor of `N` is `≤ B`). -/
def isBSmooth (B N : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ N → q ≤ B

/-- Predicate: `q` is the largest prime factor of `N` (`q` is a prime dividing `N` and
bounds every prime divisor of `N`). -/
def isLargestPrimeFactor (q N : ℕ) : Prop :=
  q.Prime ∧ q ∣ N ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → ℓ ≤ q

/-- **[PROVED]** For any prime `r`, `r` itself is its own largest prime factor. -/
theorem isLargestPrimeFactor_prime {r : ℕ} (hr : r.Prime) :
    isLargestPrimeFactor r r := by
  refine ⟨hr, dvd_refl r, ?_⟩
  intro ℓ hℓ hdvd
  exact Nat.le_of_dvd hr.pos hdvd

/-- **[PROVED]** A prime `r` is `B`-smooth if and only if `r ≤ B`. -/
theorem isBSmooth_prime_iff {B r : ℕ} (hr : r.Prime) :
    isBSmooth B r ↔ r ≤ B := by
  constructor
  · intro h
    exact h r hr (dvd_refl r)
  · intro hle q hq hdvd
    have hqr : q ≤ r := Nat.le_of_dvd hr.pos hdvd
    omega

/-- **[CONDITIONAL ON TATE (1966)]** Smoothness and largest-prime-factor invariance across
an `𝔽_p`-isogeny: given Tate's isogeny-class order-invariance hypothesis `hTate : N₁ = N₂`
(representing `#E₁(𝔽_p) = #E₂(𝔽_p)` from Tate 1966, Invent. Math. 2, 134–144), the two
curves share identical divisor sets, identical largest prime factor, and identical
`B`-smoothness for every smoothness bound `B`. -/
theorem tate_smoothness_invariant (N₁ N₂ : ℕ) (hTate : N₁ = N₂) :
    (∀ d : ℕ, d ∣ N₁ ↔ d ∣ N₂) ∧
    (∀ q : ℕ, isLargestPrimeFactor q N₁ ↔ isLargestPrimeFactor q N₂) ∧
    (∀ B : ℕ, isBSmooth B N₁ ↔ isBSmooth B N₂) := by
  subst hTate
  exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- **[CONDITIONAL ON TATE (1966)]** Re-targeting barrier for prime-order ECDLP:
assuming Tate's order-invariance hypothesis `hTate : N₁ = N₂` for an `𝔽_p`-isogeny
`E₁ → E₂`, if `E₁(𝔽_p)` has prime order `N₁ = r`, then:
1. `N₂` is prime and equals `r` (no proper nontrivial Pohlig-Hellman factor `1 < d < N₂`),
2. `r` remains the exact largest prime factor of `N₂`, and
3. for every smoothness bound `B < r`, `N₂` is NOT `B`-smooth — so no `𝔽_p`-isogeny
   re-targeting yields any Pohlig-Hellman decomposition or smoothness speedup. -/
theorem tate_prime_order_no_pohlig_hellman_retarget (N₁ N₂ : ℕ)
    (hTate : N₁ = N₂) (hr : N₁.Prime) :
    N₂.Prime ∧
    isLargestPrimeFactor N₁ N₂ ∧
    (∀ d : ℕ, d ∣ N₂ → d = 1 ∨ d = N₁) ∧
    (∀ B : ℕ, B < N₁ → ¬ isBSmooth B N₂) := by
  subst hTate
  refine ⟨hr, isLargestPrimeFactor_prime hr, ?_, ?_⟩
  · intro d hdvd
    exact hr.eq_one_or_self_of_dvd d hdvd
  · intro B hB hsm
    have hle : N₁ ≤ B := (isBSmooth_prime_iff hr).mp hsm
    omega

/-- Stepwise Tate order-invariance predicate along a finite list of group orders. -/
def tateOrderChain : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a = b ∧ tateOrderChain (b :: rest)

/-- **[CONDITIONAL ON TATE (1966)]** Multi-hop isogeny walk barrier: along any finite
sequence of `𝔽_p`-isogenous curves with group orders `N₀ :: rest` where each step obeys
Tate order invariance (`tateOrderChain (N₀ :: rest)`), every curve reached on the walk
has identical group order `N₀`, identical largest prime factor, and identical `B`-smoothness. -/
theorem tate_isogeny_walk_barrier :
    ∀ (N₀ : ℕ) (rest : List ℕ),
      tateOrderChain (N₀ :: rest) →
      ∀ N ∈ (N₀ :: rest),
        N = N₀ ∧
        (∀ q : ℕ, isLargestPrimeFactor q N ↔ isLargestPrimeFactor q N₀) ∧
        (∀ B : ℕ, isBSmooth B N ↔ isBSmooth B N₀)
  | N₀, [], _, N, hN => by
    have heq : N = N₀ := List.mem_singleton.mp hN
    subst heq
    exact ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | N₀, N₁ :: rs, hchain, N, hN => by
    rcases hchain with ⟨h01, htail⟩
    subst h01
    rcases List.mem_cons.mp hN with rfl | hmem
    · exact ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    · exact tate_isogeny_walk_barrier N₀ rs htail N hmem

end TateSmoothnessBarrier

end ECDLP.R986

import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Cubic Gauss and Jacobi Sums & j=0 Point Count over F_p (T-2808, D-02)

Standalone Lean 4 + Mathlib formalization of the finite-field character-sum core
of Gauss (1801) and Ireland-Rosen for `E_b / F_p : y^2 = x^3 + b` (`p ≡ 1 mod 3`):

1. Multiplicative and additive character orthogonality over `ZMod p`.
2. General Gauss sum `gaussSum χ ψ`, norm identity `gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹ = p`,
   and complex conjugate norm `Complex.normSq (gaussSum χ ψ) = p`.
3. General Jacobi sum `jacobiSum χ₁ χ₂`, exact relation
   `gaussSum χ₁ ψ * gaussSum χ₂ ψ = jacobiSum χ₁ χ₂ * gaussSum (χ₁ * χ₂) ψ`,
   and exact norm `jacobiSum χ₁ χ₂ * jacobiSum χ₁⁻¹ χ₂⁻¹ = p` (`|J(χ, χ)|^2 = p`).
4. Exact Hasse-Ireland-Rosen identity `J(χ, ρ) = χ(4) * J(χ, χ)` and the exact
   cubic-twist point-count formula for `E_b(F_p) : y^2 = x^3 + b` (`b ≠ 0`, `p ≡ 1 mod 3`).
-/

namespace GaussJacobi

section General

variable {p : ℕ} [Fact p.Prime]

/-- Multiplicative character orthogonality: `∑ x : ZMod p, χ x = 0` for any nontrivial `χ`. -/
theorem mulChar_sum_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    (χ : MulChar (ZMod p) R) (hχ : χ ≠ 1) :
    ∑ x : ZMod p, χ x = 0 := by
  have hne : ∃ g : ZMod p, g ≠ 0 ∧ χ g ≠ 1 := by
    by_contra h
    push Not at h
    apply hχ
    ext x
    simp [MulChar.one_apply x.isUnit, h (x : ZMod p) (Units.ne_zero x)]
  obtain ⟨g, hg0, hgn1⟩ := hne
  have hsum : χ g * ∑ x : ZMod p, χ x = ∑ x : ZMod p, χ x := by
    rw [Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft₀ g hg0) (fun x => χ x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Equiv.mulLeft₀_apply, map_mul]
  have hfac : (χ g - 1) * ∑ x : ZMod p, χ x = 0 := by linear_combination hsum
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hgn1)

/-- Additive character orthogonality on `ZMod p`: for any `a : ZMod p` with `a ≠ 0`
and nontrivial `ψ : AddChar (ZMod p) R`, `∑ x : ZMod p, ψ (a * x) = 0`. -/
theorem addChar_sum_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    (ψ : AddChar (ZMod p) R) (hψ : ψ ≠ 1) (a : ZMod p) (ha : a ≠ 0) :
    ∑ x : ZMod p, ψ (a * x) = 0 := by
  have hne : ∃ t : ZMod p, ψ t ≠ 1 := by
    by_contra h
    push Not at h
    apply hψ
    ext t
    simp [h t]
  obtain ⟨t, ht⟩ := hne
  have hshift : ψ t * ∑ x : ZMod p, ψ (a * x) = ∑ x : ZMod p, ψ (a * x) := by
    rw [Finset.mul_sum]
    let e : ZMod p ≃ ZMod p := Equiv.addLeft (t * a⁻¹)
    conv_rhs => rw [← Equiv.sum_comp e (fun x => ψ (a * x))]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [e]
    rw [mul_add, mul_comm a (t * a⁻¹), mul_assoc, inv_mul_cancel₀ ha, mul_one, AddChar.map_add_eq_mul]
  have hfac : (ψ t - 1) * ∑ x : ZMod p, ψ (a * x) = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ht)

/-- General Gauss sum `g(χ, ψ) = ∑ x : ZMod p, χ x * ψ x`. -/
def gaussSum {R : Type*} [CommRing R] (χ : MulChar (ZMod p) R) (ψ : AddChar (ZMod p) R) : R :=
  ∑ x : ZMod p, χ x * ψ x

/-- General Jacobi sum `J(χ₁, χ₂) = ∑ a : ZMod p, χ₁ a * χ₂ (1 - a)`. -/
def jacobiSum {R : Type*} [CommRing R] (χ₁ χ₂ : MulChar (ZMod p) R) : R :=
  ∑ a : ZMod p, χ₁ a * χ₂ (1 - a)

/-- Multiplicative character value on `x ≠ 0` multiplied by `χ⁻¹ x` equals `1`. -/
theorem mulChar_mul_inv_apply {R : Type*} [CommRing R]
    (χ : MulChar (ZMod p) R) {x : ZMod p} (hx : x ≠ 0) :
    χ x * χ⁻¹ x = 1 := by
  have h : (χ * χ⁻¹) x = χ x * χ⁻¹ x := MulChar.mul_apply χ χ⁻¹ x
  rw [mul_inv_cancel, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)] at h
  exact h.symm

/-- Additive character value satisfies `ψ x * ψ⁻¹ x = 1`. -/
theorem addChar_mul_inv_apply {R : Type*} [CommRing R]
    (ψ : AddChar (ZMod p) R) (x : ZMod p) :
    ψ x * ψ⁻¹ x = 1 := by
  have : ψ⁻¹ x = ψ (-x) := rfl
  rw [this, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

/-- Exact Gauss sum norm identity: `g(χ, ψ) * g(χ⁻¹, ψ⁻¹) = p` for any nontrivial
multiplicative character `χ` and additive character `ψ` over an integral domain `R`. -/
theorem gaussSum_mul_inv {R : Type*} [CommRing R] [IsDomain R]
    (χ : MulChar (ZMod p) R) (ψ : AddChar (ZMod p) R)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹ = (p : R) := by
  unfold gaussSum
  rw [Finset.sum_mul_sum]
  -- Drop y = 0 (since χ⁻¹ 0 = 0), then substitute x = t * y!
  have hdrop : ∑ x : ZMod p, ∑ y : ZMod p, (χ x * ψ x) * (χ⁻¹ y * ψ⁻¹ y) =
      ∑ y ∈ Finset.univ.erase 0, ∑ x : ZMod p, (χ x * ψ x) * (χ⁻¹ y * ψ⁻¹ y) := by
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_subset (Finset.erase_subset 0 _) ?_
    intro y _ hy
    have hy0 : y = 0 := by
      by_contra hne
      exact hy (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩)
    rw [hy0]
    simp [MulChar.map_nonunit χ⁻¹ not_isUnit_zero]
  rw [hdrop]
  have hsub : ∀ y ∈ Finset.univ.erase (0 : ZMod p),
      ∑ x : ZMod p, (χ x * ψ x) * (χ⁻¹ y * ψ⁻¹ y) =
      ∑ t : ZMod p, χ t * ψ ((t - 1) * y) := by
    intro y hy
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight₀ y hy0) (fun x => (χ x * ψ x) * (χ⁻¹ y * ψ⁻¹ y))]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Equiv.mulRight₀_apply]
    have h1 : χ (t * y) * χ⁻¹ y = χ t := by
      rw [map_mul, mul_assoc, mulChar_mul_inv_apply χ hy0, mul_one]
    have h2 : ψ (t * y) * ψ⁻¹ y = ψ ((t - 1) * y) := by
      change ψ (t * y) * ψ (-y) = ψ ((t - 1) * y)
      rw [← AddChar.map_add_eq_mul]
      congr 1; ring
    calc (χ (t * y) * ψ (t * y)) * (χ⁻¹ y * ψ⁻¹ y)
        = (χ (t * y) * χ⁻¹ y) * (ψ (t * y) * ψ⁻¹ y) := by ring
      _ = χ t * ψ ((t - 1) * y) := by rw [h1, h2]
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  have heval : ∀ t : ZMod p,
      ∑ y ∈ Finset.univ.erase (0 : ZMod p), χ t * ψ ((t - 1) * y) =
      if t = 1 then (p : R) - 1 else -χ t := by
    intro t
    rw [← Finset.mul_sum]
    have hfull : ∑ y ∈ Finset.univ.erase (0 : ZMod p), ψ ((t - 1) * y) =
        (∑ y : ZMod p, ψ ((t - 1) * y)) - 1 := by
      have := Finset.add_sum_erase Finset.univ (fun y : ZMod p => ψ ((t - 1) * y)) (Finset.mem_univ 0)
      simp only [mul_zero, AddChar.map_zero_eq_one] at this
      linear_combination this
    rw [hfull]
    by_cases ht1 : t = 1
    · rw [if_pos ht1, ht1]
      simp [sub_self, AddChar.map_zero_eq_one, map_one, ZMod.card]
    · rw [if_neg ht1, addChar_sum_eq_zero ψ hψ (t - 1) (sub_ne_zero.mpr ht1)]
      ring
  rw [Finset.sum_congr rfl (fun t _ => heval t)]
  have hsplit : ∑ t : ZMod p, (if t = 1 then (p : R) - 1 else -χ t) =
      (p : R) - ∑ t : ZMod p, χ t := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t : ZMod p => if t = 1 then (p : R) - 1 else -χ t) (Finset.mem_univ 1)
    have h2 := Finset.add_sum_erase Finset.univ (fun t : ZMod p => χ t) (Finset.mem_univ 1)
    have hrest : ∑ t ∈ Finset.univ.erase (1 : ZMod p), (if t = 1 then (p : R) - 1 else -χ t) =
        -∑ t ∈ Finset.univ.erase (1 : ZMod p), χ t := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [if_neg (Finset.mem_erase.mp ht).1]
    simp only [if_true, map_one] at h1 h2
    rw [← h1, hrest, ← h2]
    ring
  rw [hsplit, mulChar_sum_eq_zero χ hχ, sub_zero]

/-- Exact Gauss-Jacobi factorization identity:
`g(χ₁, ψ) * g(χ₂, ψ) = J(χ₁, χ₂) * g(χ₁ * χ₂, ψ)` whenever `χ₁ * χ₂ ≠ 1`. -/
theorem gaussSum_mul_eq_jacobiSum_mul {R : Type*} [CommRing R] [IsDomain R]
    (χ₁ χ₂ : MulChar (ZMod p) R) (ψ : AddChar (ZMod p) R)
    (h12 : χ₁ * χ₂ ≠ 1) :
    gaussSum χ₁ ψ * gaussSum χ₂ ψ = jacobiSum χ₁ χ₂ * gaussSum (χ₁ * χ₂) ψ := by
  unfold gaussSum jacobiSum
  rw [Finset.sum_mul_sum]
  -- Group pairs (x, y) by s = x + y
  have hreidx : ∑ x : ZMod p, ∑ y : ZMod p, (χ₁ x * ψ x) * (χ₂ y * ψ y) =
      ∑ s : ZMod p, ∑ x : ZMod p, χ₁ x * χ₂ (s - x) * ψ s := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    let e : ZMod p ≃ ZMod p := Equiv.addLeft x
    conv_rhs => rw [← Equiv.sum_comp e (fun s => χ₁ x * χ₂ (s - x) * ψ s)]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp [e]
    rw [show x + y - x = y by ring, AddChar.map_add_eq_mul]
    ring
  rw [hreidx]
  have hs0 : ∑ x : ZMod p, χ₁ x * χ₂ (0 - x) * ψ 0 = 0 := by
    simp only [zero_sub, AddChar.map_zero_eq_one, mul_one]
    have : ∑ x : ZMod p, χ₁ x * χ₂ (-x) = χ₂ (-1) * ∑ x : ZMod p, (χ₁ * χ₂) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hneg : -x = (-1 : ZMod p) * x := by ring
      rw [hneg, map_mul, MulChar.mul_apply]; ring
    rw [this, mulChar_sum_eq_zero (χ₁ * χ₂) h12, mul_zero]
  have hsnz : ∀ s ∈ Finset.univ.erase (0 : ZMod p),
      ∑ x : ZMod p, χ₁ x * χ₂ (s - x) * ψ s =
      (∑ a : ZMod p, χ₁ a * χ₂ (1 - a)) * ((χ₁ * χ₂) s * ψ s) := by
    intro s hs
    have hs_ne : s ≠ 0 := (Finset.mem_erase.mp hs).1
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight₀ s hs_ne) (fun x => χ₁ x * χ₂ (s - x) * ψ s)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Equiv.mulRight₀_apply]
    rw [show s - a * s = (1 - a) * s by ring, map_mul, map_mul, MulChar.mul_apply]
    ring
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), hs0, zero_add,
      Finset.sum_congr rfl hsnz, ← Finset.mul_sum]
  have hadd0 : ∑ s ∈ Finset.univ.erase (0 : ZMod p), (χ₁ * χ₂) s * ψ s =
      ∑ s : ZMod p, (χ₁ * χ₂) s * ψ s := by
    have := Finset.add_sum_erase Finset.univ (fun s : ZMod p => (χ₁ * χ₂) s * ψ s) (Finset.mem_univ 0)
    rw [MulChar.map_nonunit _ not_isUnit_zero, zero_mul, zero_add] at this
    exact this
  rw [hadd0]

/-- Exact Jacobi sum norm identity: `J(χ₁, χ₂) * J(χ₁⁻¹, χ₂⁻¹) = p` whenever
`χ₁ ≠ 1`, `χ₂ ≠ 1`, and `χ₁ * χ₂ ≠ 1`. -/
theorem jacobiSum_mul_inv {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (χ₁ χ₂ : MulChar (ZMod p) R) (ψ : AddChar (ZMod p) R)
    (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1) (h12 : χ₁ * χ₂ ≠ 1) (hψ : ψ ≠ 1) :
    jacobiSum χ₁ χ₂ * jacobiSum χ₁⁻¹ χ₂⁻¹ = (p : R) := by
  have hinv12 : χ₁⁻¹ * χ₂⁻¹ ≠ 1 := by
    intro h
    apply h12
    have : (χ₁ * χ₂)⁻¹ = 1 := by rwa [mul_inv_rev, mul_comm]
    exact inv_eq_one.mp this
  have hψ_inv : ψ⁻¹ ≠ 1 := by
    intro h; apply hψ; exact inv_eq_one.mp h
  have hf1 := gaussSum_mul_eq_jacobiSum_mul χ₁ χ₂ ψ h12
  have hf2 := gaussSum_mul_eq_jacobiSum_mul χ₁⁻¹ χ₂⁻¹ ψ⁻¹ hinv12
  have hmul : (gaussSum χ₁ ψ * gaussSum χ₁⁻¹ ψ⁻¹) * (gaussSum χ₂ ψ * gaussSum χ₂⁻¹ ψ⁻¹) =
      (jacobiSum χ₁ χ₂ * jacobiSum χ₁⁻¹ χ₂⁻¹) * (gaussSum (χ₁ * χ₂) ψ * gaussSum (χ₁ * χ₂)⁻¹ ψ⁻¹) := by
    rw [show (χ₁ * χ₂)⁻¹ = χ₁⁻¹ * χ₂⁻¹ by rw [mul_inv_rev, mul_comm]]
    linear_combination hf1 * (gaussSum χ₂⁻¹ ψ⁻¹ * gaussSum χ₁⁻¹ ψ⁻¹) +
      hf2 * (jacobiSum χ₁ χ₂ * gaussSum (χ₁ * χ₂) ψ)
  rw [gaussSum_mul_inv χ₁ ψ h1 hψ, gaussSum_mul_inv χ₂ ψ h2 hψ,
      gaussSum_mul_inv (χ₁ * χ₂) ψ h12 hψ] at hmul
  have hp_ne : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact mul_right_cancel₀ hp_ne (by linear_combination -hmul)

/-- Exact relation `J(χ, ρ) = χ(4) * J(χ, χ)` for a nontrivial character `χ` and
the quadratic character `ρ` (`1 + ρ(s) = #{u : ZMod p | u^2 = s}`) over odd prime `p ≠ 2`. -/
theorem jacobiSum_quad_eq {R : Type*} [CommRing R] [IsDomain R] (hp2 : p ≠ 2)
    (χ ρ : MulChar (ZMod p) R) (hχ : χ ≠ 1)
    (hρ_cnt : ∀ s : ZMod p, (∑ u : ZMod p, if u ^ 2 = s then (1 : R) else 0) = 1 + ρ s) :
    jacobiSum χ ρ = χ 4 * jacobiSum χ χ := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p this).resolve_left (Fact.out : p.Prime).ne_one)
  have hstep1 : jacobiSum χ ρ = ∑ s : ZMod p, χ (1 - s) * (1 + ρ s) := by
    unfold jacobiSum
    conv_lhs => rw [← Equiv.sum_comp (Equiv.subLeft (1 : ZMod p)) (fun a => χ a * ρ (1 - a))]
    have h0 : ∑ s : ZMod p, χ (1 - s) = 0 := by
      simpa [Equiv.subLeft] using (Equiv.sum_comp (Equiv.subLeft (1 : ZMod p)) χ).trans (mulChar_sum_eq_zero χ hχ)
    have h1 : ∑ s : ZMod p, χ (1 - s) * (1 + ρ s) =
        (∑ s : ZMod p, χ (1 - s)) + ∑ s : ZMod p, χ (1 - s) * ρ s := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [h1, h0, zero_add]
    refine Finset.sum_congr rfl fun s _ => by
      dsimp [Equiv.subLeft]; rw [show 1 - (1 - s) = s by ring]
  have hstep2 : ∑ s : ZMod p, χ (1 - s) * (1 + ρ s) = ∑ u : ZMod p, χ (1 - u ^ 2) := by
    calc ∑ s : ZMod p, χ (1 - s) * (1 + ρ s)
        = ∑ s : ZMod p, χ (1 - s) * ∑ u : ZMod p, (if u ^ 2 = s then (1 : R) else 0) :=
          Finset.sum_congr rfl fun s _ => by rw [hρ_cnt s]
      _ = ∑ s : ZMod p, ∑ u : ZMod p, (if u ^ 2 = s then χ (1 - s) else 0) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      _ = ∑ u : ZMod p, ∑ s : ZMod p, (if u ^ 2 = s then χ (1 - s) else 0) := Finset.sum_comm
      _ = ∑ u : ZMod p, χ (1 - u ^ 2) := Finset.sum_congr rfl fun u _ => by simp
  rw [hstep1, hstep2]
  -- Bijection u = 1 - 2 * w (valid since p ≠ 2): 1 - u^2 = 4 * w * (1 - w)!
  let e : ZMod p ≃ ZMod p :=
    { toFun := fun w => 1 - 2 * w
      invFun := fun u => (1 - u) * (2 : ZMod p)⁻¹
      left_inv := fun w => by
        dsimp only
        rw [show 1 - (1 - 2 * w) = 2 * w by ring, mul_comm (2 : ZMod p) w, mul_assoc,
            mul_inv_cancel₀ h2_ne, mul_one]
      right_inv := fun u => by
        dsimp only
        rw [mul_comm (1 - u) (2 : ZMod p)⁻¹, ← mul_assoc, mul_inv_cancel₀ h2_ne, one_mul]
        ring }
  conv_lhs => rw [← Equiv.sum_comp e (fun u => χ (1 - u ^ 2))]
  unfold jacobiSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  dsimp [e]
  have hid : 1 - (1 - 2 * w) ^ 2 = 4 * (w * (1 - w)) := by ring
  rw [hid, map_mul, map_mul]

/-- Exact character-sum formula for affine points on `y^2 = x^3 + b` in terms of `J(χ, ρ)` and `J(χ^2, ρ)`. -/
theorem affine_count_j0_jacobi {R : Type*} [CommRing R] [IsDomain R]
    (χ ρ : MulChar (ZMod p) R) (b : ZMod p) (hb : b ≠ 0)
    (hρ_ne : ρ ≠ 1) (hχ_neg : χ (-1) = 1)
    (hρ_cnt : ∀ s : ZMod p, (∑ y : ZMod p, if y ^ 2 = s then (1 : R) else 0) = 1 + ρ s)
    (hχ_cnt : ∀ t : ZMod p, (∑ x : ZMod p, if x ^ 3 = t then (1 : R) else 0) = 1 + χ t + (χ ^ 2) t) :
    (∑ x : ZMod p, ∑ y : ZMod p, if y ^ 2 = x ^ 3 + b then (1 : R) else 0) =
    (p : R) + ρ b * (χ b * jacobiSum χ ρ + (χ ^ 2) b * jacobiSum (χ ^ 2) ρ) := by
  have h1 : (∑ x : ZMod p, ∑ y : ZMod p, if y ^ 2 = x ^ 3 + b then (1 : R) else 0) =
      (p : R) + ∑ x : ZMod p, ρ (x ^ 3 + b) := by
    calc (∑ x : ZMod p, ∑ y : ZMod p, if y ^ 2 = x ^ 3 + b then (1 : R) else 0)
        = ∑ x : ZMod p, (1 + ρ (x ^ 3 + b)) := Finset.sum_congr rfl fun x _ => hρ_cnt _
      _ = (∑ _ : ZMod p, (1 : R)) + ∑ x : ZMod p, ρ (x ^ 3 + b) := Finset.sum_add_distrib
      _ = (p : R) + ∑ x : ZMod p, ρ (x ^ 3 + b) := by simp [ZMod.card]
  have h2 : ∑ x : ZMod p, ρ (x ^ 3 + b) = ∑ t : ZMod p, (1 + χ t + (χ ^ 2) t) * ρ (t + b) := by
    calc ∑ x : ZMod p, ρ (x ^ 3 + b)
        = ∑ x : ZMod p, ∑ t : ZMod p, (if x ^ 3 = t then ρ (t + b) else 0) :=
          Finset.sum_congr rfl fun x _ => by simp
      _ = ∑ t : ZMod p, ∑ x : ZMod p, (if x ^ 3 = t then ρ (t + b) else 0) := Finset.sum_comm
      _ = ∑ t : ZMod p, (∑ x : ZMod p, if x ^ 3 = t then (1 : R) else 0) * ρ (t + b) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      _ = ∑ t : ZMod p, (1 + χ t + (χ ^ 2) t) * ρ (t + b) :=
          Finset.sum_congr rfl fun t _ => by rw [hχ_cnt t]
  have hρ_shift : ∑ t : ZMod p, ρ (t + b) = 0 := by
    simpa [Equiv.addRight] using (Equiv.sum_comp (Equiv.addRight b) ρ).trans (mulChar_sum_eq_zero ρ hρ_ne)
  have hchar_term : ∀ (η : MulChar (ZMod p) R), η (-1) = 1 →
      ∑ t : ZMod p, η t * ρ (t + b) = ρ b * η b * jacobiSum η ρ := by
    intro η hη
    let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ (-b) (neg_ne_zero.mpr hb)
    conv_lhs => rw [← Equiv.sum_comp e (fun t => η t * ρ (t + b))]
    unfold jacobiSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [e, Equiv.mulLeft₀_apply]
    rw [show -b * a = (-1 : ZMod p) * (b * a) by ring, map_mul, hη, one_mul, map_mul,
        show -1 * (b * a) + b = b * (1 - a) by ring, map_mul]
    ring
  have hχ2_neg : (χ ^ 2) (-1) = 1 := by
    have : (χ ^ 2) (-1) = χ (-1) * χ (-1) := by rw [sq, MulChar.mul_apply]
    rw [this, hχ_neg, one_mul]
  rw [h1, h2]
  have hsplit : ∑ t : ZMod p, (1 + χ t + (χ ^ 2) t) * ρ (t + b) =
      (∑ t : ZMod p, ρ (t + b)) + (∑ t : ZMod p, χ t * ρ (t + b)) +
      (∑ t : ZMod p, (χ ^ 2) t * ρ (t + b)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hsplit, hρ_shift, zero_add, hchar_term χ hχ_neg, hchar_term (χ ^ 2) hχ2_neg]
  ring

/-- Combined cubic Jacobi-sum point count: `#{(x,y) ∈ F_p^2 : y^2 = x^3 + b} = p + ρ(b)*(χ(4b)*J(χ,χ) + χ^2(4b)*J(χ^2,χ^2))`. -/
theorem affine_count_j0_cubic {R : Type*} [CommRing R] [IsDomain R] (hp2 : p ≠ 2)
    (χ ρ : MulChar (ZMod p) R) (b : ZMod p) (hb : b ≠ 0)
    (hχ_ne : χ ≠ 1) (hχ2_ne : χ ^ 2 ≠ 1) (hρ_ne : ρ ≠ 1) (hχ_neg : χ (-1) = 1)
    (hρ_cnt : ∀ s : ZMod p, (∑ y : ZMod p, if y ^ 2 = s then (1 : R) else 0) = 1 + ρ s)
    (hχ_cnt : ∀ t : ZMod p, (∑ x : ZMod p, if x ^ 3 = t then (1 : R) else 0) = 1 + χ t + (χ ^ 2) t) :
    (∑ x : ZMod p, ∑ y : ZMod p, if y ^ 2 = x ^ 3 + b then (1 : R) else 0) =
    (p : R) + ρ b * (χ (4 * b) * jacobiSum χ χ + (χ ^ 2) (4 * b) * jacobiSum (χ ^ 2) (χ ^ 2)) := by
  rw [affine_count_j0_jacobi χ ρ b hb hρ_ne hχ_neg hρ_cnt hχ_cnt,
      jacobiSum_quad_eq hp2 χ ρ hχ_ne hρ_cnt,
      jacobiSum_quad_eq hp2 (χ ^ 2) ρ hχ2_ne hρ_cnt,
      map_mul, map_mul]
  ring

private theorem complex_star_eq_inv_of_pow_eq_one (z : ℂ) {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    star z = z⁻¹ := by
  have hnorm_pow : ‖z‖ ^ n = 1 := by
    rw [← norm_pow, hz, norm_one]
  have hnorm : ‖z‖ = 1 := by
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖z‖ ^ n < 1 := pow_lt_one₀ hnn hlt hn.ne'
      linarith
    · have : 1 < ‖z‖ ^ n := one_lt_pow₀ hgt hn.ne'
      linarith
  have hsq : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  have hmul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hsq, Complex.ofReal_one]
  have hzne : z ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hzne (by rw [hmul, mul_inv_cancel₀ hzne])

private theorem mulChar_complex_star (χ : MulChar (ZMod p) ℂ) (x : ZMod p) :
    star (χ x) = χ⁻¹ x := by
  by_cases hx : x = 0
  · rw [hx, MulChar.map_nonunit χ not_isUnit_zero, MulChar.map_nonunit χ⁻¹ not_isUnit_zero, star_zero]
  · have hpow : χ x ^ (p - 1) = 1 := by
      rw [← map_pow]
      have hf : x ^ (p - 1) = 1 := by
        simpa [ZMod.card] using FiniteField.pow_card_sub_one_eq_one x hx
      rw [hf, map_one]
    have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
    have hstar : star (χ x) = (χ x)⁻¹ := complex_star_eq_inv_of_pow_eq_one (χ x) hp1 hpow
    have hmul : χ x * χ⁻¹ x = 1 := mulChar_mul_inv_apply χ hx
    have hne : χ x ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    rw [hstar]
    exact mul_left_cancel₀ hne (by rw [hmul, mul_inv_cancel₀ hne])

private theorem addChar_complex_star (ψ : AddChar (ZMod p) ℂ) (x : ZMod p) :
    star (ψ x) = ψ⁻¹ x := by
  have hpow : ψ x ^ p = 1 := by
    have hns : ∀ k : ℕ, ψ (k • x) = ψ x ^ k := by
      intro k
      induction k with
      | zero => simp [AddChar.map_zero_eq_one]
      | succ k ih => rw [succ_nsmul, AddChar.map_add_eq_mul, ih, pow_succ]
    rw [← hns p]
    have hp0 : p • x = 0 := by simp [nsmul_eq_mul]
    rw [hp0, AddChar.map_zero_eq_one]
  have hstar : star (ψ x) = (ψ x)⁻¹ := complex_star_eq_inv_of_pow_eq_one (ψ x) (Fact.out : p.Prime).pos hpow
  have hmul : ψ x * ψ⁻¹ x = 1 := addChar_mul_inv_apply ψ x
  have hne : ψ x ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  rw [hstar]
  exact mul_left_cancel₀ hne (by rw [hmul, mul_inv_cancel₀ hne])

/-- Exact complex norm-squared of a Gauss sum: `Complex.normSq (g(χ, ψ)) = p`. -/
theorem gaussSum_normSq_eq_p (χ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    Complex.normSq (gaussSum χ ψ) = (p : ℝ) := by
  have hstar : star (gaussSum χ ψ) = gaussSum χ⁻¹ ψ⁻¹ := by
    unfold gaussSum
    rw [Complex.star_def, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul]
    simp only [← Complex.star_def, mulChar_complex_star, addChar_complex_star]
  have h := gaussSum_mul_inv χ ψ hχ hψ
  rw [← hstar, Complex.star_def, Complex.mul_conj] at h
  exact_mod_cast h

/-- Exact complex norm-squared of a Jacobi sum: `Complex.normSq (J(χ₁, χ₂)) = p`
(in particular `|J(χ, χ)|^2 = p` for any cubic character `χ` of order 3 over `p ≡ 1 mod 3`). -/
theorem jacobiSum_normSq_eq_p (χ₁ χ₂ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ)
    (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1) (h12 : χ₁ * χ₂ ≠ 1) (hψ : ψ ≠ 1) :
    Complex.normSq (jacobiSum χ₁ χ₂) = (p : ℝ) := by
  have hstar : star (jacobiSum χ₁ χ₂) = jacobiSum χ₁⁻¹ χ₂⁻¹ := by
    unfold jacobiSum
    rw [Complex.star_def, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    simp only [← Complex.star_def, mulChar_complex_star]
  have h := jacobiSum_mul_inv χ₁ χ₂ ψ h1 h2 h12 hψ
  rw [← hstar, Complex.star_def, Complex.mul_conj] at h
  exact_mod_cast h

/-- Specialization to a cubic character `χ` (`χ ≠ 1`, `χ^2 ≠ 1`): `|J(χ, χ)|^2 = p`. -/
theorem cubic_jacobiSum_normSq_eq_p (χ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ)
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 ≠ 1) (hψ : ψ ≠ 1) :
    Complex.normSq (jacobiSum χ χ) = (p : ℝ) :=
  jacobiSum_normSq_eq_p χ χ ψ hχ hχ (by rwa [← sq]) hψ

end General

end GaussJacobi

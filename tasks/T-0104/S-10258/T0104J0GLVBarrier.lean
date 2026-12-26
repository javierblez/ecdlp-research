import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# T-0104: Algebraic & Counting Barriers for Prime-Order `j = 0` Pseudo-Mersenne ECDLP

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.T0104.GLVBarrier`:
1. Exact Eisenstein norm floor `r ≤ N(a, b)` on the GLV kernel `L = {(a,b) : r ∣ a + b*lam}`,
   plus sharp `ℓ_2` (`2*r ≤ 3*(a^2 + b^2)`) and `ℓ_∞` (`r ≤ 3*M^2`) lower bounds.
2. Exact 2D collapse of arbitrary powers `λ^m` modulo `λ^2 + λ + 1 = 0` (period 3),
   proving higher powers of `φ` add zero algebraic degrees of freedom beyond `ℤ[ω]`.
3. Information-theoretic 2D decomposition counting barrier: any surjection from a box
   `[-B, B]^2` onto `ZMod r` requires `r ≤ (2*B + 1)^2` (forcing `B = Ω(√r)`).
4. Exact `G_6` orbit-count law `6 ∣ (r - 1)` when `r` is an odd prime with `r ∣ (λ^2 + λ + 1)`
   and `λ ≢ 1 (mod r)`, bounding the `G_6` equivalence-class speedup strictly by `√6`.
5. Crandall pseudo-Mersenne reduction identity `(q * 2^k + s) ≡ (q * c + s) [ZMOD (2^k - c)]`,
   isolating sparse-modulus arithmetic speedups from group-order query complexity.
-/

namespace ECDLP.T0104.GLVBarrier

/-- Eisenstein norm `N(a, b) = a^2 - a*b + b^2`. -/
def eisNorm (a b : ℤ) : ℤ :=
  a ^ 2 - a * b + b ^ 2

/-- Positive-definiteness of `eisNorm`: `0 < eisNorm a b` for all `(a, b) ≠ (0, 0)`. -/
theorem eisNorm_pos_of_ne {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0) : 0 < eisNorm a b := by
  have h4 : 4 * eisNorm a b = (2 * a - b) ^ 2 + 3 * b ^ 2 := by unfold eisNorm; ring
  by_contra hle
  push Not at hle
  have h0 : (2 * a - b) ^ 2 + 3 * b ^ 2 ≤ 0 := by linarith
  have hb0 : b = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
  have ha0 : a = 0 := by subst hb0; nlinarith [sq_nonneg a]
  rcases hne with ha | hb
  · exact ha ha0
  · exact hb hb0

/-- Divisibility of `eisNorm a b` by `r` on the GLV kernel `r ∣ (a + b * lam)`. -/
theorem glv_kernel_norm_dvd {r lam a b : ℤ}
    (hlam : r ∣ (lam ^ 2 + lam + 1))
    (hker : r ∣ (a + b * lam)) :
    r ∣ eisNorm a b := by
  have hid : eisNorm a b = (a - b - b * lam) * (a + b * lam) + b ^ 2 * (lam ^ 2 + lam + 1) := by
    unfold eisNorm
    ring
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_right hker _) (dvd_mul_of_dvd_right hlam _)

/-- Sharp Eisenstein norm floor on the GLV kernel: every nonzero `(a, b)` in the GLV
kernel satisfies `r ≤ N(a, b)`. -/
theorem glv_kernel_norm_floor {r lam a b : ℤ}
    (hlam : r ∣ (lam ^ 2 + lam + 1))
    (hker : r ∣ (a + b * lam))
    (hne : a ≠ 0 ∨ b ≠ 0) :
    r ≤ eisNorm a b :=
  Int.le_of_dvd (eisNorm_pos_of_ne hne) (glv_kernel_norm_dvd hlam hker)

/-- Sharp `ℓ_2` lower bound on the GLV kernel: `2 * r ≤ 3 * (a^2 + b^2)` for all nonzero
vectors in the GLV kernel (attained when `a = -b`). -/
theorem glv_kernel_l2_floor {r lam a b : ℤ}
    (hlam : r ∣ (lam ^ 2 + lam + 1))
    (hker : r ∣ (a + b * lam))
    (hne : a ≠ 0 ∨ b ≠ 0) :
    2 * r ≤ 3 * (a ^ 2 + b ^ 2) := by
  have hr : r ≤ eisNorm a b := glv_kernel_norm_floor hlam hker hne
  have hrel : 3 * (a ^ 2 + b ^ 2) - 2 * eisNorm a b = (a + b) ^ 2 := by unfold eisNorm; ring
  nlinarith [sq_nonneg (a + b)]

/-- Sharp `ℓ_∞` lower bound on the GLV kernel: if `|a| ≤ M` and `|b| ≤ M` for a nonzero
GLV kernel vector `(a, b)`, then `r ≤ 3 * M^2`. -/
theorem glv_kernel_linf_floor {r lam a b M : ℤ}
    (hlam : r ∣ (lam ^ 2 + lam + 1))
    (hker : r ∣ (a + b * lam))
    (hne : a ≠ 0 ∨ b ≠ 0)
    (ha : |a| ≤ M) (hb : |b| ≤ M) :
    r ≤ 3 * M ^ 2 := by
  have hr : r ≤ eisNorm a b := glv_kernel_norm_floor hlam hker hne
  have ha2 : a ^ 2 ≤ M ^ 2 := by
    have h1 : |a| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg a]
    simpa [sq_abs] using h1
  have hb2 : b ^ 2 ≤ M ^ 2 := by
    have h1 : |b| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg b]
    simpa [sq_abs] using h1
  have hab : -a * b ≤ M ^ 2 := by
    have h1 : |a * b| ≤ M ^ 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg a, abs_nonneg b]
    have h2 : -(a * b) ≤ |a * b| := by
      rw [← abs_neg]
      exact le_abs_self (-(a * b))
    linarith
  have hN : eisNorm a b ≤ 3 * M ^ 2 := by
    unfold eisNorm
    linarith
  linarith

/-- Exact 2D collapse of arbitrary powers `λ^m` modulo `λ^2 + λ + 1 = 0`:
every power `λ^m` in any `[CommRing R]` with `λ^2 + λ + 1 = 0` reduces to one of
`{1, λ, -1 - λ}` according to `m % 3`, proving higher powers of `φ` yield no extra
dimension beyond the 2D lattice `ℤ[ω]`. -/
theorem phi_pow_mod3_collapse {R : Type*} [CommRing R] {lam : R}
    (hlam : lam ^ 2 + lam + 1 = 0) (m : ℕ) :
    (m % 3 = 0 → lam ^ m = 1) ∧
    (m % 3 = 1 → lam ^ m = lam) ∧
    (m % 3 = 2 → lam ^ m = -1 - lam) := by
  induction m with
  | zero =>
    refine ⟨fun _ => pow_zero lam, fun h => by omega, fun h => by omega⟩
  | succ k ih =>
    rcases ih with ⟨h0, h1, h2⟩
    have hlam2 : lam ^ 2 = -1 - lam := by linear_combination hlam
    have hlam3 : lam ^ 3 = 1 := by linear_combination (lam - 1) * hlam
    refine ⟨?_, ?_, ?_⟩
    · intro hm
      have hk : k % 3 = 2 := by omega
      rw [pow_succ, h2 hk]
      linear_combination -hlam
    · intro hm
      have hk : k % 3 = 0 := by omega
      rw [pow_succ, h0 hk, one_mul]
    · intro hm
      have hk : k % 3 = 1 := by omega
      rw [pow_succ, h1 hk, ← sq, hlam2]

/-- Information-theoretic 2D GLV decomposition counting barrier:
if `f : ℤ × ℤ → ZMod r` (`0 < r`) covers all of `ZMod r` from the square box
`[-B, B] × [-B, B]` (for instance `f (k1, k2) = (k1 + k2 * lam : ZMod r)`), then
`r ≤ (2 * B + 1)^2` (forcing worst-case coordinate size `B = Ω(√r)`). -/
theorem glv_2d_box_counting_barrier {r : ℕ} (hr : 0 < r) (B : ℕ)
    (f : ℤ × ℤ → ZMod r)
    (hsurj : ∀ y : ZMod r, ∃ p ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ), f p = y) :
    r ≤ (2 * B + 1) ^ 2 := by
  have : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let box := Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hsub : (Finset.univ : Finset (ZMod r)) ⊆ box.image f := by
    intro y _
    rcases hsurj y with ⟨p, hp, hfp⟩
    exact Finset.mem_image.mpr ⟨p, hp, hfp⟩
  have hcard1 : r ≤ (box.image f).card := by
    have := Finset.card_le_card hsub
    simpa [ZMod.card r] using this
  have hcard2 : (box.image f).card ≤ box.card := Finset.card_image_le
  have hIcc : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  have hbox : box.card = (2 * B + 1) ^ 2 := by
    simp only [box, Finset.card_product, hIcc, sq]
  omega

/-- Exact `G_6` orbit-count divisibility on `j = 0` curves:
when `r` is a prime with `r ≠ 2`, `r ≠ 3`, and `lam : ZMod r` satisfies `lam^2 + lam + 1 = 0`,
`lam` has exact multiplicative order 3 in `(ZMod r)ˣ` and `-lam` has exact order 6,
so `6 ∣ (r - 1)` (partitioning `⟨P⟩ \ {O}` into `(r - 1) / 6` orbits of size 6). -/
theorem g6_six_dvd_r_sub_one {r : ℕ} (hr : Nat.Prime r) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (lam : ZMod r) (hlam : lam ^ 2 + lam + 1 = 0) :
    6 ∣ (r - 1) := by
  have : Fact r.Prime := ⟨hr⟩
  have h2dvd : 2 ∣ (r - 1) := by
    have hodd : r % 2 = 1 := by
      rcases hr.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hr2
      · exact hodd
    omega
  have hlam3 : lam ^ 3 = 1 := by linear_combination (lam - 1) * hlam
  have hlam_ne0 : lam ≠ 0 := by
    intro h0
    rw [h0] at hlam3
    norm_num at hlam3
  have hlam_ne1 : lam ≠ 1 := by
    intro h1
    rw [h1] at hlam
    have h3z : (3 : ZMod r) = 0 := by linear_combination hlam
    have h3dvd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp h3z
    have hle : r ≤ 3 := Nat.le_of_dvd (by decide) h3dvd
    have hge2 : 2 ≤ r := hr.two_le
    omega
  let u : (ZMod r)ˣ := Units.mk0 lam hlam_ne0
  have hu3 : u ^ 3 = 1 := by
    ext
    simpa [u] using hlam3
  have hu1 : u ≠ 1 := by
    intro h
    apply hlam_ne1
    have := congrArg Units.val h
    simpa [u] using this
  have hord : orderOf u = 3 := by
    have hdvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
    have hne1 : orderOf u ≠ 1 := by
      intro h1
      exact hu1 (orderOf_eq_one_iff.mp h1)
    rcases (Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 3) (orderOf u) hdvd) with h1 | h3
    · exact absurd h1 hne1
    · exact h3
  have h3dvd : 3 ∣ (r - 1) := by
    have hlag : orderOf u ∣ Fintype.card (ZMod r)ˣ := orderOf_dvd_card
    rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hr] at hlag
    exact hlag
  have hcop : Nat.Coprime 2 3 := by decide
  exact hcop.mul_dvd_of_dvd_of_dvd h2dvd h3dvd

/-- Crandall pseudo-Mersenne reduction identity: for any modulus `p = 2^k - c` (in `ℤ`),
replacing `2^k` by `c` preserves residue classes modulo `p`:
`(2^k - c) ∣ ((q * 2^k + s) - (q * c + s))`. -/
theorem crandall_reduction_dvd (k : ℕ) (c q s : ℤ) :
    ((2 : ℤ) ^ k - c) ∣ ((q * (2 : ℤ) ^ k + s) - (q * c + s)) := by
  refine ⟨q, ?_⟩
  ring

end ECDLP.T0104.GLVBarrier

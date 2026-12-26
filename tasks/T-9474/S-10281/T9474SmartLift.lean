import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# T-9474 (`ECDLP.SmartLift`): Smart's `p`-adic Anomalous-Curve Lift, Formal-Group Linearization mod `p^2`, and Non-Anomalous `gcd(r, p) = 1` Barrier

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.SmartLift`:
1. **Formal-group mod-`p^2` linearization**:
   - All degree `≥ 2` products `(p*u)*(p*v)` vanish modulo `p^2`.
   - Any formal group law `F(z1, z2) = z1 + z2 + z1*z2*g + z1^2*h1 + z2^2*h2` linearizes
     identically modulo `p^2` on `p*ℤ`: `p^2 ∣ (F(p*u1, p*u2) - p*(u1 + u2))`.
   - The formal-group `w`-coordinate `w = z^3 + a*z*w^2 + b*w^3` vanishes modulo `p^2` (in fact `p^3`).
   - Iterated formal-group scalar multiplication satisfies `p^2 ∣ (fgMul n (p*u) - p*(n*u))`.
   - The quotient logarithm `ψ_p(p*u) = u (mod p)` is well-defined modulo `p`.
   - Translating a lifted point `(x, y)` by a kernel element `z = p*u` via
     `(x + 2*p*y*u, y + p*(3*x^2 + a)*u)` preserves `y^2 ≡ x^3 + a*x + b (mod p^2)`.
2. **Hensel lift existence, soundness, and uniqueness modulo `p^2`**:
   - Exact equivalence `p^2 ∣ ((y0 + p*δ)^2 - (x0^3 + a*x0 + b)) ↔ p ∣ (2*y0*δ - q)`.
   - Uniqueness modulo `p^2` when `p` is prime and `¬ (p ∣ 2*y0)`.
   - Constructive existence over `ZMod p` when `p` is prime and `¬ (p ∣ 2*y0)`.
3. **Smart ECDLP recovery soundness & canonical-lift degeneracy**:
   - Exact unique recovery `uQ * uP⁻¹ = n` in `ZMod p` whenever `uQ = n * uP` and `uP ≠ 0`.
   - Invariance under nonzero scaling of `(uP, uQ)`.
   - Explicit canonical-lift degeneracy: when `uP = 0`, every `n : ZMod p` satisfies `0 = n * uP`
     (witnessed by `0 ≠ 1` for prime `p`).
4. **Exact non-anomalous `gcd(r, p) = 1` barrier**:
   - Any `r`-torsion image `u : ZMod p` with `Nat.Coprime r p` satisfies `u = 0`.
   - Every additive homomorphism `Φ : ZMod r →+ ZMod p` for distinct primes `r ≠ p` is identically `0`.
   - Lift-offset masking theorem: when `Nat.Coprime r p`, the map `t ↦ n * uP + r * t` on `ZMod p`
     is surjective (for every target `y : ZMod p`, some kernel offset `t` produces `y`),
     explaining why `[r]Q̃ = [n]([r]P̃) + [r]T` leaks zero information when `r ≠ p`, whereas
     for anomalous `r = p`, `[p]T = 0` eliminates `T` identically.
-/

namespace ECDLP.SmartLift

/-! ## Section 1: Formal-Group Linearization Modulo `p^2` -/

/-- Every product of two elements in `pℤ` is divisible by `p^2`. -/
theorem padic_square_zero_mod_p2 (p u v : ℤ) :
    p ^ 2 ∣ (p * u) * (p * v) := by
  refine ⟨u * v, ?_⟩
  ring

/-- Universal formal-group linearization modulo `p^2`: for any formal group law
`F(z1, z2) = z1 + z2 + z1*z2*g + z1^2*h1 + z2^2*h2` over `ℤ`, evaluating on
`z1 = p*u1`, `z2 = p*u2` linearizes identically modulo `p^2` to `p*(u1 + u2)`. -/
theorem formal_group_linearization_mod_p2 (p u1 u2 g h1 h2 : ℤ) :
    p ^ 2 ∣
      (((p * u1) + (p * u2) + (p * u1) * (p * u2) * g +
        (p * u1) ^ 2 * h1 + (p * u2) ^ 2 * h2) - p * (u1 + u2)) := by
  refine ⟨u1 * u2 * g + u1 ^ 2 * h1 + u2 ^ 2 * h2, ?_⟩
  ring

/-- The formal-group `w`-coordinate `w = z^3 + a*z*w^2 + b*w^3` vanishes modulo `p^3`
(hence modulo `p^2`) whenever `z = p*u` and `w = p*t`. -/
theorem formal_group_w_vanish_mod_p2 (p a b u t : ℤ) :
    p ^ 2 ∣ ((p * u) ^ 3 + a * (p * u) * (p * t) ^ 2 + b * (p * t) ^ 3) := by
  refine ⟨p * (u ^ 3 + a * u * t ^ 2 + b * t ^ 3), ?_⟩
  ring

/-- Iterated formal-group addition modulo `p^2`: given any binary operation `addF` on `ℤ`
that agrees with `+` modulo `p^2` on multiples of `p` (i.e., `p^2 ∣ (addF (p*x) (p*y) - p*(x+y))`),
its `n`-fold iteration `fgMul addF n (p*u)` satisfies `p^2 ∣ (fgMul addF n (p*u) - p*(n*u))`. -/
def fgMul (addF : ℤ → ℤ → ℤ) : ℕ → ℤ → ℤ
  | 0, _ => 0
  | n + 1, z => addF (fgMul addF n z) z

theorem formal_group_scalar_mul_mod_p2 (p : ℤ) (addF : ℤ → ℤ → ℤ)
    (hlin : ∀ x y : ℤ, p ^ 2 ∣ (addF (p * x) (p * y) - p * (x + y)))
    (hcong : ∀ z1 z1' z2 : ℤ, p ^ 2 ∣ (z1 - z1') → p ^ 2 ∣ (addF z1 z2 - addF z1' z2))
    (n : ℕ) (u : ℤ) :
    p ^ 2 ∣ (fgMul addF n (p * u) - p * ((n : ℤ) * u)) := by
  induction n with
  | zero =>
    simp [fgMul]
  | succ k ih =>
    simp only [fgMul, Nat.cast_succ]
    have h1 : p ^ 2 ∣ (addF (fgMul addF k (p * u)) (p * u) - addF (p * ((k : ℤ) * u)) (p * u)) :=
      hcong _ _ _ ih
    have h2 : p ^ 2 ∣ (addF (p * ((k : ℤ) * u)) (p * u) - p * ((k : ℤ) * u + u)) :=
      hlin ((k : ℤ) * u) u
    have hsum := dvd_add h1 h2
    have hid :
        (addF (fgMul addF k (p * u)) (p * u) - addF (p * ((k : ℤ) * u)) (p * u)) +
          (addF (p * ((k : ℤ) * u)) (p * u) - p * ((k : ℤ) * u + u)) =
        addF (fgMul addF k (p * u)) (p * u) - p * (((k : ℤ) + 1) * u) := by
      ring
    rwa [hid] at hsum

/-- Well-definedness of the formal-group logarithm `ψ_p(p*u) = u (mod p)`:
for `p ≠ 0`, `p^2 ∣ (p*u1 - p*u2)` implies `p ∣ (u1 - u2)`. -/
theorem psi_quotient_well_defined_mod_p {p u1 u2 : ℤ} (hp : p ≠ 0)
    (h : p ^ 2 ∣ (p * u1 - p * u2)) :
    p ∣ (u1 - u2) := by
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have h1 : p * (u1 - u2) = p * (p * k) := by
    calc
      p * (u1 - u2) = p * u1 - p * u2 := by ring
      _ = p ^ 2 * k := hk
      _ = p * (p * k) := by ring
  exact mul_left_cancel₀ hp h1

/-- Exact kernel-translation curve preservation modulo `p^2`: translating a lifted point
`(x, y)` on `y^2 ≡ x^3 + a*x + b (mod p^2)` by a kernel point `z = p*u` via
`(x + 2*p*y*u, y + p*(3*x^2 + a)*u)` preserves the curve equation modulo `p^2`. -/
theorem kernel_translation_preserves_curve_mod_p2 {p a b x y u : ℤ}
    (hcurve : p ^ 2 ∣ (y ^ 2 - (x ^ 3 + a * x + b))) :
    p ^ 2 ∣ ((y + p * (3 * x ^ 2 + a) * u) ^ 2 -
      ((x + 2 * p * y * u) ^ 3 + a * (x + 2 * p * y * u) + b)) := by
  have hid :
      (y + p * (3 * x ^ 2 + a) * u) ^ 2 -
        ((x + 2 * p * y * u) ^ 3 + a * (x + 2 * p * y * u) + b) =
      (y ^ 2 - (x ^ 3 + a * x + b)) +
        p ^ 2 * ((3 * x ^ 2 + a) ^ 2 * u ^ 2 - 12 * x * y ^ 2 * u ^ 2 - 8 * p * y ^ 3 * u ^ 3) := by
    ring
  rw [hid]
  exact dvd_add hcurve (dvd_mul_right (p ^ 2) _)

/-! ## Section 2: Hensel Lift Existence, Soundness, and Uniqueness Modulo `p^2` -/

/-- Exact Hensel lift congruence modulo `p^2`: given `x0^3 + a*x0 + b - y0^2 = p*q` (`p ≠ 0`),
`y0 + p*δ` satisfies `(y0 + p*δ)^2 ≡ x0^3 + a*x0 + b (mod p^2)` if and only if
`2*y0*δ ≡ q (mod p)`. -/
theorem hensel_lift_iff_mod_p2 {p a b x0 y0 q δ : ℤ} (hp : p ≠ 0)
    (hmod : x0 ^ 3 + a * x0 + b - y0 ^ 2 = p * q) :
    p ^ 2 ∣ ((y0 + p * δ) ^ 2 - (x0 ^ 3 + a * x0 + b)) ↔ p ∣ (2 * y0 * δ - q) := by
  have hid :
      (y0 + p * δ) ^ 2 - (x0 ^ 3 + a * x0 + b) =
      p * (2 * y0 * δ - q) + p ^ 2 * δ ^ 2 := by
    linear_combination -hmod
  rw [hid]
  constructor
  · intro h
    have hsub : p ^ 2 ∣ p * (2 * y0 * δ - q) := by
      have h2 := dvd_sub h (dvd_mul_right (p ^ 2) (δ ^ 2))
      simpa [add_sub_cancel_right] using h2
    rcases hsub with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul : p * (2 * y0 * δ - q) = p * (p * k) := by
      calc
        p * (2 * y0 * δ - q) = p ^ 2 * k := hk
        _ = p * (p * k) := by ring
    exact mul_left_cancel₀ hp hmul
  · intro h
    rcases h with ⟨k, hk⟩
    refine ⟨k + δ ^ 2, ?_⟩
    calc
      p * (2 * y0 * δ - q) + p ^ 2 * δ ^ 2 = p * (p * k) + p ^ 2 * δ ^ 2 := by rw [hk]
      _ = p ^ 2 * (k + δ ^ 2) := by ring

/-- Uniqueness of the Hensel lift modulo `p^2`: for a prime `p` and non-2-torsion point
(`¬ ((p : ℤ) ∣ 2 * y0)`), any two lifts `y0 + p*δ1` and `y0 + p*δ2` agree modulo `p^2`. -/
theorem hensel_lift_unique_mod_p2 {p : ℕ} (hp : Nat.Prime p)
    {a b x0 y0 q δ1 δ2 : ℤ}
    (hmod : x0 ^ 3 + a * x0 + b - y0 ^ 2 = (p : ℤ) * q)
    (hndvd : ¬ ((p : ℤ) ∣ 2 * y0))
    (h1 : (p : ℤ) ^ 2 ∣ ((y0 + (p : ℤ) * δ1) ^ 2 - (x0 ^ 3 + a * x0 + b)))
    (h2 : (p : ℤ) ^ 2 ∣ ((y0 + (p : ℤ) * δ2) ^ 2 - (x0 ^ 3 + a * x0 + b))) :
    (p : ℤ) ^ 2 ∣ ((y0 + (p : ℤ) * δ1) - (y0 + (p : ℤ) * δ2)) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd1 : (p : ℤ) ∣ (2 * y0 * δ1 - q) := (hensel_lift_iff_mod_p2 hp0 hmod).mp h1
  have hd2 : (p : ℤ) ∣ (2 * y0 * δ2 - q) := (hensel_lift_iff_mod_p2 hp0 hmod).mp h2
  have hdiff : (p : ℤ) ∣ (2 * y0) * (δ1 - δ2) := by
    have hsub := dvd_sub hd1 hd2
    have hid : (2 * y0 * δ1 - q) - (2 * y0 * δ2 - q) = (2 * y0) * (δ1 - δ2) := by ring
    rwa [hid] at hsub
  have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hd : (p : ℤ) ∣ (δ1 - δ2) := by
    rcases hpInt.dvd_or_dvd hdiff with hL | hR
    · exact absurd hL hndvd
    · exact hR
  rcases hd with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  calc
    (y0 + (p : ℤ) * δ1) - (y0 + (p : ℤ) * δ2) = (p : ℤ) * (δ1 - δ2) := by ring
    _ = (p : ℤ) * ((p : ℤ) * k) := by rw [hk]
    _ = (p : ℤ) ^ 2 * k := by ring

/-- Existence of the Hensel lift modulo `p^2`: for any prime `p` and non-2-torsion point
(`¬ ((p : ℤ) ∣ 2 * y0)`), there exists `δ : ℤ` lifting `(x0, y0)` to `y^2 ≡ x^3 + a*x + b (mod p^2)`. -/
theorem hensel_lift_exists_mod_p2 {p : ℕ} (hp : Nat.Prime p)
    {a b x0 y0 q : ℤ}
    (hmod : x0 ^ 3 + a * x0 + b - y0 ^ 2 = (p : ℤ) * q)
    (hndvd : ¬ ((p : ℤ) ∣ 2 * y0)) :
    ∃ δ : ℤ, (p : ℤ) ^ 2 ∣ ((y0 + (p : ℤ) * δ) ^ 2 - (x0 ^ 3 + a * x0 + b)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h2y_ne : ((2 * y0 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (2 * y0) p).mp h0)
  let δz : ZMod p := ((2 * y0 : ℤ) : ZMod p)⁻¹ * (q : ZMod p)
  refine ⟨(δz.val : ℤ), ?_⟩
  rw [hensel_lift_iff_mod_p2 hp0 hmod]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hval : ((δz.val : ℕ) : ZMod p) = δz := ZMod.natCast_zmod_val δz
  rw [hval]
  dsimp only [δz]
  have hmul : (2 * (y0 : ZMod p)) * ((2 * (y0 : ZMod p))⁻¹ * (q : ZMod p)) = (q : ZMod p) := by
    rw [← mul_assoc, mul_inv_cancel₀ (by simpa using h2y_ne), one_mul]
  have hcast : ((2 * y0 : ℤ) : ZMod p) = 2 * (y0 : ZMod p) := by push_cast; ring
  rw [hcast]
  rw [hmul, sub_self]

/-! ## Section 3: Smart ECDLP Recovery Soundness & Canonical-Lift Degeneracy -/

/-- Smart's attack exact dlog recovery soundness over `ZMod p` (prime `p`):
if `uQ = n * uP` and `uP ≠ 0`, then `uQ * uP⁻¹ = n`, and `n` is uniquely determined. -/
theorem smart_dlog_soundness {p : ℕ} (hp : Nat.Prime p) {n uP uQ : ZMod p}
    (hlin : uQ = n * uP) (hP : uP ≠ 0) :
    uQ * uP⁻¹ = n ∧ ∀ m : ZMod p, uQ = m * uP → m = n := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_⟩
  · rw [hlin, mul_assoc, mul_inv_cancel₀ hP, mul_one]
  · intro m hm
    have hmul : m * uP = n * uP := by rw [← hm, hlin]
    exact mul_right_cancel₀ hP hmul

/-- Common nonzero scaling invariance of Smart's ratio `uQ * uP⁻¹` (covers sign flips
`-x/y` vs `x/y` and coordinate rescalings). -/
theorem smart_dlog_scale_invariant {p : ℕ} (hp : Nat.Prime p) {c uP uQ : ZMod p}
    (hc : c ≠ 0) :
    (c * uQ) * (c * uP)⁻¹ = uQ * uP⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  rw [mul_inv, mul_assoc, mul_left_comm uQ c⁻¹, mul_inv_cancel_left₀ hc]

/-- Explicit canonical-lift degeneracy: if `uP = 0` in `ZMod p` (occurring iff `[p]P̃ = O mod p^2`),
then `0 = n * uP` holds for ALL `n : ZMod p`, and in particular two distinct scalars `0 ≠ 1`
both satisfy the recovery relation (zero information about `n`). -/
theorem smart_canonical_lift_degeneracy {p : ℕ} (hp : Nat.Prime p) {uP : ZMod p}
    (hcanon : uP = 0) :
    (∀ n : ZMod p, (0 : ZMod p) = n * uP) ∧
    ((0 : ZMod p) ≠ (1 : ZMod p) ∧ (0 : ZMod p) = 0 * uP ∧ (0 : ZMod p) = 1 * uP) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun n => by simp [hcanon], ?_, by simp [hcanon], by simp [hcanon]⟩
  exact zero_ne_one

/-! ## Section 4: Exact Non-Anomalous `gcd(r, p) = 1` Barrier -/

/-- Exact `r`-torsion collapse in `ZMod p`: when `p` is prime and `Nat.Coprime r p`,
the only `r`-torsion element of `(ZMod p, +)` is `0`. -/
theorem non_anomalous_torsion_collapse {p r : ℕ} (hp : Nat.Prime p)
    (hcop : Nat.Coprime r p) {u : ZMod p} (htor : (r : ZMod p) * u = 0) :
    u = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hr_ne : (r : ZMod p) ≠ 0 := by
    intro hr0
    have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp hr0
    have h1 : p ∣ 1 := by
      have hg : p ∣ Nat.gcd r p := Nat.dvd_gcd hdvd dvd_rfl
      rwa [hcop.gcd_eq_one] at hg
    exact hp.not_dvd_one h1
  exact (mul_eq_zero.mp htor).resolve_left hr_ne

/-- Non-anomalous prime-order homomorphism barrier: for any two distinct primes `r ≠ p`,
every additive group homomorphism `Φ : ZMod r →+ ZMod p` is identically zero.
Hence no `p`-adic lift into `E_1(ℤ/p^2ℤ) ≅ (ℤ/pℤ, +)` can yield a nontrivial homomorphism
from a non-anomalous prime-order group `E(𝔽_p)` of order `r ≠ p`. -/
theorem non_anomalous_hom_trivial {p r : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hne : r ≠ p) (Φ : ZMod r →+ ZMod p) (x : ZMod r) :
    Φ x = 0 := by
  have hcop : Nat.Coprime r p := (Nat.coprime_primes hr hp).mpr hne
  have hrx : r • x = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have htor : (r : ZMod p) * Φ x = 0 := by
    have hmap := congrArg Φ hrx
    rw [map_nsmul, map_zero, nsmul_eq_mul] at hmap
    exact hmap
  exact non_anomalous_torsion_collapse hp hcop htor

/-- Non-anomalous lift-offset one-time-pad masking: when `Nat.Coprime r p`, for any
secret `n`, base image `uP`, and arbitrary target `y : ZMod p`, there exists a unique
kernel lift offset `t : ZMod p` such that `n * uP + r * t = y`. Thus `[r]Q̃ = [n]([r]P̃) + [r]T`
is information-theoretically masked by the unknown lift offset `T ∈ E_1(ℤ/p^2ℤ)` whenever
`r ≠ p`, whereas for anomalous `r = p`, `(p : ZMod p) * t = 0` annihilates `T` identically. -/
theorem non_anomalous_lift_offset_masking {p r : ℕ} (hp : Nat.Prime p)
    (hcop : Nat.Coprime r p) (n uP y : ZMod p) :
    ∃! t : ZMod p, n * uP + (r : ZMod p) * t = y := by
  have : Fact p.Prime := ⟨hp⟩
  have hr_ne : (r : ZMod p) ≠ 0 := by
    intro hr0
    have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp hr0
    have h1 : p ∣ 1 := by
      have hg : p ∣ Nat.gcd r p := Nat.dvd_gcd hdvd dvd_rfl
      rwa [hcop.gcd_eq_one] at hg
    exact hp.not_dvd_one h1
  refine ⟨(r : ZMod p)⁻¹ * (y - n * uP), ?_, ?_⟩
  · dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
    ring
  · intro t ht
    have hrt : (r : ZMod p) * t = y - n * uP := by linear_combination ht
    calc
      t = (r : ZMod p)⁻¹ * ((r : ZMod p) * t) := by rw [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
      _ = (r : ZMod p)⁻¹ * (y - n * uP) := by rw [hrt]

/-- Contrast with the anomalous case `r = p`: the kernel lift offset `(p : ZMod p) * t`
vanishes identically for every `t : ZMod p`, leaving `n * uP + p * t = n * uP`. -/
theorem anomalous_lift_offset_annihilated {p : ℕ} (n uP t : ZMod p) :
    n * uP + (p : ZMod p) * t = n * uP := by
  simp

end ECDLP.SmartLift

import Mathlib

/-!
# T-2470: RFC 9381 ECVRF Full Uniqueness, `≤ 1/r` False-Output Soundness, Cofactor-Clearing Security, & Zero-Loss DDH Pseudorandomness

Standalone Lean 4 + Mathlib formalization over any prime-order elliptic-curve group
`[AddCommGroup G]` with generator `P : G` satisfying `r • P = 0` and `P ≠ 0` (prime `r`):

1. **Prime-order group arithmetic**: `ZMod r` scalar multiplication `ecMul`, algebraic laws,
   trivial kernel (`ecMul_eq_zero_iff`), injectivity (`ecMul_injective`), and prime-order linear
   inversion (`ecMul_solve_of_ord`, explicitly requiring `r • Q = 0`).
2. **RFC 9381 ECVRF completeness, extraction, full uniqueness, & `≤ 1/r` false-output soundness**:
   - ECVRF verification `ecvrfVerify P Y H Γ U V c s : U = [s]P - [c]Y ∧ V = [s]H - [c]Γ`.
   - `ecvrf_completeness`, `ecvrf_two_transcript_extract` (binding BOTH `[x*]P = Y` and `[x*]H = Γ`
     under explicit prime-order checks `r • Y = 0`, `r • H = 0`, `r • Γ = 0`), `ecvrf_full_uniqueness`
     (`x₁ = x₂ ∧ Γ₁ = Γ₂`), and exact `≤ 1 / r` soundness against forging any wrong output
     `Γ ≠ [x]H` (`ecvrf_false_output_unique_c`, `ecvrf_false_output_explicit_c`,
     `ecvrf_false_output_card_le_one`, `ecvrf_false_output_soundness_le_inv_r`).
3. **Small-subgroup cofactor uniqueness break & RFC 9381 cofactor-clearing fix**:
   - `ecvrf_cofactor_uniqueness_break`: any nonzero `h`-torsion point `T` (`h • T = 0, T ≠ 0`)
     creates distinct `Γ + T ≠ Γ` both passing cofactor-multiplied verification under the same proof.
   - `ecvrf_cofactor_clearing_annihilates_torsion`: RFC 9381 clearing `Γ ↦ h • Γ` annihilates `T`
     (`h • (Γ + T) = h • Γ`).
   - `ecvrf_cofactor_clearing_injective_on_prime_subgroup`: whenever `Nat.Coprime h r`, `Q ↦ h • Q`
     is injective on `{Q | r • Q = 0}`, preserving VRF output distinctness
     (`ecvrf_cofactor_cleared_full_uniqueness`).
4. **Exact zero-distance HVZK bijection & zero-loss DDH → ECVRF pseudorandomness reduction**:
   - Explicit `Equiv` bijection `ecvrfHVZKEquiv` between real prover randomness `k` and simulator
     randomness `s`, proving `ecvrf_hvzk_point_commute`, exact equal acceptance counts
     (`ecvrf_hvzk_accept_count_eq`), and exact zero-distance HVZK (`ecvrf_hvzk_zero_distance`).
   - Zero-loss DDH reduction `ecvrf_ddh_real_count_eq` (exact equality of distinguisher acceptance
     counts between real ECVRF and the DDH simulator on real DDH tuples `Z = [a * b]P`) and
     `ecvrf_zero_loss_ddh_advantage_eq` (`Adv_DDH(B) = Adv_ECVRF_PR(Dist)` with zero loss).

Strictly standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace RFC9381ECVRF

open Finset
open scoped Classical

/-! ## 1. Prime-Order Group Arithmetic over `[AddCommGroup G]` -/

section PrimeOrderGroup

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication by `a : ZMod r` in an additive group `G`, defined as `a.val • Q`. -/
def ecMul (a : ZMod r) (Q : G) : G :=
  a.val • Q

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  unfold ecMul
  rw [ZMod.val_zero, zero_nsmul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  have hr : 1 < r := (Fact.out : Nat.Prime r).one_lt
  unfold ecMul
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hr, one_nsmul]

omit [Fact (Nat.Prime r)] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  conv_rhs => rw [← Nat.div_add_mod m r]
  rw [add_nsmul, mul_nsmul, hord, nsmul_zero, zero_add]

theorem ecMul_natCast (Q : G) (hord : r • Q = 0) (m : ℕ) :
    ecMul (m : ZMod r) Q = m • Q := by
  unfold ecMul
  rw [ZMod.val_natCast, nsmul_mod_eq Q hord m]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  unfold ecMul
  rw [ZMod.val_add, nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  unfold ecMul
  rw [ZMod.val_mul, nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

theorem ecMul_neg (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -(ecMul a Q) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ecMul_add Q hord (-a) a, neg_add_cancel, ecMul_zero]

theorem ecMul_sub (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hord a (-b), ecMul_neg Q hord b, ← sub_eq_add_neg]

omit [Fact (Nat.Prime r)] in
theorem ecMul_add_point (a : ZMod r) (A B : G) :
    ecMul a (A + B) = ecMul a A + ecMul a B :=
  smul_add a.val A B

omit [Fact (Nat.Prime r)] in
theorem ord_ecMul (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    r • ecMul a Q = 0 := by
  unfold ecMul
  rw [← mul_nsmul, mul_comm a.val r, mul_nsmul, hord, nsmul_zero]

theorem ecMul_eq_zero_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (a : ZMod r) :
    ecMul a P = 0 ↔ a = 0 := by
  constructor
  · intro ha
    by_contra hne
    have h1 : ecMul (1 : ZMod r) P = 0 := by
      rw [← inv_mul_cancel₀ hne, ecMul_mul P hord a⁻¹ a, ha]
      unfold ecMul
      exact nsmul_zero _
    rw [ecMul_one] at h1
    exact hP h1
  · intro ha
    rw [ha, ecMul_zero]

theorem ecMul_injective (P : G) (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun a : ZMod r => ecMul a P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by
    rw [ecMul_sub P hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

theorem ecMul_solve_of_ord (P Q : G) (hordP : r • P = 0) (hordQ : r • Q = 0)
    (c d : ZMod r) (hd : d ≠ 0) (heq : ecMul d Q = ecMul c P) :
    ecMul (c / d) P = Q := by
  have h1 : ecMul d⁻¹ (ecMul d Q) = ecMul d⁻¹ (ecMul c P) := congrArg (ecMul d⁻¹) heq
  rw [← ecMul_mul Q hordQ, inv_mul_cancel₀ hd, ecMul_one] at h1
  rw [← ecMul_mul P hordP, mul_comm d⁻¹ c, ← div_eq_mul_inv] at h1
  exact h1.symm

end PrimeOrderGroup

/-! ## 2. RFC 9381 ECVRF Completeness, Extraction, Full Uniqueness, & `≤ 1/r` False-Output Soundness -/

section ECVRFCore

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- **RFC 9381 ECVRF verification equations** (RFC 9381 §5.3):
`U = [s]P - [c]Y` and `V = [s]H - [c]Γ`. -/
def ecvrfVerify (P Y H Γ U V : G) (c s : ZMod r) : Prop :=
  U = ecMul s P - ecMul c Y ∧ V = ecMul s H - ecMul c Γ

/-- **RFC 9381 ECVRF completeness**: for honest public key `Y = [x]P`, VRF output `Γ = [x]H`,
nonce `k`, challenge `c`, and response `s = k + c * x`, commitments `U = [k]P` and `V = [k]H`
satisfy `ecvrfVerify`. -/
theorem ecvrf_completeness (P H : G) (hordP : r • P = 0) (hordH : r • H = 0)
    (x k c : ZMod r) :
    ecvrfVerify P (ecMul x P) H (ecMul x H) (ecMul k P) (ecMul k H) c (k + c * x) := by
  constructor
  · rw [ecMul_add P hordP, ← ecMul_mul P hordP, add_sub_cancel_right]
  · rw [ecMul_add H hordH, ← ecMul_mul H hordH, add_sub_cancel_right]

/-- **Two-transcript special-soundness extraction + output binding**:
two valid ECVRF transcripts `(c₁, s₁)` and `(c₂, s₂)` sharing `(U, V)` with `c₁ ≠ c₂`
(under explicit prime-order subgroup checks `r • P = r • Y = r • H = r • Γ = 0`) constructively
extract `x* = (s₁ - s₂) / (c₁ - c₂)` binding BOTH `[x*]P = Y` AND `[x*]H = Γ`. -/
theorem ecvrf_two_transcript_extract (P Y H Γ U V : G)
    (hordP : r • P = 0) (hordY : r • Y = 0) (hordH : r • H = 0) (hordΓ : r • Γ = 0)
    (c₁ s₁ c₂ s₂ : ZMod r) (hne : c₁ ≠ c₂)
    (hv₁ : ecvrfVerify P Y H Γ U V c₁ s₁)
    (hv₂ : ecvrfVerify P Y H Γ U V c₂ s₂) :
    let x_star : ZMod r := (s₁ - s₂) / (c₁ - c₂)
    ecMul x_star P = Y ∧ ecMul x_star H = Γ := by
  have hden : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  have hrelY : ecMul (c₁ - c₂) Y = ecMul (s₁ - s₂) P := by
    rw [ecMul_sub Y hordY, ecMul_sub P hordP]
    have heq : ecMul s₁ P - ecMul c₁ Y = ecMul s₂ P - ecMul c₂ Y := hv₁.1.symm.trans hv₂.1
    calc ecMul c₁ Y - ecMul c₂ Y
        = (ecMul s₁ P - ecMul s₂ P) -
          ((ecMul s₁ P - ecMul c₁ Y) - (ecMul s₂ P - ecMul c₂ Y)) := by abel
      _ = ecMul s₁ P - ecMul s₂ P := by rw [heq, sub_self, sub_zero]
  have hrelΓ : ecMul (c₁ - c₂) Γ = ecMul (s₁ - s₂) H := by
    rw [ecMul_sub Γ hordΓ, ecMul_sub H hordH]
    have heq : ecMul s₁ H - ecMul c₁ Γ = ecMul s₂ H - ecMul c₂ Γ := hv₁.2.symm.trans hv₂.2
    calc ecMul c₁ Γ - ecMul c₂ Γ
        = (ecMul s₁ H - ecMul s₂ H) -
          ((ecMul s₁ H - ecMul c₁ Γ) - (ecMul s₂ H - ecMul c₂ Γ)) := by abel
      _ = ecMul s₁ H - ecMul s₂ H := by rw [heq, sub_self, sub_zero]
  exact ⟨ecMul_solve_of_ord P Y hordP hordY (s₁ - s₂) (c₁ - c₂) hden hrelY,
         ecMul_solve_of_ord H Γ hordH hordΓ (s₁ - s₂) (c₁ - c₂) hden hrelΓ⟩

/-- **ECVRF full uniqueness**: for any prime-order generator `P ≠ 0` (`r • P = 0`), if two
extracted/honest witnesses `(x₁, Γ₁)` and `(x₂, Γ₂)` both bind to the same public key `Y` and
hash-to-curve point `H`, then `x₁ = x₂` and `Γ₁ = Γ₂` identically (even under malicious keys). -/
theorem ecvrf_full_uniqueness (P Y H Γ₁ Γ₂ : G)
    (hordP : r • P = 0) (hP : P ≠ 0) (x₁ x₂ : ZMod r)
    (h1P : ecMul x₁ P = Y) (h1H : ecMul x₁ H = Γ₁)
    (h2P : ecMul x₂ P = Y) (h2H : ecMul x₂ H = Γ₂) :
    x₁ = x₂ ∧ Γ₁ = Γ₂ := by
  have hx : x₁ = x₂ := ecMul_injective P hordP hP (h1P.trans h2P.symm)
  exact ⟨hx, by rw [← h1H, ← h2H, hx]⟩

/-- **Unique challenge under any false VRF output `Γ ≠ [x]H`**:
even for an adversary knowing `x` and `h` (`Y = [x]P`, `H = [h]P`), if `Γ = [g]P` is a false
output (`g ≠ x * h`), then for ANY fixed commitments `(U, V)` (not even restricted to `⟨P⟩`),
any two valid proofs `(c₁, s₁)` and `(c₂, s₂)` MUST satisfy `c₁ = c₂`. -/
theorem ecvrf_false_output_unique_c (P U V : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (x h g : ZMod r) (hfalse : g ≠ x * h) (c₁ s₁ c₂ s₂ : ZMod r)
    (hv₁ : ecvrfVerify P (ecMul x P) (ecMul h P) (ecMul g P) U V c₁ s₁)
    (hv₂ : ecvrfVerify P (ecMul x P) (ecMul h P) (ecMul g P) U V c₂ s₂) :
    c₁ = c₂ := by
  have hPeq : ecMul (s₁ - s₂) P = ecMul ((c₁ - c₂) * x) P := by
    rw [ecMul_sub P hordP, ecMul_mul P hordP, ecMul_sub (ecMul x P) (ord_ecMul P hordP x)]
    have heq : ecMul s₁ P - ecMul c₁ (ecMul x P) = ecMul s₂ P - ecMul c₂ (ecMul x P) :=
      hv₁.1.symm.trans hv₂.1
    calc ecMul s₁ P - ecMul s₂ P
        = (ecMul c₁ (ecMul x P) - ecMul c₂ (ecMul x P)) +
          ((ecMul s₁ P - ecMul c₁ (ecMul x P)) - (ecMul s₂ P - ecMul c₂ (ecMul x P))) := by abel
      _ = ecMul c₁ (ecMul x P) - ecMul c₂ (ecMul x P) := by rw [heq, sub_self, add_zero]
  have hs_diff : s₁ - s₂ = (c₁ - c₂) * x := ecMul_injective P hordP hP hPeq
  have hHeq : ecMul ((s₁ - s₂) * h) P = ecMul ((c₁ - c₂) * g) P := by
    rw [ecMul_mul P hordP, ecMul_sub (ecMul h P) (ord_ecMul P hordP h),
        ecMul_mul P hordP, ecMul_sub (ecMul g P) (ord_ecMul P hordP g)]
    have heq : ecMul s₁ (ecMul h P) - ecMul c₁ (ecMul g P) =
        ecMul s₂ (ecMul h P) - ecMul c₂ (ecMul g P) := hv₁.2.symm.trans hv₂.2
    calc ecMul s₁ (ecMul h P) - ecMul s₂ (ecMul h P)
        = (ecMul c₁ (ecMul g P) - ecMul c₂ (ecMul g P)) +
          ((ecMul s₁ (ecMul h P) - ecMul c₁ (ecMul g P)) -
           (ecMul s₂ (ecMul h P) - ecMul c₂ (ecMul g P))) := by abel
      _ = ecMul c₁ (ecMul g P) - ecMul c₂ (ecMul g P) := by rw [heq, sub_self, add_zero]
  have hh_diff : (s₁ - s₂) * h = (c₁ - c₂) * g := ecMul_injective P hordP hP hHeq
  have hprod : (c₁ - c₂) * (g - x * h) = 0 := by linear_combination -hh_diff + h * hs_diff
  have hnz : g - x * h ≠ 0 := sub_ne_zero.mpr hfalse
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hnz)

/-- **Explicit closed-form forced challenge** when commitments lie in `⟨P⟩` (`U = [u]P, V = [v]P`):
any valid proof for false output `Γ = [g]P` (`g ≠ x * h`) forces `c = (u * h - v) / (g - x * h)`. -/
theorem ecvrf_false_output_explicit_c (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (x h g u v c s : ZMod r) (hfalse : g ≠ x * h)
    (hv : ecvrfVerify P (ecMul x P) (ecMul h P) (ecMul g P) (ecMul u P) (ecMul v P) c s) :
    c = (u * h - v) / (g - x * h) := by
  have h1 : s - c * x = u := by
    apply ecMul_injective P hordP hP
    dsimp only
    rw [ecMul_sub P hordP, ecMul_mul P hordP]
    exact hv.1.symm
  have h2 : s * h - c * g = v := by
    apply ecMul_injective P hordP hP
    dsimp only
    rw [ecMul_sub P hordP, ecMul_mul P hordP, ecMul_mul P hordP]
    exact hv.2.symm
  have hlin : c * (g - x * h) = u * h - v := by linear_combination h * h1 - h2
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hfalse) hlin

/-- **At most one admissible challenge** for any false VRF output `Γ = [g]P` (`g ≠ x * h`). -/
theorem ecvrf_false_output_card_le_one (P U V : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (x h g : ZMod r) (hfalse : g ≠ x * h) :
    (Finset.univ.filter (fun c : ZMod r =>
      ∃ s : ZMod r, ecvrfVerify P (ecMul x P) (ecMul h P) (ecMul g P) U V c s)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro c₁ hc₁ c₂ hc₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
  obtain ⟨s₁, hv₁⟩ := hc₁
  obtain ⟨s₂, hv₂⟩ := hc₂
  exact ecvrf_false_output_unique_c P U V hordP hP x h g hfalse c₁ s₁ c₂ s₂ hv₁ hv₂

/-- **Exact `≤ 1 / r` false-output soundness bound**: over a uniform challenge `c ∈ ZMod r`,
forging a proof for ANY wrong output `Γ = [g]P ≠ [x]H` succeeds with probability at most `1 / r`. -/
theorem ecvrf_false_output_soundness_le_inv_r (P U V : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (x h g : ZMod r) (hfalse : g ≠ x * h) :
    ((Finset.univ.filter (fun c : ZMod r =>
        ∃ s : ZMod r, ecvrfVerify P (ecMul x P) (ecMul h P) (ecMul g P) U V c s)).card : ℚ) /
      (r : ℚ) ≤ 1 / (r : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  have hle : ((Finset.univ.filter (fun c : ZMod r =>
        ∃ s : ZMod r, ecvrfVerify P (ecMul x P) (ecMul h P) (ecMul g P) U V c s)).card : ℚ) ≤ 1 := by
    exact_mod_cast ecvrf_false_output_card_le_one P U V hordP hP x h g hfalse
  exact div_le_div_of_nonneg_right hle (le_of_lt hrpos)

end ECVRFCore

/-! ## 3. Small-Subgroup Cofactor Uniqueness Break & RFC 9381 Cofactor-Clearing Fix -/

section CofactorClearing

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Cofactor-multiplied verification (without clearing `Γ`): checks `h • U = h • ([s]P - [c]Y)`
and `h • V = h • ([s]H - [c]Γ)`. -/
def ecvrfCofactorVerify (h : ℕ) (P Y H Γ U V : G) (c s : ZMod r) : Prop :=
  h • U = h • (ecMul s P - ecMul c Y) ∧ h • V = h • (ecMul s H - ecMul c Γ)

omit [Fact (Nat.Prime r)] in
lemma h_nsmul_ecMul_torsion (h : ℕ) (T : G) (hT : h • T = 0) (c : ZMod r) :
    h • ecMul c T = 0 := by
  unfold ecMul
  rw [← mul_nsmul, mul_comm c.val h, mul_nsmul, hT, nsmul_zero]

omit [Fact (Nat.Prime r)] in
/-- **Small-subgroup cofactor uniqueness break without clearing**:
for ANY cofactor `h` and ANY nonzero `h`-torsion point `T` (`h • T = 0`, `T ≠ 0`), shifting a
valid VRF output `Γ` to `Γ' = Γ + T` yields a STRICTLY DISTINCT point `Γ' ≠ Γ` that ALSO passes
cofactor-multiplied verification with the exact same proof `(c, s)` and commitments `(U, V)`. -/
theorem ecvrf_cofactor_uniqueness_break (h : ℕ) (P Y H Γ U V T : G)
    (c s : ZMod r) (hT : h • T = 0) (hTne : T ≠ 0)
    (hv : ecvrfVerify P Y H Γ U V c s) :
    Γ + T ≠ Γ ∧
    ecvrfCofactorVerify h P Y H Γ U V c s ∧
    ecvrfCofactorVerify h P Y H (Γ + T) U V c s := by
  refine ⟨?_, ⟨congrArg (h • ·) hv.1, congrArg (h • ·) hv.2⟩,
    ⟨congrArg (h • ·) hv.1, ?_⟩⟩
  · intro heq
    exact hTne (add_left_cancel (heq.trans (add_zero Γ).symm))
  · rw [ecMul_add_point, sub_add_eq_sub_sub, smul_sub, h_nsmul_ecMul_torsion h T hT c, sub_zero]
    exact congrArg (h • ·) hv.2

omit [Fact (Nat.Prime r)] in
/-- **RFC 9381 cofactor-clearing annihilates all `h`-torsion**:
mapping `Γ ↦ h • Γ` (RFC 9381 §5.2 `proof_to_hash`) collapses `Γ + T` identically back to `h • Γ`. -/
theorem ecvrf_cofactor_clearing_annihilates_torsion (h : ℕ) (Γ T : G) (hT : h • T = 0) :
    h • (Γ + T) = h • Γ := by
  rw [smul_add, hT, add_zero]

/-- **RFC 9381 cofactor-clearing preserves prime-order injectivity when `gcd(h, r) = 1`**:
on the prime-order subgroup `{Q : G | r • Q = 0}`, `h • Q₁ = h • Q₂ → Q₁ = Q₂`. -/
theorem ecvrf_cofactor_clearing_injective_on_prime_subgroup (h : ℕ) (hcop : Nat.Coprime h r)
    (Q₁ Q₂ : G) (hord₁ : r • Q₁ = 0) (hord₂ : r • Q₂ = 0)
    (heq : h • Q₁ = h • Q₂) :
    Q₁ = Q₂ := by
  have hh_ne : (h : ZMod r) ≠ 0 := by
    intro h0
    have hdvd : r ∣ h := (ZMod.natCast_eq_zero_iff h r).mp h0
    have h1 : r ∣ Nat.gcd h r := Nat.dvd_gcd hdvd (dvd_refl r)
    rw [hcop.gcd_eq_one] at h1
    exact (Fact.out : Nat.Prime r).not_dvd_one h1
  have hmul : ecMul (h : ZMod r) Q₁ = ecMul (h : ZMod r) Q₂ := by
    rw [ecMul_natCast Q₁ hord₁ h, ecMul_natCast Q₂ hord₂ h, heq]
  have hinv := congrArg (ecMul (h : ZMod r)⁻¹) hmul
  rw [← ecMul_mul Q₁ hord₁, ← ecMul_mul Q₂ hord₂, inv_mul_cancel₀ hh_ne,
      ecMul_one, ecMul_one] at hinv
  exact hinv

/-- **RFC 9381 cofactor-cleared uniqueness & distinctness**:
any two torsion-perturbed outputs `Γ₁ + T₁` and `Γ₂ + T₂` (`h • T₁ = h • T₂ = 0`,
`r • Γ₁ = r • Γ₂ = 0`) have equal RFC 9381 cleared outputs `h • (Γ₁ + T₁) = h • (Γ₂ + T₂)`
**if and only if** their prime-order parts coincide (`Γ₁ = Γ₂`). -/
theorem ecvrf_cofactor_cleared_full_uniqueness (h : ℕ) (hcop : Nat.Coprime h r)
    (Γ₁ Γ₂ T₁ T₂ : G) (hord₁ : r • Γ₁ = 0) (hord₂ : r • Γ₂ = 0)
    (hT₁ : h • T₁ = 0) (hT₂ : h • T₂ = 0) :
    h • (Γ₁ + T₁) = h • (Γ₂ + T₂) ↔ Γ₁ = Γ₂ := by
  rw [ecvrf_cofactor_clearing_annihilates_torsion h Γ₁ T₁ hT₁,
      ecvrf_cofactor_clearing_annihilates_torsion h Γ₂ T₂ hT₂]
  exact ⟨ecvrf_cofactor_clearing_injective_on_prime_subgroup h hcop Γ₁ Γ₂ hord₁ hord₂,
         fun heq => by rw [heq]⟩

end CofactorClearing

/-! ## 4. Exact Zero-Distance HVZK Bijection & Zero-Loss DDH → ECVRF Pseudorandomness Reduction -/

section HVZKAndZeroLossDDH

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Real ECVRF prover transcript `(U, V, s)` on nonce `k`, secret `x`, and challenge `c`. -/
def ecvrfRealTx (P H : G) (x c k : ZMod r) : G × G × ZMod r :=
  (ecMul k P, ecMul k H, k + c * x)

/-- Zero-knowledge HVZK simulator transcript `(U, V, s)` on response `s` and challenge `c`
(requires zero knowledge of `x`). -/
def ecvrfSimTx (P Y H Γ : G) (c s : ZMod r) : G × G × ZMod r :=
  (ecMul s P - ecMul c Y, ecMul s H - ecMul c Γ, s)

/-- **Explicit HVZK `Equiv` bijection** mapping real prover nonce `k` to simulator response
`s = k + c * x` (inverse `s ↦ s - c * x`). -/
def ecvrfHVZKEquiv (x c : ZMod r) : ZMod r ≃ ZMod r where
  toFun k := k + c * x
  invFun s := s - c * x
  left_inv k := by ring
  right_inv s := by ring

/-- Pointwise identity: real transcript on `k` equals simulator transcript on `ecvrfHVZKEquiv x c k`. -/
theorem ecvrf_hvzk_point_commute (P H : G) (hordP : r • P = 0) (hordH : r • H = 0)
    (x c k : ZMod r) :
    ecvrfRealTx P H x c k =
      ecvrfSimTx P (ecMul x P) H (ecMul x H) c (ecvrfHVZKEquiv x c k) := by
  unfold ecvrfRealTx ecvrfSimTx ecvrfHVZKEquiv
  have hv := ecvrf_completeness P H hordP hordH x k c
  exact Prod.ext hv.1 (Prod.ext hv.2 rfl)

/-- **Exact equality of HVZK acceptance counts** for ANY distinguisher `D : G × G × ZMod r → Bool`. -/
theorem ecvrf_hvzk_accept_count_eq (P H : G) (hordP : r • P = 0) (hordH : r • H = 0)
    (x c : ZMod r) (D : G × G × ZMod r → Bool) :
    (Finset.univ.filter (fun k : ZMod r => D (ecvrfRealTx P H x c k) = true)).card =
    (Finset.univ.filter (fun s : ZMod r =>
      D (ecvrfSimTx P (ecMul x P) H (ecMul x H) c s) = true)).card := by
  refine Finset.card_bij (fun k _ => ecvrfHVZKEquiv x c k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [← ecvrf_hvzk_point_commute P H hordP hordH x c k]
    exact hk
  · intro k₁ _ k₂ _ heq
    exact (ecvrfHVZKEquiv x c).injective heq
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨(ecvrfHVZKEquiv x c).symm s, ?_, Equiv.apply_symm_apply _ s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ecvrf_hvzk_point_commute P H hordP hordH x c ((ecvrfHVZKEquiv x c).symm s),
        Equiv.apply_symm_apply]
    exact hs

/-- **Exact zero-distance HVZK**: for ANY distinguisher `D`, the rational probability difference
between real ECVRF proofs and simulated proofs is identically `0`. -/
theorem ecvrf_hvzk_zero_distance (P H : G) (hordP : r • P = 0) (hordH : r • H = 0)
    (x c : ZMod r) (D : G × G × ZMod r → Bool) :
    |(((Finset.univ.filter (fun k : ZMod r => D (ecvrfRealTx P H x c k) = true)).card : ℚ) /
        (r : ℚ)) -
     (((Finset.univ.filter (fun s : ZMod r =>
        D (ecvrfSimTx P (ecMul x P) H (ecMul x H) c s) = true)).card : ℚ) /
        (r : ℚ))| = 0 := by
  rw [ecvrf_hvzk_accept_count_eq P H hordP hordH x c D, sub_self, abs_zero]

/-- **DDH → ECVRF pseudorandomness reduction adversary `ddhToEcvrfView`**:
given a DDH tuple `(P, Y, H, Z)` and simulator coins `(c, s)`, constructs the ECVRF view
`(Y, H, Z, U_sim, V_sim, c, s)`. -/
def ddhToEcvrfView (P Y H Z : G) (c s : ZMod r) :
    G × G × G × (G × G × ZMod r) × ZMod r :=
  (Y, H, Z, ecvrfSimTx P Y H Z c s, c)

/-- Real ECVRF game view for secret `a`, hash-to-curve discrete log `b`, nonce `k`, challenge `c`. -/
def realEcvrfView (P : G) (a b k c : ZMod r) :
    G × G × G × (G × G × ZMod r) × ZMod r :=
  (ecMul a P, ecMul b P, ecMul a (ecMul b P), ecvrfRealTx P (ecMul b P) a c k, c)

/-- **Exact acceptance-count equality on real DDH tuples (`Z = [a * b]P`)**:
for ANY fixed `(a, b)` and ANY ECVRF distinguisher `Dist`, the number of `(k, c)` coins accepted
in the real ECVRF game equals the number of `(c, s)` coins accepted by the DDH reduction
`ddhToEcvrfView P ([a]P) ([b]P) ([a*b]P) c s`. -/
theorem ecvrf_ddh_real_count_eq (P : G) (hordP : r • P = 0) (a b : ZMod r)
    (Dist : G × G × G × (G × G × ZMod r) × ZMod r → Bool) :
    (Finset.univ.filter (fun kc : ZMod r × ZMod r =>
      Dist (realEcvrfView P a b kc.1 kc.2) = true)).card =
    (Finset.univ.filter (fun cs : ZMod r × ZMod r =>
      Dist (ddhToEcvrfView P (ecMul a P) (ecMul b P) (ecMul (a * b) P) cs.1 cs.2) = true)).card := by
  let f : ZMod r × ZMod r → ZMod r × ZMod r := fun kc => (kc.2, ecvrfHVZKEquiv a kc.2 kc.1)
  have hf_eq : ∀ kc : ZMod r × ZMod r,
      realEcvrfView P a b kc.1 kc.2 =
      ddhToEcvrfView P (ecMul a P) (ecMul b P) (ecMul (a * b) P) (f kc).1 (f kc).2 := by
    intro ⟨k, c⟩
    dsimp only [realEcvrfView, ddhToEcvrfView, f]
    have hmul : ecMul (a * b) P = ecMul a (ecMul b P) := ecMul_mul P hordP a b
    have hcomm := ecvrf_hvzk_point_commute P (ecMul b P) hordP (ord_ecMul P hordP b) a c k
    rw [hmul, hcomm]
  refine Finset.card_bij (fun kc _ => f kc) ?_ ?_ ?_
  · intro kc hkc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkc ⊢
    rw [← hf_eq kc]
    exact hkc
  · intro kc₁ _ kc₂ _ heq
    dsimp only [f] at heq
    have ⟨hc, hs⟩ := Prod.ext_iff.mp heq
    dsimp only at hc hs
    have hk : kc₁.1 = kc₂.1 := by
      rw [hc] at hs
      exact (ecvrfHVZKEquiv a kc₂.2).injective hs
    exact Prod.ext hk hc
  · intro ⟨c, s⟩ hcs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
    let k := (ecvrfHVZKEquiv a c).symm s
    have hfk : f (k, c) = (c, s) := by
      dsimp only [f, k]
      exact Prod.ext rfl (Equiv.apply_symm_apply _ s)
    refine ⟨(k, c), ?_, hfk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hf_eq (k, c), hfk]
    exact hcs

/-- **Zero-loss DDH → ECVRF pseudorandomness advantage equality**:
for ANY distinguisher `Dist` and ANY fixed `(a, b, z)` (with real tuple `Z_real = [a * b]P` and
random tuple `Z_rand = [z]P`), the DDH distinguishing advantage of `B_DDH` equals the exact ECVRF
pseudorandomness advantage of `Dist` with **ZERO reduction loss (exact factor `1`)**. -/
theorem ecvrf_zero_loss_ddh_advantage_eq (P : G) (hordP : r • P = 0) (a b z : ZMod r)
    (Dist : G × G × G × (G × G × ZMod r) × ZMod r → Bool) :
    let prRealECVRF : ℚ :=
      ((Finset.univ.filter (fun kc : ZMod r × ZMod r =>
        Dist (realEcvrfView P a b kc.1 kc.2) = true)).card : ℚ) / ((r : ℚ) ^ 2)
    let prDDHReal : ℚ :=
      ((Finset.univ.filter (fun cs : ZMod r × ZMod r =>
        Dist (ddhToEcvrfView P (ecMul a P) (ecMul b P) (ecMul (a * b) P) cs.1 cs.2) = true)).card : ℚ) /
        ((r : ℚ) ^ 2)
    let prIdealRand : ℚ :=
      ((Finset.univ.filter (fun cs : ZMod r × ZMod r =>
        Dist (ddhToEcvrfView P (ecMul a P) (ecMul b P) (ecMul z P) cs.1 cs.2) = true)).card : ℚ) /
        ((r : ℚ) ^ 2)
    |prDDHReal - prIdealRand| = |prRealECVRF - prIdealRand| := by
  intro prRealECVRF prDDHReal prIdealRand
  have hcnt := ecvrf_ddh_real_count_eq P hordP a b Dist
  have heq : prDDHReal = prRealECVRF := by
    dsimp only [prDDHReal, prRealECVRF]
    rw [hcnt]
  rw [heq]

end HVZKAndZeroLossDDH

end RFC9381ECVRF

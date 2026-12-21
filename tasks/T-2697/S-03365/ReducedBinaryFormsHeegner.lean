import Mathlib.Data.Int.GCD
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

/-!
# Reduced Binary Quadratic Forms, Class-Number-1 Bound, & the 9 Heegner Hilbert Class Polynomials

Standalone Lean 4 + Mathlib formalization for `T-2697` (`D-02`):
1. Primitive positive-definite binary quadratic forms `f = (a, b, c) ∈ ℤ³` with discriminant
   `D = b² - 4 a c < 0`, general `SL₂(ℤ)` action `actSL2`, and generators
   `S : (a, b, c) ↦ (c, -b, a)` and `T^k : (a, b, c) ↦ (a, b + 2ak, ak² + bk + c)`:
   - Exact evaluation covariance `(f.actSL2 p q r s).eval x y = f.eval (px + qy) (rx + sy)`,
   - General `GL₂(ℤ)` discriminant scaling `disc (actSL2 p q r s f) = (ps - qr)² * disc f`,
   - Exact `SL₂(ℤ)` discriminant and primitivity invariance under `S` and `T^k`.
2. Gauss reduction predicate `IsReduced`:
   - `0 < a`, `|b| ≤ a ≤ c`, and boundary tie-breaking `|b| = a ∨ a = c → 0 ≤ b`,
   - **Gauss Reduction Inequality**: `3 * a² ≤ -f.disc` (equivalently `3 * a² ≤ |D|`),
   - **Finiteness Theorem**: for any fixed `D < 0`, `{f | f.IsReduced ∧ f.disc = D}.Finite`.
3. Exact class-number-1 uniqueness `h(D) = 1` for all 9 Heegner discriminants
   `D ∈ {-3, -4, -7, -8, -11, -19, -43, -67, -163}`:
   every reduced form of discriminant `D` equals the principal form `principalForm D`.
4. Exact Hilbert class polynomials `H_D(X) = X - j(D)` and all 9 Heegner integer identities
   `j(D) = c_D³` and `|1728 - j(D)| = |D| * s_D²` (including `1728 - j(-8) = -8 * 28²`,
   `1728 - j(D) = (-D) * s_D²` for odd `D ≤ -7`, `j(-3) = 0`, and `j(-4) = 1728`).
-/

namespace ReducedBinaryFormsHeegner

open Polynomial

/-! ## Part 1: Binary Quadratic Forms & `SL₂(ℤ)` Action -/

section BinaryForms

/-- Integer binary quadratic form `a x² + b x y + c y²`. -/
@[ext]
structure BinQuadForm where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

/-- Discriminant `D = b² - 4 a c`. -/
def BinQuadForm.disc (f : BinQuadForm) : ℤ :=
  f.b ^ 2 - 4 * f.a * f.c

/-- Evaluation `f(x, y) = a x² + b x y + c y²`. -/
def BinQuadForm.eval (f : BinQuadForm) (x y : ℤ) : ℤ :=
  f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2

/-- Positive-definite predicate: `a > 0` and `D < 0`. -/
def BinQuadForm.IsPosDef (f : BinQuadForm) : Prop :=
  0 < f.a ∧ f.disc < 0

/-- Primitivity predicate: `gcd(a, gcd(b, c)) = 1`. -/
def BinQuadForm.IsPrimitive (f : BinQuadForm) : Prop :=
  Int.gcd f.a (Int.gcd f.b f.c) = 1

/-- General linear change of variables `(x, y) ↦ (p x + q y, r x + s y)`. -/
def BinQuadForm.actSL2 (f : BinQuadForm) (p q r s : ℤ) : BinQuadForm where
  a := f.a * p ^ 2 + f.b * p * r + f.c * r ^ 2
  b := 2 * f.a * p * q + f.b * (p * s + q * r) + 2 * f.c * r * s
  c := f.a * q ^ 2 + f.b * q * s + f.c * s ^ 2

/-- `SL₂(ℤ)` generator `S : (a, b, c) ↦ (c, -b, a)` corresponding to `[[0, -1], [1, 0]]`. -/
def BinQuadForm.actS (f : BinQuadForm) : BinQuadForm :=
  ⟨f.c, -f.b, f.a⟩

/-- `SL₂(ℤ)` translation `T^k : (a, b, c) ↦ (a, b + 2ak, ak² + bk + c)` for `[[1, k], [0, 1]]`. -/
def BinQuadForm.actTk (f : BinQuadForm) (k : ℤ) : BinQuadForm :=
  ⟨f.a, f.b + 2 * f.a * k, f.a * k ^ 2 + f.b * k + f.c⟩

/-- `actS` matches `actSL2 0 (-1) 1 0`. -/
theorem BinQuadForm.actS_eq_actSL2 (f : BinQuadForm) :
    f.actS = f.actSL2 0 (-1) 1 0 := by
  ext <;> simp [BinQuadForm.actS, BinQuadForm.actSL2]

/-- `actTk k` matches `actSL2 1 k 0 1`. -/
theorem BinQuadForm.actTk_eq_actSL2 (f : BinQuadForm) (k : ℤ) :
    f.actTk k = f.actSL2 1 k 0 1 := by
  ext
  · simp [BinQuadForm.actTk, BinQuadForm.actSL2]
  · simp [BinQuadForm.actTk, BinQuadForm.actSL2]; ring
  · simp [BinQuadForm.actTk, BinQuadForm.actSL2]

/-- Exact evaluation covariance under `actSL2`. -/
theorem BinQuadForm.actSL2_eval (f : BinQuadForm) (p q r s x y : ℤ) :
    (f.actSL2 p q r s).eval x y = f.eval (p * x + q * y) (r * x + s * y) := by
  unfold BinQuadForm.eval BinQuadForm.actSL2
  ring

/-- General `GL₂(ℤ)` discriminant scaling: `disc(actSL2 p q r s f) = (p s - q r)² * disc f`. -/
theorem BinQuadForm.actSL2_disc (f : BinQuadForm) (p q r s : ℤ) :
    (f.actSL2 p q r s).disc = (p * s - q * r) ^ 2 * f.disc := by
  unfold BinQuadForm.disc BinQuadForm.actSL2
  ring

/-- Exact `SL₂(ℤ)` discriminant invariance (`p s - q r = 1`). -/
theorem BinQuadForm.actSL2_disc_eq (f : BinQuadForm) {p q r s : ℤ} (hdet : p * s - q * r = 1) :
    (f.actSL2 p q r s).disc = f.disc := by
  rw [f.actSL2_disc, hdet]
  ring

/-- Discriminant invariance under `S`. -/
theorem BinQuadForm.actS_disc (f : BinQuadForm) : f.actS.disc = f.disc := by
  unfold BinQuadForm.disc BinQuadForm.actS
  ring

/-- Discriminant invariance under `T^k`. -/
theorem BinQuadForm.actTk_disc (f : BinQuadForm) (k : ℤ) : (f.actTk k).disc = f.disc := by
  unfold BinQuadForm.disc BinQuadForm.actTk
  ring

/-- `S` is an involution on binary quadratic forms: `S(S(f)) = f`. -/
theorem BinQuadForm.actS_involutive (f : BinQuadForm) : f.actS.actS = f := by
  ext <;> simp [BinQuadForm.actS]

/-- `T^k` is an additive group action: `T^{k₂}(T^{k₁}(f)) = T^{k₁ + k₂}(f)`. -/
theorem BinQuadForm.actTk_add (f : BinQuadForm) (k₁ k₂ : ℤ) :
    (f.actTk k₁).actTk k₂ = f.actTk (k₁ + k₂) := by
  ext
  · simp [BinQuadForm.actTk]
  · simp [BinQuadForm.actTk]; ring
  · simp [BinQuadForm.actTk]; ring

/-- `T^0` acts as the identity. -/
theorem BinQuadForm.actTk_zero (f : BinQuadForm) : f.actTk 0 = f := by
  ext <;> simp [BinQuadForm.actTk]

/-- Helper: `Int.gcd a (Int.gcd b c) = 1` iff every common integer divisor of `a, b, c` is a unit (`∣ 1`). -/
theorem BinQuadForm.isPrimitive_iff_dvd (f : BinQuadForm) :
    f.IsPrimitive ↔ ∀ d : ℤ, d ∣ f.a → d ∣ f.b → d ∣ f.c → d ∣ 1 := by
  unfold BinQuadForm.IsPrimitive
  constructor
  · intro hprim d hda hdb hdc
    have hdbc : (d.natAbs : ℕ) ∣ Int.gcd f.b f.c :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdb) (Int.natAbs_dvd_natAbs.mpr hdc)
    have hdall : (d.natAbs : ℕ) ∣ Int.gcd f.a (Int.gcd f.b f.c) :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hda) hdbc
    rw [hprim] at hdall
    have h1 : d.natAbs = 1 := Nat.dvd_one.mp hdall
    exact Int.natAbs_dvd.mp (by simp [h1])
  · intro hall
    set g := Int.gcd f.a (Int.gcd f.b f.c)
    have hga : (g : ℤ) ∣ f.a := Int.gcd_dvd_left f.a (Int.gcd f.b f.c)
    have hgbc : g ∣ Int.gcd f.b f.c := Nat.gcd_dvd_right f.a.natAbs (Int.gcd f.b f.c)
    have hgb : (g : ℤ) ∣ f.b :=
      Int.natCast_dvd.mpr (dvd_trans hgbc (Nat.gcd_dvd_left f.b.natAbs f.c.natAbs))
    have hgc : (g : ℤ) ∣ f.c :=
      Int.natCast_dvd.mpr (dvd_trans hgbc (Nat.gcd_dvd_right f.b.natAbs f.c.natAbs))
    have hg1 : (g : ℤ) ∣ 1 := hall g hga hgb hgc
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hg1)

/-- Primitivity is preserved under `S`. -/
theorem BinQuadForm.actS_primitive {f : BinQuadForm} (hp : f.IsPrimitive) :
    f.actS.IsPrimitive := by
  rw [BinQuadForm.isPrimitive_iff_dvd] at hp ⊢
  intro d hdc hdb hda
  exact hp d hda (dvd_neg.mp hdb) hdc

/-- Primitivity is preserved under `T^k`. -/
theorem BinQuadForm.actTk_primitive {f : BinQuadForm} (hp : f.IsPrimitive) (k : ℤ) :
    (f.actTk k).IsPrimitive := by
  rw [BinQuadForm.isPrimitive_iff_dvd] at hp ⊢
  intro d hda hdb' hdc'
  change d ∣ f.a at hda
  change d ∣ f.b + 2 * f.a * k at hdb'
  change d ∣ f.a * k ^ 2 + f.b * k + f.c at hdc'
  have h2ak : d ∣ 2 * f.a * k := by
    have : 2 * f.a * k = f.a * (2 * k) := by ring
    rw [this]
    exact dvd_mul_of_dvd_left hda _
  have hdb : d ∣ f.b := (dvd_add_left h2ak).mp hdb'
  have hak2 : d ∣ f.a * k ^ 2 := dvd_mul_of_dvd_left hda _
  have hbk : d ∣ f.b * k := dvd_mul_of_dvd_left hdb _
  have hdc : d ∣ f.c := (dvd_add_right (dvd_add hak2 hbk)).mp hdc'
  exact hp d hda hdb hdc

/-- Any positive-definite form satisfies `0 < c`. -/
theorem BinQuadForm.posDef_c_pos {f : BinQuadForm} (hpd : f.IsPosDef) : 0 < f.c := by
  have ha := hpd.1
  have hd := hpd.2
  unfold BinQuadForm.disc at hd
  have hb2 : 0 ≤ f.b ^ 2 := sq_nonneg f.b
  nlinarith

end BinaryForms

/-! ## Part 2: Gauss Reduction Inequality & Finiteness of Reduced Forms -/

section GaussReduction

/-- Gauss reduced positive-definite binary quadratic form predicate:
`0 < a`, `|b| ≤ a ≤ c`, and `|b| = a ∨ a = c → 0 ≤ b`. -/
def BinQuadForm.IsReduced (f : BinQuadForm) : Prop :=
  0 < f.a ∧ |f.b| ≤ f.a ∧ f.a ≤ f.c ∧ (|f.b| = f.a ∨ f.a = f.c → 0 ≤ f.b)

/-- **Gauss Reduction Inequality**:
every reduced form satisfies `3 * a² ≤ -D` (equivalently `3 * a² ≤ |D|`). -/
theorem gauss_reduction_bound {f : BinQuadForm} (hred : f.IsReduced) :
    3 * f.a ^ 2 ≤ -f.disc := by
  rcases hred with ⟨ha, hba, hac, _⟩
  unfold BinQuadForm.disc
  have hb_sq : f.b ^ 2 ≤ f.a ^ 2 := by
    have h1 := abs_le.mp hba
    nlinarith
  have hac_mul : f.a ^ 2 ≤ f.a * f.c := by nlinarith
  nlinarith

/-- Every reduced form has strictly negative discriminant (`D ≤ -3 < 0`) and is positive-definite. -/
theorem isReduced_isPosDef {f : BinQuadForm} (hred : f.IsReduced) :
    f.IsPosDef := by
  have hb := gauss_reduction_bound hred
  have ha : 1 ≤ f.a := hred.1
  refine ⟨hred.1, ?_⟩
  nlinarith

/-- Bounding box for reduced forms of discriminant `D`: `1 ≤ a ≤ -D`, `D ≤ b ≤ -D`, `1 ≤ c ≤ -D`. -/
theorem isReduced_bounding_box {f : BinQuadForm} (hred : f.IsReduced) :
    1 ≤ f.a ∧ f.a ≤ -f.disc ∧ f.disc ≤ f.b ∧ f.b ≤ -f.disc ∧ 1 ≤ f.c ∧ f.c ≤ -f.disc := by
  have hgb := gauss_reduction_bound hred
  rcases hred with ⟨ha, hba, hac, _⟩
  have hba_bounds := abs_le.mp hba
  have ha_le : f.a ≤ -f.disc := by nlinarith
  have hc_le : f.c ≤ -f.disc := by
    unfold BinQuadForm.disc at hgb ⊢
    have hb2 : f.b ^ 2 ≤ f.a ^ 2 := by nlinarith
    have h4 : 4 * f.a * f.c = f.b ^ 2 - (f.b ^ 2 - 4 * f.a * f.c) := by ring
    nlinarith
  refine ⟨ha, ha_le, by linarith, by linarith, by linarith, hc_le⟩

/-- **Finiteness of Reduced Forms**:
for every fixed negative discriminant `D < 0`, the set of reduced binary quadratic forms
of discriminant `D` is finite. -/
theorem reduced_forms_finite (D : ℤ) :
    {f : BinQuadForm | f.IsReduced ∧ f.disc = D}.Finite := by
  let box : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc 1 (-D) ×ˢ (Finset.Icc D (-D) ×ˢ Finset.Icc 1 (-D))
  let toTriple : BinQuadForm → ℤ × ℤ × ℤ := fun f => (f.a, f.b, f.c)
  have hinj : Function.Injective toTriple := by
    intro f₁ f₂ h
    simp only [toTriple, Prod.mk.injEq] at h
    rcases h with ⟨ha, hb, hc⟩
    exact BinQuadForm.ext ha hb hc
  have hsub : {f : BinQuadForm | f.IsReduced ∧ f.disc = D} ⊆ toTriple ⁻¹' (box : Set (ℤ × ℤ × ℤ)) := by
    intro f ⟨hred, hdisc⟩
    have hbox := isReduced_bounding_box hred
    rw [hdisc] at hbox
    simp only [Set.mem_preimage, Finset.mem_coe, box, Finset.mem_product, Finset.mem_Icc, toTriple]
    exact ⟨⟨hbox.1, hbox.2.1⟩, ⟨hbox.2.2.1, hbox.2.2.2.1⟩, ⟨hbox.2.2.2.2.1, hbox.2.2.2.2.2⟩⟩
  exact (box.finite_toSet.preimage hinj.injOn).subset hsub

end GaussReduction

/-! ## Part 3: Exact Class-Number-1 Uniqueness `h(D) = 1` for All 9 Heegner Discriminants -/

section HeegnerClassNumberOne

/-- The principal binary quadratic form of discriminant `D` (`D ≡ 0` or `1 mod 4`):
`(1, 0, -D / 4)` for even `D`, and `(1, 1, (1 - D) / 4)` for odd `D`. -/
def principalForm (D : ℤ) : BinQuadForm :=
  if D % 2 = 0 then ⟨1, 0, -D / 4⟩ else ⟨1, 1, (1 - D) / 4⟩

/-- Helper to discharge `a` and `b` uniqueness for odd Heegner discriminants using `3 * a² ≤ -D`. -/
private theorem heegner_odd_unique {f : BinQuadForm} {D Amax c0 : ℤ}
    (hred : f.IsReduced) (hdisc : f.disc = D)
    (hbound : f.a ≤ Amax)
    (hcheck : ∀ a b : ℤ, 1 ≤ a → a ≤ Amax → -a ≤ b → b ≤ a →
      (b = -a → 0 ≤ b) → (4 * a) ∣ (b ^ 2 - D) → a * (4 * a) ≤ b ^ 2 - D → a = 1 ∧ b = 1)
    (hc0 : 4 * c0 = 1 - D) :
    f = ⟨1, 1, c0⟩ := by
  rcases hred with ⟨ha, hba, hac, htie⟩
  have hba_lr := abs_le.mp hba
  have hdvd : (4 * f.a) ∣ (f.b ^ 2 - D) := by
    refine ⟨f.c, ?_⟩
    unfold BinQuadForm.disc at hdisc
    linarith
  have hle_c : f.a * (4 * f.a) ≤ f.b ^ 2 - D := by
    unfold BinQuadForm.disc at hdisc
    nlinarith
  have htie' : f.b = -f.a → 0 ≤ f.b := fun hb => by
    apply htie
    left
    rw [hb, abs_neg, abs_of_pos ha]
  have h11 := hcheck f.a f.b ha hbound hba_lr.1 hba_lr.2 htie' hdvd hle_c
  rcases h11 with ⟨ha1, hb1⟩
  have hc_eq : f.c = c0 := by
    unfold BinQuadForm.disc at hdisc
    rw [ha1, hb1] at hdisc
    linarith
  exact BinQuadForm.ext ha1 hb1 hc_eq

/-- `h(-3) = 1`: unique reduced form of discriminant `-3` is `(1, 1, 1)`. -/
theorem heegner_h1_D3 {f : BinQuadForm} (hred : f.IsReduced) (hdisc : f.disc = -3) :
    f = principalForm (-3) := by
  have hgb := gauss_reduction_bound hred
  rw [hdisc] at hgb
  have ha1 : f.a ≤ 1 := by nlinarith
  have h := heegner_odd_unique hred hdisc ha1
    (fun a b ha1' ha2 hbl hbu htie hdvd _ => by
      interval_cases a; interval_cases b <;> norm_num at hdvd <;> omega)
    (c0 := 1) (by norm_num)
  simpa [principalForm] using h

/-- `h(-4) = 1`: unique reduced form of discriminant `-4` is `(1, 0, 1)`. -/
theorem heegner_h1_D4 {f : BinQuadForm} (hred : f.IsReduced) (hdisc : f.disc = -4) :
    f = principalForm (-4) := by
  have hgb := gauss_reduction_bound hred
  rw [hdisc] at hgb
  rcases hred with ⟨ha, hba, _, _⟩
  have ha1 : f.a = 1 := by nlinarith
  have hba_lr := abs_le.mp hba
  rw [ha1] at hba_lr
  have hb0 : f.b = 0 := by
    unfold BinQuadForm.disc at hdisc
    rw [ha1] at hdisc
    have hcases : f.b = -1 ∨ f.b = 0 ∨ f.b = 1 := by omega
    rcases hcases with h | h | h <;> rw [h] at hdisc ⊢ <;> omega
  have hc1 : f.c = 1 := by
    unfold BinQuadForm.disc at hdisc
    rw [ha1, hb0] at hdisc
    omega
  simpa [principalForm] using BinQuadForm.ext ha1 hb0 hc1

/-- `h(-7) = 1`: unique reduced form of discriminant `-7` is `(1, 1, 2)`. -/
theorem heegner_h1_D7 {f : BinQuadForm} (hred : f.IsReduced) (hdisc : f.disc = -7) :
    f = principalForm (-7) := by
  have hgb := gauss_reduction_bound hred
  rw [hdisc] at hgb
  have ha1 : f.a ≤ 1 := by nlinarith
  have h := heegner_odd_unique hred hdisc ha1
    (fun a b ha1' ha2 hbl hbu htie hdvd _ => by
      interval_cases a; interval_cases b <;> norm_num at hdvd <;> omega)
    (c0 := 2) (by norm_num)
  simpa [principalForm] using h

/-- `h(-8) = 1`: unique reduced form of discriminant `-8` is `(1, 0, 2)`. -/
theorem heegner_h1_D8 {f : BinQuadForm} (hred : f.IsReduced) (hdisc : f.disc = -8) :
    f = principalForm (-8) := by
  have hgb := gauss_reduction_bound hred
  rw [hdisc] at hgb
  rcases hred with ⟨ha, hba, _, _⟩
  have ha1 : f.a = 1 := by nlinarith
  have hba_lr := abs_le.mp hba
  rw [ha1] at hba_lr
  have hb0 : f.b = 0 := by
    unfold BinQuadForm.disc at hdisc
    rw [ha1] at hdisc
    have hcases : f.b = -1 ∨ f.b = 0 ∨ f.b = 1 := by omega
    rcases hcases with h | h | h <;> rw [h] at hdisc ⊢ <;> omega
  have hc2 : f.c = 2 := by
    unfold BinQuadForm.disc at hdisc
    rw [ha1, hb0] at hdisc
    omega
  simpa [principalForm] using BinQuadForm.ext ha1 hb0 hc2

/-- `h(-11) = 1`: unique reduced form of discriminant `-11` is `(1, 1, 3)`. -/
theorem heegner_h1_D11 {f : BinQuadForm} (hred : f.IsReduced) (hdisc : f.disc = -11) :
    f = principalForm (-11) := by
  have hgb := gauss_reduction_bound hred
  rw [hdisc] at hgb
  have ha1 : f.a ≤ 1 := by nlinarith
  have h := heegner_odd_unique hred hdisc ha1
    (fun a b ha1' ha2 hbl hbu htie hdvd _ => by
      interval_cases a; interval_cases b <;> norm_num at hdvd <;> omega)
    (c0 := 3) (by norm_num)
  simpa [principalForm] using h

/-- `h(-19) = 1`: unique reduced form of discriminant `-19` is `(1, 1, 5)`. -/
theorem heegner_h1_D19 {f : BinQuadForm} (hred : f.IsReduced) (hdisc : f.disc = -19) :
    f = principalForm (-19) := by
  have hgb := gauss_reduction_bound hred
  rw [hdisc] at hgb
  have ha2 : f.a ≤ 2 := by nlinarith
  have h := heegner_odd_unique hred hdisc ha2
    (fun a b ha1' ha2' hbl hbu htie hdvd _ => by
      interval_cases a <;> interval_cases b <;> norm_num at hdvd <;> omega)
    (c0 := 5) (by norm_num)
  simpa [principalForm] using h

/-- `h(-43) = 1`: unique reduced form of discriminant `-43` is `(1, 1, 11)`. -/
theorem heegner_h1_D43 {f : BinQuadForm} (hred : f.IsReduced) (hdisc : f.disc = -43) :
    f = principalForm (-43) := by
  have hgb := gauss_reduction_bound hred
  rw [hdisc] at hgb
  have ha3 : f.a ≤ 3 := by nlinarith
  have h := heegner_odd_unique hred hdisc ha3
    (fun a b ha1' ha2' hbl hbu htie hdvd _ => by
      interval_cases a <;> interval_cases b <;> norm_num at hdvd <;> omega)
    (c0 := 11) (by norm_num)
  simpa [principalForm] using h

/-- `h(-67) = 1`: unique reduced form of discriminant `-67` is `(1, 1, 17)`. -/
theorem heegner_h1_D67 {f : BinQuadForm} (hred : f.IsReduced) (hdisc : f.disc = -67) :
    f = principalForm (-67) := by
  have hgb := gauss_reduction_bound hred
  rw [hdisc] at hgb
  have ha4 : f.a ≤ 4 := by nlinarith
  have h := heegner_odd_unique hred hdisc ha4
    (fun a b ha1' ha2' hbl hbu htie hdvd _ => by
      interval_cases a <;> interval_cases b <;> norm_num at hdvd <;> omega)
    (c0 := 17) (by norm_num)
  simpa [principalForm] using h

/-- `h(-163) = 1`: unique reduced form of discriminant `-163` is `(1, 1, 41)`. -/
theorem heegner_h1_D163 {f : BinQuadForm} (hred : f.IsReduced) (hdisc : f.disc = -163) :
    f = principalForm (-163) := by
  have hgb := gauss_reduction_bound hred
  rw [hdisc] at hgb
  have ha7 : f.a ≤ 7 := by nlinarith
  have h := heegner_odd_unique hred hdisc ha7
    (fun a b ha1' ha2' hbl hbu htie hdvd _ => by
      interval_cases a <;> interval_cases b <;> norm_num at hdvd <;> omega)
    (c0 := 41) (by norm_num)
  simpa [principalForm] using h

/-- Unified class-number-1 uniqueness across all 9 Heegner discriminants. -/
theorem heegner_all_nine_class_number_one {D : ℤ}
    (hD : D ∈ ({-3, -4, -7, -8, -11, -19, -43, -67, -163} : Finset ℤ))
    {f : BinQuadForm} (hred : f.IsReduced) (hdisc : f.disc = D) :
    f = principalForm D := by
  fin_cases hD
  · exact heegner_h1_D3 hred hdisc
  · exact heegner_h1_D4 hred hdisc
  · exact heegner_h1_D7 hred hdisc
  · exact heegner_h1_D8 hred hdisc
  · exact heegner_h1_D11 hred hdisc
  · exact heegner_h1_D19 hred hdisc
  · exact heegner_h1_D43 hred hdisc
  · exact heegner_h1_D67 hred hdisc
  · exact heegner_h1_D163 hred hdisc

end HeegnerClassNumberOne

/-! ## Part 4: The 9 Heegner Hilbert Class Polynomials & Exact Cubic/Square Identities -/

section HeegnerHilbertPolynomials

/-- The 9 Heegner class-number-1 imaginary-quadratic discriminants. -/
inductive HeegnerDisc where
  | d3 | d4 | d7 | d8 | d11 | d19 | d43 | d67 | d163
  deriving DecidableEq

/-- Discriminant value `D ∈ {-3, -4, -7, -8, -11, -19, -43, -67, -163}`. -/
def HeegnerDisc.D : HeegnerDisc → ℤ
  | .d3 => -3
  | .d4 => -4
  | .d7 => -7
  | .d8 => -8
  | .d11 => -11
  | .d19 => -19
  | .d43 => -43
  | .d67 => -67
  | .d163 => -163

/-- Exact integer CM `j`-invariant `j(D)` for each of the 9 Heegner discriminants. -/
def HeegnerDisc.jVal : HeegnerDisc → ℤ
  | .d3 => 0
  | .d4 => 1728
  | .d7 => -3375
  | .d8 => 8000
  | .d11 => -32768
  | .d19 => -884736
  | .d43 => -884736000
  | .d67 => -147197952000
  | .d163 => -262537412640768000

/-- Exact cube root `c_D` satisfying `j(D) = c_D³`. -/
def HeegnerDisc.cVal : HeegnerDisc → ℤ
  | .d3 => 0
  | .d4 => 12
  | .d7 => -15
  | .d8 => 20
  | .d11 => -32
  | .d19 => -96
  | .d43 => -960
  | .d67 => -5280
  | .d163 => -640320

/-- Exact square factor `s_D` satisfying `|1728 - j(D)| = |D| * s_D²`. -/
def HeegnerDisc.sVal : HeegnerDisc → ℤ
  | .d3 => 24
  | .d4 => 0
  | .d7 => 27
  | .d8 => 28
  | .d11 => 56
  | .d19 => 216
  | .d43 => 4536
  | .d67 => 46872
  | .d163 => 40133016

/-- Exact cubic identity `j(D) = c_D³` for all 9 Heegner discriminants. -/
theorem heegner_j_eq_cube (h : HeegnerDisc) :
    h.jVal = h.cVal ^ 3 := by
  cases h <;> norm_num [HeegnerDisc.jVal, HeegnerDisc.cVal]

/-- Exact square-discriminant identity `|1728 - j(D)| = |D| * s_D²` for all 9 Heegner discriminants. -/
theorem heegner_abs_1728_sub_j (h : HeegnerDisc) :
    |1728 - h.jVal| = |h.D| * h.sVal ^ 2 := by
  cases h <;> norm_num [HeegnerDisc.D, HeegnerDisc.jVal, HeegnerDisc.sVal]

/-- Exact signed identity `1728 - j(-8) = -8 * 28²`. -/
theorem heegner_d8_signed :
    1728 - HeegnerDisc.d8.jVal = -8 * 28 ^ 2 := by
  norm_num [HeegnerDisc.jVal]

/-- Exact signed identity `1728 - j(D) = (-D) * s_D²` for all 7 odd Heegner discriminants (`D ≤ -3` odd). -/
theorem heegner_odd_signed (h : HeegnerDisc) (hodd : h ≠ .d4) (h8 : h ≠ .d8) :
    1728 - h.jVal = (-h.D) * h.sVal ^ 2 := by
  cases h <;> simp_all [HeegnerDisc.D, HeegnerDisc.jVal, HeegnerDisc.sVal]

/-- Principal form is reduced, primitive, and has exact discriminant `h.D` for all 9 Heegner discriminants. -/
theorem heegner_principal_valid (h : HeegnerDisc) :
    (principalForm h.D).IsReduced ∧ (principalForm h.D).IsPrimitive ∧ (principalForm h.D).disc = h.D := by
  cases h <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    simp [HeegnerDisc.D, principalForm, BinQuadForm.IsReduced, BinQuadForm.IsPrimitive,
      BinQuadForm.disc]

/-- Degree-1 Hilbert class polynomial `H_D(X) = X - j(D) ∈ ℤ[X]` for each Heegner discriminant. -/
noncomputable def hilbertClassPoly (h : HeegnerDisc) : Polynomial ℤ :=
  X - C h.jVal

/-- `H_D(X)` is monic of degree `1` for every Heegner discriminant. -/
theorem hilbertClassPoly_monic_and_deg (h : HeegnerDisc) :
    (hilbertClassPoly h).Monic ∧ (hilbertClassPoly h).natDegree = 1 := by
  unfold hilbertClassPoly
  exact ⟨Polynomial.monic_X_sub_C _, Polynomial.natDegree_X_sub_C _⟩

/-- Exact root characterization `H_D(y) = 0 ↔ y = j(D)` over `ℤ`. -/
theorem hilbertClassPoly_eval_zero_iff (h : HeegnerDisc) (y : ℤ) :
    (hilbertClassPoly h).eval y = 0 ↔ y = h.jVal := by
  unfold hilbertClassPoly
  simp [sub_eq_zero]

/-- Exact modular root characterization over any commutative ring `R` (including `ZMod p`):
`H_D(y) = 0 ↔ y = (j(D) : R)`. -/
theorem hilbertClassPoly_aeval_zero_iff {R : Type*} [CommRing R] (h : HeegnerDisc) (y : R) :
    aeval y (hilbertClassPoly h) = 0 ↔ y = (h.jVal : R) := by
  unfold hilbertClassPoly
  simp [sub_eq_zero]

end HeegnerHilbertPolynomials

end ReducedBinaryFormsHeegner

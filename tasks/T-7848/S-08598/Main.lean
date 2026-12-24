import Mathlib

/-!
# T-7848 (ECDLP.R986): Isogeny-Induced Group Homomorphism, Prime-Order Injectivity, and Exact DLP Transfer

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R986` (zero `sorry`,
standard axioms only, no `native_decide`, `#` commands, or custom syntax).

## Main Results
1. **Isogeny structure with dual**: `IsogenyData G₁ G₂` packages an `AddMonoidHom`
   `φ : G₁ →+ G₂`, its dual `φ̂ : G₂ →+ G₁`, and degree `d : ℕ` satisfying
   `φ̂ (φ x) = d • x` and `φ (φ̂ y) = d • y` (specializing directly to `F_p`-rational
   isogenies `W₁.toAffine.Point →+ W₂.toAffine.Point` for Mathlib `WeierstrassCurve (ZMod p)`).
2. **Prime-order subgroup dichotomy** (`prime_order_hom_dichotomy`): for any group
   homomorphism `φ : G₁ →+ G₂` and `P : G₁` of prime order `r`, either `φ` vanishes
   identically on `⟨P⟩` (`AddSubgroup.zmultiples P`) or `φ` is injective on `⟨P⟩` with
   `addOrderOf (φ P) = r` and `ker φ ∩ ⟨P⟩ = ⊥`.
3. **Coprime-degree injectivity** (`IsogenyData.ker_inter_zmultiples_eq_bot`,
   `IsogenyData.injective_on_zmultiples`, `finite_ker_dvd_coprime_injective`):
   when `Nat.Coprime d r`, both the dual-isogeny identity `φ̂ ∘ φ = [d]` and finite
   kernel-order divisibility `|ker φ| ∣ d` force `ker φ ∩ ⟨P⟩ = ⊥`, injectivity of `φ`
   on `⟨P⟩`, `addOrderOf (φ P) = r`, and an explicit subgroup isomorphism
   `⟨P⟩ ≃+ ⟨φ P⟩` (`subgroupEquivOfInjective`).
4. **Exact DLP transfer** (`dlog_transfer`, `dlog_transfer_iff`,
   `IsogenyData.dlog_dual_roundtrip`, `ec_isogeny_dlp_transfer`): canonical discrete
   logarithm `dlog P Q r` satisfies `dlog (φ P) (φ Q) r = dlog P Q r` identically,
   with dual round-trip `dlog P (φ̂ (φ Q)) r = (d * dlog P Q r) % r`, and direct
   specialization to `WeierstrassCurve.Affine.Point` over `ZMod p`.
-/

namespace ECDLP.R986

section PrimeOrderHelpers

/-- On an element `P` of finite additive order `r`, `m • P = n • P` for `m, n < r` implies `m = n`. -/
theorem nsmul_inj_lt_order {G : Type*} [AddCommGroup G] {P : G} {r m n : ℕ}
    (hr : addOrderOf P = r) (hm : m < r) (hn : n < r) (heq : m • P = n • P) :
    m = n := by
  have hle : ∀ {a b : ℕ}, a ≤ b → a < r → b < r → a • P = b • P → a = b := by
    intro a b hab ha hb h
    have hdiff : (b - a) • P = 0 := by
      have h1 : a • P + (b - a) • P = b • P := by
        rw [← add_nsmul, Nat.add_sub_of_le hab]
      rw [h] at h1
      exact add_left_cancel (h1.trans (add_zero (b • P)).symm)
    have hdvd : r ∣ (b - a) := by
      rw [← hr]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hdiff
    have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  rcases le_total m n with hmn | hnm
  · exact hle hmn hm hn heq
  · exact (hle hnm hn hm heq.symm).symm

/-- Reduction of `n • P` modulo `r = addOrderOf P`. -/
theorem nsmul_mod_order {G : Type*} [AddCommGroup G] {P : G} {r : ℕ}
    (hr : addOrderOf P = r) (n : ℕ) :
    (n % r) • P = n • P := by
  have hdiv : (n / r) * r + n % r = n := by
    rw [mul_comm]
    exact Nat.div_add_mod n r
  have hrP : r • P = 0 := by rw [← hr]; exact addOrderOf_nsmul_eq_zero P
  calc
    (n % r) • P = (n / r) • (r • P) + (n % r) • P := by rw [hrP, smul_zero, zero_add]
    _ = ((n / r) * r) • P + (n % r) • P := by rw [mul_nsmul']
    _ = ((n / r) * r + n % r) • P := by rw [add_nsmul]
    _ = n • P := by rw [hdiv]

/-- Every element of `AddSubgroup.zmultiples P` has a canonical representative `k • P` with `k < r`
whenever `addOrderOf P = r` and `0 < r`. -/
theorem exists_nat_lt_of_mem_zmultiples {G : Type*} [AddCommGroup G] {P Q : G} {r : ℕ}
    (hr : addOrderOf P = r) (hrpos : 0 < r) (hQ : Q ∈ AddSubgroup.zmultiples P) :
    ∃ k < r, k • P = Q := by
  rw [AddSubgroup.mem_zmultiples_iff] at hQ
  rcases hQ with ⟨z, rfl⟩
  cases z with
  | ofNat n =>
    refine ⟨n % r, Nat.mod_lt n hrpos, ?_⟩
    rw [nsmul_mod_order hr n]
    exact (natCast_zsmul P n).symm
  | negSucc n =>
    have hm_lt : (n + 1) % r < r := Nat.mod_lt (n + 1) hrpos
    have hrP : r • P = 0 := by rw [← hr]; exact addOrderOf_nsmul_eq_zero P
    have hneg : Int.negSucc n • P = -(((n + 1) % r) • P) := by
      rw [negSucc_zsmul, ← nsmul_mod_order hr (n + 1)]
    by_cases h0 : (n + 1) % r = 0
    · refine ⟨0, hrpos, ?_⟩
      rw [hneg, h0, zero_nsmul, neg_zero]
    · refine ⟨r - (n + 1) % r, by omega, ?_⟩
      rw [hneg]
      apply eq_neg_of_add_eq_zero_left
      rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hm_lt), hrP]

/-- For any `AddMonoidHom φ`, `addOrderOf (φ P)` divides `addOrderOf P`. -/
theorem addOrderOf_map_dvd {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (φ : G₁ →+ G₂) (P : G₁) :
    addOrderOf (φ P) ∣ addOrderOf P := by
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]

/-- On a prime-order generator `P`, `addOrderOf (φ P)` is either `1` (meaning `φ P = 0`)
or `r` (meaning `φ P ≠ 0`). -/
theorem addOrderOf_map_prime_dichotomy {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (φ : G₁ →+ G₂) {P : G₁} {r : ℕ} (hp : r.Prime) (hr : addOrderOf P = r) :
    φ P = 0 ∨ addOrderOf (φ P) = r := by
  have hdvd : addOrderOf (φ P) ∣ r := hr ▸ addOrderOf_map_dvd φ P
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hr'
  · left
    have h0 : 1 • φ P = 0 := h1 ▸ addOrderOf_nsmul_eq_zero (φ P)
    simpa using h0
  · right
    exact hr'

/-- If `φ P ≠ 0` for `P` of prime order `r`, then `addOrderOf (φ P) = r`. -/
theorem addOrderOf_map_eq_of_ne_zero {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (φ : G₁ →+ G₂) {P : G₁} {r : ℕ} (hp : r.Prime) (hr : addOrderOf P = r) (hne : φ P ≠ 0) :
    addOrderOf (φ P) = r :=
  (addOrderOf_map_prime_dichotomy φ hp hr).resolve_left hne

end PrimeOrderHelpers

section HomDichotomy

/-- **Prime-order subgroup dichotomy**: for any group homomorphism `φ : G₁ →+ G₂` and generator
`P : G₁` of prime order `r`, either `φ` is identically zero on `⟨P⟩`, or `φ` is injective on `⟨P⟩`
with `addOrderOf (φ P) = r`. -/
theorem prime_order_hom_dichotomy {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (φ : G₁ →+ G₂) {P : G₁} {r : ℕ} (hp : r.Prime) (hr : addOrderOf P = r) :
    (∀ Q ∈ AddSubgroup.zmultiples P, φ Q = 0) ∨
      (Function.Injective (φ.comp (AddSubgroup.zmultiples P).subtype) ∧ addOrderOf (φ P) = r) := by
  rcases addOrderOf_map_prime_dichotomy φ hp hr with hzero | hord
  · left
    intro Q hQ
    rw [AddSubgroup.mem_zmultiples_iff] at hQ
    rcases hQ with ⟨z, rfl⟩
    rw [map_zsmul, hzero, smul_zero]
  · right
    refine ⟨?_, hord⟩
    intro ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩ hmap
    apply Subtype.ext
    rcases exists_nat_lt_of_mem_zmultiples hr hp.pos hQ₁ with ⟨k₁, hk₁, rfl⟩
    rcases exists_nat_lt_of_mem_zmultiples hr hp.pos hQ₂ with ⟨k₂, hk₂, rfl⟩
    have hEq : k₁ • φ P = k₂ • φ P := by
      simpa [AddMonoidHom.comp_apply, map_nsmul] using hmap
    have hk : k₁ = k₂ := nsmul_inj_lt_order hord hk₁ hk₂ hEq
    show k₁ • P = k₂ • P
    rw [hk]

/-- Equivalent characterizations of injectivity of `φ` on a prime-order subgroup `⟨P⟩`:
injectivity on `⟨P⟩` ↔ trivial kernel intersection `ker φ ∩ ⟨P⟩ = ⊥`. -/
theorem prime_order_injective_iff {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (φ : G₁ →+ G₂) {P : G₁} {r : ℕ} (hp : r.Prime) (hr : addOrderOf P = r) :
    Function.Injective (φ.comp (AddSubgroup.zmultiples P).subtype) ↔
      (φ.ker ⊓ AddSubgroup.zmultiples P = ⊥) := by
  constructor
  · intro hinj
    rw [eq_bot_iff]
    intro x hx
    rw [AddSubgroup.mem_inf, AddMonoidHom.mem_ker] at hx
    have h0 : (φ.comp (AddSubgroup.zmultiples P).subtype) ⟨x, hx.2⟩ =
        (φ.comp (AddSubgroup.zmultiples P).subtype) ⟨0, AddSubgroup.zero_mem _⟩ := by
      simp [AddMonoidHom.comp_apply, hx.1]
    have hsub := hinj h0
    exact AddSubgroup.mem_bot.mpr (congrArg Subtype.val hsub)
  · intro hbot
    rcases prime_order_hom_dichotomy φ hp hr with htriv | ⟨hinj, _⟩
    · exfalso
      have hPmem : P ∈ φ.ker ⊓ AddSubgroup.zmultiples P := by
        rw [AddSubgroup.mem_inf, AddMonoidHom.mem_ker]
        exact ⟨htriv P (AddSubgroup.mem_zmultiples P), AddSubgroup.mem_zmultiples P⟩
      rw [hbot, AddSubgroup.mem_bot] at hPmem
      have hord1 : addOrderOf P = 1 := by rw [hPmem, addOrderOf_zero]
      rw [hr] at hord1
      exact hp.ne_one hord1
    · exact hinj

/-- Trivial kernel intersection with `⟨P⟩` is equivalent to `φ P ≠ 0`. -/
theorem ker_inter_zmultiples_eq_bot_iff {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (φ : G₁ →+ G₂) {P : G₁} {r : ℕ} (hp : r.Prime) (hr : addOrderOf P = r) :
    (φ.ker ⊓ AddSubgroup.zmultiples P = ⊥) ↔ φ P ≠ 0 := by
  constructor
  · intro hbot h0
    have hPmem : P ∈ φ.ker ⊓ AddSubgroup.zmultiples P := by
      rw [AddSubgroup.mem_inf, AddMonoidHom.mem_ker]
      exact ⟨h0, AddSubgroup.mem_zmultiples P⟩
    rw [hbot, AddSubgroup.mem_bot] at hPmem
    have hord1 : addOrderOf P = 1 := by rw [hPmem, addOrderOf_zero]
    rw [hr] at hord1
    exact hp.ne_one hord1
  · intro hne
    rw [← prime_order_injective_iff φ hp hr]
    rcases prime_order_hom_dichotomy φ hp hr with htriv | ⟨hinj, _⟩
    · exact absurd (htriv P (AddSubgroup.mem_zmultiples P)) hne
    · exact hinj

end HomDichotomy

section IsogenyModel

/-- Algebraic data of a degree-`d` isogeny `φ : G₁ →+ G₂` with dual isogeny `φ̂ : G₂ →+ G₁`
satisfying `φ̂ ∘ φ = [d]` and `φ ∘ φ̂ = [d]`. Applies directly to rational point groups
`E₁(F_p) →+ E₂(F_p)` of `F_p`-rational isogenies between elliptic curves. -/
structure IsogenyData (G₁ G₂ : Type*) [AddCommGroup G₁] [AddCommGroup G₂] where
  toHom : G₁ →+ G₂
  dual : G₂ →+ G₁
  deg : ℕ
  dual_comp : ∀ x : G₁, dual (toHom x) = deg • x
  comp_dual : ∀ y : G₂, toHom (dual y) = deg • y

/-- Every element in the kernel of a degree-`d` isogeny is annihilated by `d`. -/
theorem IsogenyData.ker_nsmul_eq_zero {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (Φ : IsogenyData G₁ G₂) {x : G₁} (hx : Φ.toHom x = 0) :
    Φ.deg • x = 0 := by
  rw [← Φ.dual_comp x, hx, map_zero]

/-- If `gcd(d, r) = 1` for a degree-`d` isogeny `Φ` and prime-order point `P` (`addOrderOf P = r`),
then `Φ.toHom P ≠ 0`. -/
theorem IsogenyData.map_ne_zero_of_coprime {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (Φ : IsogenyData G₁ G₂) {P : G₁} {r : ℕ}
    (hp : r.Prime) (hr : addOrderOf P = r) (hcop : Nat.Coprime Φ.deg r) :
    Φ.toHom P ≠ 0 := by
  intro h0
  have hdP : Φ.deg • P = 0 := Φ.ker_nsmul_eq_zero h0
  have hdvd : r ∣ Φ.deg := by
    rw [← hr]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hdP
  have h1 : r ∣ 1 := by
    have hg : r ∣ Nat.gcd Φ.deg r := Nat.dvd_gcd hdvd dvd_rfl
    rwa [hcop.gcd_eq_one] at hg
  exact hp.not_dvd_one h1

/-- **Coprime-degree kernel triviality**: `gcd(d, r) = 1` implies `ker(φ_*) ∩ ⟨P⟩ = ⊥`. -/
theorem IsogenyData.ker_inter_zmultiples_eq_bot {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (Φ : IsogenyData G₁ G₂) {P : G₁} {r : ℕ}
    (hp : r.Prime) (hr : addOrderOf P = r) (hcop : Nat.Coprime Φ.deg r) :
    Φ.toHom.ker ⊓ AddSubgroup.zmultiples P = ⊥ :=
  (ker_inter_zmultiples_eq_bot_iff Φ.toHom hp hr).mpr (Φ.map_ne_zero_of_coprime hp hr hcop)

/-- **Coprime-degree injectivity**: `gcd(d, r) = 1` implies `φ_*` is injective on `⟨P⟩` and
preserves the prime order `addOrderOf (φ_* P) = r`. -/
theorem IsogenyData.injective_on_zmultiples {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (Φ : IsogenyData G₁ G₂) {P : G₁} {r : ℕ}
    (hp : r.Prime) (hr : addOrderOf P = r) (hcop : Nat.Coprime Φ.deg r) :
    Function.Injective (Φ.toHom.comp (AddSubgroup.zmultiples P).subtype) ∧
      addOrderOf (Φ.toHom P) = r := by
  have hne := Φ.map_ne_zero_of_coprime hp hr hcop
  exact ⟨(prime_order_injective_iff Φ.toHom hp hr).mpr (Φ.ker_inter_zmultiples_eq_bot hp hr hcop),
    addOrderOf_map_eq_of_ne_zero Φ.toHom hp hr hne⟩

/-- **Finite kernel-order criterion**: for any group homomorphism `φ : G₁ →+ G₂` whose kernel is
finite with `|ker φ| ∣ d` and `gcd(d, r) = 1`, `ker φ ∩ ⟨P⟩ = ⊥`, `φ` is injective on `⟨P⟩`, and
`addOrderOf (φ P) = r`. -/
theorem finite_ker_dvd_coprime_injective {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (φ : G₁ →+ G₂) [Fintype φ.ker] {d : ℕ} (hdvd_ker : Fintype.card φ.ker ∣ d)
    {P : G₁} {r : ℕ} (hp : r.Prime) (hr : addOrderOf P = r) (hcop : Nat.Coprime d r) :
    φ.ker ⊓ AddSubgroup.zmultiples P = ⊥ ∧
      Function.Injective (φ.comp (AddSubgroup.zmultiples P).subtype) ∧
      addOrderOf (φ P) = r := by
  have hne : φ P ≠ 0 := by
    intro h0
    let x : φ.ker := ⟨P, h0⟩
    have hcard_zero : (Fintype.card φ.ker) • x = 0 := by
      have hdvd_ord : addOrderOf x ∣ Fintype.card φ.ker := addOrderOf_dvd_card (x := x)
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd_ord
    have hcard_P : (Fintype.card φ.ker) • P = 0 := congrArg Subtype.val hcard_zero
    rcases hdvd_ker with ⟨m, hm⟩
    have hdP : d • P = 0 := by
      rw [hm, mul_comm, mul_nsmul', hcard_P, smul_zero]
    have hr_dvd_d : r ∣ d := hr ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hdP
    have h1 : r ∣ 1 := by
      have hg : r ∣ Nat.gcd d r := Nat.dvd_gcd hr_dvd_d dvd_rfl
      rwa [hcop.gcd_eq_one] at hg
    exact hp.not_dvd_one h1
  have hbot := (ker_inter_zmultiples_eq_bot_iff φ hp hr).mpr hne
  exact ⟨hbot, (prime_order_injective_iff φ hp hr).mpr hbot,
    addOrderOf_map_eq_of_ne_zero φ hp hr hne⟩

/-- Dual isogeny swaps source and target while preserving degree `d`. -/
def IsogenyData.symm {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (Φ : IsogenyData G₁ G₂) : IsogenyData G₂ G₁ where
  toHom := Φ.dual
  dual := Φ.toHom
  deg := Φ.deg
  dual_comp := Φ.comp_dual
  comp_dual := Φ.dual_comp

/-- Explicit subgroup isomorphism `⟨P⟩ ≃+ ⟨φ(P)⟩` induced by a homomorphism `φ` with
`ker φ ∩ ⟨P⟩ = ⊥` (hence in particular by any degree-`d` isogeny with `gcd(d, r) = 1`). -/
noncomputable def subgroupEquivOfInjective {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (φ : G₁ →+ G₂) {P : G₁} {r : ℕ} (hp : r.Prime) (hr : addOrderOf P = r)
    (hbot : φ.ker ⊓ AddSubgroup.zmultiples P = ⊥) :
    AddSubgroup.zmultiples P ≃+ AddSubgroup.zmultiples (φ P) := by
  have hinj : Function.Injective (φ.comp (AddSubgroup.zmultiples P).subtype) :=
    (prime_order_injective_iff φ hp hr).mpr hbot
  let f : AddSubgroup.zmultiples P →+ AddSubgroup.zmultiples (φ P) :=
    { toFun := fun ⟨Q, hQ⟩ =>
        ⟨φ Q, by
          rw [AddSubgroup.mem_zmultiples_iff] at hQ ⊢
          rcases hQ with ⟨z, rfl⟩
          exact ⟨z, (map_zsmul φ z P).symm⟩⟩
      map_zero' := by apply Subtype.ext; exact map_zero φ
      map_add' := fun ⟨a, _⟩ ⟨b, _⟩ => by apply Subtype.ext; exact map_add φ a b }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    apply hinj
    exact congrArg Subtype.val hab
  · rintro ⟨R, hR⟩
    rw [AddSubgroup.mem_zmultiples_iff] at hR
    rcases hR with ⟨z, rfl⟩
    refine ⟨⟨z • P, AddSubgroup.mem_zmultiples_iff.mpr ⟨z, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    exact map_zsmul φ z P

end IsogenyModel

section ExactDLPTransfer

/-- Canonical discrete logarithm `log_P(Q) ∈ {0, ..., r - 1}` for `Q ∈ ⟨P⟩` with `addOrderOf P = r`. -/
noncomputable def dlog {G : Type*} [AddCommGroup G] (P Q : G) (r : ℕ)
    (h : ∃ k < r, k • P = Q) : ℕ :=
  Classical.choose h

theorem dlog_lt {G : Type*} [AddCommGroup G] {P Q : G} {r : ℕ}
    (h : ∃ k < r, k • P = Q) :
    dlog P Q r h < r :=
  (Classical.choose_spec h).1

theorem dlog_smul {G : Type*} [AddCommGroup G] {P Q : G} {r : ℕ}
    (h : ∃ k < r, k • P = Q) :
    (dlog P Q r h) • P = Q :=
  (Classical.choose_spec h).2

/-- Uniqueness of the canonical discrete logarithm in `[0, r)`. -/
theorem dlog_eq_of_smul {G : Type*} [AddCommGroup G] {P Q : G} {r k : ℕ}
    (hr : addOrderOf P = r) (h : ∃ m < r, m • P = Q) (hk : k < r) (hQ : k • P = Q) :
    dlog P Q r h = k :=
  nsmul_inj_lt_order hr (dlog_lt h) hk ((dlog_smul h).trans hQ.symm)

/-- Scalar-equation equivalence under an isogeny/homomorphism with trivial kernel intersection:
`k • φ(P) = φ(Q) ↔ k • P = Q` for every `k : ℕ` and `Q ∈ ⟨P⟩`. -/
theorem dlog_transfer_iff {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (φ : G₁ →+ G₂) {P Q : G₁} {r : ℕ}
    (hp : r.Prime) (hr : addOrderOf P = r)
    (hbot : φ.ker ⊓ AddSubgroup.zmultiples P = ⊥)
    (hQ : Q ∈ AddSubgroup.zmultiples P) (k : ℕ) :
    k • φ P = φ Q ↔ k • P = Q := by
  have hinj := (prime_order_injective_iff φ hp hr).mpr hbot
  constructor
  · intro hmap
    have hkP : k • P ∈ AddSubgroup.zmultiples P := by
      rw [AddSubgroup.mem_zmultiples_iff]
      exact ⟨(k : ℤ), natCast_zsmul P k⟩
    have hEq : (φ.comp (AddSubgroup.zmultiples P).subtype) ⟨k • P, hkP⟩ =
        (φ.comp (AddSubgroup.zmultiples P).subtype) ⟨Q, hQ⟩ := by
      simpa [AddMonoidHom.comp_apply, map_nsmul] using hmap
    exact congrArg Subtype.val (hinj hEq)
  · intro h
    rw [← h, map_nsmul]

/-- **Exact DLP transfer theorem**: for any homomorphism `φ : G₁ →+ G₂` with `ker φ ∩ ⟨P⟩ = ⊥`
(in particular any degree-`d` isogeny with `gcd(d, r) = 1`), `Q ∈ ⟨P⟩` maps to `φ(Q) ∈ ⟨φ(P)⟩`
and satisfies `log_{φ(P)}(φ(Q)) = log_P(Q)` identically. -/
theorem dlog_transfer {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (φ : G₁ →+ G₂) {P Q : G₁} {r : ℕ}
    (hp : r.Prime) (hr : addOrderOf P = r)
    (hbot : φ.ker ⊓ AddSubgroup.zmultiples P = ⊥)
    (hQ : Q ∈ AddSubgroup.zmultiples P) :
    ∃ (h₁ : ∃ k < r, k • P = Q) (h₂ : ∃ k < r, k • φ P = φ Q),
      dlog (φ P) (φ Q) r h₂ = dlog P Q r h₁ := by
  have h₁ : ∃ k < r, k • P = Q := exists_nat_lt_of_mem_zmultiples hr hp.pos hQ
  have h₂ : ∃ k < r, k • φ P = φ Q := by
    refine ⟨dlog P Q r h₁, dlog_lt h₁, ?_⟩
    rw [← map_nsmul, dlog_smul h₁]
  have hord : addOrderOf (φ P) = r :=
    addOrderOf_map_eq_of_ne_zero φ hp hr ((ker_inter_zmultiples_eq_bot_iff φ hp hr).mp hbot)
  refine ⟨h₁, h₂, ?_⟩
  exact dlog_eq_of_smul hord h₂ (dlog_lt h₁) (by rw [← map_nsmul, dlog_smul h₁])

/-- **Isogeny DLP transfer theorem** (coprime degree `gcd(d, r) = 1`):
combines injectivity on `⟨P⟩`, preservation of order `r`, and exact equality
`log_{φ(P)}(φ(Q)) = log_P(Q)`. -/
theorem IsogenyData.dlog_transfer_coprime {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (Φ : IsogenyData G₁ G₂) {P Q : G₁} {r : ℕ}
    (hp : r.Prime) (hr : addOrderOf P = r) (hcop : Nat.Coprime Φ.deg r)
    (hQ : Q ∈ AddSubgroup.zmultiples P) :
    Function.Injective (Φ.toHom.comp (AddSubgroup.zmultiples P).subtype) ∧
      addOrderOf (Φ.toHom P) = r ∧
      ∃ (h₁ : ∃ k < r, k • P = Q) (h₂ : ∃ k < r, k • Φ.toHom P = Φ.toHom Q),
        dlog (Φ.toHom P) (Φ.toHom Q) r h₂ = dlog P Q r h₁ := by
  have hbot := Φ.ker_inter_zmultiples_eq_bot hp hr hcop
  have hinj := Φ.injective_on_zmultiples hp hr hcop
  exact ⟨hinj.1, hinj.2, dlog_transfer Φ.toHom hp hr hbot hQ⟩

/-- **Dual-isogeny round-trip scaling**: applying `φ̂ ∘ φ = [d]` multiplies the discrete
logarithm by `d (mod r)`: `log_P(φ̂(φ(Q))) = (d * log_P(Q)) % r`. -/
theorem IsogenyData.dlog_dual_roundtrip {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (Φ : IsogenyData G₁ G₂) {P Q : G₁} {r : ℕ}
    (hp : r.Prime) (hr : addOrderOf P = r) (hQ : Q ∈ AddSubgroup.zmultiples P) :
    ∃ (h₁ : ∃ k < r, k • P = Q) (h₂ : ∃ k < r, k • P = Φ.dual (Φ.toHom Q)),
      dlog P (Φ.dual (Φ.toHom Q)) r h₂ = (Φ.deg * dlog P Q r h₁) % r := by
  have h₁ : ∃ k < r, k • P = Q := exists_nat_lt_of_mem_zmultiples hr hp.pos hQ
  have hsmul : ((Φ.deg * dlog P Q r h₁) % r) • P = Φ.dual (Φ.toHom Q) := by
    rw [nsmul_mod_order hr, mul_nsmul', dlog_smul h₁, Φ.dual_comp Q]
  have h₂ : ∃ k < r, k • P = Φ.dual (Φ.toHom Q) :=
    ⟨(Φ.deg * dlog P Q r h₁) % r, Nat.mod_lt _ hp.pos, hsmul⟩
  exact ⟨h₁, h₂, dlog_eq_of_smul hr h₂ (Nat.mod_lt _ hp.pos) hsmul⟩

/-- **Two-way DLP equivalence via dual isogeny**: for `gcd(d, r) = 1`, `φ` transfers `⟨P⟩` to
`⟨φ(P)⟩` and `φ̂` transfers `⟨φ(P)⟩` back to `⟨φ̂(φ(P))⟩ = ⟨d • P⟩ = ⟨P⟩`, both preserving
discrete logarithms identically. -/
theorem IsogenyData.two_way_dlog_transfer {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (Φ : IsogenyData G₁ G₂) {P Q : G₁} {r : ℕ}
    (hp : r.Prime) (hr : addOrderOf P = r) (hcop : Nat.Coprime Φ.deg r)
    (hQ : Q ∈ AddSubgroup.zmultiples P) :
    (∃ (h₁ : ∃ k < r, k • P = Q) (h₂ : ∃ k < r, k • Φ.toHom P = Φ.toHom Q),
        dlog (Φ.toHom P) (Φ.toHom Q) r h₂ = dlog P Q r h₁) ∧
      (∃ (h₂ : ∃ k < r, k • Φ.toHom P = Φ.toHom Q)
          (h₃ : ∃ k < r, k • Φ.dual (Φ.toHom P) = Φ.dual (Φ.toHom Q)),
        dlog (Φ.dual (Φ.toHom P)) (Φ.dual (Φ.toHom Q)) r h₃ =
          dlog (Φ.toHom P) (Φ.toHom Q) r h₂) := by
  have hbot1 := Φ.ker_inter_zmultiples_eq_bot hp hr hcop
  have hord2 : addOrderOf (Φ.toHom P) = r := (Φ.injective_on_zmultiples hp hr hcop).2
  have hQ2 : Φ.toHom Q ∈ AddSubgroup.zmultiples (Φ.toHom P) := by
    rw [AddSubgroup.mem_zmultiples_iff] at hQ ⊢
    rcases hQ with ⟨z, rfl⟩
    exact ⟨z, (map_zsmul Φ.toHom z P).symm⟩
  have hbot2 : Φ.symm.toHom.ker ⊓ AddSubgroup.zmultiples (Φ.toHom P) = ⊥ :=
    Φ.symm.ker_inter_zmultiples_eq_bot hp hord2 hcop
  exact ⟨dlog_transfer Φ.toHom hp hr hbot1 hQ,
    dlog_transfer Φ.symm.toHom hp hord2 hbot2 hQ2⟩

end ExactDLPTransfer

section EllipticCurveSpecialization

/-- **Elliptic-curve specialization on Mathlib `WeierstrassCurve.Affine.Point` over `F_p`**:
for any two Weierstrass curves `W₁, W₂` over `ZMod p` (`p` prime) and any `F_p`-rational
degree-`d` isogeny `Φ : IsogenyData W₁.toAffine.Point W₂.toAffine.Point`, if `P : W₁.toAffine.Point`
has prime order `r` with `gcd(d, r) = 1`, then:
1. `Φ.toHom` has trivial kernel intersection with `⟨P⟩` and is injective on `⟨P⟩`;
2. `addOrderOf (Φ.toHom P) = r`;
3. for every `Q ∈ ⟨P⟩`, `log_{φ(P)}(φ(Q)) = log_P(Q)` identically;
4. the dual isogeny round-trip scales the discrete log by `d mod r`. -/
theorem ec_isogeny_dlp_transfer {p : ℕ} [Fact p.Prime]
    (W₁ W₂ : WeierstrassCurve (ZMod p))
    (Φ : IsogenyData W₁.toAffine.Point W₂.toAffine.Point)
    {P Q : W₁.toAffine.Point} {r : ℕ}
    (hp : r.Prime) (hr : addOrderOf P = r) (hcop : Nat.Coprime Φ.deg r)
    (hQ : Q ∈ AddSubgroup.zmultiples P) :
    Φ.toHom.ker ⊓ AddSubgroup.zmultiples P = ⊥ ∧
      Function.Injective (Φ.toHom.comp (AddSubgroup.zmultiples P).subtype) ∧
      addOrderOf (Φ.toHom P) = r ∧
      (∃ (h₁ : ∃ k < r, k • P = Q) (h₂ : ∃ k < r, k • Φ.toHom P = Φ.toHom Q),
        dlog (Φ.toHom P) (Φ.toHom Q) r h₂ = dlog P Q r h₁) ∧
      (∃ (h₁ : ∃ k < r, k • P = Q) (h₃ : ∃ k < r, k • P = Φ.dual (Φ.toHom Q)),
        dlog P (Φ.dual (Φ.toHom Q)) r h₃ = (Φ.deg * dlog P Q r h₁) % r) := by
  have hbot := Φ.ker_inter_zmultiples_eq_bot hp hr hcop
  have hinj := Φ.injective_on_zmultiples hp hr hcop
  exact ⟨hbot, hinj.1, hinj.2,
    dlog_transfer Φ.toHom hp hr hbot hQ,
    Φ.dlog_dual_roundtrip hp hr hQ⟩

/-- **Elliptic-curve prime-order dichotomy on `W₁.toAffine.Point →+ W₂.toAffine.Point` over `F_p`**:
for any induced homomorphism `φ_* : W₁.toAffine.Point →+ W₂.toAffine.Point` and prime-order point
`P ∈ W₁(F_p)`, either `φ_*` is identically zero on `⟨P⟩` or `φ_*` is injective on `⟨P⟩` with
`addOrderOf (φ_* P) = r` and `ker(φ_*) ∩ ⟨P⟩ = ⊥`. -/
theorem ec_prime_order_dichotomy {p : ℕ} [Fact p.Prime]
    (W₁ W₂ : WeierstrassCurve (ZMod p))
    (φ : W₁.toAffine.Point →+ W₂.toAffine.Point)
    {P : W₁.toAffine.Point} {r : ℕ}
    (hp : r.Prime) (hr : addOrderOf P = r) :
    (∀ Q ∈ AddSubgroup.zmultiples P, φ Q = 0) ∨
      (Function.Injective (φ.comp (AddSubgroup.zmultiples P).subtype) ∧
        addOrderOf (φ P) = r ∧
        φ.ker ⊓ AddSubgroup.zmultiples P = ⊥) := by
  rcases prime_order_hom_dichotomy φ hp hr with htriv | ⟨hinj, hord⟩
  · exact Or.inl htriv
  · exact Or.inr ⟨hinj, hord, (prime_order_injective_iff φ hp hr).mp hinj⟩

end EllipticCurveSpecialization

end ECDLP.R986

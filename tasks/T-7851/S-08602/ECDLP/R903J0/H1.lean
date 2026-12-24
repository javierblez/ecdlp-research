import Mathlib

/-!
# T-7851 (ECDLP.R903J0): Prime-Order Homomorphic Transfer Barrier

Standalone Lean 4 + Mathlib module `ECDLP/R903J0/H1.lean` in namespace `ECDLP.R903J0`
(zero `sorry`, standard axioms only, no `native_decide`, `#` commands, or custom syntax).

## Model-Scoped Barrier Summary
Models an order-`r` DLP instance via the cyclic group `ZMod r` (canonical scalar group of an
order-`r` elliptic-curve subgroup `⟨P⟩`) and arbitrary additive group homomorphisms
`ψ : ZMod r →+ G` (with `G` any `AddCommGroup`, in particular any finite abelian group).
Proves:
1. **Image order divides `r`** (`addOrderOf_hom_dvd`, `addOrderOf_hom_one_dvd`):
   for every `ψ : ZMod r →+ G` and `P : ZMod r`, `addOrderOf (ψ P) ∣ r`.
2. **Exact modulo-order determination** (`transferred_dlp_iff_modEq`,
   `transferred_dlp_one_iff_modEq`, `transferred_dlp_indistinguishable_shift`):
   `ψ (n₁ • P) = ψ (n₂ • P) ↔ n₁ ≡ n₂ [MOD addOrderOf (ψ P)]`; in particular `ψ` cannot
   distinguish `n` from `n + addOrderOf (ψ 1)`.
3. **Exact family pinning criterion** (`pinsSecret_iff_lcm_eq`):
   for any `0 < r` and finite family `ψ_i : ZMod r →+ G_i` (`i ∈ s`), the family uniquely
   determines `n : ZMod r` iff `s.lcm (fun i => addOrderOf (ψ i 1)) = r`.
4. **Prime-`r` Pohlig-Hellman barrier** (`prime_image_order_one_or_r`,
   `prime_pinsSecret_exists_injective_order_r`, `prime_no_proper_suborder_family_pins`,
   `prime_suborder_hom_trivial`):
   when `r` is prime, every `addOrderOf (ψ i 1)` is `1` or `r`; any family pinning `n`
   must already contain an injective transfer of full order `r`, and any family of
   strictly smaller-order transfers is identically zero.
5. **`j = 0` elliptic-curve family corollary** (`j0Curve`, `j0_prime_order_transfer_barrier`):
   specializes the barrier to prime-order subgroups `⟨P⟩` on `j = 0` Weierstrass curves
   `y² = x³ + b` over `ZMod p`, showing that any isogeny/homomorphic transfer family
   pinning `log_P(Q)` must preserve an equivalent order-`r` DLP on some target.
-/

namespace ECDLP.R903J0

section SingleHomomorphism

/-- Every element of `ZMod r` is annihilated by `r`. -/
theorem zmod_nsmul_self {r : ℕ} (P : ZMod r) : r • P = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- **(i) Image order divides `r`**: for any group homomorphism `ψ : ZMod r →+ G` and any
`P : ZMod r`, `addOrderOf (ψ P)` divides `r`. -/
theorem addOrderOf_hom_dvd {r : ℕ} {G : Type*} [AddCommGroup G]
    (ψ : ZMod r →+ G) (P : ZMod r) :
    addOrderOf (ψ P) ∣ r := by
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  rw [← map_nsmul, zmod_nsmul_self, map_zero]

/-- Specialization of (i) to the canonical generator `1 : ZMod r`. -/
theorem addOrderOf_hom_one_dvd {r : ℕ} {G : Type*} [AddCommGroup G]
    (ψ : ZMod r →+ G) :
    addOrderOf (ψ 1) ∣ r :=
  addOrderOf_hom_dvd ψ 1

/-- For any element `g` of an `AddCommGroup G`, `m • g = n • g ↔ m ≡ n [MOD addOrderOf g]`. -/
theorem nsmul_eq_nsmul_iff_modEq {G : Type*} [AddCommGroup G] (g : G) (m n : ℕ) :
    m • g = n • g ↔ m ≡ n [MOD addOrderOf g] := by
  have hle : ∀ a b : ℕ, a ≤ b → (a • g = b • g ↔ addOrderOf g ∣ (b - a)) := by
    intro a b hab
    constructor
    · intro h
      have hdiff : (b - a) • g = 0 := by
        have h1 : a • g + (b - a) • g = b • g := by
          rw [← add_nsmul, Nat.add_sub_of_le hab]
        rw [h] at h1
        exact add_left_cancel (h1.trans (add_zero (b • g)).symm)
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hdiff
    · intro hdvd
      have hdiff : (b - a) • g = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd
      have h1 : a • g + (b - a) • g = b • g := by
        rw [← add_nsmul, Nat.add_sub_of_le hab]
      rw [hdiff, add_zero] at h1
      exact h1
  rcases le_total m n with hmn | hnm
  · rw [hle m n hmn, Nat.modEq_iff_dvd' hmn]
  · rw [eq_comm, hle n m hnm]
    exact ⟨fun h => ((Nat.modEq_iff_dvd' hnm).mpr h).symm,
      fun h => (Nat.modEq_iff_dvd' hnm).mp h.symm⟩

/-- **(ii) Exact modulo-order determination**: for any homomorphism `ψ : ZMod r →+ G` and
`P : ZMod r`, the transferred instance `ψ (n • P)` determines `n : ℕ` if and only if
modulo `addOrderOf (ψ P)`. -/
theorem transferred_dlp_iff_modEq {r : ℕ} {G : Type*} [AddCommGroup G]
    (ψ : ZMod r →+ G) (P : ZMod r) (n₁ n₂ : ℕ) :
    ψ (n₁ • P) = ψ (n₂ • P) ↔ n₁ ≡ n₂ [MOD addOrderOf (ψ P)] := by
  rw [map_nsmul, map_nsmul, nsmul_eq_nsmul_iff_modEq]

/-- Specialization of (ii) to the canonical generator `1 : ZMod r`:
`ψ (n₁ : ZMod r) = ψ (n₂ : ZMod r) ↔ n₁ ≡ n₂ [MOD addOrderOf (ψ 1)]`. -/
theorem transferred_dlp_one_iff_modEq {r : ℕ} {G : Type*} [AddCommGroup G]
    (ψ : ZMod r →+ G) (n₁ n₂ : ℕ) :
    ψ (n₁ : ZMod r) = ψ (n₂ : ZMod r) ↔ n₁ ≡ n₂ [MOD addOrderOf (ψ 1)] := by
  have h1 : (n₁ : ZMod r) = n₁ • (1 : ZMod r) := by simp
  have h2 : (n₂ : ZMod r) = n₂ • (1 : ZMod r) := by simp
  rw [h1, h2]
  exact transferred_dlp_iff_modEq ψ 1 n₁ n₂

/-- Explicit indistinguishability coset shift: shifting the secret scalar by
`d = addOrderOf (ψ 1)` leaves the transferred image unchanged. -/
theorem transferred_dlp_indistinguishable_shift {r : ℕ} {G : Type*} [AddCommGroup G]
    (ψ : ZMod r →+ G) (n : ℕ) :
    ψ (((n + addOrderOf (ψ 1) : ℕ) : ZMod r)) = ψ (n : ZMod r) := by
  rw [transferred_dlp_one_iff_modEq]
  exact Nat.add_mod_right n (addOrderOf (ψ 1))

/-- A homomorphism `ψ : ZMod r →+ G` (`0 < r`) is injective iff `addOrderOf (ψ 1) = r`. -/
theorem hom_injective_iff_addOrderOf_eq {r : ℕ} [NeZero r] {G : Type*} [AddCommGroup G]
    (ψ : ZMod r →+ G) :
    Function.Injective ψ ↔ addOrderOf (ψ 1) = r := by
  constructor
  · intro hinj
    have hdvd : addOrderOf (ψ 1) ∣ r := addOrderOf_hom_one_dvd ψ
    have h0 : ψ ((addOrderOf (ψ 1) : ℕ) : ZMod r) = ψ 0 := by
      rw [show ((addOrderOf (ψ 1) : ℕ) : ZMod r) = addOrderOf (ψ 1) • (1 : ZMod r) by simp]
      rw [map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
    have hcast : ((addOrderOf (ψ 1) : ℕ) : ZMod r) = 0 := hinj h0
    have hrdvd : r ∣ addOrderOf (ψ 1) := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    exact Nat.dvd_antisymm hdvd hrdvd
  · intro hord n₁ n₂ hEq
    have h1 : ψ (n₁.val : ZMod r) = ψ (n₂.val : ZMod r) := by
      simpa [ZMod.natCast_zmod_val] using hEq
    have hmod : n₁.val ≡ n₂.val [MOD addOrderOf (ψ 1)] :=
      (transferred_dlp_one_iff_modEq ψ n₁.val n₂.val).mp h1
    rw [hord] at hmod
    have hval : n₁.val = n₂.val := by
      have hm1 : n₁.val % r = n₁.val := Nat.mod_eq_of_lt n₁.val_lt
      have hm2 : n₂.val % r = n₂.val := Nat.mod_eq_of_lt n₂.val_lt
      change n₁.val % r = n₂.val % r at hmod
      omega
    exact ZMod.val_injective r hval

end SingleHomomorphism

section FamilyPinning

/-- A finite family of homomorphisms `ψ_i : ZMod r →+ G_i` (`i ∈ s`) *pins the secret* `n : ZMod r`
if the joint tuple `(ψ_i(n))_{i ∈ s}` determines `n` uniquely. -/
def pinsSecret {r : ℕ} {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    (s : Finset ι) (ψ : ∀ i, ZMod r →+ G i) : Prop :=
  ∀ n₁ n₂ : ZMod r, (∀ i ∈ s, ψ i n₁ = ψ i n₂) → n₁ = n₂

/-- The lcm of the image orders `addOrderOf (ψ_i 1)` over `i ∈ s` always divides `r`. -/
theorem family_lcm_dvd {r : ℕ} {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    (s : Finset ι) (ψ : ∀ i, ZMod r →+ G i) :
    s.lcm (fun i => addOrderOf (ψ i 1)) ∣ r := by
  exact Finset.lcm_dvd fun i _ => addOrderOf_hom_one_dvd (ψ i)

/-- **(iii) Exact family pinning theorem**: for any `0 < r` and any finite family of
homomorphisms `ψ_i : ZMod r →+ G_i` (`i ∈ s`), the family pins `n : ZMod r` uniquely
if and only if `s.lcm (fun i => addOrderOf (ψ_i 1)) = r`. -/
theorem pinsSecret_iff_lcm_eq {r : ℕ} [NeZero r] {ι : Type*} {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] (s : Finset ι) (ψ : ∀ i, ZMod r →+ G i) :
    pinsSecret s ψ ↔ s.lcm (fun i => addOrderOf (ψ i 1)) = r := by
  set L := s.lcm (fun i => addOrderOf (ψ i 1)) with hL_def
  constructor
  · intro hpin
    have hLdvd : L ∣ r := family_lcm_dvd s ψ
    have hzero : ∀ i ∈ s, ψ i (L : ZMod r) = ψ i 0 := by
      intro i hi
      have hidvd : addOrderOf (ψ i 1) ∣ L := Finset.dvd_lcm hi
      rw [show (L : ZMod r) = L • (1 : ZMod r) by simp, map_nsmul, map_zero]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hidvd
    have hcast : (L : ZMod r) = 0 := hpin (L : ZMod r) 0 hzero
    have hrdvd : r ∣ L := (ZMod.natCast_eq_zero_iff L r).mp hcast
    exact Nat.dvd_antisymm hLdvd hrdvd
  · intro hL n₁ n₂ hall
    set k := (n₁ - n₂).val
    have hk_lt : k < r := ZMod.val_lt (n₁ - n₂)
    have hkdvd : ∀ i ∈ s, addOrderOf (ψ i 1) ∣ k := by
      intro i hi
      apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      have hsub : ψ i (n₁ - n₂) = 0 := by
        rw [map_sub, hall i hi, sub_self]
      have hcast : (k : ZMod r) = n₁ - n₂ := ZMod.natCast_zmod_val (n₁ - n₂)
      rw [← map_nsmul, show k • (1 : ZMod r) = (k : ZMod r) by simp, hcast, hsub]
    have hL_dvd_k : L ∣ k := Finset.lcm_dvd hkdvd
    rw [hL] at hL_dvd_k
    have hk0 : k = 0 := Nat.eq_zero_of_dvd_of_lt hL_dvd_k hk_lt
    have hdiff0 : n₁ - n₂ = 0 := by
      rw [← ZMod.natCast_zmod_val (n₁ - n₂)]
      change (k : ZMod r) = 0
      rw [hk0, Nat.cast_zero]
    exact sub_eq_zero.mp hdiff0

end FamilyPinning

section PrimeOrderBarrier

/-- **(iv-a) Prime-order dichotomy**: when `r` is prime, every homomorphism `ψ : ZMod r →+ G`
has image order `1` (identically zero) or `r` (injective). -/
theorem prime_image_order_one_or_r {r : ℕ} (hr : r.Prime) {G : Type*} [AddCommGroup G]
    (ψ : ZMod r →+ G) :
    addOrderOf (ψ 1) = 1 ∨ addOrderOf (ψ 1) = r :=
  hr.eq_one_or_self_of_dvd _ (addOrderOf_hom_one_dvd ψ)

/-- Any homomorphism `ψ : ZMod r →+ G` with `addOrderOf (ψ 1) < r` for prime `r` is
identically zero (`ψ = 0`). -/
theorem prime_suborder_hom_trivial {r : ℕ} (hr : r.Prime) {G : Type*} [AddCommGroup G]
    (ψ : ZMod r →+ G) (hlt : addOrderOf (ψ 1) < r) :
    ∀ n : ZMod r, ψ n = 0 := by
  have h1 : addOrderOf (ψ 1) = 1 :=
    (prime_image_order_one_or_r hr ψ).resolve_right (ne_of_lt hlt)
  have hψ1 : ψ 1 = 0 := by
    have := h1 ▸ addOrderOf_nsmul_eq_zero (ψ 1)
    simpa using this
  intro n
  have : NeZero r := ⟨hr.ne_zero⟩
  have hcast : n = n.val • (1 : ZMod r) := by simp
  rw [hcast, map_nsmul, hψ1, smul_zero]

/-- **(iv-b) Prime-order transfer barrier (no Pohlig-Hellman decomposition)**:
for prime `r`, if a finite family `ψ_i : ZMod r →+ G_i` (`i ∈ s`) pins `n : ZMod r` uniquely,
then some single member `i ∈ s` ALREADY has image order `r` and is injective (leaving an
equivalent order-`r` DLP on `G_i`). -/
theorem prime_pinsSecret_exists_injective_order_r {r : ℕ} (hr : r.Prime) {ι : Type*}
    {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    (s : Finset ι) (ψ : ∀ i, ZMod r →+ G i)
    (hpin : pinsSecret s ψ) :
    ∃ i ∈ s, addOrderOf (ψ i 1) = r ∧ Function.Injective (ψ i) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have hL : s.lcm (fun i => addOrderOf (ψ i 1)) = r :=
    (pinsSecret_iff_lcm_eq s ψ).mp hpin
  by_contra hnone
  push Not at hnone
  have hall1 : ∀ i ∈ s, addOrderOf (ψ i 1) = 1 := by
    intro i hi
    rcases prime_image_order_one_or_r hr (ψ i) with h1 | hfull
    · exact h1
    · exfalso
      have hinj : Function.Injective (ψ i) := (hom_injective_iff_addOrderOf_eq (ψ i)).mpr hfull
      exact hnone i hi hfull hinj
  have hLdvd1 : s.lcm (fun i => addOrderOf (ψ i 1)) ∣ 1 :=
    Finset.lcm_dvd fun i hi => by rw [hall1 i hi]
  rw [hL] at hLdvd1
  exact hr.not_dvd_one hLdvd1

/-- **(iv-c) Complete obstruction to strictly smaller-order decompositions**:
for prime `r`, NO finite family of homomorphisms whose image orders are all strictly less
than `r` can pin `n : ZMod r` (in fact every member vanishes identically on `ZMod r`). -/
theorem prime_no_proper_suborder_family_pins {r : ℕ} (hr : r.Prime) {ι : Type*}
    {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    (s : Finset ι) (ψ : ∀ i, ZMod r →+ G i)
    (hsub : ∀ i ∈ s, addOrderOf (ψ i 1) < r) :
    ¬ pinsSecret s ψ ∧ (∀ i ∈ s, ∀ n : ZMod r, ψ i n = 0) := by
  refine ⟨?_, fun i hi => prime_suborder_hom_trivial hr (ψ i) (hsub i hi)⟩
  intro hpin
  rcases prime_pinsSecret_exists_injective_order_r hr s ψ hpin with ⟨i, hi, hord, _⟩
  exact (ne_of_lt (hsub i hi)) hord

end PrimeOrderBarrier

section J0CurveCorollary

/-- Short Weierstrass `j = 0` curve `y² = x³ + b` over a field `F`. -/
def j0Curve {F : Type*} [Field F] (b : F) : WeierstrassCurve F where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 0
  a₆ := b

/-- Canonical homomorphism `ZMod r →+ H` sending `k ↦ k.val • P` for any element `P : H`
satisfying `r • P = 0` (such as a prime-order point on `W.toAffine.Point`). -/
def zmodHomOfOrder {r : ℕ} [NeZero r] {H : Type*} [AddCommGroup H]
    (P : H) (hrP : r • P = 0) : ZMod r →+ H where
  toFun k := k.val • P
  map_zero' := by simp
  map_add' x y := by
    have hval : (x + y).val = (x.val + y.val) % r := ZMod.val_add x y
    have hdiv : r * ((x.val + y.val) / r) + (x.val + y.val) % r = x.val + y.val :=
      Nat.div_add_mod (x.val + y.val) r
    rw [hval, ← add_nsmul]
    calc
      ((x.val + y.val) % r) • P
          = ((x.val + y.val) / r) • (r • P) + ((x.val + y.val) % r) • P := by
            rw [hrP, smul_zero, zero_add]
      _ = (((x.val + y.val) / r) * r) • P + ((x.val + y.val) % r) • P := by
            rw [mul_nsmul']
      _ = (r * ((x.val + y.val) / r) + (x.val + y.val) % r) • P := by
            rw [mul_comm, add_nsmul]
      _ = (x.val + y.val) • P := by rw [hdiv]

theorem zmodHomOfOrder_one {r : ℕ} [NeZero r] (hr1 : 1 < r) {H : Type*} [AddCommGroup H]
    (P : H) (hrP : r • P = 0) :
    zmodHomOfOrder P hrP 1 = P := by
  change (1 : ZMod r).val • P = P
  have h1 : (1 : ZMod r).val = 1 := by
    rw [ZMod.val_one'' (ne_of_gt hr1)]
  rw [h1, one_nsmul]

/-- **(v) `j = 0` elliptic-curve family corollary**:
Let `E_b : y² = x³ + b` over `ZMod p`, `P ∈ E_b(F_p)` of prime order `r`, and let
`Φ_i : E_b(F_p) →+ G_i` (`i ∈ s`) be any finite family of group homomorphisms (including
isogenies, endomorphisms, or maps into any finite abelian groups).
1. Every image point `Φ_i(P)` has order dividing `r`, hence order `1` or `r`.
2. The family pins `n : ZMod r` (for `Q = n • P`) if and only if some `i ∈ s` has
   `addOrderOf (Φ_i P) = r` (an injective embedding of `⟨P⟩` preserving the full order-`r` DLP).
3. Consequently, no homomorphism-based Pohlig-Hellman decomposition exists on prime-order
   `j = 0` curves. -/
theorem j0_prime_order_transfer_barrier {p r : ℕ} [Fact p.Prime] (hr : r.Prime)
    (b : ZMod p) (P : (j0Curve b).toAffine.Point) (hordP : addOrderOf P = r)
    {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    (s : Finset ι) (Φ : ∀ i, (j0Curve b).toAffine.Point →+ G i) :
    (∀ i, addOrderOf (Φ i P) = 1 ∨ addOrderOf (Φ i P) = r) ∧
      (letI : NeZero r := ⟨hr.ne_zero⟩
       let hrP : r • P = 0 := hordP ▸ addOrderOf_nsmul_eq_zero P
       let ψ : ∀ i, ZMod r →+ G i := fun i => (Φ i).comp (zmodHomOfOrder P hrP)
       (pinsSecret s ψ ↔ ∃ i ∈ s, addOrderOf (Φ i P) = r)) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have hrP : r • P = 0 := hordP ▸ addOrderOf_nsmul_eq_zero P
  let ψ : ∀ i, ZMod r →+ G i := fun i => (Φ i).comp (zmodHomOfOrder P hrP)
  have hψ1 : ∀ i, ψ i 1 = Φ i P := fun i => by
    change Φ i (zmodHomOfOrder P hrP 1) = Φ i P
    rw [zmodHomOfOrder_one hr.one_lt P hrP]
  refine ⟨fun i => ?_, ?_⟩
  · have h := prime_image_order_one_or_r hr (ψ i)
    rwa [hψ1 i] at h
  · constructor
    · intro hpin
      rcases prime_pinsSecret_exists_injective_order_r hr s ψ hpin with ⟨i, hi, hord, _⟩
      rw [hψ1 i] at hord
      exact ⟨i, hi, hord⟩
    · rintro ⟨i, hi, hord⟩
      rw [pinsSecret_iff_lcm_eq]
      have hLdvd : s.lcm (fun j => addOrderOf (ψ j 1)) ∣ r := family_lcm_dvd s ψ
      have hrdvd : r ∣ s.lcm (fun j => addOrderOf (ψ j 1)) := by
        have h1 := Finset.dvd_lcm (f := fun j => addOrderOf (ψ j 1)) hi
        rwa [hψ1 i, hord] at h1
      exact Nat.dvd_antisymm hLdvd hrdvd

end J0CurveCorollary

end ECDLP.R903J0

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace ECDLP.R1065.SmartAttack

section FormalGroupModPSquared

/-- Algebraic collapse of the formal group law mod `p^2`:
any two elements of `pℤ` (`p ∣ a` and `p ∣ b`) have product divisible by `p^2`,
so every quadratic-and-higher formal-group term `c * a * b` vanishes identically
modulo `p^2`, reducing `F(a, b) = a + b + c * a * b` to pure addition `a + b (mod p^2)`. -/
theorem formal_group_quadratic_vanishes_mod_p_sq {p a b c : ℤ}
    (ha : p ∣ a) (hb : p ∣ b) :
    p ^ 2 ∣ c * a * b := by
  rcases ha with ⟨u, rfl⟩
  rcases hb with ⟨v, rfl⟩
  refine ⟨c * u * v, ?_⟩
  ring

/-- Exact additivity of the formal-group parameter quotient `z ↦ (z / p) mod p` on `pℤ / p^2ℤ`:
for `z1 = p * u1`, `z2 = p * u2`, and any higher-order remainder `p^2 * w`,
`((z1 + z2 + p^2 * w) / p : ℤ) ≡ u1 + u2 (mod p)`. -/
theorem formal_group_log_additive_zmod {p : ℕ} (hp : 0 < p) (u1 u2 w : ℤ) :
    (((p : ℤ) * u1 + (p : ℤ) * u2 + (p : ℤ) ^ 2 * w) / (p : ℤ) : ZMod p) =
      (u1 : ZMod p) + (u2 : ZMod p) := by
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hfac :
      (p : ℤ) * u1 + (p : ℤ) * u2 + (p : ℤ) ^ 2 * w =
        (p : ℤ) * (u1 + u2 + (p : ℤ) * w) := by ring
  rw [hfac, Int.mul_ediv_cancel_left _ hpz]
  push_cast
  simp

/-- Lift independence of Smart's map `Q ↦ log([p] Q̃)`:
if two lifts `Q1, Q2` in the lifted curve group `Ẽ` differ by an element `K = Q1 - Q2`
whose `p`-multiple lies in the kernel of `log` (i.e. `log (p • K) = 0`, matching
`[p] Ẽ_1 ⊆ Ẽ_2`), then `log (p • Q1) = log (p • Q2)`. -/
theorem smart_lift_independent
    {Etilde H : Type*} [AddCommGroup Etilde] [AddCommGroup H]
    (logMap : Etilde →+ H) (p : ℕ)
    {Q1 Q2 : Etilde} (hker : logMap (p • (Q1 - Q2)) = 0) :
    logMap (p • Q1) = logMap (p • Q2) := by
  have hsub : logMap (p • Q1) - logMap (p • Q2) = 0 := by
    rw [← map_sub, ← smul_sub]
    exact hker
  exact sub_eq_zero.mp hsub

end FormalGroupModPSquared

section SmartIsomorphismAndRecovery

variable {E : Type*} [AddCommGroup E]

/-- On an anomalous prime-order curve (`Fintype.card E = p` with `p` prime),
every nonzero point `P ≠ 0` automatically has exact additive order `p`. -/
theorem anomalous_nonzero_has_order_p [Fintype E] {p : ℕ}
    (hp : Nat.Prime p) (hcard : Fintype.card E = p)
    {P : E} (hP : P ≠ 0) :
    addOrderOf P = p := by
  have hdvd : addOrderOf P ∣ Fintype.card E := addOrderOf_dvd_card
  rw [hcard] at hdvd
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hEq
  · exfalso
    have h0 : addOrderOf P • P = 0 := addOrderOf_nsmul_eq_zero P
    rw [h1, one_nsmul] at h0
    exact hP h0
  · exact hEq

/-- Any additive homomorphism `smartLog : E →+ ZMod p` from an anomalous curve
(`Fintype.card E = p`, `p` prime) with a non-canonical lift satisfying `smartLog P ≠ 0`
is injective (hence bijective by equal finite cardinalities). -/
theorem smartLog_injective [Fintype E] {p : ℕ} [Fact (Nat.Prime p)]
    (hcard : Fintype.card E = p)
    (smartLog : E →+ ZMod p)
    {P : E} (hord : addOrderOf P = p) (hlogP : smartLog P ≠ 0) :
    Function.Injective smartLog := by
  have hp : Nat.Prime p := Fact.out
  -- First show every element Q of E is a multiple of P (since ⟨P⟩ has card p = card E)
  have hmem_all : ∀ Q : E, Q ∈ AddSubgroup.zmultiples P := by
    have htop : AddSubgroup.zmultiples P = ⊤ := by
      apply AddSubgroup.eq_top_of_card_eq
      rw [Nat.card_zmultiples P, hord, Nat.card_eq_fintype_card, hcard]
    intro Q
    rw [htop]
    trivial
  -- Now prove trivial kernel of smartLog
  intro Q1 Q2 hfeq
  have hdiff : Q1 - Q2 ∈ AddSubgroup.zmultiples P := hmem_all (Q1 - Q2)
  rcases AddSubgroup.mem_zmultiples_iff.mp hdiff with ⟨k, hk⟩
  have hlog0 : smartLog (k • P) = 0 := by
    rw [hk, map_sub, hfeq, sub_self]
  rw [map_zsmul, zsmul_eq_mul] at hlog0
  have hk0 : (k : ZMod p) = 0 := (mul_eq_zero.mp hlog0).resolve_right hlogP
  have hdvd : (p : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hk0
  have hkp0 : k • P = 0 := by
    rw [← hord] at hdvd
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mp hdvd
  rw [hkp0] at hk
  exact sub_eq_zero.mp hk.symm

/-- Bijectivity of Smart's formal-group logarithm `smartLog : E →+ ZMod p` on an
anomalous curve `#E(F_p) = p` (`p` prime, `smartLog P ≠ 0`). -/
theorem smartLog_bijective [Fintype E] {p : ℕ} [Fact (Nat.Prime p)]
    (hcard : Fintype.card E = p)
    (smartLog : E →+ ZMod p)
    {P : E} (hord : addOrderOf P = p) (hlogP : smartLog P ≠ 0) :
    Function.Bijective smartLog := by
  have hinj := smartLog_injective hcard smartLog hord hlogP
  have hcard_eq : Fintype.card E = Fintype.card (ZMod p) := by
    rw [hcard, ZMod.card p]
  exact (Fintype.bijective_iff_injective_and_card smartLog).mpr ⟨hinj, hcard_eq⟩

/-- Explicit additive group isomorphism `E(F_p) ≃+ (ZMod p, +)` induced by Smart's
formal-group logarithm on any prime-order anomalous curve (`#E(F_p) = p`). -/
noncomputable def smartAddEquiv [Fintype E] {p : ℕ} [Fact (Nat.Prime p)]
    (hcard : Fintype.card E = p)
    (smartLog : E →+ ZMod p)
    {P : E} (hord : addOrderOf P = p) (hlogP : smartLog P ≠ 0) :
    E ≃+ ZMod p :=
  AddEquiv.ofBijective smartLog (smartLog_bijective hcard smartLog hord hlogP)

/-- Exact linearity of Smart's logarithm on scalar multiples:
`smartLog (n • P) = (n : ZMod p) * smartLog P`. -/
theorem smartLog_nsmul {p : ℕ} (smartLog : E →+ ZMod p) (P : E) (n : ℕ) :
    smartLog (n • P) = (n : ZMod p) * smartLog P := by
  rw [map_nsmul, nsmul_eq_mul]

/-- Exact discrete-logarithm recovery formula over the field `ZMod p`:
if `Q = n • P` and `smartLog P ≠ 0`, then `(n : ZMod p) = smartLog Q / smartLog P`. -/
theorem smart_dlog_recovery_zmod {p : ℕ} [Fact (Nat.Prime p)]
    (smartLog : E →+ ZMod p) {P Q : E} {n : ℕ}
    (hlogP : smartLog P ≠ 0) (hQ : Q = n • P) :
    (n : ZMod p) = smartLog Q / smartLog P := by
  rw [hQ, smartLog_nsmul, mul_div_cancel_right₀ _ hlogP]

/-- Exact bidirectional ECDLP equivalence on an anomalous prime-order curve:
`Q = n • P ↔ (n : ZMod p) = smartLog Q / smartLog P`. -/
theorem smart_dlog_recovery_iff [Fintype E] {p : ℕ} [Fact (Nat.Prime p)]
    (hcard : Fintype.card E = p)
    (smartLog : E →+ ZMod p)
    {P : E} (hord : addOrderOf P = p) (hlogP : smartLog P ≠ 0)
    (Q : E) (n : ℕ) :
    Q = n • P ↔ (n : ZMod p) = smartLog Q / smartLog P := by
  constructor
  · exact smart_dlog_recovery_zmod smartLog hlogP
  · intro hdiv
    have hmul : smartLog Q = (n : ZMod p) * smartLog P := by
      have h1 := (eq_div_iff hlogP).mp hdiv
      exact h1.symm
    have heq : smartLog Q = smartLog (n • P) := by
      rw [smartLog_nsmul]
      exact hmul
    exact smartLog_injective hcard smartLog hord hlogP heq

/-- Canonical integer recovery in `[0, p)`: if `n < p` and `Q = n • P`, then
`n = (smartLog Q / smartLog P).val`. -/
theorem smart_dlog_recovery_nat {p : ℕ} [Fact (Nat.Prime p)]
    (smartLog : E →+ ZMod p) {P Q : E} {n : ℕ}
    (hlogP : smartLog P ≠ 0) (hn : n < p) (hQ : Q = n • P) :
    n = (smartLog Q / smartLog P).val := by
  rw [← smart_dlog_recovery_zmod smartLog hlogP hQ, ZMod.val_natCast, Nat.mod_eq_of_lt hn]

/-- Sharp non-anomalous obstruction: if `P` has prime order `r ≠ p`, then ANY additive
homomorphism `ψ : E →+ ZMod p` vanishes identically on `⟨P⟩`, proving why Smart's
`p`-adic logarithm fails outside the anomalous `#E(F_p) = p` locus. -/
theorem smart_obstruction_non_anomalous {p r : ℕ} [Fact (Nat.Prime p)]
    (hr : Nat.Prime r) (hne : r ≠ p)
    (ψ : E →+ ZMod p) {P : E} (hord : addOrderOf P = r) :
    ∀ n : ℕ, ψ (n • P) = 0 := by
  have hp : Nat.Prime p := Fact.out
  have hP0 : ψ P = 0 := by
    have hr0 : (r : ZMod p) * ψ P = 0 := by
      rw [← nsmul_eq_mul, ← map_nsmul, ← hord, addOrderOf_nsmul_eq_zero, map_zero]
    have hrne : (r : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
      rcases (Nat.dvd_prime hr).mp hdvd with h1 | hEq
      · exact hp.ne_one h1
      · exact hne hEq.symm
    exact (mul_eq_zero.mp hr0).resolve_left hrne
  intro n
  rw [map_nsmul, hP0, smul_zero]

/-- Bundled Smart `p`-adic attack correctness theorem for `T-9309` (`ECDLP.R1065.SmartAttack`):
under exact anomalous conditions (`p` prime, `Fintype.card E = p`, `addOrderOf P = p`,
non-canonical lift `smartLog P ≠ 0`), `smartLog` is an isomorphism `E ≃+ ZMod p` and
recovers `n = log_P(Q)` uniquely via `smartLog Q / smartLog P (mod p)`. -/
theorem smart_attack_correctness [Fintype E] {p : ℕ} [Fact (Nat.Prime p)]
    (hcard : Fintype.card E = p)
    (smartLog : E →+ ZMod p)
    {P : E} (hord : addOrderOf P = p) (hlogP : smartLog P ≠ 0) :
    Function.Bijective smartLog ∧
    (∀ Q : E, ∀ n : ℕ, Q = n • P ↔ (n : ZMod p) = smartLog Q / smartLog P) ∧
    (∀ Q : E, ∀ n : ℕ, n < p → Q = n • P → n = (smartLog Q / smartLog P).val) :=
  ⟨smartLog_bijective hcard smartLog hord hlogP,
   fun Q n => smart_dlog_recovery_iff hcard smartLog hord hlogP Q n,
   fun _ _ hn hQ => smart_dlog_recovery_nat smartLog hlogP hn hQ⟩

end SmartIsomorphismAndRecovery

end ECDLP.R1065.SmartAttack

import Mathlib

/-!
# The Teichmuller-splitting defect on prime-order curves

This file formalizes the structural identities for the canonical
Teichmuller-splitting section and the cotangent defect `tau_p` used in the
`p`-adic lifting program.

Let `p` be the residue characteristic, `r` the prime order of the reduced
curve group `H = E(F_p)`, and `G = E(Z/p^2)` the lift group.  The reduction
map `pi : G ->+ H` has kernel `E_1` killed by `p`, while `H` is killed by
`r`.  For an integer `k` with `p * k = 1 + m * r`, the canonical section is

  `s(Q) = p • lift(k • Q)`.

We prove in arbitrary finite abelian groups:

* `pi (s Q) = Q` (the section reduces to `Q`);
* `r • s Q = 0` (the section lands in the `r`-torsion subgroup);
* `s` is an additive homomorphism, hence `s (-Q) = - s Q`;
* for any defect numerator `delta` which is even under `Q |-> -Q` and any
  coordinate `y` which is odd under `Q |-> -Q`, the defect
  `tau Q = delta Q * (2 * y Q)^{-1}` satisfies `tau (-Q) = - tau Q`;
* the sum of `tau Q` over all nonzero `Q` in `H` is `0 mod p`.

Finally, we certify the six prime-order curves from T-10873
(`(p, b, r) = (1009,14,1013), ... , (4001,27,4019)`) by kernel-checked
arithmetic certificates including the exact inverses `k = p^{-1} mod r`,
and apply the structural theorems to every certified curve.
-/

namespace ECDLP.Teichmuller

open scoped BigOperators

/-! ## Scalar multiplication arithmetic -/

/-- Associativity of natural-number scalar multiplication. -/
lemma nsmul_mul_assoc {G : Type*} [AddCommGroup G] (a b : ℕ) (x : G) :
    a • (b • x) = (a * b) • x := by
  induction a with
  | zero => simp
  | succ a ih =>
      calc
        (a + 1) • (b • x) = a • (b • x) + 1 • (b • x) := by
          rw [add_nsmul]
        _ = (a * b) • x + b • x := by rw [ih, one_nsmul]
        _ = (a * b + b) • x := by rw [add_nsmul]
        _ = ((a + 1) * b) • x := by rw [Nat.succ_mul]

/-- Commutativity of iterated natural-number scalar multiplication. -/
lemma nsmul_comm {G : Type*} [AddCommGroup G] (a b : ℕ) (x : G) :
    a • (b • x) = b • (a • x) := by
  rw [nsmul_mul_assoc, nsmul_mul_assoc, Nat.mul_comm]

/-- If `p * k = 1 + m * r` and `r` annihilates `H`, then `p • (k • Q) = Q`. -/
lemma pk_smul_eq {H : Type*} [AddCommGroup H] {p k r m : ℕ}
    (hm : p * k = 1 + m * r) (hH : ∀ Q : H, r • Q = 0) (Q : H) :
    p • (k • Q) = Q := by
  rw [nsmul_mul_assoc, hm, add_nsmul, one_nsmul]
  rw [← nsmul_mul_assoc]
  rw [hH Q, nsmul_zero, add_zero]

/-! ## The canonical Teichmuller section -/

/-- The candidate section `s(Q) = p • lift(k • Q)` from `H` to the lift group `G`. -/
def teichSection {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p k : ℕ) (lift : H → G) (Q : H) : G :=
  p • lift (k • Q)

/-- The section value `s(Q)` reduces to `Q` modulo `p`. -/
theorem teichSection_reduces
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {p k r m : ℕ} (hm : p * k = 1 + m * r)
    (π : G →+ H) (hH : ∀ Q : H, r • Q = 0)
    (lift : H → G) (hlift : ∀ Q, π (lift Q) = Q)
    (Q : H) :
    π (teichSection p k lift Q) = Q := by
  unfold teichSection
  rw [map_nsmul, hlift, pk_smul_eq hm hH Q]

/-- The section value `s(Q)` is `r`-torsion: `r • s(Q) = 0`. -/
theorem teichSection_r_torsion
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {p k r : ℕ}
    (π : G →+ H)
    (hker : ∀ x : G, π x = 0 → p • x = 0)
    (hH : ∀ Q : H, r • Q = 0)
    (lift : H → G) (hlift : ∀ Q, π (lift Q) = Q)
    (Q : H) :
    r • teichSection p k lift Q = 0 := by
  unfold teichSection
  have hmem : π (r • lift (k • Q)) = 0 := by
    rw [map_nsmul, hlift]
    calc
      r • (k • Q) = (r * k) • Q := by rw [nsmul_mul_assoc]
      _ = (k * r) • Q := by rw [Nat.mul_comm]
      _ = k • (r • Q) := (nsmul_mul_assoc k r Q).symm
      _ = 0 := by rw [hH Q, nsmul_zero]
  have hp := hker (r • lift (k • Q)) hmem
  calc
    r • (p • lift (k • Q)) = (r * p) • lift (k • Q) := by rw [nsmul_mul_assoc]
    _ = (p * r) • lift (k • Q) := by rw [Nat.mul_comm]
    _ = p • (r • lift (k • Q)) := (nsmul_mul_assoc p r (lift (k • Q))).symm
    _ = 0 := hp

/-- The section sends `0` to `0` when the chosen lift of `0` is `0`. -/
theorem teichSection_zero
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p k : ℕ) (lift : H → G) (hlift0 : lift 0 = 0) :
    teichSection p k lift 0 = 0 := by
  unfold teichSection
  rw [nsmul_zero, hlift0, nsmul_zero]

/-- The section is additive.  The ambiguity between different lifts lies in
the kernel of `π`, which is annihilated by `p`. -/
theorem teichSection_add
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p k : ℕ) (π : G →+ H)
    (hker : ∀ x : G, π x = 0 → p • x = 0)
    (lift : H → G) (hlift : ∀ Q, π (lift Q) = Q)
    (Q1 Q2 : H) :
    teichSection p k lift (Q1 + Q2) =
      teichSection p k lift Q1 + teichSection p k lift Q2 := by
  unfold teichSection
  let X := lift (k • (Q1 + Q2))
  let Y := lift (k • Q1)
  let Z := lift (k • Q2)
  have hkerD : π (X - (Y + Z)) = 0 := by
    simp [X, Y, Z, hlift]
  have hpD : p • (X - (Y + Z)) = 0 := hker _ hkerD
  have hsub : p • (X - (Y + Z)) = p • X - p • (Y + Z) := by
    rw [nsmul_sub]
  have hadd : p • (Y + Z) = p • Y + p • Z := by
    rw [nsmul_add]
  have hzero : p • X - (p • Y + p • Z) = 0 := by
    rw [← hadd, ← hsub]
    exact hpD
  have heq : p • X = p • Y + p • Z := sub_eq_zero.mp hzero
  simpa [X, Y, Z] using heq

/-- The canonical section as an additive homomorphism `H →+ G`. -/
def teichSectionHom
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p k : ℕ) (π : G →+ H)
    (hker : ∀ x : G, π x = 0 → p • x = 0)
    (lift : H → G) (hlift : ∀ Q, π (lift Q) = Q) (hlift0 : lift 0 = 0) :
    H →+ G where
  toFun := teichSection p k lift
  map_zero' := teichSection_zero p k lift hlift0
  map_add' := teichSection_add p k π hker lift hlift

/-- Oddness of the section: `s(-Q) = -s(Q)`. -/
theorem teichSection_neg
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p k : ℕ) (π : G →+ H)
    (hker : ∀ x : G, π x = 0 → p • x = 0)
    (lift : H → G) (hlift : ∀ Q, π (lift Q) = Q) (hlift0 : lift 0 = 0)
    (Q : H) :
    teichSection p k lift (-Q) = - teichSection p k lift Q := by
  exact (teichSectionHom p k π hker lift hlift hlift0).map_neg Q

/-! ## The cotangent defect `tau_p` -/

/-- The Teichmuller defect `tau Q = delta Q * (2 * y Q)^{-1}`. -/
def tau {H : Type*} (p : ℕ) (δ y : H → ZMod p) (Q : H) : ZMod p :=
  δ Q * (2 * y Q)⁻¹

/-- Antisymmetry of the defect: `tau(-Q) = -tau(Q)`. -/
theorem tau_neg {H : Type*} [AddCommGroup H] {p : ℕ} [Fact (Nat.Prime p)]
    (δ y : H → ZMod p)
    (hδ : ∀ Q, δ (-Q) = δ Q)
    (hy : ∀ Q, y (-Q) = - y Q)
    (Q : H) :
    tau p δ y (-Q) = - tau p δ y Q := by
  unfold tau
  rw [hδ Q, hy Q]
  have htwoy : (2 : ZMod p) * (-y Q) = -(2 * y Q) := by ring
  rw [htwoy, inv_neg]
  ring

/-- The zero-sum identity `sum_{Q != 0} tau(Q) = 0 mod p`.  Pairing `Q` with `-Q`
gives `S = -S`, hence `2 S = 0`, and `2 != 0` in `ZMod p` for odd `p`. -/
theorem tau_sum_zero
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {p : ℕ} [Fact (Nat.Prime p)]
    (δ y : H → ZMod p)
    (hδ : ∀ Q, δ (-Q) = δ Q)
    (hy : ∀ Q, y (-Q) = - y Q)
    (h2 : (2 : ZMod p) ≠ 0) :
    ∑ Q ∈ Finset.univ.erase (0 : H), tau p δ y Q = 0 := by
  classical
  let S : Finset H := Finset.univ.erase 0
  change ∑ Q ∈ S, tau p δ y Q = 0
  have hS_eq : ∑ Q ∈ S, tau p δ y (-Q) = ∑ Q ∈ S, tau p δ y Q := by
    have himage : S.image (fun Q : H => -Q) = S := by
      ext Q
      simp only [S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨R, hR, rfl⟩
        simpa using hR
      · intro hQ
        exact ⟨-Q, by simpa using hQ, neg_neg Q⟩
    calc
      ∑ Q ∈ S, tau p δ y (-Q)
          = ∑ R ∈ S.image (fun Q : H => -Q), tau p δ y R := by
              rw [Finset.sum_image]
              intro A _ B _ hAB
              exact neg_injective hAB
      _ = ∑ Q ∈ S, tau p δ y Q := by rw [himage]
  have hsum_neg : ∑ Q ∈ S, tau p δ y (-Q) = - ∑ Q ∈ S, tau p δ y Q := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun Q _ => tau_neg δ y hδ hy Q)
  have hS_neg : ∑ Q ∈ S, tau p δ y Q = - ∑ Q ∈ S, tau p δ y Q := by
    calc
      ∑ Q ∈ S, tau p δ y Q = ∑ Q ∈ S, tau p δ y (-Q) := hS_eq.symm
      _ = - ∑ Q ∈ S, tau p δ y Q := hsum_neg
  have hdouble : (2 : ZMod p) * (∑ Q ∈ S, tau p δ y Q) = 0 := by
    have hzero : (∑ Q ∈ S, tau p δ y Q) + (∑ Q ∈ S, tau p δ y Q) = 0 := by
      nth_rewrite 2 [hS_neg]
      exact add_neg_cancel _
    calc
      (2 : ZMod p) * (∑ Q ∈ S, tau p δ y Q)
          = (∑ Q ∈ S, tau p δ y Q) + (∑ Q ∈ S, tau p δ y Q) := by ring
      _ = 0 := hzero
  exact (mul_eq_zero.mp hdouble).resolve_left h2


/-! ## Coordinate realization of the defect -/

/-- Affine coordinates with the standard short-Weierstrass negation
`(x, y) |-> (x, -y)`. -/
structure AffinePoint (R : Type*) where
  x : R
  y : R

/-- Negation of an affine point. -/
def AffinePoint.neg {R : Type*} [Neg R] (P : AffinePoint R) : AffinePoint R :=
  ⟨P.x, -P.y⟩

@[simp] lemma AffinePoint.neg_x {R : Type*} [Neg R] (P : AffinePoint R) :
    P.neg.x = P.x := rfl

@[simp] lemma AffinePoint.neg_y {R : Type*} [Neg R] (P : AffinePoint R) :
    P.neg.y = -P.y := rfl

/-- The defect extracted from the `x`-coordinate of `s(Q)` minus the lift of
`x(Q)` in `ZMod (p^2)`, divided by `p` (encoded abstractly by `divp`). -/
def coordinateDefect {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p k : ℕ) (lift : H → G)
    (divp : ZMod (p ^ 2) → ZMod p)
    (xG : G → ZMod (p ^ 2)) (xQ : H → ZMod (p ^ 2)) (Q : H) : ZMod p :=
  divp (xG (teichSection p k lift Q) - xQ Q)

/-- Geometric derivation of the defect identities.  The only geometric inputs
are that the section is odd, the `x`-coordinate is even under negation on both
the lift group and the curve group, and the `y`-coordinate is odd. -/
theorem coordinate_defect_identities
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype H] [DecidableEq H]
    (p k : ℕ) (π : G →+ H)
    (hker : ∀ x : G, π x = 0 → p • x = 0)
    (lift : H → G) (hlift : ∀ Q, π (lift Q) = Q) (hlift0 : lift 0 = 0)
    [Fact (Nat.Prime p)] (h2 : (2 : ZMod p) ≠ 0)
    (xG : G → ZMod (p ^ 2))
    (xQ : H → ZMod (p ^ 2))
    (yH : H → ZMod p)
    (divp : ZMod (p ^ 2) → ZMod p)
    (hxG_neg : ∀ R : G, xG (-R) = xG R)
    (hxQ_neg : ∀ Q : H, xQ (-Q) = xQ Q)
    (hyH_neg : ∀ Q : H, yH (-Q) = - yH Q) :
    (∀ Q : H, coordinateDefect p k lift divp xG xQ (-Q) =
      coordinateDefect p k lift divp xG xQ Q) ∧
    (∀ Q : H, tau p (coordinateDefect p k lift divp xG xQ) yH (-Q) =
      - tau p (coordinateDefect p k lift divp xG xQ) yH Q) ∧
    (∑ Q ∈ Finset.univ.erase (0 : H),
      tau p (coordinateDefect p k lift divp xG xQ) yH Q = 0) := by
  have hsec_neg : ∀ Q : H,
      teichSection p k lift (-Q) = - teichSection p k lift Q :=
    teichSection_neg p k π hker lift hlift hlift0
  have hδ_even : ∀ Q : H,
      coordinateDefect p k lift divp xG xQ (-Q) =
        coordinateDefect p k lift divp xG xQ Q := by
    intro Q
    simp only [coordinateDefect, hsec_neg Q,
      hxG_neg (teichSection p k lift Q), hxQ_neg Q]
  refine ⟨hδ_even, ?_, ?_⟩
  · intro Q
    exact tau_neg _ yH hδ_even hyH_neg Q
  · exact tau_sum_zero _ yH hδ_even hyH_neg h2

/-! ## Certified prime-order curves -/

/-- Parameters `(p, b, r, k, m)` of a certified curve with `p * k = 1 + m * r`. -/
structure CurveParam where
  p : ℕ
  b : ℕ
  r : ℕ
  k : ℕ
  m : ℕ
  deriving DecidableEq, Repr

/-- Arithmetic certificate for a curve parameter tuple. -/
def CurveParam.Certified (c : CurveParam) : Prop :=
  Nat.Prime c.p ∧ Nat.Prime c.r ∧ c.p ≠ 2 ∧ c.p ≠ c.r ∧
    c.p * c.k = 1 + c.m * c.r

/-- The six prime-order curves from T-10873/T-10896. -/
def sixCurves : List CurveParam :=
  [ ⟨1009, 14, 1013, 253, 252⟩,
    ⟨1511, 22, 1571, 288, 277⟩,
    ⟨2003, 20, 2083, 703, 676⟩,
    ⟨2503, 97, 2477, 1048, 1059⟩,
    ⟨3001, 31, 3067, 2277, 2228⟩,
    ⟨4001, 27, 4019, 2456, 2445⟩ ]

theorem sixCurves_length : sixCurves.length = 6 := rfl

/-- Kernel-checked arithmetic certification of all six curves. -/
theorem sixCurves_certified :
    ∀ c ∈ sixCurves, c.Certified := by
  intro c hc
  simp only [sixCurves, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- For odd prime `p`, `2` is nonzero in `ZMod p`. -/
lemma zmod_two_ne_zero {p : ℕ} (hp : Nat.Prime p) (hpne : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ p := hp.two_le
  have hp2 : p = 2 := by omega
  exact hpne hp2

/-- Abstract data for a curve group pair `(G, H)` with reduction `π`, lift,
and the defect components `δ` and `y`. -/
structure DefectData (p r k m : ℕ) (G H : Type*)
    [AddCommGroup G] [AddCommGroup H] where
  hm : p * k = 1 + m * r
  π : G →+ H
  hπ : Function.Surjective π
  hker : ∀ x : G, π x = 0 → p • x = 0
  hH : ∀ Q : H, r • Q = 0
  lift : H → G
  hlift : ∀ Q, π (lift Q) = Q
  hlift0 : lift 0 = 0
  δ : H → ZMod p
  y : H → ZMod p
  hδ_neg : ∀ Q, δ (-Q) = δ Q
  hy_neg : ∀ Q, y (-Q) = - y Q

/-- The four structural identities for a certified curve. -/
theorem certified_curve_identities
    (c : CurveParam) (hc : c.Certified)
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype H] [DecidableEq H]
    (D : DefectData c.p c.r c.k c.m G H) :
    (∀ Q : H, c.r • teichSection c.p c.k D.lift Q = 0) ∧
    (∀ Q : H, D.π (teichSection c.p c.k D.lift Q) = Q) ∧
    (∀ Q : H, teichSection c.p c.k D.lift (-Q) =
      - teichSection c.p c.k D.lift Q) ∧
    (∀ Q : H, tau c.p D.δ D.y (-Q) = - tau c.p D.δ D.y Q) ∧
    (∑ Q ∈ Finset.univ.erase (0 : H), tau c.p D.δ D.y Q = 0) := by
  have h2 : (2 : ZMod c.p) ≠ 0 := zmod_two_ne_zero hc.1 hc.2.2.1
  have : Fact (Nat.Prime c.p) := ⟨hc.1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q
    exact teichSection_r_torsion D.π D.hker D.hH D.lift D.hlift Q
  · intro Q
    exact teichSection_reduces D.hm D.π D.hH D.lift D.hlift Q
  · intro Q
    exact teichSection_neg c.p c.k D.π D.hker D.lift D.hlift D.hlift0 Q
  · intro Q
    exact tau_neg D.δ D.y D.hδ_neg D.hy_neg Q
  · exact tau_sum_zero D.δ D.y D.hδ_neg D.hy_neg h2

/-- All six certified curves instantiate the structural identities. -/
theorem six_curves_identities
    (c : CurveParam) (hc : c ∈ sixCurves)
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype H] [DecidableEq H]
    (D : DefectData c.p c.r c.k c.m G H) :
    (∀ Q : H, c.r • teichSection c.p c.k D.lift Q = 0) ∧
    (∀ Q : H, D.π (teichSection c.p c.k D.lift Q) = Q) ∧
    (∀ Q : H, teichSection c.p c.k D.lift (-Q) =
      - teichSection c.p c.k D.lift Q) ∧
    (∀ Q : H, tau c.p D.δ D.y (-Q) = - tau c.p D.δ D.y Q) ∧
    (∑ Q ∈ Finset.univ.erase (0 : H), tau c.p D.δ D.y Q = 0) := by
  exact certified_curve_identities c (sixCurves_certified c hc) D

end ECDLP.Teichmuller

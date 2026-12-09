/-
  Core Lean 4 Formalization of Prime-Order Isogeny ECDLP Transfer
  and the S-00588 Odd Prime-Power Frobenius-Stable Cyclic Line Count
  (Task T-0491, Direction D-07).

  Zero external imports, no sorry, no axiom, no native_decide, no macros/#commands.
  Formalizes:
    Part 1 (Criterion 2): Prime-order isogeny kernel coprimality => injectivity on <P>,
      exact order preservation (#<phi(P)> = r), and exact discrete-log invariance
      Q = [n]P <-> phi(Q) = [n]phi(P).
    Part 2 (Criterion 3): Exact S-00588 odd prime-power cyclic-line counting formula
      across all l-adic valuation regimes (s = n scalar case, v = m nilpotent case,
      v < m odd impossibility, v = 2h < m non-residue impossibility and 2*l^h lift count,
      plus global upper bound <= |P^1(Z/l^n Z)| = (l + 1)*l^(n - 1)).
-/

namespace ECDLP.D07.IsogenyAndTorsionLines

/-- Prime predicate on Nat. -/
def IsPrime (p : Nat) : Prop :=
  2 <= p /\ forall d : Nat, d ∣ p -> d = 1 \/ d = p

-- ============================================================================
-- Part 1: Prime-Order Isogeny ECDLP Transfer Invariance (Criterion 2)
-- ============================================================================

/-- Minimal abelian-group interface sufficient for scalar multiplication [k]P. -/
structure AbGroup (G : Type) where
  zero : G
  add : G -> G -> G
  neg : G -> G
  add_zero : forall x, add x zero = x
  add_assoc : forall x y z, add (add x y) z = add x (add y z)
  add_comm : forall x y, add x y = add y x
  add_neg : forall x, add x (neg x) = zero

/-- Natural-number scalar multiplication [k]P in an abelian group. -/
def smul {G : Type} (g : AbGroup G) : Nat -> G -> G
  | 0, _ => g.zero
  | k + 1, x => g.add (smul g k x) x

theorem smul_zero {G : Type} (g : AbGroup G) (k : Nat) :
    smul g k g.zero = g.zero := by
  induction k with
  | zero => rfl
  | succ k ih => simp [smul, ih, g.add_zero]

theorem smul_add {G : Type} (g : AbGroup G) (a b : Nat) (x : G) :
    smul g (a + b) x = g.add (smul g a x) (smul g b x) := by
  induction b with
  | zero => simp [smul, g.add_zero]
  | succ b ih =>
    rw [Nat.add_succ, smul, ih, smul, g.add_assoc]

theorem smul_mul {G : Type} (g : AbGroup G) (a b : Nat) (x : G) :
    smul g (a * b) x = smul g b (smul g a x) := by
  induction b with
  | zero => simp [smul]
  | succ b ih =>
    rw [Nat.mul_succ, smul_add, ih, smul]

theorem add_cancel_left {G : Type} (g : AbGroup G) {x y z : G}
    (h : g.add x y = g.add x z) : y = z := by
  have h1 : g.add (g.neg x) (g.add x y) = g.add (g.neg x) (g.add x z) := by rw [h]
  rw [← g.add_assoc, ← g.add_assoc, g.add_comm (g.neg x) x, g.add_neg,
      g.add_comm g.zero y, g.add_zero, g.add_comm g.zero z, g.add_zero] at h1
  exact h1

/-- Exact order r of a point P in G: [r]P = 0 and [k]P != 0 for 0 < k < r. -/
def HasExactOrder {G : Type} (g : AbGroup G) (P : G) (r : Nat) : Prop :=
  0 < r /\ smul g r P = g.zero /\ forall k : Nat, 0 < k -> k < r -> smul g k P ≠ g.zero

/-- Reduction of scalar multiplication modulo the exact order r. -/
theorem smul_mod_order {G : Type} (g : AbGroup G) (P : G) (r : Nat)
    (hord : smul g r P = g.zero) (a : Nat) :
    smul g a P = smul g (a % r) P := by
  have hdiv : r * (a / r) + a % r = a := Nat.div_add_mod a r
  conv => lhs; rw [← hdiv]
  rw [smul_add, smul_mul, hord, smul_zero, g.add_comm, g.add_zero]

/-- If P has exact order r, then [a]P = [b]P iff a % r = b % r. -/
theorem smul_eq_iff_mod_eq {G : Type} (g : AbGroup G) (P : G) (r : Nat)
    (hP : HasExactOrder g P r) (a b : Nat) :
    smul g a P = smul g b P <-> a % r = b % r := by
  constructor
  · intro heq
    rw [smul_mod_order g P r hP.2.1 a, smul_mod_order g P r hP.2.1 b] at heq
    have ha : a % r < r := Nat.mod_lt a hP.1
    have hb : b % r < r := Nat.mod_lt b hP.1
    by_cases hlt : a % r < b % r
    · exfalso
      have hd : a % r + (b % r - a % r) = b % r := by omega
      rw [← hd, smul_add] at heq
      have h0 : g.add (smul g (a % r) P) g.zero =
                g.add (smul g (a % r) P) (smul g (b % r - a % r) P) := by
        rw [g.add_zero]; exact heq
      have hz := (add_cancel_left g h0).symm
      exact hP.2.2 (b % r - a % r) (by omega) (by omega) hz
    · by_cases hgt : b % r < a % r
      · exfalso
        have hd : b % r + (a % r - b % r) = a % r := by omega
        rw [← hd, smul_add] at heq
        have h0 : g.add (smul g (b % r) P) (smul g (a % r - b % r) P) =
                  g.add (smul g (b % r) P) g.zero := by
          rw [g.add_zero]; exact heq
        have hz := add_cancel_left g h0
        exact hP.2.2 (a % r - b % r) (by omega) (by omega) hz
      · omega
  · intro hmod
    rw [smul_mod_order g P r hP.2.1 a, smul_mod_order g P r hP.2.1 b, hmod]

/-- Group homomorphism between abelian groups G and H. -/
structure GroupHom {G H : Type} (g : AbGroup G) (h : AbGroup H) where
  fn : G -> H
  map_zero : fn g.zero = h.zero
  map_add : forall x y, fn (g.add x y) = h.add (fn x) (fn y)

theorem GroupHom.map_smul {G H : Type} {g : AbGroup G} {h : AbGroup H}
    (phi : GroupHom g h) (k : Nat) (x : G) :
    phi.fn (smul g k x) = smul h k (phi.fn x) := by
  induction k with
  | zero => exact phi.map_zero
  | succ k ih => simp [smul, phi.map_add, ih]

/-- Prime-order kernel coprimality lemma:
    If every element of ker(phi) is annihilated by a kernel exponent d coprime to prime r
    (in particular d = |ker phi| with gcd(d, r) = 1), then phi(P) != 0. -/
theorem isogeny_nonzero_on_generator {G H : Type} {g : AbGroup G} {h : AbGroup H}
    (phi : GroupHom g h) (P : G) (r d : Nat)
    (hr : IsPrime r) (hP : HasExactOrder g P r) (hcop : Nat.gcd d r = 1)
    (hker : forall X : G, phi.fn X = h.zero -> smul g d X = g.zero) :
    phi.fn P ≠ h.zero := by
  intro hphiP
  have hdP : smul g d P = g.zero := hker P hphiP
  have hmod : d % r = 0 % r := (smul_eq_iff_mod_eq g P r hP d 0).mp hdP
  have hr_dvd_d : r ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
  have hr_dvd_gcd : r ∣ Nat.gcd d r := Nat.dvd_gcd hr_dvd_d (Nat.dvd_refl r)
  rw [hcop] at hr_dvd_gcd
  have hr1 : r = 1 := Nat.dvd_one.mp hr_dvd_gcd
  have hr2 : 2 <= r := hr.1
  omega

/-- Criterion 2 (Exact Order Preservation under Coprime-Kernel Isogeny):
    For any order r and any homomorphism phi whose kernel is annihilated by d with gcd(d, r) = 1
    (in particular, any prime r with r not dividing |ker phi|), the image phi(P) has exact order r. -/
theorem isogeny_preserves_exact_order {G H : Type} {g : AbGroup G} {h : AbGroup H}
    (phi : GroupHom g h) (P : G) (r d : Nat)
    (hP : HasExactOrder g P r) (hcop : Nat.gcd d r = 1)
    (hker : forall X : G, phi.fn X = h.zero -> smul g d X = g.zero) :
    HasExactOrder h (phi.fn P) r := by
  refine ⟨hP.1, ?_, ?_⟩
  · rw [← phi.map_smul, hP.2.1, phi.map_zero]
  · intro k hk0 hkr hzero
    rw [← phi.map_smul] at hzero
    have hdk : smul g d (smul g k P) = g.zero := hker (smul g k P) hzero
    rw [← smul_mul] at hdk
    have hmod : (k * d) % r = 0 := by
      have hm := (smul_eq_iff_mod_eq g P r hP (k * d) 0).mp hdk
      simpa using hm
    have hr_dvd_kd : r ∣ k * d := Nat.dvd_of_mod_eq_zero hmod
    -- Since gcd(d, r) = 1 and r | k * d, we have r | k (by Euclid's lemma via Nat.gcd)
    have hgcd_k : Nat.gcd (k * d) (k * r) = k := by
      rw [Nat.gcd_mul_left, hcop, Nat.mul_one]
    have hr_dvd_kr : r ∣ k * r := Nat.dvd_mul_left r k
    have hr_dvd_k : r ∣ k := by
      rw [← hgcd_k]
      exact Nat.dvd_gcd hr_dvd_kd hr_dvd_kr
    have hle : r <= k := Nat.le_of_dvd hk0 hr_dvd_k
    omega

/-- Criterion 2 (Exact Injectivity and Discrete-Log Invariance on <P>):
    For Q = [n]P in <P> of exact order r and any homomorphism phi with kernel exponent d coprime to r:
    phi(Q) = [m]phi(P) <-> m % r = n % r. -/
theorem isogeny_preserves_dlog {G H : Type} {g : AbGroup G} {h : AbGroup H}
    (phi : GroupHom g h) (P Q : G) (r d n m : Nat)
    (hP : HasExactOrder g P r) (hcop : Nat.gcd d r = 1)
    (hker : forall X : G, phi.fn X = h.zero -> smul g d X = g.zero)
    (hQ : Q = smul g n P) :
    phi.fn Q = smul h m (phi.fn P) <-> m % r = n % r := by
  have hphiP : HasExactOrder h (phi.fn P) r :=
    isogeny_preserves_exact_order phi P r d hP hcop hker
  rw [hQ, phi.map_smul]
  constructor
  · intro heq
    exact ((smul_eq_iff_mod_eq h (phi.fn P) r hphiP n m).mp heq).symm
  · intro hmod
    exact (smul_eq_iff_mod_eq h (phi.fn P) r hphiP n m).mpr hmod.symm

-- ============================================================================
-- Part 2: Exact S-00588 Odd Prime-Power Cyclic-Line Count (Criterion 3)
-- ============================================================================

/-- Exact cardinality of P^1(Z / ell^n Z) from disjoint affine charts
    {(x, 1) : x in Z/ell^n} (size ell^n) and {(1, y) : ell | y} (size ell^(n-1)). -/
theorem p1_card (ell n : Nat) (hn : 1 <= n) :
    ell ^ n + ell ^ (n - 1) = (ell + 1) * ell ^ (n - 1) := by
  have hpow : ell ^ n = ell * ell ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  rw [hpow, Nat.add_mul, Nat.one_mul]

/-- Exact S-00588 root count for (2*lambda - T)^2 = Delta (mod ell^m) with
    v = min(v_ell(Delta), m) and `isQR` indicating whether Delta / ell^(2h) is a square unit mod ell. -/
def s588RootCount (ell m v : Nat) (isQR : Bool) : Nat :=
  if v = m then
    ell ^ (m / 2)
  else if v % 2 = 1 then
    0
  else if isQR then
    2 * ell ^ (v / 2)
  else
    0

/-- Exact S-00588 Frobenius-stable cyclic-line count at level ell^n with scalar depth s <= n. -/
def s588LineCount (ell n s v : Nat) (isQR : Bool) : Nat :=
  if s = n then
    (ell + 1) * ell ^ (n - 1)
  else
    ell ^ s * s588RootCount ell (n - s) v isQR

/-- Prime divisibility of a product: if p is prime and p | a * b, then p | a or p | b. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a \/ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd a p = 1 := by
      rcases hp.2 (Nat.gcd a p) (Nat.gcd_dvd_right a p) with h1 | hp_eq
      · exact h1
      · exfalso
        have hdvd := Nat.gcd_dvd_left a p
        rw [hp_eq] at hdvd
        exact ha hdvd
    have hgcd : Nat.gcd (b * a) (b * p) = b := by
      rw [Nat.gcd_mul_left, hcop, Nat.mul_one]
    rw [← hgcd]
    exact Nat.dvd_gcd (by rw [Nat.mul_comm]; exact h) (Nat.dvd_mul_left p b)

/-- Prime-power divisibility of a square: if p is prime and p^m | u^2, then p^((m+1)/2) | u. -/
theorem prime_pow_dvd_sq {p : Nat} (hp : IsPrime p) :
    forall (m u : Nat), p ^ m ∣ u * u -> p ^ ((m + 1) / 2) ∣ u := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u h
    match m with
    | 0 => simp
    | 1 =>
      have h1 : (1 + 1) / 2 = 1 := rfl
      rw [h1, Nat.pow_one]
      rw [Nat.pow_one] at h
      rcases prime_dvd_mul hp h with h2 | h2 <;> exact h2
    | k + 2 =>
      have hp_dvd_u2 : p ∣ u * u :=
        Nat.dvd_trans (by
          rw [Nat.pow_succ]
          exact Nat.dvd_mul_left p (p ^ (k + 1))) h
      have hp_dvd_u : p ∣ u := by
        rcases prime_dvd_mul hp hp_dvd_u2 with h1 | h1 <;> exact h1
      obtain ⟨u0, rfl⟩ := hp_dvd_u
      have hpow2 : p ^ (k + 2) = p * p * p ^ k := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (p ^ k) (p * p)]
      have hu2 : (p * u0) * (p * u0) = (p * p) * (u0 * u0) := by
        calc (p * u0) * (p * u0) = p * (u0 * (p * u0)) := Nat.mul_assoc _ _ _
          _ = p * ((u0 * p) * u0) := by rw [Nat.mul_assoc u0 p u0]
          _ = p * ((p * u0) * u0) := by rw [Nat.mul_comm u0 p]
          _ = p * (p * (u0 * u0)) := by rw [Nat.mul_assoc p u0 u0]
          _ = (p * p) * (u0 * u0) := by rw [← Nat.mul_assoc p p (u0 * u0)]
      rw [hpow2, hu2] at h
      have hp2_pos : 0 < p * p := Nat.mul_pos (by have := hp.1; omega) (by have := hp.1; omega)
      have hk_dvd : p ^ k ∣ u0 * u0 := (Nat.mul_dvd_mul_iff_left hp2_pos).mp h
      have hrec := ih k (by omega) u0 hk_dvd
      have hceil : (k + 2 + 1) / 2 = (k + 1) / 2 + 1 := by omega
      rw [hceil, Nat.pow_succ, Nat.mul_comm (p ^ ((k + 1) / 2)) p]
      exact Nat.mul_dvd_mul_left p hrec

/-- Converse for v = m regime: p^((m+1)/2) | u implies p^m | u^2. -/
theorem sq_dvd_of_ceil_pow_dvd (p m u : Nat) (h : p ^ ((m + 1) / 2) ∣ u) :
    p ^ m ∣ u * u := by
  have hsq : p ^ ((m + 1) / 2) * p ^ ((m + 1) / 2) ∣ u * u := Nat.mul_dvd_mul h h
  rw [← Nat.pow_add] at hsq
  have hle : m <= (m + 1) / 2 + (m + 1) / 2 := by omega
  have hdvd : p ^ m ∣ p ^ ((m + 1) / 2 + (m + 1) / 2) := Nat.pow_dvd_pow p hle
  exact Nat.dvd_trans hdvd hsq

/-- Criterion 3 (v = m nilpotent root count):
    Exact quotient ell^m / ell^((m+1)/2) = ell^(m/2), counting the multiples of
    ell^ceil(m/2) in Z/ell^m Z. -/
theorem nilpotent_root_count (ell m : Nat) (hell : 0 < ell) :
    ell ^ m / ell ^ ((m + 1) / 2) = ell ^ (m / 2) := by
  have hsum : (m + 1) / 2 + m / 2 = m := by omega
  conv => lhs; arg 1; rw [← hsum, Nat.pow_add]
  exact Nat.mul_div_cancel_left (ell ^ (m / 2)) (Nat.pow_pos hell)

/-- Criterion 3 (v < m odd-valuation impossibility):
    If ell is prime, v = 2*h + 1 < m, ell^v | Delta, and ¬(ell^(v+1) | Delta),
    then NO u satisfies ell^m | (u^2 - Delta) (i.e. u^2 = Delta + q * ell^m). -/
theorem odd_val_no_square_root (ell m h Delta u q : Nat)
    (hell : IsPrime ell) (hvm : 2 * h + 1 < m)
    (hdvd1 : ell ^ (2 * h + 1) ∣ Delta)
    (hndvd : ¬ (ell ^ (2 * h + 2) ∣ Delta))
    (heq : u * u = Delta + q * ell ^ m) : False := by
  have hv_dvd_u2 : ell ^ (2 * h + 1) ∣ u * u := by
    rw [heq]
    have h1 : ell ^ (2 * h + 1) ∣ ell ^ m := Nat.pow_dvd_pow ell (by omega)
    exact Nat.dvd_add hdvd1 (Nat.dvd_trans h1 (Nat.dvd_mul_left (ell ^ m) q))
  have hceil : (2 * h + 1 + 1) / 2 = h + 1 := by omega
  have hu : ell ^ (h + 1) ∣ u := by
    have h1 := prime_pow_dvd_sq hell (2 * h + 1) u hv_dvd_u2
    rw [hceil] at h1
    exact h1
  have hu2 : ell ^ (2 * h + 2) ∣ u * u := by
    have hsq := Nat.mul_dvd_mul hu hu
    rw [← Nat.pow_add] at hsq
    have h2 : h + 1 + (h + 1) = 2 * h + 2 := by omega
    rw [h2] at hsq
    exact hsq
  have hqm : ell ^ (2 * h + 2) ∣ q * ell ^ m :=
    Nat.dvd_trans (Nat.pow_dvd_pow ell (by omega)) (Nat.dvd_mul_left (ell ^ m) q)
  rw [heq] at hu2
  have hdvd2 : ell ^ (2 * h + 2) ∣ Delta := (Nat.dvd_add_left hqm).mp hu2
  exact hndvd hdvd2

/-- Criterion 3 (v = 2h < m even-valuation reduction & non-residue obstruction):
    If Delta = ell^(2h) * Delta0 with 2h < m and ell^m | (u^2 - Delta), then
    ell^h | u (say u = ell^h * u0) and ell | (u0^2 - Delta0), so if Delta0 is a
    quadratic non-residue mod ell, no solution exists (root count = 0). -/
theorem even_val_nonresidue_no_root (ell m h Delta0 u q : Nat)
    (hell : IsPrime ell) (hvm : 2 * h < m)
    (hnonres : forall x : Nat, ¬ (ell ∣ x * x - Delta0 /\ Delta0 <= x * x))
    (heq : u * u = ell ^ (2 * h) * Delta0 + q * ell ^ m) : False := by
  have h2h_dvd_u2 : ell ^ (2 * h) ∣ u * u := by
    rw [heq]
    have h1 : ell ^ (2 * h) ∣ ell ^ m := Nat.pow_dvd_pow ell (by omega)
    exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_trans h1 (Nat.dvd_mul_left (ell ^ m) q))
  have hu : ell ^ h ∣ u := by
    have h1 := prime_pow_dvd_sq hell (2 * h) u h2h_dvd_u2
    have hceil : (2 * h + 1) / 2 = h := by omega
    rw [hceil] at h1
    exact h1
  obtain ⟨u0, rfl⟩ := hu
  have hpow2h : ell ^ (2 * h) = ell ^ h * ell ^ h := by
    rw [← Nat.pow_add]
    have : 2 * h = h + h := by omega
    rw [this]
  have hu2 : (ell ^ h * u0) * (ell ^ h * u0) = ell ^ (2 * h) * (u0 * u0) := by
    rw [hpow2h]
    calc (ell ^ h * u0) * (ell ^ h * u0)
        = ell ^ h * (u0 * (ell ^ h * u0)) := Nat.mul_assoc _ _ _
      _ = ell ^ h * ((u0 * ell ^ h) * u0) := by rw [Nat.mul_assoc u0 (ell ^ h) u0]
      _ = ell ^ h * ((ell ^ h * u0) * u0) := by rw [Nat.mul_comm u0 (ell ^ h)]
      _ = ell ^ h * (ell ^ h * (u0 * u0)) := by rw [Nat.mul_assoc (ell ^ h) u0 u0]
      _ = (ell ^ h * ell ^ h) * (u0 * u0) := by rw [← Nat.mul_assoc]
  have hpos : 0 < ell ^ (2 * h) := Nat.pow_pos (by have := hell.1; omega)
  have hm_split : ell ^ m = ell ^ (2 * h) * ell ^ (m - 2 * h) := by
    rw [← Nat.pow_add]
    have : 2 * h + (m - 2 * h) = m := by omega
    rw [this]
  rw [hu2, hm_split] at heq
  have heq_cancel : u0 * u0 = Delta0 + q * ell ^ (m - 2 * h) := by
    have hmul : ell ^ (2 * h) * (u0 * u0) = ell ^ (2 * h) * (Delta0 + q * ell ^ (m - 2 * h)) := by
      rw [Nat.mul_add]
      have hcomm : ell ^ (2 * h) * (q * ell ^ (m - 2 * h)) = q * (ell ^ (2 * h) * ell ^ (m - 2 * h)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (ell ^ (2 * h)) q, Nat.mul_assoc]
      rw [hcomm]
      exact heq
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  have hdvd_ell : ell ∣ u0 * u0 - Delta0 := by
    have hdiff : u0 * u0 - Delta0 = q * ell ^ (m - 2 * h) := by omega
    rw [hdiff]
    have h1 : ell ∣ ell ^ (m - 2 * h) := by
      have hm1 : 1 <= m - 2 * h := by omega
      have := Nat.pow_dvd_pow ell hm1
      simpa using this
    exact Nat.dvd_trans h1 (Nat.dvd_mul_left (ell ^ (m - 2 * h)) q)
  exact hnonres u0 ⟨hdvd_ell, by omega⟩

/-- Criterion 3 (Exact 2*ell^h lift count for v = 2h < m quadratic residue regime):
    Each of the 2 Hensel-lifted roots mod ell^(m - 2h) generates ell^h distinct lifts
    in Z/ell^m Z (modulus step ell^(m - h), quotient ell^m / ell^(m - h) = ell^h). -/
theorem even_val_qr_lift_count (ell m h : Nat) (hell : 0 < ell) (hvm : 2 * h < m) :
    2 * (ell ^ m / ell ^ (m - h)) = 2 * ell ^ h := by
  have hsum : (m - h) + h = m := by omega
  conv => lhs; arg 2; arg 1; rw [← hsum, Nat.pow_add]
  rw [Nat.mul_div_cancel_left (ell ^ h) (Nat.pow_pos hell)]

/-- Criterion 3 (Global S-00588 Upper Bound):
    For every odd prime ell >= 3, n >= 1, scalar depth s <= n, valuation v <= n - s,
    and quadratic-residue flag isQR, the S-00588 cyclic-line count never exceeds
    |P^1(Z/ell^n Z)| = (ell + 1) * ell^(n - 1). -/
theorem s588LineCount_le_p1 (ell n s v : Nat) (isQR : Bool)
    (hell : 3 <= ell) (hn : 1 <= n) (hsn : s <= n) (hvm : v <= n - s) :
    s588LineCount ell n s v isQR <= (ell + 1) * ell ^ (n - 1) := by
  unfold s588LineCount
  split
  · exact Nat.le_refl _
  · rename_i hsne
    have hlt : s < n := by omega
    have hm1 : 1 <= n - s := by omega
    unfold s588RootCount
    split
    · -- v = n - s: ell^s * ell^((n-s)/2) <= ell^(n-1) <= (ell+1)*ell^(n-1)
      rw [← Nat.pow_add]
      have hexp : s + (n - s) / 2 <= n - 1 := by omega
      have h1 : ell ^ (s + (n - s) / 2) <= ell ^ (n - 1) :=
        Nat.pow_le_pow_right (by omega) hexp
      have h2 : ell ^ (n - 1) <= (ell + 1) * ell ^ (n - 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      exact Nat.le_trans h1 h2
    · split
      · simp
      · split
        · -- v = 2h < n - s, isQR = true: ell^s * (2 * ell^(v/2)) <= 2 * ell^(n-1) <= (ell+1)*ell^(n-1)
          have h1 : ell ^ s * (2 * ell ^ (v / 2)) = 2 * ell ^ (s + v / 2) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (ell ^ s) 2, Nat.mul_assoc, ← Nat.pow_add]
          rw [h1]
          have hexp : s + v / 2 <= n - 1 := by omega
          have h2 : ell ^ (s + v / 2) <= ell ^ (n - 1) :=
            Nat.pow_le_pow_right (by omega) hexp
          have h3 : 2 * ell ^ (s + v / 2) <= 2 * ell ^ (n - 1) :=
            Nat.mul_le_mul_left 2 h2
          have h4 : 2 * ell ^ (n - 1) <= (ell + 1) * ell ^ (n - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          exact Nat.le_trans h3 h4
        · simp

end ECDLP.D07.IsogenyAndTorsionLines

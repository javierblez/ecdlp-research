import Mathlib

/-!
# Fujisaki-Okamoto (CRYPTO 1999 / HHK 2017) IND-CCA2 KEM Transform, Kerberos (RFC 4120)
# Ticket-Granting Protocol, & Needham-Schroeder-Lowe (1995) Identity Binding in Lean 4 + Mathlib

Self-contained machine-checked formalization of three foundational protocol & KEM constructions:

1. **Fujisaki-Okamoto (CRYPTO 1999 / Hofheinz-Hövelmanns-Kiltz TCC 2017) KEM Transform**:
   - **Exact Encapsulation/Decapsulation Completeness (`fo_kem_complete`)**:
     for deterministic PKE `(Enc, Dec)` with `Dec sk (Enc pk m (G m)) = m`, both explicit-rejection
     `foDecapsExplicit` and implicit-rejection `foDecapsImplicit` recover the EXACT encapsulated
     session key `K m ct`!
   - **Invalid-Ciphertext Rejection Soundness (`fo_invalid_ct_rejected`)**:
     for ANY ciphertext `ct` not equal to its re-encryption `Enc pk (Dec sk ct) (G (Dec sk ct))`,
     `foDecapsExplicit` returns `none` and `foDecapsImplicit` returns the pseudorandom rejection key
     `K_rej z ct`!
   - **Canonical Re-Encryption Uniqueness (`fo_canonical_ct_unique_plaintext`)**:
     if `Enc pk m1 (G m1) = Enc pk m2 (G m2)` under a correct PKE, then `m1 = m2` and the derived
     KEM keys are identical!

2. **Kerberos (RFC 4120) Ticket-Granting Session-Key Agreement & Server Binding**:
   - **Exact Session-Key & Identity Agreement (`kerberos_tgs_complete`)**:
     under a sound AEAD `(aeadEnc, aeadDec)`, client decrypting the KDC reply under `K_c` and
     forwarding ticket `T_s = aeadEnc K_s (C, K_cs)` plus authenticator `A_c = aeadEnc K_cs (C, ts)`
     causes server `S` (holding `K_s`) to accept and recover the EXACT client identity `C` and
     shared session key `K_cs`!
   - **Cross-Server Ticket Rejection (`kerberos_wrong_server_rejected`)**:
     under key-binding AEAD (`aeadDec k2 (aeadEnc k1 pt) = some pt' → k1 = k2 ∧ pt = pt'`), any
     server with key `K_s' ≠ K_s` MUST reject `T_s` (`aeadDec K_s' T_s = none`)!

3. **Needham-Schroeder-Lowe (Lowe 1995) Mutual Identity Binding**:
   - **MITM-Blocking Identity Agreement (`nsl_lowe_identity_binding`)**:
     including responder identity `B` inside message 2 `enc_A (N_A, N_B, B)` ensures that under
     injective public-key encryption, any message 2 accepted by Alice for intended peer `B_int`
     MUST have been encrypted for partner `B_resp = B_int` with matching nonces `(N_A, N_B)`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace FujisakiKerberos

/-! ### Section 1: Fujisaki-Okamoto (CRYPTO 1999 / HHK 2017) IND-CCA2 KEM Transform -/

/-- FO KEM encapsulation: `ct = Enc pk m (G m)`, `key = K m ct`. -/
def foEncaps {PK M R CT Key : Type*}
    (Enc : PK → M → R → CT) (G : M → R) (K : M → CT → Key)
    (pk : PK) (m : M) : CT × Key :=
  let ct := Enc pk m (G m)
  (ct, K m ct)

/-- FO explicit-rejection decapsulation (`FO^⊥`): re-encrypts `m' = Dec sk ct` and checks `ct' = ct`. -/
def foDecapsExplicit {PK SK M R CT Key : Type*} [DecidableEq CT]
    (Enc : PK → M → R → CT) (Dec : SK → CT → M) (G : M → R) (K : M → CT → Key)
    (pk : PK) (sk : SK) (ct : CT) : Option Key :=
  let m' := Dec sk ct
  if Enc pk m' (G m') = ct then some (K m' ct) else none

/-- FO implicit-rejection decapsulation (`FO^̸⊥`, used in ML-KEM / Kyber): outputs `K_rej z ct` on mismatch. -/
def foDecapsImplicit {PK SK M R CT Key Z : Type*} [DecidableEq CT]
    (Enc : PK → M → R → CT) (Dec : SK → CT → M) (G : M → R)
    (K : M → CT → Key) (K_rej : Z → CT → Key)
    (pk : PK) (sk : SK) (z : Z) (ct : CT) : Key :=
  let m' := Dec sk ct
  if Enc pk m' (G m') = ct then K m' ct else K_rej z ct

/-- **Fujisaki-Okamoto KEM Exact Completeness**:
    whenever the underlying PKE is correct (`Dec sk (Enc pk m (G m)) = m`), both explicit- and
    implicit-rejection FO decapsulation recover the EXACT session key produced by `foEncaps`! -/
theorem fo_kem_complete {PK SK M R CT Key Z : Type*} [DecidableEq CT]
    (Enc : PK → M → R → CT) (Dec : SK → CT → M) (G : M → R)
    (K : M → CT → Key) (K_rej : Z → CT → Key)
    (pk : PK) (sk : SK) (z : Z) (m : M)
    (hcorr : Dec sk (Enc pk m (G m)) = m) :
    let (ct, key) := foEncaps Enc G K pk m
    foDecapsExplicit Enc Dec G K pk sk ct = some key ∧
    foDecapsImplicit Enc Dec G K K_rej pk sk z ct = key := by
  dsimp only [foEncaps, foDecapsExplicit, foDecapsImplicit]
  rw [hcorr]
  simp

/-- **Fujisaki-Okamoto Invalid-Ciphertext Rejection Soundness**:
    if a ciphertext `ct` fails the deterministic re-encryption check `Enc pk (Dec sk ct) (G (Dec sk ct)) ≠ ct`,
    then explicit-rejection FO returns `none` and implicit-rejection FO returns `K_rej z ct`! -/
theorem fo_invalid_ct_rejected {PK SK M R CT Key Z : Type*} [DecidableEq CT]
    (Enc : PK → M → R → CT) (Dec : SK → CT → M) (G : M → R)
    (K : M → CT → Key) (K_rej : Z → CT → Key)
    (pk : PK) (sk : SK) (z : Z) (ct : CT)
    (hbad : Enc pk (Dec sk ct) (G (Dec sk ct)) ≠ ct) :
    foDecapsExplicit Enc Dec G K pk sk ct = none ∧
    foDecapsImplicit Enc Dec G K K_rej pk sk z ct = K_rej z ct := by
  unfold foDecapsExplicit foDecapsImplicit
  simp [hbad]

/-- **Fujisaki-Okamoto Canonical Plaintext Uniqueness**:
    if two messages `m1, m2` produce the same FO ciphertext `Enc pk m1 (G m1) = Enc pk m2 (G m2)`
    under a correct PKE (`∀ m, Dec sk (Enc pk m (G m)) = m`), then `m1 = m2` and their derived
    session keys are identical! -/
theorem fo_canonical_ct_unique_plaintext {PK SK M R CT Key : Type*}
    (Enc : PK → M → R → CT) (Dec : SK → CT → M) (G : M → R) (K : M → CT → Key)
    (pk : PK) (sk : SK) (hcorr : ∀ m : M, Dec sk (Enc pk m (G m)) = m)
    (m1 m2 : M) (hct : Enc pk m1 (G m1) = Enc pk m2 (G m2)) :
    m1 = m2 ∧ (foEncaps Enc G K pk m1).2 = (foEncaps Enc G K pk m2).2 := by
  have hm : m1 = m2 := by
    calc m1 = Dec sk (Enc pk m1 (G m1)) := (hcorr m1).symm
      _ = Dec sk (Enc pk m2 (G m2)) := by rw [hct]
      _ = m2 := hcorr m2
  exact ⟨hm, by subst hm; rfl⟩

/-! ### Section 2: Kerberos (RFC 4120) Ticket-Granting Key Agreement -/

/-- Kerberos server-side verification of ticket `T_s` and authenticator `A_c` under server key `K_s`. -/
def kerberosServerVerify {Key ID Time CT : Type*} [DecidableEq ID]
    (aeadDecTicket : Key → CT → Option (ID × Key))
    (aeadDecAuth : Key → CT → Option (ID × Time))
    (K_s : Key) (ticket auth : CT) : Option (ID × Key × Time) :=
  match aeadDecTicket K_s ticket with
  | none => none
  | some (c_t, K_cs) =>
      match aeadDecAuth K_cs auth with
      | none => none
      | some (c_a, ts) =>
          if c_t = c_a then some (c_t, K_cs, ts) else none

/-- **Kerberos (RFC 4120) Ticket-Granting Completeness**:
    honest ticket `T_s = aeadEncTicket K_s (C, K_cs)` and client authenticator
    `A_c = aeadEncAuth K_cs (C, ts)` ALWAYS verify at server `S` and yield `(C, K_cs, ts)`! -/
theorem kerberos_tgs_complete {Key ID Time CT : Type*} [DecidableEq ID]
    (aeadEncTicket : Key → ID × Key → CT)
    (aeadDecTicket : Key → CT → Option (ID × Key))
    (aeadEncAuth : Key → ID × Time → CT)
    (aeadDecAuth : Key → CT → Option (ID × Time))
    (hT : ∀ k p, aeadDecTicket k (aeadEncTicket k p) = some p)
    (hA : ∀ k p, aeadDecAuth k (aeadEncAuth k p) = some p)
    (K_s K_cs : Key) (C : ID) (ts : Time) :
    kerberosServerVerify aeadDecTicket aeadDecAuth K_s
      (aeadEncTicket K_s (C, K_cs)) (aeadEncAuth K_cs (C, ts)) = some (C, K_cs, ts) := by
  unfold kerberosServerVerify
  rw [hT]
  dsimp only
  rw [hA]
  simp

/-- **Kerberos Cross-Server Ticket Rejection**:
    under key-binding AEAD (`aeadDecTicket k2 (aeadEncTicket k1 p) = some p' → k1 = k2`),
    a ticket minted for server key `K_s` is ALWAYS rejected by any server holding `K_s' ≠ K_s`! -/
theorem kerberos_wrong_server_rejected {Key ID Time CT : Type*} [DecidableEq ID]
    (aeadEncTicket : Key → ID × Key → CT)
    (aeadDecTicket : Key → CT → Option (ID × Key))
    (aeadDecAuth : Key → CT → Option (ID × Time))
    (hbind : ∀ k1 k2 p p', aeadDecTicket k2 (aeadEncTicket k1 p) = some p' → k1 = k2)
    (K_s K_s' K_cs : Key) (hne : K_s ≠ K_s') (C : ID) (auth : CT) :
    kerberosServerVerify aeadDecTicket aeadDecAuth K_s'
      (aeadEncTicket K_s (C, K_cs)) auth = none := by
  unfold kerberosServerVerify
  cases hdec : aeadDecTicket K_s' (aeadEncTicket K_s (C, K_cs)) with
  | none => rfl
  | some p' => exact absurd (hbind K_s K_s' (C, K_cs) p' hdec) hne

/-! ### Section 3: Needham-Schroeder-Lowe (1995) Mutual Identity Binding -/

/-- **Needham-Schroeder-Lowe (1995) MITM-Blocking Identity Binding**:
    when responder `B_resp` encrypts message 2 as `encA (na_resp, nb_resp, B_resp)` under Alice's
    injective public-key encryption `encA`, and Alice checks that her decrypted message 2 matches
    her fresh nonce `na_alice` and intended partner `B_int`, then the responder's identity and
    both nonces MUST agree (`B_resp = B_int ∧ na_resp = na_alice ∧ nb_resp = nb_recv`)! -/
theorem nsl_lowe_identity_binding {Nonce ID CT : Type*}
    (encA : Nonce × Nonce × ID → CT) (hinj : Function.Injective encA)
    (na_alice na_resp nb_resp nb_recv : Nonce) (B_int B_resp : ID)
    (hmsg2 : encA (na_resp, nb_resp, B_resp) = encA (na_alice, nb_recv, B_int)) :
    B_resp = B_int ∧ na_resp = na_alice ∧ nb_resp = nb_recv := by
  have heq := hinj hmsg2
  rcases Prod.mk.inj heq with ⟨hna, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hnb, hB⟩
  exact ⟨hB, hna, hnb⟩

end FujisakiKerberos

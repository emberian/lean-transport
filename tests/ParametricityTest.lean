import Transport.Parametricity

/-!
# End-to-End Tests for `Transport.Parametricity`

Exercises:
1. Non-isomorphic `PartialGalois` relation `BufRel : Rel (List AbstractAcct) ByteArray`
   (neither `RightTotal` nor `RightUnique`: invalid buffers decode to `none`, and trailing
   padding bytes make distinct `ByteArray`s decode to the same abstract account list).
2. Universal conservation theorem transported via `DomainRightTotal` (`transfer_forall_domain`),
   automatically injecting the concrete `ValidBuf buf →` guard.
3. Constructive existential liveness witness transported via `LeftTotal` + `RelImpliesValid`.
4. Polarity-sensitive contravariant implication and covariant `≠` (`LeftUnique` without `RightUnique`).
5. Negative test: covariant `=` on non-`RightUnique` `BufRel` is cleanly rejected.
6. Missing leaf bridge emission: exact minimal `Rel.arr ... op_abs op_conc` bridge type.
7. Compositional container relators (`ListRel`, `ProdRel`, `OptionRel`) & higher-order `List.foldl`/`List.map`.
8. Strict axiom verification (no `sorryAx`, no univalence, no custom axioms).
-/

open Transport.Parametricity

namespace ParametricityTests

/-! ## 1. Abstract Account Model vs. Partial, Non-Canonical `ByteArray` Buffer -/

structure AbstractAcct where
  owner : UInt8
  balance : UInt8
  deriving DecidableEq, Repr

/-- Abstract total balance over a list of accounts. -/
def totalBalance (accs : List AbstractAcct) : Nat :=
  accs.foldl (fun acc a => acc + a.balance.toNat) 0

/-- Abstract self-transfer on the head account (conserves total balance trivially, or swaps
between the first two accounts when both exist and the first has sufficient funds). -/
def transferPair (accs : List AbstractAcct) (amt : Nat) : List AbstractAcct :=
  match accs with
  | a :: b :: rest =>
    if amt ≤ a.balance.toNat ∧ b.balance.toNat + amt < 256 then
      { a with balance := UInt8.ofNat (a.balance.toNat - amt) } ::
      { b with balance := UInt8.ofNat (b.balance.toNat + amt) } :: rest
    else
      a :: b :: rest
  | other => other

/-- Abstract predicate: at least one account exists. -/
def nonEmptyAccts (accs : List AbstractAcct) : Prop :=
  accs.length > 0

/-! ### Concrete `ByteArray` Wire Format (Partial & Non-Canonical!) -/

/-- Magic header byte `0xAC`. -/
def magicByte : UInt8 := 0xAC

/-- Encode an abstract account list as `[0xAC, count, owner₀, bal₀, owner₁, bal₁, ...]`. -/
def encodeAccts (accs : List AbstractAcct) : ByteArray :=
  let rec go (xs : List AbstractAcct) (buf : ByteArray) : ByteArray :=
    match xs with
    | [] => buf
    | a :: rest => go rest ((buf.push a.owner).push a.balance)
  let header := (ByteArray.empty.push magicByte).push (UInt8.ofNat accs.length)
  go accs header

/-- Decode `n` accounts starting at offset `off` in `buf`. Trailing bytes beyond `off + 2 * n`
are ignored — making the encoding genuinely **non-canonical** (NOT `RightUnique`!). -/
def decodeLoop (buf : ByteArray) (off : Nat) : Nat → Option (List AbstractAcct)
  | 0 => some []
  | n + 1 =>
    if off + 1 < buf.size then
      let owner := buf.get! off
      let bal := buf.get! (off + 1)
      match decodeLoop buf (off + 2) n with
      | some rest => some ({ owner, balance := bal } :: rest)
      | none => none
    else
      none

/-- Partial decoder: fails (`none`) if header is missing, magic byte mismatches, or buffer is
truncated. Succeeds (`some`) even when arbitrary trailing padding bytes follow the payload! -/
def decodeAccts (buf : ByteArray) : Option (List AbstractAcct) :=
  if buf.size ≥ 2 ∧ buf.get! 0 = magicByte then
    let count := (buf.get! 1).toNat
    if 2 + 2 * count ≤ buf.size then
      decodeLoop buf 2 count
    else
      none
  else
    none

/-- Concrete validity predicate on raw `ByteArray` buffers. -/
def ValidBuf (buf : ByteArray) : Prop :=
  buf.size ≥ 2 ∧ buf.get! 0 = magicByte ∧ 2 + 2 * (buf.get! 1).toNat ≤ buf.size

/-- Representation relation `BufRel : Rel (List AbstractAcct) ByteArray` (restricted to
lists of length `< 256` so count fits in one byte; here we bundle `List AbstractAcct` with
a bounded-length wrapper or define `BoundedAccts` so `LeftTotal` holds unconditionally!). -/
structure BoundedAccts where
  accts : List AbstractAcct
  hLen : accts.length < 256
  deriving DecidableEq

def bTotalBalance (x : BoundedAccts) : Nat := totalBalance x.accts
def bNonEmpty (x : BoundedAccts) : Prop := nonEmptyAccts x.accts

def bTransferPair (x : BoundedAccts) (amt : Nat) : BoundedAccts where
  accts := transferPair x.accts amt
  hLen := by
    cases hx : x.accts with
    | nil => simp [transferPair]
    | cons a rest =>
      cases rest with
      | nil => simp [transferPair]
      | cons b rest' =>
        simp only [transferPair]
        split
        · simpa [hx] using x.hLen
        · simpa [hx] using x.hLen

def encodeBounded (x : BoundedAccts) : ByteArray := encodeAccts x.accts

def decodeBounded (buf : ByteArray) : Option BoundedAccts :=
  if buf.size ≥ 2 ∧ buf.get! 0 = magicByte ∧ 2 + 2 * (buf.get! 1).toNat ≤ buf.size then
    match decodeLoop buf 2 (buf.get! 1).toNat with
    | some xs =>
      if hl : xs.length < 256 then some ⟨xs, hl⟩ else none
    | none => none
  else
    none

/-- The partial, non-canonical representation relation between `BoundedAccts` and `ByteArray`. -/
def BufRel : Rel BoundedAccts ByteArray :=
  fun x buf => decodeBounded buf = some x

/-! ### Proofs of `PartialGalois`, `DomainRightTotal`, and Non-Isomorphism -/

private theorem decodeLoop_length (buf : ByteArray) (off n : Nat) (xs : List AbstractAcct)
    (h : decodeLoop buf off n = some xs) : xs.length = n := by
  induction n generalizing off xs with
  | zero =>
    simp only [decodeLoop, Option.some.injEq] at h
    subst h; rfl
  | succ k ih =>
    simp only [decodeLoop] at h
    split at h
    · cases hd : decodeLoop buf (off + 2) k with
      | none => simp [hd] at h
      | some rest =>
        simp only [hd, Option.some.injEq] at h
        subst h
        simp [ih (off + 2) rest hd]
    · cases h

private theorem decodeLoop_isSome (buf : ByteArray) (off n : Nat)
    (h : off + 2 * n ≤ buf.size) : ∃ xs, decodeLoop buf off n = some xs := by
  induction n generalizing off with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    have hlt : off + 1 < buf.size := by omega
    have hnext : (off + 2) + 2 * k ≤ buf.size := by omega
    obtain ⟨rest, hrest⟩ := ih (off + 2) hnext
    refine ⟨{ owner := buf.get! off, balance := buf.get! (off + 1) } :: rest, ?_⟩
    simp [decodeLoop, hlt, hrest]

private theorem encodeAccts_go_size (xs : List AbstractAcct) (buf : ByteArray) :
    (encodeAccts.go xs buf).size = buf.size + 2 * xs.length := by
  induction xs generalizing buf with
  | nil => simp [encodeAccts.go]
  | cons a rest ih =>
    simp only [encodeAccts.go, List.length_cons]
    rw [ih]
    simp [ByteArray.size_push]
    omega

private theorem byteArray_getBang_push_lt (buf : ByteArray) (v : UInt8) (i : Nat)
    (hi : i < buf.size) : (buf.push v).get! i = buf.get! i := by
  have hi' : i < buf.data.size := hi
  change (buf.data.push v)[i]! = buf.data[i]!
  rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD]
  simp only [Array.getD, Array.size_push, hi', Nat.lt_succ_of_lt hi', ↓reduceDIte]
  exact Array.getElem_push_lt hi'

private theorem byteArray_getBang_push_eq (buf : ByteArray) (v : UInt8) :
    (buf.push v).get! buf.size = v := by
  change (buf.data.push v)[buf.data.size]! = v
  rw [Array.getElem!_eq_getD]
  simp only [Array.getD, Array.size_push, Nat.lt_succ_self, ↓reduceDIte]
  exact Array.getElem_push_eq

private theorem encodeAccts_go_getBang_lt (xs : List AbstractAcct) (buf : ByteArray) (i : Nat)
    (hi : i < buf.size) : (encodeAccts.go xs buf).get! i = buf.get! i := by
  induction xs generalizing buf with
  | nil => rfl
  | cons a rest ih =>
    simp only [encodeAccts.go]
    have hi1 : i < (buf.push a.owner).size := by simp [ByteArray.size_push]; omega
    have hi2 : i < ((buf.push a.owner).push a.balance).size := by simp [ByteArray.size_push]; omega
    rw [ih _ hi2, byteArray_getBang_push_lt _ _ _ hi1, byteArray_getBang_push_lt _ _ _ hi]

private theorem decodeLoop_encodeAccts_go (xs : List AbstractAcct) (buf : ByteArray) :
    decodeLoop (encodeAccts.go xs buf) buf.size xs.length = some xs := by
  induction xs generalizing buf with
  | nil => rfl
  | cons a rest ih =>
    simp only [encodeAccts.go, List.length_cons, decodeLoop]
    have hsz : (encodeAccts.go rest ((buf.push a.owner).push a.balance)).size =
        buf.size + 2 + 2 * rest.length := by
      rw [encodeAccts_go_size]; simp [ByteArray.size_push]
    have hlt : buf.size + 1 < (encodeAccts.go rest ((buf.push a.owner).push a.balance)).size := by
      omega
    simp only [hlt, ↓reduceIte]
    have hown : (encodeAccts.go rest ((buf.push a.owner).push a.balance)).get! buf.size = a.owner := by
      have hi1 : buf.size < (buf.push a.owner).size := by simp [ByteArray.size_push]
      have hi2 : buf.size < ((buf.push a.owner).push a.balance).size := by
        simp [ByteArray.size_push]; omega
      rw [encodeAccts_go_getBang_lt _ _ _ hi2, byteArray_getBang_push_lt _ _ _ hi1, byteArray_getBang_push_eq]
    have hbal : (encodeAccts.go rest ((buf.push a.owner).push a.balance)).get! (buf.size + 1) = a.balance := by
      have hsz1 : (buf.push a.owner).size = buf.size + 1 := by simp [ByteArray.size_push]
      have hi2 : buf.size + 1 < ((buf.push a.owner).push a.balance).size := by simp [ByteArray.size_push]
      rw [encodeAccts_go_getBang_lt _ _ _ hi2, ← hsz1, byteArray_getBang_push_eq]
    have hnextSz : ((buf.push a.owner).push a.balance).size = buf.size + 2 := by
      simp [ByteArray.size_push]
    have hrec : decodeLoop (encodeAccts.go rest ((buf.push a.owner).push a.balance))
        (buf.size + 2) rest.length = some rest := by
      rw [← hnextSz]; exact ih _
    rw [hown, hbal, hrec]

theorem decodeBounded_encodeBounded (x : BoundedAccts) :
    decodeBounded (encodeBounded x) = some x := by
  cases x with | mk xs hLen =>
  let hdr := (ByteArray.empty.push magicByte).push (UInt8.ofNat xs.length)
  have hhdrSz : hdr.size = 2 := by simp [hdr, ByteArray.size_push]
  have hsz : (encodeAccts.go xs hdr).size = 2 + 2 * xs.length := by
    rw [encodeAccts_go_size, hhdrSz]
  have h0 : (encodeAccts.go xs hdr).get! 0 = magicByte := by
    rw [encodeAccts_go_getBang_lt xs hdr 0 (by omega)]
    have h0' : 0 < (ByteArray.empty.push magicByte).size := by simp [ByteArray.size_push]
    rw [byteArray_getBang_push_lt _ _ 0 h0']
    exact byteArray_getBang_push_eq ByteArray.empty magicByte
  have h1 : (encodeAccts.go xs hdr).get! 1 = UInt8.ofNat xs.length := by
    rw [encodeAccts_go_getBang_lt xs hdr 1 (by omega)]
    have hsz0 : (ByteArray.empty.push magicByte).size = 1 := by simp [ByteArray.size_push]
    rw [← hsz0]
    exact byteArray_getBang_push_eq _ _
  have hcnt : (UInt8.ofNat xs.length).toNat = xs.length := by
    simp [Nat.mod_eq_of_lt hLen]
  have hvalid : (encodeAccts.go xs hdr).size ≥ 2 ∧
      (encodeAccts.go xs hdr).get! 0 = magicByte ∧
      2 + 2 * ((encodeAccts.go xs hdr).get! 1).toNat ≤ (encodeAccts.go xs hdr).size := by
    refine ⟨by omega, h0, ?_⟩
    rw [h1, hcnt, hsz]; omega
  unfold decodeBounded encodeBounded encodeAccts
  dsimp only
  dsimp only [hdr] at hvalid h1 hsz
  have hvalid1 : (encodeAccts.go xs ((ByteArray.empty.push magicByte).push (UInt8.ofNat xs.length))).size ≥ 2 := hvalid.1
  have hvalid2 : (encodeAccts.go xs ((ByteArray.empty.push magicByte).push (UInt8.ofNat xs.length))).get! 0 = magicByte := hvalid.2.1
  have hvalid3 : 2 + 2 * xs.length ≤ (encodeAccts.go xs ((ByteArray.empty.push magicByte).push (UInt8.ofNat xs.length))).size := by
    rw [hsz]; exact Nat.le_refl _
  simp only [h1, hcnt, hvalid1, hvalid2, hvalid3, and_self, ↓reduceIte]
  have hdec := decodeLoop_encodeAccts_go xs hdr
  rw [hhdrSz] at hdec
  dsimp only [hdr] at hdec
  rw [hdec]
  simp [hLen]

/-- `PartialGalois` instance for `BufRel` (gives `LeftTotal`, `LeftUnique`, `DomainRightTotal`!). -/
instance instPartialGaloisBufRel : PartialGalois BufRel encodeBounded decodeBounded where
  encode_rel x := decodeBounded_encodeBounded x
  decode_some_iff _ _ := Iff.rfl

/-- `DomainRightTotal BufRel ValidBuf`: every valid `ByteArray` decodes to a `BoundedAccts`! -/
instance instDomainRightTotalBufRelValid : DomainRightTotal BufRel ValidBuf := by
  refine PartialGalois.domainRightTotal_of_imp (R := BufRel) fun buf hValid => ?_
  have hlen : 2 + 2 * (buf.get! 1).toNat ≤ buf.size := hValid.2.2
  have hValid' : buf.size ≥ 2 ∧ buf.get! 0 = magicByte ∧ 2 + 2 * (buf.get! 1).toNat ≤ buf.size := hValid
  unfold decodeBounded
  simp only [hValid']
  obtain ⟨xs, hxs⟩ := decodeLoop_isSome buf 2 (buf.get! 1).toNat hlen
  have hxsLen : xs.length < 256 := by
    rw [decodeLoop_length buf 2 _ xs hxs]
    exact (buf.get! 1).toNat_lt
  rw [hxs]
  simp [hxsLen]

/-- `RelImpliesValid BufRel ValidBuf`: every `BufRel`-related `ByteArray` satisfies `ValidBuf`! -/
instance instRelImpliesValidBufRelValid : RelImpliesValid BufRel ValidBuf where
  relImpliesValid x buf h := by
    simp only [BufRel, decodeBounded] at h
    split at h
    · assumption
    · cases h

/-- Proof that `BufRel` is **NOT** `RightTotal` (empty `ByteArray` has no abstract account list). -/
theorem bufRel_not_rightTotal : ¬ RightTotal BufRel := by
  intro hRT
  obtain ⟨x, hx⟩ := hRT.rightTotal ByteArray.empty
  simp [BufRel, decodeBounded] at hx

/-- Proof that `BufRel` is **NOT** `RightUnique` (adding a trailing padding byte gives a
distinct `ByteArray` decoding to the exact same `BoundedAccts` — genuinely NOT an isomorphism!). -/
theorem bufRel_not_rightUnique : ¬ RightUnique BufRel := by
  intro hRU
  let emptyX : BoundedAccts := ⟨[], by simp⟩
  let b₁ : ByteArray := encodeBounded emptyX
  let b₂ : ByteArray := b₁.push 0xFF
  have h₁ : BufRel emptyX b₁ := PartialGalois.encode_rel (R := BufRel) emptyX
  have h₂ : BufRel emptyX b₂ := by
    have hb₁ : b₁ = (ByteArray.empty.push magicByte).push 0 := rfl
    have hb₂sz : b₂.size = 3 := by simp [b₂, hb₁, ByteArray.size_push]
    have hb₂0 : b₂.get! 0 = magicByte := by
      have : b₁.size = 2 := by simp [hb₁, ByteArray.size_push]
      rw [byteArray_getBang_push_lt b₁ 0xFF 0 (by omega)]
      have h0 : 0 < (ByteArray.empty.push magicByte).size := by simp [ByteArray.size_push]
      rw [hb₁, byteArray_getBang_push_lt _ _ 0 h0]
      exact byteArray_getBang_push_eq ByteArray.empty magicByte
    have hb₂1 : b₂.get! 1 = 0 := by
      have : b₁.size = 2 := by simp [hb₁, ByteArray.size_push]
      rw [byteArray_getBang_push_lt b₁ 0xFF 1 (by omega)]
      have hsz0 : (ByteArray.empty.push magicByte).size = 1 := by simp [ByteArray.size_push]
      rw [hb₁, ← hsz0]
      exact byteArray_getBang_push_eq _ _
    have hv : b₂.size ≥ 2 ∧ b₂.get! 0 = magicByte ∧ 2 + 2 * (b₂.get! 1).toNat ≤ b₂.size := by
      rw [hb₂sz, hb₂0, hb₂1]; decide
    unfold BufRel decodeBounded
    simp only [hv, hb₂1]
    rfl
  have heq : b₁ = b₂ := hRU.rightUnique h₁ h₂
  have hszEq : b₁.size = b₂.size := congrArg ByteArray.size heq
  simp [b₂, ByteArray.size_push] at hszEq

/-! ### Concrete Operations on Raw `ByteArray` & `@[parametric]` Leaf Bridges -/

/-- Concrete total balance computed directly by decoding/scanning the `ByteArray`. -/
def bufTotalBalance (buf : ByteArray) : Nat :=
  match decodeBounded buf with
  | some x => bTotalBalance x
  | none => 0

/-- Concrete transfer on a raw `ByteArray`. -/
def bufTransferPair (buf : ByteArray) (amt : Nat) : ByteArray :=
  match decodeBounded buf with
  | some x => encodeBounded (bTransferPair x amt)
  | none => buf

/-- Concrete non-emptiness predicate on a raw `ByteArray`. -/
def bufNonEmpty (buf : ByteArray) : Prop :=
  match decodeBounded buf with
  | some x => bNonEmpty x
  | none => False

@[parametric]
theorem totalBalance_rel : Rel.arr BufRel Eq bTotalBalance bufTotalBalance := by
  intro x buf h
  simp [bufTotalBalance, BufRel] at h ⊢
  rw [h]

@[parametric]
theorem transferPair_rel : Rel.arr BufRel (Rel.arr Eq BufRel) bTransferPair bufTransferPair := by
  intro x buf h amt₁ amt₂ hamt
  subst hamt
  simp only [bufTransferPair, BufRel] at h ⊢
  rw [h]
  exact decodeBounded_encodeBounded (bTransferPair x amt₁)

@[parametric]
theorem nonEmpty_rel : Rel.arr BufRel PropIff bNonEmpty bufNonEmpty := by
  intro x buf h
  simp only [bufNonEmpty, BufRel] at h ⊢
  rw [h]

/-! ## 2. Abstract Theorems & Type-Directed Parametric Proof Transfer -/

private theorem foldl_add_shift (xs : List AbstractAcct) (k : Nat) :
    xs.foldl (fun acc a => acc + a.balance.toNat) k =
    k + xs.foldl (fun acc a => acc + a.balance.toNat) 0 := by
  induction xs generalizing k with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (k + a.balance.toNat), ih a.balance.toNat]
    omega

/-- Abstract universal conservation theorem (no validity guard!). -/
theorem abs_conservation :
    ∀ (x : BoundedAccts) (amt : Nat),
      bTotalBalance (bTransferPair x amt) = bTotalBalance x := by
  intro x amt
  cases hx : x.accts with
  | nil => simp [bTotalBalance, bTransferPair, totalBalance, transferPair, hx]
  | cons a rest =>
    cases rest with
    | nil => simp [bTotalBalance, bTransferPair, totalBalance, transferPair, hx]
    | cons b rest' =>
      simp only [bTotalBalance, bTransferPair, totalBalance, transferPair, hx]
      split
      · rename_i hcond
        rcases hcond with ⟨hle, hlt⟩
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_shift rest' ((UInt8.ofNat (a.balance.toNat - amt)).toNat + (UInt8.ofNat (b.balance.toNat + amt)).toNat)]
        rw [foldl_add_shift rest' (a.balance.toNat + b.balance.toNat)]
        have h1 : (UInt8.ofNat (a.balance.toNat - amt)).toNat = a.balance.toNat - amt := by
          have ha : a.balance.toNat < 256 := a.balance.toNat_lt
          simp [Nat.mod_eq_of_lt (by omega : a.balance.toNat - amt < 256)]
        have h2 : (UInt8.ofNat (b.balance.toNat + amt)).toNat = b.balance.toNat + amt := by
          simp [Nat.mod_eq_of_lt hlt]
        rw [h1, h2]
        omega
      · rfl

/-- **Test 1A (tactic)**: Universal conservation transported onto raw `ByteArray` via
`DomainRightTotal BufRel ValidBuf` — automatically injects `ValidBuf buf →`! -/
theorem conc_conservation :
    ∀ (buf : ByteArray), ValidBuf buf → ∀ (amt : Nat),
      bufTotalBalance (bufTransferPair buf amt) = bufTotalBalance buf := by
  transport_parametric [BufRel] using abs_conservation

/- **Test 1A (command)**: Same theorem synthesized and declared via `#transport_parametric ... as`. -/
#transport_parametric [BufRel] abs_conservation as conc_conservation_cmd :
  ∀ (buf : ByteArray), ValidBuf buf → ∀ (amt : Nat),
    bufTotalBalance (bufTransferPair buf amt) = bufTotalBalance buf

/-- Abstract constructive existential liveness theorem: whenever total balance is ≥ 1,
there exists an account state with equal balance that is non-empty! -/
theorem abs_liveness :
    ∀ (x : BoundedAccts),
      bTotalBalance x ≥ 1 →
      ∃ (x' : BoundedAccts),
        bTotalBalance x' = bTotalBalance x ∧ bNonEmpty x' := by
  intro x hge
  refine ⟨x, rfl, ?_⟩
  cases hx : x.accts with
  | nil =>
    simp [bTotalBalance, totalBalance, hx] at hge
  | cons a rest =>
    simp [bNonEmpty, nonEmptyAccts, hx]

/-- **Test 1B (guarded existential)**: Constructive existential liveness witness transported
with BOTH `ValidBuf buf →` (via `DomainRightTotal`) AND `∃ buf', ValidBuf buf' ∧ ...`
(via `LeftTotal` + `RelImpliesValid`)! -/
theorem conc_liveness_valid :
    ∀ (buf : ByteArray), ValidBuf buf →
      bufTotalBalance buf ≥ 1 →
      ∃ (buf' : ByteArray), ValidBuf buf' ∧
        bufTotalBalance buf' = bufTotalBalance buf ∧ bufNonEmpty buf' := by
  transport_parametric [BufRel] using abs_liveness

/-- **Test 1B (unguarded existential)**: Same liveness theorem targeting `∃ buf', ...`. -/
theorem conc_liveness :
    ∀ (buf : ByteArray), ValidBuf buf →
      bufTotalBalance buf ≥ 1 →
      ∃ (buf' : ByteArray),
        bufTotalBalance buf' = bufTotalBalance buf ∧ bufNonEmpty buf' := by
  transport_parametric [BufRel] using abs_liveness

/-- Abstract disequality theorem: unequal total balances imply unequal account states. -/
theorem abs_distinct_balances :
    ∀ (x₁ x₂ : BoundedAccts),
      bTotalBalance x₁ ≠ bTotalBalance x₂ → x₁ ≠ x₂ := by
  intro x₁ x₂ hne heq
  subst heq
  exact hne rfl

/-- **Test 1C (polarity flip on `≠`)**: Covariant `b₁ ≠ b₂` requires ONLY `LeftUnique BufRel`
(NOT `RightUnique`!), so it transfers cleanly even on our non-canonical `ByteArray` encoding! -/
theorem conc_distinct_balances :
    ∀ (b₁ : ByteArray), ValidBuf b₁ → ∀ (b₂ : ByteArray), ValidBuf b₂ →
      bufTotalBalance b₁ ≠ bufTotalBalance b₂ → b₁ ≠ b₂ := by
  transport_parametric [BufRel] using abs_distinct_balances

/-! ## 3. Compositional Container Relators & Higher-Order Parametricity (`ListRel`, `List.map`, `List.foldl`) -/

/-- Simple non-isomorphic account representation: `(owner, balance, pad)` triples. -/
structure PaddedAcct where
  owner : UInt8
  balance : UInt8
  pad : Nat
  deriving DecidableEq

def PaddedRel : Rel AbstractAcct PaddedAcct :=
  fun a p => a.owner = p.owner ∧ a.balance = p.balance

def ValidPadded (p : PaddedAcct) : Prop := p.pad ≤ 8

instance : LeftTotal PaddedRel := ⟨fun a => ⟨⟨a.owner, a.balance, 0⟩, rfl, rfl⟩⟩
instance : RightTotal PaddedRel := ⟨fun p => ⟨⟨p.owner, p.balance⟩, rfl, rfl⟩⟩
instance : LeftUnique PaddedRel :=
  ⟨fun a₁ a₂ p h₁ h₂ => by
    cases a₁; cases a₂
    cases h₁.1.trans h₂.1.symm; cases h₁.2.trans h₂.2.symm; rfl⟩
instance : DomainRightTotal PaddedRel ValidPadded :=
  ⟨fun p _ => ⟨⟨p.owner, p.balance⟩, rfl, rfl⟩⟩

@[parametric]
theorem acct_balance_rel : Rel.arr PaddedRel Eq AbstractAcct.balance PaddedAcct.balance :=
  fun _ _ h => h.2

/-- Abstract theorem using higher-order `List.foldl` + `List.length` + `List.map`. -/
theorem abs_list_len_and_sum :
    ∀ (xs : List AbstractAcct),
      (xs.map AbstractAcct.balance).length = xs.length ∧
      xs.foldl (fun acc a => acc + a.balance.toNat) 0 ≥ 0 := by
  intro xs
  exact ⟨List.length_map .., Nat.zero_le _⟩

/-- **Test 2A**: Automatic `ListRel PaddedRel` + higher-order `List.map` & `List.foldl` synthesis! -/
theorem conc_list_len_and_sum :
    ∀ (ys : List PaddedAcct),
      (ys.map PaddedAcct.balance).length = ys.length ∧
      ys.foldl (fun acc p => acc + p.balance.toNat) 0 ≥ 0 := by
  transport_parametric [PaddedRel] using abs_list_len_and_sum

/-- **Test 2B**: Automatic compositional `DomainRightTotal (ListRel PaddedRel)` lifting! -/
theorem conc_list_domain_guarded :
    ∀ (ys : List PaddedAcct), (∀ y ∈ ys, ValidPadded y) →
      (ys.map PaddedAcct.balance).length = ys.length ∧
      ys.foldl (fun acc p => acc + p.balance.toNat) 0 ≥ 0 := by
  transport_parametric [PaddedRel] using abs_list_len_and_sum

/-! ## 4. Negative Tests: Missing Grade & Missing Leaf Bridge Diagnostics -/

/-- Abstract theorem whose conclusion uses covariant `=` on `BoundedAccts`. -/
theorem abs_transfer_zero :
    ∀ (x : BoundedAccts), bTransferPair x 0 = x := by
  intro x
  cases x with | mk xs hLen =>
  cases xs with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [bTransferPair, transferPair]
      split
      · simp [UInt8.ofNat_toNat]
      · rfl

/- **Test 3A (Negative Test)**: Covariant `=` on `BufRel` MUST fail cleanly because
`BufRel` lacks `RightUnique` (non-canonical padding)! -/
open Lean Meta in
#eval show MetaM Unit from do
  let relExpr := mkConst ``BufRel
  let thmExpr := mkConst ``abs_transfer_zero
  let targetTy ← withLocalDeclD `buf (mkConst ``ByteArray) fun buf => do
    let v := mkApp (mkConst ``ValidBuf) buf
    let lhs := mkApp2 (mkConst ``bufTransferPair) buf (mkNatLit 0)
    let eq := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``ByteArray) lhs buf
    mkForallFVars #[buf] (← mkArrow v eq)
  match ← synthesizeRelTransfer #[relExpr] thmExpr targetTy with
  | .ok _ _ => throwError "UNEXPECTED: covariant Eq on non-RightUnique BufRel should have failed!"
  | .error msg =>
    unless msg.contains "RightUnique" do throwError "Wrong rejection: {msg}"
    IO.println "[OK] Correctly rejected covariant Eq without RightUnique"
  | .missingBridges _ detail =>
    throwError "Expected a missing grade, got missing bridge: {detail}"

/-- Unbridged operations (deliberately NO `@[parametric]` tag). -/
def absBonus (x : BoundedAccts) : Nat := bTotalBalance x + 1
def bufBonus (buf : ByteArray) : Nat := bufTotalBalance buf + 1

theorem abs_bonus_pos : ∀ (x : BoundedAccts), absBonus x ≥ 1 := by
  intro x; simp [absBonus]

/- **Test 3B (Missing Leaf Bridge Emission)**: Verify synthesizer reports the exact minimal
missing bridge `Rel.arr BufRel Eq absBonus bufBonus`! -/
open Lean Meta in
#eval show MetaM Unit from do
  let relExpr := mkConst ``BufRel
  let thmExpr := mkConst ``abs_bonus_pos
  let targetTy ← withLocalDeclD `buf (mkConst ``ByteArray) fun buf => do
    let v := mkApp (mkConst ``ValidBuf) buf
    let lhs := mkApp (mkConst ``bufBonus) buf
    let ge ← mkAppM ``GE.ge #[lhs, mkNatLit 1]
    mkForallFVars #[buf] (← mkArrow v ge)
  match ← synthesizeRelTransfer #[relExpr] thmExpr targetTy with
  | .ok _ _ => throwError "UNEXPECTED: unbridged absBonus/bufBonus should have reported missing bridge!"
  | .error msg => throwError s!"Expected missingBridges, got generic error: {msg}"
  | .missingBridges bridges _ =>
    if bridges.isEmpty then
      throwError "Expected at least one MissingBridge entry!"
    let decl := bridges[0]!.suggestedDecl
    IO.println s!"[OK] Emitted minimal bridge: {decl}"
    let expected ← mkAppM ``Rel.arr #[relExpr, ← mkAppOptM ``Eq #[mkConst ``Nat]]
    unless ← isDefEq bridges[0]!.requiredType (mkApp2 expected (mkConst ``absBonus) (mkConst ``bufBonus)) do
      throwError "Wrong bridge type: {decl}"

-- Congruence handles the outer operation. Report the missing inner pair.
theorem abs_bonus_nested : ∀ x, Nat.succ (absBonus x) > 0 := fun _ => Nat.succ_pos _

open Lean Meta in
#eval show MetaM Unit from do
  let target ← withLocalDeclD `buf (mkConst ``ByteArray) fun buf => do
    let lhs := mkApp (mkConst ``Nat.succ) (mkApp (mkConst ``bufBonus) buf)
    let gt ← mkAppM ``GT.gt #[lhs, mkNatLit 0]
    mkForallFVars #[buf] (← mkArrow (mkApp (mkConst ``ValidBuf) buf) gt)
  match ← synthesizeRelTransfer #[mkConst ``BufRel] (mkConst ``abs_bonus_nested) target with
  | .missingBridges #[b] _ =>
    unless b.absOp.isConstOf ``absBonus && b.concOp.isConstOf ``bufBonus do
      throwError "Expected a leaf under congruence, got {b.suggestedDecl}"
  | _ => throwError "Expected a missing inner bridge"

/-! ## 5. Strict Axiom Audit -/

open Lean Meta in
#eval show MetaM Unit from do
  let targets := #[``conc_conservation, ``conc_conservation_cmd, ``conc_liveness_valid,
    ``conc_liveness, ``conc_distinct_balances, ``conc_list_len_and_sum, ``conc_list_domain_guarded]
  -- Arithmetic proofs in the source and codec may use Classical.choice on
  -- some toolchains. Transfer should introduce no new axiom of its own.
  let inputs := #[``abs_conservation, ``abs_liveness, ``abs_distinct_balances, ``abs_list_len_and_sum,
    ``totalBalance_rel, ``transferPair_rel, ``nonEmpty_rel, ``instDomainRightTotalBufRelValid,
    ``instPartialGaloisBufRel, ``instRelImpliesValidBufRelValid, ``acct_balance_rel]
  let allowed ← inputs.foldlM (fun acc n => do return acc ++ (← collectAxioms n)) #[]
  for n in targets do
    for ax in ← collectAxioms n do
      unless allowed.contains ax && #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"
  IO.println s!"[OK] Checked axioms of {targets.size} transported theorems"

end ParametricityTests

import Transport.Census

/-!
# Constant-level dependency cone, structural `Expr` hashing, and spec-sensitivity analysis

Compares base `.olean`s (from `LEAN_PATH` before shadow elaboration) against the re-elaborated
seed `.olean`s using alpha-invariant, `mdata`-stripped, level-normalized kernel `Expr` structural
hashes (`typeHash`, `valueHash`, and transitive `collectAxioms`) to compute the changed-constant
set `ΔC` (`typeChanged`, `bodyChanged`, `added`, `deleted`).

Walks `ConstantInfo` (`getUsedConstantsAsSet` on `type` and `value`) across reached modules (unioning
base and shadow `.olean`s so broken declarations whose shadow proofs recovered to `sorryAx` or failed
to elaborate still retain their true pre-break dependencies) to compute the reverse constant
dependency cone (`inTypeCone`, `inProofCone`) and partition downstream theorems for `transport sensitivity`:
* `refuted`       (`broken` and in `Cone(ΔC)`): properly turned red when the spec/definition changed;
* `typeSurvivor`  (`closed` and in `TypeCone(ΔC)`): **SPEC-SENSITIVITY ALARM** — theorem statement
                  references the changed/weakened spec constant yet still compiled green;
* `proofSurvivor` (`closed`, outside `TypeCone(ΔC)` but in `ProofCone(ΔC)`): proof references a
                  changed constant yet still compiled green;
* `collateral`    (`broken` outside `Cone(ΔC)`, e.g. syntax/namespace collision);
* `orthogonal`    (`closed` outside `Cone(ΔC)`).
-/

namespace Transport
open Lean

/-! ## Alpha-invariant, `mdata`-stripped, level-normalized 64-bit FNV-1a `Expr` structural hash -/

private def fnvOffset : UInt64 := 14695981039346656037
private def fnvPrime : UInt64 := 1099511628211

private def mixByte (h : UInt64) (b : UInt8) : UInt64 :=
  (h ^^^ b.toUInt64) * fnvPrime

private def mixU64 (h : UInt64) (v : UInt64) : UInt64 :=
  let h := mixByte h (v &&& 0xff).toUInt8
  let h := mixByte h ((v >>> 8) &&& 0xff).toUInt8
  let h := mixByte h ((v >>> 16) &&& 0xff).toUInt8
  let h := mixByte h ((v >>> 24) &&& 0xff).toUInt8
  let h := mixByte h ((v >>> 32) &&& 0xff).toUInt8
  let h := mixByte h ((v >>> 40) &&& 0xff).toUInt8
  let h := mixByte h ((v >>> 48) &&& 0xff).toUInt8
  mixByte h ((v >>> 56) &&& 0xff).toUInt8

private def mixNat (h : UInt64) (n : Nat) : UInt64 :=
  mixU64 h n.toUInt64

private def mixStr (h : UInt64) (s : String) : UInt64 :=
  s.toUTF8.foldl mixByte (mixNat h s.utf8ByteSize)

private def mixName (h : UInt64) : Name → UInt64
  | .anonymous => mixByte h 0
  | .str p s => mixStr (mixName (mixByte h 1) p) s
  | .num p k => mixNat (mixName (mixByte h 2) p) k

private def mixLevel (lparams : List Name) (h : UInt64) : Level → UInt64
  | .zero => mixByte h 10
  | .succ l => mixLevel lparams (mixByte h 11) l
  | .max a b => mixLevel lparams (mixLevel lparams (mixByte h 12) a) b
  | .imax a b => mixLevel lparams (mixLevel lparams (mixByte h 13) a) b
  | .param n =>
    match lparams.idxOf? n with
    | some idx => mixNat (mixByte h 14) idx
    | none => mixName (mixByte h 15) n
  | .mvar id => mixName (mixByte h 16) id.name

private partial def mixExpr (lparams : List Name) (h : UInt64) (e : Expr) : UInt64 :=
  match e with
  | .mdata _ b => mixExpr lparams h b
  | .bvar i => mixNat (mixByte h 20) i
  | .fvar id => mixName (mixByte h 21) id.name
  | .mvar id => mixName (mixByte h 22) id.name
  | .sort u => mixLevel lparams (mixByte h 23) u
  | .const n us =>
    let h := mixName (mixByte h 24) n
    let h := mixNat h us.length
    us.foldl (mixLevel lparams) h
  | .app f x => mixExpr lparams (mixExpr lparams (mixByte h 25) f) x
  | .lam _ t b _ => mixExpr lparams (mixExpr lparams (mixByte h 26) t) b
  | .forallE _ t b _ => mixExpr lparams (mixExpr lparams (mixByte h 27) t) b
  | .letE _ t v b _ => mixExpr lparams (mixExpr lparams (mixExpr lparams (mixByte h 28) t) v) b
  | .lit (.natVal n) => mixNat (mixByte h 29) n
  | .lit (.strVal s) => mixStr (mixByte h 30) s
  | .proj s i b => mixExpr lparams (mixNat (mixName (mixByte h 31) s) i) b

private def hexDigit (n : UInt64) : Char :=
  let d := (n &&& 0xf).toNat
  if d < 10 then Char.ofNat ('0'.toNat + d) else Char.ofNat ('a'.toNat + (d - 10))

private def toHex64 (v : UInt64) : String := Id.run do
  let mut chars : List Char := []
  for i in [:16] do
    let shift := (15 - i) * 4
    chars := hexDigit (v >>> shift.toUInt64) :: chars
  return String.ofList chars.reverse

/-- Canonical alpha-invariant, `mdata`-stripped, level-parameter-normalized structural hash. -/
def hashExpr (lparams : List Name) (e : Expr) : String :=
  toHex64 (mixExpr lparams fnvOffset e)

/-! ## Safe `.olean` (and `.olean.server` / `.olean.private`) constant loading & axiom collection -/

/-- Retain compacted regions for the CLI's lifetime so zero-copy `Name`/`Expr` pointers stay valid. -/
initialize keptRegions : IO.Ref (Array CompactedRegion) ← IO.mkRef #[]

/-- Read all `ConstantInfo` records of an `.olean` file, loading `.olean.server` and `.olean.private`
via `readModuleDataParts` when `isModule` is true so private declarations and theorem bodies are
included. Returns `(constantsMap, isModule)`. -/
def readOleanConstants (oleanFile : System.FilePath) :
    IO (Std.HashMap Name ConstantInfo × Bool) := do
  if !(← oleanFile.pathExists) then return ({}, false)
  try
    let (main, reg0) ← readModuleData oleanFile
    keptRegions.modify (·.push reg0)
    if !main.isModule then
      let mut m : Std.HashMap Name ConstantInfo := {}
      for ci in main.constants do
        m := m.insert ci.name ci
      return (m, false)
    let sFile := oleanFile.addExtension "server"
    let pFile := oleanFile.addExtension "private"
    -- An exported-only view can hide entire proofs. Require the same three
    -- parts the Lean importer reads for a module.
    let parts ← readModuleDataParts #[oleanFile, sFile, pFile]
    let mut m : Std.HashMap Name ConstantInfo := {}
    for (md, reg) in parts do
      keptRegions.modify (·.push reg)
      for ci in md.constants do
        m := m.insert ci.name ci
    return (m, true)
  catch e =>
    throw <| IO.userError s!"cannot read {oleanFile}: {e}"

private abbrev EnvReader := ReaderT Environment Id

private instance : MonadEnv EnvReader where
  getEnv := read
  modifyEnv _ := pure ()

/-- Pure transitive `collectAxioms` query against a live `Environment`. -/
def collectAxiomsOf (env : Environment) (n : Name) : Array Name :=
  ((Lean.collectAxioms (m := EnvReader) n).run env).qsort Name.lt

/-- Standard Lean core/kernel axioms recognized even without loading `Init` `.olean`s. -/
def coreAxioms : NameSet :=
  ([`propext, `Quot.sound, `Classical.choice, `sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler] : List Name)
    |>.foldl (fun s n => s.insert n) {}

/-- Compute transitive axioms of `root` across an explicit `ConstantInfo` map `cmap`,
using `fallback` for external constants not present in `cmap`. -/
def collectAxiomsFromMap (cmap : Std.HashMap Name ConstantInfo)
    (fallback : Name → Array Name) (root : Name) : Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut axioms : NameSet := {}
  let mut stack : List Name := [root]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      match cmap[c]? with
      | some (.axiomInfo v) =>
        axioms := axioms.insert c
        stack := v.type.getUsedConstants.toList ++ stack
      | some (.defnInfo v) =>
        stack := v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList ++ stack
      | some (.thmInfo v) =>
        stack := v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList ++ stack
      | some (.opaqueInfo v) =>
        stack := v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList ++ stack
      | some (.ctorInfo v) =>
        stack := v.type.getUsedConstants.toList ++ stack
      | some (.recInfo v) =>
        stack := v.type.getUsedConstants.toList ++ stack
      | some (.inductInfo v) =>
        stack := v.type.getUsedConstants.toList ++ v.ctors ++ stack
      | some (.quotInfo _) => pure ()
      | none =>
        for ax in fallback c do
          axioms := axioms.insert ax
  return axioms.toArray.qsort Name.lt

def ciKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

/-- Whether `n` is a compiler/elaborator auxiliary constant (`.match_1`, `._proof_1`, `.eq_1`, `._sunfold`, etc.)
rather than a user declaration (note: user `private` declarations satisfy `(privateToUserName n).isInternalDetail == false`). -/
def isAuxConstant (n : Name) : Bool :=
  let u := privateToUserName n
  u.isInternalDetail ||
  match u with
  | .str _ s =>
    s == "inj" || s == "injEq" || s == "sizeOf_spec" || s == "noConfusion" ||
    s == "noConfusionType" || s == "casesOn" || s == "recOn" || s == "brecOn" ||
    s == "below" || s == "ibelow" || s.startsWith "_cstage" || s.startsWith "_sunfold" ||
    s.endsWith "_redArg" || s.endsWith "_boxed" ||
    match s.splitOn "_cstage" with
    | _ :: rest@(_ :: _) => (rest.getLast?.bind String.toNat?).isSome
    | _ => false
  | _ => false

private def valueHash (ci : ConstantInfo) : Option String :=
  (ci.value? (allowOpaque := true)).map (hashExpr ci.levelParams)

/-! ## `ΔC` and Reverse Constant-Dependency Cone -/

structure DeltaConstants where
  typeChanged : Array String := #[]
  bodyChanged : Array String := #[]
  added : Array String := #[]
  deleted : Array String := #[]
  deriving ToJson, FromJson, Inhabited

def DeltaConstants.total (d : DeltaConstants) : Nat :=
  d.typeChanged.size + d.bodyChanged.size + d.added.size + d.deleted.size

structure SensitivityEntry where
  module : String
  name : String
  file : String
  line : Nat
  category : String
  inTypeCone : Bool
  inProofCone : Bool
  triggers : Array String := #[]
  positiveTriggers : Array String := #[]
  negativeTriggers : Array String := #[]
  deriving ToJson, FromJson, Inhabited

structure SensitivityReport where
  delta : DeltaConstants := {}
  refutedCount : Nat := 0
  typeSurvivorCount : Nat := 0
  proofSurvivorCount : Nat := 0
  collateralCount : Nat := 0
  orthogonalCount : Nat := 0
  typeSurvivors : Array SensitivityEntry := #[]
  proofSurvivors : Array SensitivityEntry := #[]
  refuted : Array SensitivityEntry := #[]
  collateral : Array SensitivityEntry := #[]
  orthogonal : Array SensitivityEntry := #[]
  deriving ToJson, FromJson, Inhabited

private def shadowOleanPath (out : System.FilePath) (m : Name) : System.FilePath :=
  (m.components.foldl (fun p c => p / c.toString) (out / "olean")).addExtension "olean"

/-- Map an auxiliary/internal constant `Fixture.Spec.foo.match_1` back to its enclosing user
constant `Fixture.Spec.foo` when present in `userSet`, so `triggers` names user-facing `ΔC` roots. -/
private partial def rootUserConst (userSet : NameSet) (n : Name) : Name :=
  let u := privateToUserName n
  if userSet.contains u then u
  else if userSet.contains n then n
  else match u with
    | .str p _ => if p.isAnonymous then u else rootUserConst userSet p
    | .num p _ => if p.isAnonymous then u else rootUserConst userSet p
    | .anonymous => u

private structure Occurrences where
  positive : NameSet := {}
  negative : NameSet := {}
  seen : Std.HashSet (Expr × Bool) := {}

private def Occurrences.add (s : Occurrences) (pos : Bool) (n : Name) : Occurrences :=
  if pos then { s with positive := s.positive.insert n }
  else { s with negative := s.negative.insert n }

/-- Trace statement occurrences through predicate bodies. Beta reduction matters for
higher-order wrappers such as `def Reject (p : Prop) := ¬p`. Keep both signs when a
root occurs on both sides of an arrow. Data operations inherit the surrounding sign
from the conservative dependency graph. Never unfold a theorem proof here. -/
private partial def traceSpec (constants : Std.HashMap Name ConstantInfo)
    (roots : Std.HashMap Name NameSet) (direct : NameSet) (userNames : NameSet)
    (active : NameSet) (pos : Bool) (e : Expr) : StateM Occurrences Unit := do
  if (← get).seen.contains (e, pos) then return
  modify fun s => { s with seen := s.seen.insert (e, pos) }
  let visit := traceSpec constants roots direct userNames active
  match e with
  | .mdata _ b => visit pos b
  | .forallE _ d b _ | .lam _ d b _ => visit (!pos) d; visit pos b
  | .letE _ _ v b _ => visit pos (b.instantiate1 v)
  | .proj n _ b => visit pos (mkConst n); visit pos b
  | .app .. | .const .. =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if fn.isLambda then
      visit pos (fn.beta args)
      return
    if let some n := fn.constName? then
      if let some (.defnInfo d) := constants[n]? then
        if d.type.getForallBody.consumeMData == mkSort .zero &&
            !active.contains n then
          if direct.contains n then
            modify (·.add pos (rootUserConst userNames n))
          -- Repeated applications like `Reject (Reject P)` are not recursion.
          let recursive := d.all.any d.value.getUsedConstantsAsSet.contains
          let next := if recursive then active.insert n else active
          let unfoldSpec := traceSpec constants roots direct userNames next pos
          unfoldSpec d.type
          unfoldSpec (d.value.beta args)
          return
      for t in (roots.getD n {}).toList do modify (·.add pos t)
      let flip := n == ``Not || n == ``Ne
      let both := n == ``Iff || (n == ``Eq && args[0]? == some (mkSort .zero))
      for arg in args do
        visit (if flip then !pos else pos) arg
        if both then visit (!pos) arg
    else
      visit pos fn
      for arg in args do visit pos arg
  | _ => pure ()

private def namesSorted (ns : NameSet) : Array String :=
  (ns.toArray.map (·.toString)).qsort (· < ·)

/-- Compute `ΔC` across `seeds`, propagate the transitive reverse constant-dependency cone across
all `reach` modules (using both base and shadow `.olean`s), annotate every `ModuleReport`'s `Record`s
with `inTypeCone`, `inProofCone`, and `sensitivity`, and build the full `SensitivityReport`. -/
def analyzeConeAndSensitivity
    (baseSp : System.SearchPath)
    (outDir : System.FilePath)
    (seeds : Array Name)
    (reach : Std.HashSet Name)
    (reports : Array ModuleReport) :
    IO (Array ModuleReport × SensitivityReport) := do
  let seedSet : NameSet := seeds.foldl (fun s m => s.insert m) {}
  -- Collect broken record names per module so error-recovered `sorryAx` theorem bodies in seeds
  -- are recognized as broken downstream checks rather than user-intended `bodyChanged` seed defs.
  let mut brokenRecords : Std.HashSet String := {}
  for r in reports do
    for rec in r.records do
      if rec.status == .broken || rec.status == .residual then
        brokenRecords := brokenRecords.insert rec.name

  -- 1. Load base and shadow ConstantInfo maps for every reached module.
  let mut baseAll : Std.HashMap Name ConstantInfo := {}
  let mut shadowAll : Std.HashMap Name ConstantInfo := {}
  let mut modBase : Std.HashMap Name (Std.HashMap Name ConstantInfo) := {}
  let mut modShadow : Std.HashMap Name (Std.HashMap Name ConstantInfo) := {}
  for m in reach.toList do
    let bMap ← match ← Lean.SearchPath.findModuleWithExt baseSp "olean" m with
      | some bp => Prod.fst <$> readOleanConstants bp
      | none => pure {}
    let (sMap, _) ← readOleanConstants (shadowOleanPath outDir m)
    modBase := modBase.insert m bMap
    modShadow := modShadow.insert m sMap
    for (k, v) in bMap.toList do baseAll := baseAll.insert k v
    for (k, v) in sMap.toList do shadowAll := shadowAll.insert k v

  let coreFallback := fun (c : Name) => if coreAxioms.contains c then #[c] else #[]

  -- 2. Compute raw ΔC (including aux constants for transitive cone fidelity) and user-facing ΔC on seeds.
  let mut rawDelta : NameSet := {}
  let mut typeChanged : Array String := #[]
  let mut bodyChanged : Array String := #[]
  let mut added : Array String := #[]
  let mut deleted : Array String := #[]
  let mut seedEditedThms : NameSet := {}

  for m in seeds do
    -- A failed import gives us no evidence of deletion.
    unless reports.any (fun r => r.module == m.toString && r.oleanWritten) do continue
    let bMap := modBase.getD m {}
    let sMap := modShadow.getD m {}
    for (n, bCi) in bMap.toList do
      let uName := privateToUserName n
      match sMap[n]? with
      | none =>
        rawDelta := rawDelta.insert n
        if !isAuxConstant n then
          deleted := deleted.push uName.toString
      | some sCi =>
        if hashExpr bCi.levelParams bCi.type != hashExpr sCi.levelParams sCi.type ||
            ciKind bCi != ciKind sCi then
          rawDelta := rawDelta.insert n
          if !isAuxConstant n then
            typeChanged := typeChanged.push uName.toString
            if ciKind sCi == "theorem" then
              seedEditedThms := seedEditedThms.insert uName |>.insert n
        else if valueHash bCi != valueHash sCi ||
            collectAxiomsFromMap baseAll coreFallback n != collectAxiomsFromMap shadowAll coreFallback n then
          -- Skip marking a broken theorem's `sorryAx` error-recovery body as a seed spec edit.
          let isBrokenThm := ciKind sCi == "theorem" &&
            (brokenRecords.contains uName.toString || brokenRecords.contains n.toString)
          if !isBrokenThm then
            rawDelta := rawDelta.insert n
            if !isAuxConstant n then
              bodyChanged := bodyChanged.push uName.toString

    for (n, sCi) in sMap.toList do
      if !bMap.contains n then
        rawDelta := rawDelta.insert n
        let uName := privateToUserName n
        if !isAuxConstant n then
          added := added.push uName.toString
          if ciKind sCi == "theorem" then
            seedEditedThms := seedEditedThms.insert uName |>.insert n

  let sortDedup (xs : Array String) : Array String := Id.run do
    let s := xs.qsort (· < ·)
    let mut out : Array String := #[]
    for x in s do
      if out.back? != some x then out := out.push x
    return out

  let delta : DeltaConstants := {
    typeChanged := sortDedup typeChanged
    bodyChanged := sortDedup bodyChanged
    added := sortDedup added
    deleted := sortDedup deleted
  }

  -- 3. Union constant dependencies across baseAll and shadowAll, plus lookup by userName.
  let mut allNames : NameSet := {}
  for (n, _) in baseAll.toList do allNames := allNames.insert n
  for (n, _) in shadowAll.toList do allNames := allNames.insert n

  let mut typeDepsOf : Std.HashMap Name NameSet := {}
  let mut valDepsOf : Std.HashMap Name NameSet := {}
  let mut revDeps : Std.HashMap Name (Array Name) := {}
  let mut byUserName : Std.HashMap Name (Array Name) := {}

  for n in allNames.toList do
    let mut td : NameSet := {}
    let mut vd : NameSet := {}
    if let some bCi := baseAll[n]? then
      td := bCi.type.getUsedConstantsAsSet
      if let some v := bCi.value? (allowOpaque := true) then
        vd := v.getUsedConstantsAsSet
    if let some sCi := shadowAll[n]? then
      td := sCi.type.getUsedConstantsAsSet.foldl (fun acc x => acc.insert x) td
      if let some v := sCi.value? (allowOpaque := true) then
        -- Ignore `sorryAx` injected solely by error recovery when base already existed.
        for x in v.getUsedConstants do
          if x != ``sorryAx || !baseAll.contains n then
            vd := vd.insert x
    typeDepsOf := typeDepsOf.insert n td
    valDepsOf := valDepsOf.insert n vd
    let u := privateToUserName n
    byUserName := byUserName.insert u ((byUserName.getD u #[]).push n)
    let allDeps := vd.foldl (fun acc x => acc.insert x) td
    for dep in allDeps.toList do
      if dep != n then
        revDeps := revDeps.insert dep ((revDeps.getD dep #[]).push n)

  -- Also map every rawDelta auxiliary constant (e.g. `foo.match_1`) to its enclosing declaration `foo`
  -- if `foo` is in `allNames`, so downstream users of `foo` see `foo` in the cone even when only
  -- an auxiliary sub-declaration hash changed.
  let mut allUserNames : NameSet := {}
  for n in allNames.toList do
    if !isAuxConstant n then allUserNames := allUserNames.insert (privateToUserName n)

  -- 4. Forward BFS from `rawDelta` to compute `coneTriggers[c]`: the set of user-facing ΔC roots
  -- that transitively reach constant `c`.
  -- Note on proof-irrelevance: a `theorem` (`thmInfo`) whose STATEMENT did not change does not
  -- propagate semantic change to downstream types/proofs simply because its own proof term was
  -- re-elaborated; non-theorem constants (defs, inductives, axioms, opaques) and `typeChanged`/`added`/`deleted`
  -- theorems DO propagate!
  let propagatesSemanticChange (c : Name) : Bool :=
    match shadowAll[c]?.orElse (fun _ => baseAll[c]?) with
    | some (.thmInfo _) =>
      -- A theorem only alters downstream semantics if its statement changed, it was added/deleted,
      -- or we are checking direct seed triggers.
      let u := (privateToUserName c).toString
      delta.typeChanged.contains u || delta.added.contains u || delta.deleted.contains u
    | _ => true

  let mut triggersOf : Std.HashMap Name NameSet := {}
  let mut queue : Array Name := #[]
  for d in rawDelta.toList do
    -- Exclude seed theorems whose body changed without a type change from acting as ΔC triggers.
    let isUneditedSeedThm :=
      match shadowAll[d]?.orElse (fun _ => baseAll[d]?) with
      | some (.thmInfo _) =>
        let u := (privateToUserName d).toString
        !delta.typeChanged.contains u && !delta.added.contains u && !delta.deleted.contains u
      | _ => false
    if isUneditedSeedThm then continue
    let root := rootUserConst allUserNames d
    let init := (triggersOf.getD d {}).insert root
    triggersOf := triggersOf.insert d init
    queue := queue.push d

  let mut qi := 0
  while qi < queue.size do
    let u := queue[qi]!
    qi := qi + 1
    if !propagatesSemanticChange u && !rawDelta.contains u then continue
    let uTrigs := triggersOf.getD u {}
    for v in revDeps.getD u #[] do
      let prev := triggersOf.getD v {}
      let mut merged := prev
      let mut grew := false
      for t in uTrigs.toList do
        if !merged.contains t then
          merged := merged.insert t
          grew := true
      if grew then
        triggersOf := triggersOf.insert v merged
        if propagatesSemanticChange v then
          queue := queue.push v

  -- Helper: check whether declaration `declName` has direct type dependencies or proof dependencies
  -- in `triggersOf` (excluding self).
  let classifyCone (declName : Name) : Bool × Bool × Array String × Array String × Array String := Id.run do
    let candidates :=
      let direct := if allNames.contains declName then #[declName] else #[]
      let privs := byUserName.getD declName #[]
      direct ++ privs.filter (· != declName)
    let mut typeRoots : NameSet := {}
    let mut inProof := false
    let mut trigs : NameSet := {}
    let selfUser := privateToUserName declName
    for c in candidates do
      for dep in (typeDepsOf.getD c {}).toList do
        if dep == c || privateToUserName dep == selfUser then continue
        let ts := triggersOf.getD dep {}
        if !ts.isEmpty then
          for t in ts.toList do
            if t != selfUser then
              typeRoots := typeRoots.insert t
              trigs := trigs.insert t
      for dep in (valDepsOf.getD c {}).toList do
        if dep == c || privateToUserName dep == selfUser then continue
        let ts := triggersOf.getD dep {}
        if !ts.isEmpty then
          inProof := true
          for t in ts.toList do
            if t != selfUser then trigs := trigs.insert t
    let mut positive : NameSet := {}
    let mut negative : NameSet := {}
    if !typeRoots.isEmpty then
      -- Use each snapshot's own definitions. Error recovery may erase a dependency
      -- on one side, and a change can move a guard from premise to conclusion.
      for constants in #[baseAll, shadowAll] do
        for c in candidates do
          let some ci := constants[c]? | continue
          let occ := (traceSpec constants triggersOf rawDelta allUserNames {} true ci.type).run {} |>.2
          for t in typeRoots.toList do
            if occ.positive.contains t then positive := positive.insert t
            if occ.negative.contains t then negative := negative.insert t
    return (!typeRoots.isEmpty, (inProof || !typeRoots.isEmpty) && !trigs.isEmpty,
      namesSorted trigs, namesSorted positive, namesSorted negative)

  -- 5. Annotate records and partition downstream theorems for `SensitivityReport`.
  let mut updatedReports : Array ModuleReport := #[]
  let mut typeSurvivors : Array SensitivityEntry := #[]
  let mut proofSurvivors : Array SensitivityEntry := #[]
  let mut refuted : Array SensitivityEntry := #[]
  let mut collateral : Array SensitivityEntry := #[]
  let mut orthogonal : Array SensitivityEntry := #[]

  for rep in reports do
    let modName := rep.module.toName
    let isSeedMod := seedSet.contains modName
    let mut newRecs : Array Record := #[]
    for rec in rep.records do
      let dName := rec.name.toName
      let (inType, inProofRaw, trigs, positiveTriggers, negativeTriggers) := classifyCone dName
      -- Also check diagnostic text for deleted seed constants when a broken command failed before
      -- adding its ConstantInfo to either `.olean`.
      let mut inTypeFinal := inType
      let mut inProofFinal := inProofRaw
      let mut trigsFinal := trigs
      if !inTypeFinal && !inProofFinal && (rec.status == .broken || rec.status == .residual) then
        let errBlob := String.intercalate "\n" (rec.errors.map (·.text)).toList
        for del in delta.deleted ++ delta.typeChanged do
          let short := (del.splitOn ".").getLast?.getD del
          if (errBlob.splitOn short).length > 1 then
            inTypeFinal := true
            inProofFinal := true
            if !trigsFinal.contains del then trigsFinal := trigsFinal.push del

      let isTheorem := rec.kind == "theorem" || rec.kind == "lemma" ||
        (match shadowAll[dName]?.orElse (fun _ => baseAll[dName]?) with
         | some (.thmInfo _) => true | _ => false)
      let isEditedSeedThm := isSeedMod && (seedEditedThms.contains dName)
      -- Partition every downstream theorem (and unedited theorems in seed modules!).
      let mut cat? : Option String := none
      -- An edited proof did not survive unchanged. Keep its cone annotation
      -- but reserve survivor alarms for green, unedited declarations.
      if isTheorem && !isEditedSeedThm &&
          (rec.status == .closed || rec.status == .broken || rec.status == .residual) then
        if !isSeedMod || inTypeFinal || inProofFinal || rec.status == .broken || rec.status == .residual then
          let isBroken := rec.status == .broken || rec.status == .residual
          let inCone := inTypeFinal || inProofFinal
          let cat :=
            if isBroken && inCone then "refuted"
            else if !isBroken && inTypeFinal then "typeSurvivor"
            else if !isBroken && inProofFinal then "proofSurvivor"
            else if isBroken && !inCone then "collateral"
            else "orthogonal"
          cat? := some cat
          let entry : SensitivityEntry := {
            module := rep.module
            name := rec.name
            file := rep.file
            line := rec.line
            category := cat
            inTypeCone := inTypeFinal
            inProofCone := inProofFinal
            triggers := trigsFinal
            positiveTriggers
            negativeTriggers
          }
          match cat with
          | "refuted" => refuted := refuted.push entry
          | "typeSurvivor" => typeSurvivors := typeSurvivors.push entry
          | "proofSurvivor" => proofSurvivors := proofSurvivors.push entry
          | "collateral" => collateral := collateral.push entry
          | _ => orthogonal := orthogonal.push entry

      newRecs := newRecs.push {
        rec with
        inTypeCone := inTypeFinal
        inProofCone := inProofFinal
        positiveTriggers
        negativeTriggers
        sensitivity := cat?
      }
    updatedReports := updatedReports.push { rep with records := newRecs }

  let rankEntries (es : Array SensitivityEntry) : Array SensitivityEntry :=
    es.qsort fun a b =>
      if a.triggers.size != b.triggers.size then a.triggers.size > b.triggers.size
      else if a.module != b.module then a.module < b.module
      else a.line < b.line

  let sens : SensitivityReport := {
    delta
    refutedCount := refuted.size
    typeSurvivorCount := typeSurvivors.size
    proofSurvivorCount := proofSurvivors.size
    collateralCount := collateral.size
    orthogonalCount := orthogonal.size
    typeSurvivors := rankEntries typeSurvivors
    proofSurvivors := rankEntries proofSurvivors
    refuted := rankEntries refuted
    collateral := rankEntries collateral
    orthogonal := rankEntries orthogonal
  }
  return (updatedReports, sens)

/-- Render Markdown summary and ranked survivor/refuted tables for `census.md`. -/
def SensitivityReport.toMarkdown (s : SensitivityReport) : String := Id.run do
  let mut md := "## Spec-Sensitivity Analysis\n\n"
  let d := s.delta
  md := md ++ s!"- **Changed constants (`ΔC`)**: {d.total} " ++
    s!"(typeChanged {d.typeChanged.size}, bodyChanged {d.bodyChanged.size}, added {d.added.size}, deleted {d.deleted.size})\n"
  if !d.typeChanged.isEmpty then md := md ++ s!"  - `typeChanged`: {", ".intercalate (d.typeChanged.toList.map fun x => s!"`{x}`")}\n"
  if !d.bodyChanged.isEmpty then md := md ++ s!"  - `bodyChanged`: {", ".intercalate (d.bodyChanged.toList.map fun x => s!"`{x}`")}\n"
  if !d.added.isEmpty then md := md ++ s!"  - `added`: {", ".intercalate (d.added.toList.map fun x => s!"`{x}`")}\n"
  if !d.deleted.isEmpty then md := md ++ s!"  - `deleted`: {", ".intercalate (d.deleted.toList.map fun x => s!"`{x}`")}\n"
  md := md ++ s!"- **Downstream theorem partition**: " ++
    s!"refuted **{s.refutedCount}**, typeSurvivor **{s.typeSurvivorCount}**, " ++
    s!"proofSurvivor **{s.proofSurvivorCount}**, collateral **{s.collateralCount}**, " ++
    s!"orthogonal **{s.orthogonalCount}**\n\n"

  if !s.typeSurvivors.isEmpty then
    md := md ++ "### SPEC-SENSITIVITY ALARM: Type Survivors (`closed` despite statement in `Cone(ΔC)`)\n\n"
    md := md ++ "| Rank | Module | Theorem | Line | Changed Spec Triggers (`ΔC`) |\n"
    md := md ++ "|---:|---|---|---:|---|\n"
    for h : i in [:s.typeSurvivors.size] do
      let e := s.typeSurvivors[i]
      let tr := ", ".intercalate (e.triggers.toList.map fun x =>
        let signs := (if e.positiveTriggers.contains x then "+" else "") ++
          (if e.negativeTriggers.contains x then "−" else "")
        s!"{signs}`{x}`")
      md := md ++ s!"| {i + 1} | `{e.module}` | `{e.name}` | {e.line} | {tr} |\n"
    md := md ++ "\n"

  if !s.proofSurvivors.isEmpty then
    md := md ++ "### SPEC-SENSITIVITY ALARM: Proof Survivors (`closed` despite proof in `Cone(ΔC)`)\n\n"
    md := md ++ "| Rank | Module | Theorem | Line | Changed Triggers (`ΔC`) |\n"
    md := md ++ "|---:|---|---|---:|---|\n"
    for h : i in [:s.proofSurvivors.size] do
      let e := s.proofSurvivors[i]
      let tr := ", ".intercalate (e.triggers.toList.map fun x => s!"`{x}`")
      md := md ++ s!"| {i + 1} | `{e.module}` | `{e.name}` | {e.line} | {tr} |\n"
    md := md ++ "\n"

  if !s.refuted.isEmpty then
    md := md ++ "### Refuted Theorems (`broken` in `Cone(ΔC)`)\n\n"
    md := md ++ "| Module | Theorem | Line | Triggers (`ΔC`) |\n"
    md := md ++ "|---|---|---:|---|\n"
    for e in s.refuted do
      let tr := ", ".intercalate (e.triggers.toList.map fun x => s!"`{x}`")
      md := md ++ s!"| `{e.module}` | `{e.name}` | {e.line} | {tr} |\n"
    md := md ++ "\n"

  if !s.collateral.isEmpty then
    md := md ++ "### Collateral Breaks (`broken` outside `Cone(ΔC)`)\n\n"
    for e in s.collateral do
      md := md ++ s!"- `{e.module}:{e.name}@{e.line}`\n"
    md := md ++ "\n"

  return md

end Transport

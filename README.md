# transport: carry a Lean 4 tree across a representation change

Run `transport` after you change a shared definition, for example widening a felt to eight felts
or bumping a geometry extent. It re-elaborates every declaration downstream of the change, in
dependency order. Where a declaration breaks, it repairs it mechanically where it can. It then
reports a census: each command in the change's reach is closed, repaired, re-typed, rewritten,
or left as a residual goal with its location.

The census is also the answer to "would editing the SPEC reliably turn the proofs about the
circuit red?". `--no-repair` lists exactly which declarations the edit breaks, one row per
declaration. Lake's answer is only a list of red modules.

## Usage

Run it from the Lean root of a tree whose oleans were built at the old version. `transport`
never runs `lake build`, and it never writes into `.lake`.

    lake env /path/to/transport run --root . --changed Path/To/Changed.lean \
        [--since REF] [--out DIR] [-j N] [--apply] [worker flags]

- `--changed F` (repeatable) or `--since REF`: the seed, i.e. the files you edited by hand. With
  `--since`, these are the `.lean` files that differ from REF, plus untracked ones.
- `--out DIR` holds:
  - the shadow oleans;
  - `reports/<Module>.json`;
  - `census.json` and `census.md`;
  - `patched/<path>.lean`, the repaired sources.
- `--apply` copies the patched sources over the tree.
- `-j N` sets how many worker processes run at once. Each worker imports its module's whole
  closure, so budget memory per worker.

Worker flags (the change's own vocabulary):

| flag | effect |
|---|---|
| `--no-repair` | only re-elaborate and count (the "before" census) |
| `--rename OLD=NEW` | whole-identifier rename, applied only inside commands that break |
| `--rewrite 'PAT ==> TMPL'` | syntactic term rewrite. `PAT` is a Lean term with `?v` holes, matched structurally on the command's syntax tree; `TMPL` is the replacement text, with `?v` filled in |
| `--iso OLD,NEW,EMBED,PROJ,LAW` | representation-isomorphism triple (`embed : Old → New`, `proj : New → Old`, section `law`) |
| `--rel [R_MOD:]R_NAME` | graded binary parametricity relation `R : Rel A B` (uses `Transport.Parametricity` / `transport_parametric` with `--lemma` source theorems and reports minimal missing `@[parametric]` bridges) |
| `--lemma NAME` | a transport lemma (added to simp-based reproofs and tried as abstract source theorem for `--rel`) |
| `--tactic TAC` | an extra whole-proof tactic to try |
| `-D opt=val` | a Lean option, as for `lean -D` |

## How it works

1. **Reach.** The driver reads every module header in the tree. It takes the reverse-dependency
   closure of the changed modules and schedules them in topological order.
2. **Shadow oleans.** Each module runs in its own worker. The worker's `LEAN_PATH` puts
   `DIR/olean` first, so a module imports its upstream as changed and repaired, never as the
   stale lake build. A worker writes its module's olean even when residual errors remain. Lean's
   own error recovery has left each failed proof as `sorryAx`, so everything downstream of a break
   is still elaborated and counted; a break does not hide what is behind it. If a module's header
   cannot be imported, its dependents are reported as blocked. They are never elaborated against
   a stale olean.
3. **Command by command.** The worker elaborates each command with `Elab.async false`. When a
   command errors, the worker retries it from the state just before it, trying these repairs in
   order:
   1. **Change-implied edits** (`rewritten`): `--rename`, then `--rewrite`. These are kept even
      when they are not enough on their own, because the old spelling no longer exists.
   2. **Pin re-typing** (`retyped`):
      - `#guard a == lit` or `#guard a = lit`;
      - a closed `theorem t : a = lit` or `example : a = lit`;
      - a `#guard_msgs` docstring.

      In each case the literal side becomes what the changed definitions now compute (`#eval a`,
      or the generated message). This CHANGES A STATEMENT. That is what a concrete-data pin is
      for, and the census prints every old -> new for review. A literal is a closed term made of
      literals and data constructors (`some`, `none`, `true`, lists). A statement with any other
      identifier on its right is never re-typed.
   3. **Reproof** (`repaired`): the statement is kept and only the proof term is replaced. The
      tool first tries the original proof followed by `all_goals first | rfl | omega |
      simp_all [lemmas] | grind`. Then it tries whole proofs:
      - `simp [lemmas]`, `simp_all [lemmas]`, `omega`, `simp [lemmas] <;> omega`, `rfl`, `grind`;
      - `decide` or `native_decide`, only if the original proof already used it, because
        concrete-data checks stay compiled;
      - any `--tactic`.

   The first candidate that elaborates with no error is kept, and the rest of the file is
   elaborated after it. Otherwise the command is a **residual**: its errors (the unsolved goals,
   in Lean's own words) and its location go into the census.
4. **Generated regions.** In a source region written like this:

       -- transport:gen Some.generator
       ...
       -- transport:end

   the text between the two marker lines IS the output of the `String`-valued Lean term
   `Some.generator`, evaluated in the environment just before the region. The term is usually a
   `def` in an upstream module that reads the one source of truth, such as an extent. The worker
   regenerates the region before elaborating it. Literal walks that proofs need unrolled (so every
   positional fact is `rfl`) therefore follow the definition they are unrolled from. The generator
   is Lean, and it reads the real definition, not a regex over the source.

## Graded Binary Parametricity (`Transport.Parametricity`)

Beyond syntactic rewrites and `simp` tactic search, `Transport.Parametricity` provides a
zero-univalence graded binary parametricity & type-directed proof transfer library inspired by
Trocq (POPL 2024) and Partial Galois Connections (Kappelmann, APLAS 2023):

- **Asymmetric relational grades**: `LeftTotal`, `RightTotal`, `LeftUnique`, `RightUnique`,
  `DomainLeftTotal`, `DomainRightTotal`, `RelImpliesValid`, Trocq map classes (`HasG2a`,
  `HasG2b`, `HasM3`), and codec/PER `PartialGalois` + `PartialGaloisConn` / `PartialGaloisEquiv`.
- **Variance-sensitive relators**: `Rel.arr`, `Rel.darr`, polarity-graded `PropImp` /
  `PropRevImp` / `PropIff`, logical connectives (`And`, `Or`, `Not`, `Imp`, `Iff`, `Eq`, `Ne`,
  `LE`, `LT`), and compositional containers (`ListRel`, `ArrayRel`, `OptionRel`, `ExceptRel`,
  `ProdRel`, `SumRel`, `SubtypeRel`).
- **Asymmetric quantifier transfer**: `transfer_forall`, `transfer_forall_domain` (injects
  concrete validity guards `Valid b →` for non-isomorphic / partial representations such as raw
  `ByteArray`), `transfer_exists`, and `transfer_exists_with_valid`.
- **`MetaM` type-directed synthesizer**: tag leaf operation bridges with `@[parametric]` (and
  optional default relations with `@[parametric_rel]`), then synthesize direct kernel-checked
  proof terms in $O(|T|)$ without tactic search:

```lean
import Transport.Parametricity
open Transport.Parametricity

theorem conc_conservation :
    ∀ (buf : ByteArray), ValidBuf buf → ∀ (amt : Nat),
      bufTotalBalance (bufTransferPair buf amt) = bufTotalBalance buf := by
  transport_parametric [BufRel] using abs_conservation

#transport_parametric [BufRel] abs_conservation as conc_conservation_cmd :
  ∀ (buf : ByteArray), ValidBuf buf → ∀ (amt : Nat),
    bufTotalBalance (bufTransferPair buf amt) = bufTotalBalance buf
```

When a leaf operation lacks a `@[parametric]` bridge, `synthesizeRelTransfer` emits the exact
minimal required relational bridge `Rel.arr ... op_abs op_conc`.

## Census statuses

- `closed`: re-elaborated against the changed upstream with no error and no edit.
- `broken`: errored, with `--no-repair` set.
- `rewritten`: the change's renames or rewrites, or a regenerated region, were enough.
- `retyped`: a pin's literal side was re-typed (the statement changed; review the old -> new).
- `repaired`: the proof was replaced and the statement is untouched.
- `residual`: no strategy closed it. A person takes it from here.

The gate for a change: `broken` with `--no-repair`, against `residual` after the repair run, on
the same seed. Before either, run a control: the seed files named as changed but left unedited.
It must report zero `broken`, apart from errors that already exist in the tree, and it is what
shows that the worker's elaboration agrees with `lake build`.

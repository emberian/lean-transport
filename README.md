# lean-transport v0.4

`transport` follows a change through a Lean 4 project. It can repair proofs, show which theorems
still compile after a specification changes, and group failures that need the same bridge lemma.
The repository pins Lean `v4.36.0` and also supports `v4.37.1`. Build the executable with the
same toolchain as the project under test.

## Quick start

Build `lean-transport` with `lake build`. In the project you want to check, build the **original**
sources with Lake, then edit the seed files. Keep the original build artifacts until the audit is
complete. They supply the reference statements, proofs and axioms.

```bash
transport=/path/to/lean-transport/.lake/build/bin/transport

# Count failures before any repairs.
lake env "$transport" run --changed Example/Model.lean --no-repair --out before

# Try repairs and inspect after/census.md and after/patched/.
lake env "$transport" run --changed Example/Model.lean --out after \
  --iso Nat,Model.Packet,Model.pack,Model.unpack,Model.unpack_pack

# Check a specification mutation without repairing proofs.
lake env "$transport" sensitivity --changed Example/Spec.lean --out audit \
  --audit-json audit/findings.json --fail-on-survivors
```

Use `--root DIR` to select the source root (default `.`). Repeat `--changed FILE` for multiple
seeds or use `--since REF` to include modified and untracked Lean files. Paths passed to
`--changed` are relative to the source root. Limit concurrent workers with `-j N` (default 8).

The default output directory is `transport-out/`. Use a separate directory per run when comparing
results. The driver does not build the target project. It writes fresh artifacts under `olean/`
and links available artifacts for unreached modules in the same package, including
`.olean.server`, `.olean.private`, `.ir`, `.ir.sig` and `.ilean`. A failed import skips transitive
dependents. A failed proof can leave Lean's error recovery term in a shadow module so other
failures can still be diagnosed. Use the shadow directory for diagnosis only.

`run` writes proposed source edits under `patched/`. Add `--apply` to write accepted edits back
to the project, including when other commands still have residual goals. Incomplete module
elaboration prevents application. Review the census and run `lake build` on the resulting sources.

## Reading the sensitivity report

The seed delta separates additions, deletions, type changes and body changes. The comparison
uses 64-bit structural hashes of kernel expressions, ignoring binder names and metadata and
normalizing universe parameter names. It also compares axiom dependencies within the reached
graph. The cone combines original and shadow dependencies so a failed proof cannot erase its
original references.

Consider a theorem `foo_sound : Wrapped n → n ≤ 10`, with `Wrapped n := Spec n` and
`Spec n := helperGuard n ∧ n ≤ 10`. Removing a check from `helperGuard` can leave the theorem
green. The audit follows the predicate bodies and reports `foo_sound` as a **type survivor**
with `helperGuard` in `negativeTriggers`.

| Category | Interpretation |
|---|---|
| `typeSurvivor` | A statement in the cone still compiles unchanged. Review the specification and its coverage. |
| `proofSurvivor` | Only the proof is in the cone and it still compiles unchanged. |
| `refuted` | Elaboration failed inside the cone. This does not establish mathematical falsity. |
| `collateral` | Elaboration failed outside the cone. |
| `orthogonal` | An unchanged theorem outside the cone compiled successfully. |

`positiveTriggers` and `negativeTriggers` describe occurrences in the statement. Implication
premises and negation flip the sign. Equivalence visits each side with both signs. The analysis
substitutes arguments when following predicate definitions and treats data operations
conservatively. These signs describe syntax and do not prove semantic monotonicity. A survivor
can be intentional, for example when the theorem uses only one conjunct.

`sensitivity` disables repairs and generation. A successful audit returns 0 even when some
theorems break. `--fail-on-survivors` returns 1 for either class of survivor. `run` returns 1
for unresolved commands. Both modes fail if elaboration is incomplete.

## Proof repair

Each worker elaborates commands synchronously. On a failure it retries candidates from the
previous Lean command state. It targets the failing subterm or tactic step before replacing the
surrounding proof. This preserves earlier witnesses, local definitions and case splits. The
worker also handles equation arms, `where` declarations, structure fields and field defaults.

| Flag | Effect |
|---|---|
| `--no-repair` | Report original breakage without editing commands. |
| `--iso OLD,NEW,EMBED,PROJ,LAW` | Match the elaborated and expected types at the error, including projections and nested maps through `Option`, `List`, `Array` and `Except`. Add the section law `∀ x, PROJ (EMBED x) = x` to simplification. |
| `--lemma NAME` | Supply a simplification lemma or source theorem for relational transfer. Repeat for multiple theorems. |
| `--rel [MODULE:]RELATION` | Try type-directed transfer with the supplied relations and `--lemma` sources. |
| `--rename OLD=NEW` | Rename identifier components in failing commands. |
| `--rewrite 'PAT ==> TEMPLATE'` | Match a Lean term pattern with `?v` holes and substitute the captured source into the template. |
| `--tactic TAC` | Add a tactic to the step and whole-proof candidates. |
| `--strict-statements` | Check repaired theorem statements against the baseline. This is the default. |
| `--allow-type-change` | Permit type changes while retaining axiom checks. |
| `-D opt=val` | Set a Lean option. |

Every successful proof candidate, including a direct rewrite, goes through the ratchet.
It compares theorem types with the baseline and rejects `sorryAx` and newly introduced
nonstandard axioms. The standard logic allowance covers `propext`, `Quot.sound` and
`Classical.choice`. An explicit concrete-data pin such as `theorem extent_pin : extent = 2`
can be **retyped** to the newly computed literal. Review these separately because they change
the assertion. The census includes both versions. The same mechanism can update `#guard` and
`#guard_msgs`. Regions between `-- transport:gen TERM` and `-- transport:end` are regenerated
from a Lean expression of type `String`.

## Interactive proofs

Add this package as a Lake dependency and use `import Transport`. For a smaller import,
`Transport.EUnif` provides the equational tactics and `Transport.Search` adds proof search
and one-sided transfer.

```lean
import Transport

example (P : Nat → Prop) (n : Nat) (h : P (n + 1)) : P (1 + n) := by
  eexact h

example (xs : List Nat) : xs ++ [] = xs := by
  have_simps_to h : xs ++ []
  exact h

example : ∀ xs : Array Nat, (xs.push 7).size = xs.size + 1 := by
  transfer
  simp
```

* `eexact` and `eassumption` transport a proof along an equality of propositions.
  `eapply` matches a conclusion the same way and leaves its premises as goals.
  `#simps_to expr` displays a simplification. `have_simps_to h : expr` keeps its proof.
  On an equality goal, `simps_to` simplifies the left side and matches the result
  against the right. It fails if simplification makes no progress.
* Register an equality or equivalence with `@[eunif_hint]`. Ordinary hints match
  without calling other hints. Use `@[local eunif_hint local_rec]` for bounded
  chaining within a section. `@[eunif_hint_rec]` also enables bounded chaining.
  `Transport.eUnify` returns equality evidence and rolls back failed matches.
  `Transport.EUnifCfg` controls simplification, arithmetic and higher-order search.
* `zip` commits to `@[zip_safe]` rules and explores `@[zip_rule 100]` alternatives
  by cumulative cost. Higher numbers give higher priority. Search defaults to 128
  nodes and depth 12. Unsolved premises remain available for the next tactic.
  `zip?` suggests an `exact` or `refine` step. Enable `trace.Transport.search`
  to inspect the choices.
* `transfer` infers a source proposition and leaves it as the goal. In the array
  example this gives `∀ xs : List Nat, (xs ++ [7]).length = xs.length + 1`.
  `transfer?` displays that proposition. `transfer [R, S]` tries explicit relations
  before `@[parametric_rel]` registrations and the default list views of arrays
  and byte arrays. Define operation bridges with `@[parametric]`. A universal
  goal needs `RightTotal R` or a validity guard with `DomainRightTotal R Valid`.
  An existential needs `LeftTotal R`. The `eliminate_domrng` tactic uses local
  facts, instances and search rules to prove these grades. See the
  [worked examples](tests/EUnifAndTransferTest.lean).

## Relational transfer

Make `Transport.Parametricity` available on the project's Lake search path, for example by
adding this package as a local dependency. Register operation bridges with `@[parametric]`.
The following example uses the modules in [the test fixture](tests/fixture/Fixture).

```lean
import Transport.Parametricity
import Fixture.Model

open Transport.Parametricity Fixture.Model

def Matches : Rel Nat Box := fun n b => n = b.value
instance : RightTotal Matches := ⟨fun b => ⟨b.value, rfl⟩⟩

@[parametric] theorem read_bridge : Rel.arr Matches Eq score readBox := by
  intro n b h
  change n = b.value at h
  unfold score readBox
  omega

theorem read_pos : ∀ b : Box, readBox b > 0 := by
  transport_parametric [Matches] using positive
```

To try the fixture's registered bridge on failing clients of `Fixture.Model`, run the following
from the fixture root after building the baseline and changing the model.

```bash
lake env "$transport" run --changed Fixture/Model.lean \
  --rel Fixture.Bridges:Fixture.Bridges.Matches --lemma Fixture.Model.positive
```

The driver schedules reached relation modules before their clients and avoids importing a
relation module into its own dependencies. Patches include the additional imports. For a single
file use `transport worker MOD FILE OLEAN REPORT PATCHED` with the same worker flags. Provide
fresh upstream artifacts on `LEAN_PATH`. A worker returns 0 when it writes a usable shadow
module, even if the report contains residual goals.

The synthesizer builds proof terms using asymmetric totality and uniqueness assumptions.
For example, a decoder with invalid inputs can support universal transfer under a validity
guard via `DomainRightTotal`. The [Lean tests](tests/ParametricityTest.lean) exercise guarded
quantifiers, noncanonical encodings, higher-order container operations, missing bridges
and axiom checks. The library draws on [Trocq](https://arxiv.org/abs/2310.14022) and
[partial Galois connections](https://arxiv.org/abs/2303.05244).

## Effectful refinement

Import `Transport.Autoref` and open `Transport.Parametricity`. Use `monad_rel`
on two existing programs and `#autoref` to generate the second one.

```lean
import Transport.Autoref
open Transport.Parametricity

def reference : StateM Nat Unit := do
  let x ← get
  set (x + x)

def fast : StateM Nat Unit := do
  let x ← get
  set (x * 2)

@[csimp] theorem reference_eq_fast : reference = fast := by monad_rel

def steps (xs : List Nat) : StateM (List Nat) Unit := do
  let one ← pure 1
  for x in xs do
    modify fun l => (x + one) :: l

#autoref vecSteps from steps via ListArrayRel (@Eq Nat)
#check steps_vecSteps_rel
#guard ((vecSteps #[1, 2]).run #[9]).2 == #[3, 2, 9]
```

`StateTRel P L R` runs the two computations from any pair of states related by
`P`. The final states must satisfy `P` and the results must satisfy `R` under
the underlying monad lifting `L`. For a two-run frame property, choose a
relation that compares just the observable fields. `monad_rel [P]` supplies
an intermediate relation explicitly. Unsolved leaf obligations remain as goals.

`#autoref` accepts a full relation such as
`Rel.arr (ListArrayRel Eq) (StateTRel Matches IdRel Eq)` or a base relation
to lift through function arguments and `StateM`. Omit `via` for homogeneous
refinement. The command unfolds helpers marked `@[transport_unfold]`, infers
the concrete type, then searches `@[autoref_rule 200]` lemmas in descending
priority followed by `@[parametric]` bridges. It simplifies the executable
term with proved equalities and registers the resulting theorem as a bridge.
The command rejects proofs or implementations that depend on `sorryAx` or
`Classical.choice`. On Lean 4.37.1 the standard range iterator itself depends
on choice. For choice-free range loops use `open scoped StructuralRange`
before defining the source. This selects a structurally recursive iterator
over the same indices. Ordinary range loops still work with `monad_rel` and
inherit the source's axiom dependencies.

Use `set_option trace.Transport.refinement true` to inspect rule selection.
The [examples](tests/MonadAndAutorefTest.lean) include an exception-throwing
loop, a validity guard on an array table and checks for proof dependencies.

## Deriving datatype relations and lifting programs

```lean
import Transport
open Transport.Parametricity

inductive Tree (α : Type) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α

#derive_bnf Tree
#check Tree.rel_mono
#check Tree.recOn_rel

structure Handle where
  num : Nat
@[parametric_rel] abbrev handleRel := Rel.cograph Handle.num

def step (n : Nat) := n + 1
#lift_def advance : Handle → Nat from step
#check step_advance_rel
example : advance ⟨2⟩ = 3 := rfl
```

`#derive_bnf` reads a single non-indexed datatype with type parameters and
independent constructor fields. It generates an executable map, an inductive
relator, equality, inclusion, inverse, composition and graph laws, four grade
instances and registered bridges for constructors, record projections and
constant-motive eliminators. Nested lists, arrays, options, sums, products,
exceptions and functions with a fixed domain are supported. Splitting
relational composition through a function space uses classical choice.
The map itself computes without choice.

For closed records use `#derive_transport Old New via [balance ↦ funds]`.
Other fields match by name, in any order. Register the field relations using
`@[parametric_rel]` first. The generated `Old_New_Rel_Valid` combines the
field domains. You can state the resulting bounds inline in a theorem.
When a source proof must be reconstructed, the guard asks for
data satisfying the source invariant. The [account example](tests/BnfAndLiftTest.lean)
transports a theorem across a bounded representation with an erased proof.

`#lift_def` uses an encoder (`HasG2a`) for outputs and a decoder
(`HasG2b R.inv`) for inputs, composing them through arrows, built-in containers
and derived datatypes. It accepts a named base relation or a full signature
relation after `via` and emits a registered theorem and a simp equation.
You can also supply a `PartialRetraction` instance or register a
`PartialGaloisConn Eq Eq encode decode` with `#derive_transport Old New via conn`.
More general partial connections require domain evidence.
`#register_fast_impl spec fast := proof`
registers a kernel-checked compiler rewrite when both functions have the same
type. The default equality proof is `rfl`.

For a change of inductive carrier, supply two initial polynomial algebras
as `cfg : Transport.AlgConfig A B Old New`. Register the graph with
`#derive_transport Old New via cfg`. For a definition `f := oldAlg.fold step`,
`#lift_def g : New → Result from f via cfg` specializes the same step on
the target algebra. The configuration appears only in the correctness proof.
The dual operation uses `CoalgConfig` and `corec`.
`#assert_no_scar Old toOld ofOld in g g.code` traces kernel types and bodies
and compiled IR calls, reporting a dependency path on failure. Run it in the
defining module so Lean has the full bodies and compiler output available.

## Indexed families and judgments

```lean
import Transport
open Transport.Parametricity

inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α 0
  | cons {n} : α → Vec α n → Vec α (n+1)

#derive_indexed_rel Vec

example {A B : Type} {R : Rel A B} {x : A} {y : B} (h : R x y) :
    Vec.Rel R Eq (.cons x .nil) (.cons y .nil) := by zip
```

The arguments of `Vec.Rel` relate elements and lengths respectively.
Each constructor checks the result indices and relates recursive children.
`rel_index` recovers the length relation. For multiple indices use
`rel_index0`, `rel_index1` and so on. A data index whose type depends on
earlier indices is paired with its prefix in a dependent sum. For example,
the second relation for `(n : Nat) → Fin n → Type` acts on `Σ n, Fin n`.

`rel_comp` combines two proofs sharing a middle value. For direct payloads
and parameter-independent indices, `rel_split` constructs a middle value
at equal indices. There is no general splitting rule for arbitrary index
relations. A length witness alone need not yield a vector of that length
with the required elements. The command supports one family with direct
recursion, including tables with fields of type `Fin n → α`. It rejects
nested recursive fields. Fixed dependent fields use heterogeneous equality.

For a judgment `J` with independent index domains, the final index is the
output. Supply an instance of `J.Rules` for the index relations and target
judgment. Each constructor gets one obligation with simulation hypotheses
for its recursive premises. `J.rel_sim` then builds a related output for
any related inputs. `J.rel_forward` identifies a specified output using
`RightUnique`. Use `J.rel_iff` with rules in both directions and uniqueness
on both sides. `J.rel_total` also constructs representatives of the inputs
given left totality. The target of `rel_sim` can be a separate predicate.

## Coinduction up to compatible relations

Open `Transport.Coinductive` to use `RelFn`, `gfp`, `paco` and `gpaco`.
This library specializes the [generalized parameterized coinduction rules](https://github.com/snu-sf/paco/blob/master/src/gpaco2.v)
to the companion closure. In a proof of `gfp F x y`, start with
`gpaco_init` and apply `gpaco_cofix` to a candidate relation. The new
hypothesis is guarded. Use `gpaco_step` to take a productive step before
closing a recursive goal with `gpaco_done`. Use `gpaco_clo` with a proof of
`Compat F G` to apply an up-to technique.

`bisim_diag`, `bisim_inv` and `bisim_comp` apply to labelled transition
systems. For effectful machines, `machine_context` uses the bind and pure
laws of `MonadRel` and requires a proof that both contexts commute with
transitions. The [examples](tests/IndexedAndCoinductiveTest.lean) transfer
an intrinsic evaluator and prove that a counter emits every natural number
in order using a coinductive hypothesis about just the initial state.

## Reports and CI

Each accepted edit records a `trustTier`. A successful relational transfer is
`certified`. Other repair strategies, including typed coercion edits and proof
search, are marked `tactic`. The declaration reports the final strategy's tier
or `none` when no edit was accepted. All repairs must still re-elaborate.

`reports/<Module>.json` records the worker's command diagnostics and edits.
`census.json` adds cone annotations, the sensitivity partition, ranked clusters and
a top-level `findings` array. `census.md` presents these for review.
`--audit-json PATH` also writes a standalone object containing the same `findings` array.
Each finding has string fields `severity`, `rule`, `decl` and `detail`, matching the
`lean-audit-kit` finding format.

| Severity | Rule | Evidence |
|---|---|---|
| P0 | `ratchet.statement_changed` | A candidate changed or removed a theorem statement. |
| P0 | `ratchet.axiom_widened` | A candidate used a disallowed axiom. |
| P1 | `sensitivity.type_survivor` | An unedited statement still compiles in the change cone. |
| P2 | `cluster.missing_bridge` | A transfer attempt needs the specified relational lemma. |

Following [Maestro](https://arxiv.org/abs/2610.25920), failures preserve local evidence for
coordinating repairs across modules. Ordinary goal clusters use normalized pretty-printed goals
and are heuristic. Parametric clusters group the exact qualified `@[parametric]` signatures
reported by the synthesizer. Their details include the attempted tactic, diagnostic, remaining
goals and proposed signature. Duplicate attempts by one declaration count once. The tool
does not add placeholder proofs for these obligations.

### Checking a missing bridge

The worker recovers typed goals from tactic snapshots. For a term proof it can
temporarily substitute `by skip` to recover the expected type. It closes the
target over its assumptions and their dependencies, expanding local definitions.
The screener reuses results for alpha-equivalent closed propositions within one
run. A changed hypothesis gets a separate check even if the targets print alike.

| `bridge_verdict` | Interpretation |
|---|---|
| `falsified` | Lean's kernel checked a proof of the negated bridge. Inspect the P0 witness before attempting a repair. |
| `plausible` | At least one assignment satisfied all assumptions and the target held on the tested samples. This is not a proof. |
| `vacuous_sample` | No sampled assignment satisfied the assumptions. This does not establish inconsistency. |
| `non_executable` | A type, proposition or reduction was unsupported or exceeded the budget. See `screen_reason`. |

The Markdown report starts with any falsified bridges. In JSON, inspect
`counterexample`, `refutation_checked`, `tested_witnesses` and `closed_bridge_stmt`
on a cluster or its individual `details`. The representative statement uses the
first waiting declaration's assumptions. Check each detail before reusing it.
A diagnostic without a recoverable proposition has a null statement. Use
`theorem` for `lemma` in projects with only Lean core syntax.

For example, replacing a list with its deduplicated form can invalidate
`∀ xs : List Nat, xs.eraseDups.length = xs.length`. The witness `xs := [0, 0]`
exhibits the loss of one element. The library entry point is
`Transport.BridgeFalsify.screenBridge`, which accepts a closed `Lean.Expr` in `MetaM`.

## Build and test

```bash
lake build
lake env lean tests/ParametricityTest.lean
python3 tests/run_tests.py
```

The integration suite makes a temporary fixture copy and uses the repository toolchain.
It includes applied-patch builds, negative ratchet tests and replay of a reported bridge.

[Apache License 2.0](LICENSE)

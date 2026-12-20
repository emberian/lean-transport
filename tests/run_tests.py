#!/usr/bin/env python3
# Licensed under the Apache License, Version 2.0.
"""End-to-end integration test suite for `transport`."""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
FIXTURE_SRC = REPO_ROOT / "tests" / "fixture"
TRANSPORT_BIN = REPO_ROOT / ".lake" / "build" / "bin" / "transport"


def run_cmd(
    args: list[str],
    cwd: Path,
    expect_rc: int | None = 0,
    stdin: str | None = None,
) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        args,
        cwd=str(cwd),
        text=True,
        input=stdin,
        capture_output=True,
    )
    if expect_rc is not None and proc.returncode != expect_rc:
        raise AssertionError(
            f"Command {args} in {cwd} exited with {proc.returncode} (expected {expect_rc})\n"
            f"--- stdout ---\n{proc.stdout}\n--- stderr ---\n{proc.stderr}"
        )
    if cwd == REPO_ROOT and "warning:" in (proc.stdout + proc.stderr).lower():
        raise AssertionError(f"Warnings in {args}\n{proc.stdout}\n{proc.stderr}")
    return proc


def load_census(out_dir: Path) -> dict:
    c = json.loads((out_dir / "census.json").read_text(encoding="utf-8"))
    for f in c["findings"]:
        assert set(f) == {"severity", "rule", "decl", "detail"} and all(
            isinstance(v, str) and v for v in f.values()
        ), f
    return c


def snapshot_sources(root: Path) -> dict[Path, str]:
    saved: dict[Path, str] = {}
    for p in root.rglob("*.lean"):
        if ".lake" not in p.parts:
            saved[p] = p.read_text(encoding="utf-8")
    return saved


def restore_sources(saved: dict[Path, str]) -> None:
    for p, content in saved.items():
        p.write_text(content, encoding="utf-8")


def main() -> int:
    print("[0/10] Building `transport` binary via `lake build`...")
    run_cmd(["lake", "build"], cwd=REPO_ROOT, expect_rc=0)
    assert TRANSPORT_BIN.exists(), f"Missing transport binary at {TRANSPORT_BIN}"

    with tempfile.TemporaryDirectory(prefix="lean-transport-e2e-") as tmp:
        tmp_path = Path(tmp)
        work_root = tmp_path / "fixture"
        shutil.copytree(
            FIXTURE_SRC,
            work_root,
            ignore=shutil.ignore_patterns(".lake", "transport-out", "out"),
        )

        lakefile = work_root / "lakefile.toml"
        lakefile.write_text(lakefile.read_text().replace('"../.."', json.dumps(str(REPO_ROOT))))
        shutil.copyfile(REPO_ROOT / "lean-toolchain", work_root / "lean-toolchain")
        print("[0/10] Building baseline fixture Lake project...")
        run_cmd(["lake", "build"], cwd=work_root, expect_rc=0)
        baseline = snapshot_sources(work_root)

        def transport(
            mode: str, module: str, out: Path, *flags: str, rc: int = 0,
        ) -> dict:
            run_cmd(
                ["lake", "env", str(TRANSPORT_BIN), mode, "--root", ".",
                 "--changed", f"Fixture/{module}.lean", "--out", str(out), *flags],
                cwd=work_root, expect_rc=rc,
            )
            return load_census(out)

        iso = ["--iso", "Nat,Fixture.Rep.Packet,Fixture.Rep.pack,Fixture.Rep.unpack,Fixture.Rep.unpack_pack"]

        # ------------------------------------------------------------------
        # 1. Unedited control (`0 broken`) + companion artifact linkFarm check
        # ------------------------------------------------------------------
        print("[1/10] Testing unedited control (`--no-repair` -> 0 broken + companion linkFarm)...")
        base_artifacts = work_root / ".lake/build/lib/lean/Fixture"
        original = {p: (p.stat().st_mtime_ns, p.stat().st_ino) for p in base_artifacts.glob("Unreached.*")}
        out1 = tmp_path / "out-control"
        c1 = transport("run", "Rep", out1, "--no-repair")
        assert not c1["skipped"]
        assert c1["reached"] == len(c1["modules"]) == 3
        assert not c1["findings"]
        assert all(m["module"] != "Fixture.Unreached" for m in c1["modules"])
        assert not (out1 / "reports" / "Fixture.Unreached.json").exists()
        broken_cnt = sum(
            1
            for m in c1["modules"]
            for r in m["records"]
            if r["status"] in ("broken", "residual")
        )
        assert broken_cnt == 0, f"Control run had {broken_cnt} broken commands"

        # Verify companion artifacts for unreached `module` file `Fixture.Unreached` were symlinked!
        shadow_unreached = out1 / "olean" / "Fixture" / "Unreached"
        for ext in (".olean", ".olean.server", ".olean.private", ".ir", ".ilean"):
            comp = Path(str(shadow_unreached) + ext)
            assert comp.resolve() == (base_artifacts / comp.name).resolve()
            assert comp.is_symlink() and comp.exists(), (
                f"Expected companion symlink {comp.name} in shadow linkFarm"
            )
        print("      PASS: 0 broken commands; all 5 module companion symlinks verified.")

        # ------------------------------------------------------------------
        # 2. Representation change + surgical mid-proof repair + rich containers
        #    + `#guard` / `#guard_msgs` / pin retyping + `transport:gen`
        # ------------------------------------------------------------------
        print("[2/10] Testing representation change + surgical 6-line proof repair + pins + gen...")
        restore_sources(baseline)
        rep_widened = """namespace Fixture.Rep

structure Packet where
  lo : Nat
  tag : Nat
  deriving Repr, DecidableEq

def extent : Nat := 4

def pack (n : Nat) : Packet := { lo := 0 + n, tag := 1 }
def unpack (p : Packet) : Nat := p.lo

theorem unpack_pack (n : Nat) : unpack (pack n) = n := by
  simp [unpack, pack]

def renderSlots : String :=
  String.intercalate "\\n" ((List.range extent).map fun i => s!"def slot{i} : Nat := {i}")

@[irreducible] def CertWitness (m : Nat) : Prop :=
  ∃ r : Nat, r * r + 7 = m

theorem mkCertWitness (n : Nat) : CertWitness (n * n + 7) := by
  unfold CertWitness
  exact ⟨n, rfl⟩

end Fixture.Rep
"""
        (work_root / "Fixture" / "Rep.lean").write_text(rep_widened, encoding="utf-8")

        # First confirm `--no-repair` breaks Downstream declarations.
        out2_before = tmp_path / "out-rep-before"
        c2_before = transport("run", "Rep", out2_before, "--no-repair", rc=1)
        before_broken = [
            r["name"]
            for m in c2_before["modules"]
            for r in m["records"]
            if r["status"] == "broken"
        ]
        assert "Fixture.Downstream.certified_roundtrip" in before_broken, (
            f"Expected certified_roundtrip to break before repair, got {before_broken}"
        )

        # Now run repair with `--iso`!
        out2 = tmp_path / "out-rep-repair"
        c2 = transport("run", "Rep", out2, *iso)
        ds_mod = next(m for m in c2["modules"] if m["module"] == "Fixture.Downstream")
        by_name = {r["name"]: r for r in ds_mod["records"]}

        for decl, strategy in (("send", "iso-embed:"), ("receive", "iso-proj:")):
            rec = by_name["Fixture.Downstream." + decl]
            assert rec["status"] == "repaired" and rec["edits"][0]["strategy"].startswith(strategy), rec

        # Check surgical mid-proof repair on `certified_roundtrip`:
        cert_rec = by_name["Fixture.Downstream.certified_roundtrip"]
        assert cert_rec["trustTier"] == "tactic"
        assert cert_rec["status"] == "repaired", f"Expected repaired, got {cert_rec}"
        assert any(
            e["strategy"].startswith("surgical:") for e in cert_rec["edits"]
        ), f"Expected surgical step strategy, got {cert_rec['edits']}"

        patched_ds = (out2 / "patched" / "Fixture" / "Downstream.lean").read_text(
            encoding="utf-8"
        )
        # Prove outer 6-line structure (`intro n`, `have hw := mkCertWitness n`, `let target`) survived intact!
        assert "  intro n\n  have hw" in patched_ds
        assert "have hw : CertWitness (n * n + 7) := mkCertWitness n" in patched_ds, (
            f"Outer `have hw` structure was destroyed in patched file:\n{patched_ds}"
        )
        assert "let target := n * n + 7" in patched_ds
        assert "refine ⟨target, hw, ?_⟩" in patched_ds

        # Check rich containers (`declValEqns`, `whereDecls`, `structInstField`) all repaired:
        assert by_name["Fixture.Downstream.roundtrip_cases"]["status"] == "repaired"
        assert by_name["Fixture.Downstream.roundtrip_where"]["status"] == "repaired"
        assert "| k + 1 => by" in patched_ds and "helper n\nwhere" in patched_ds
        assert "check := by\n    intro n" in patched_ds
        inst_recs = [
            r for r in ds_mod["records"] if r["kind"] == "instance"
        ]
        assert len(inst_recs) == 1 and inst_recs[0]["status"] == "repaired"

        # Check `#guard`, `#guard_msgs`, concrete-data theorem pin retyping, and `transport:gen`:
        assert by_name["Fixture.Downstream.extent_pin"]["status"] == "retyped"
        retyped_kinds = {
            r["kind"] for r in ds_mod["records"] if r["status"] == "retyped"
        }
        assert {"guardCmd", "guardMsgsCmd", "theorem"}.issubset(retyped_kinds), (
            f"Expected guardCmd, guardMsgsCmd, theorem retyped; got {retyped_kinds}"
        )
        gen_recs = [r for r in ds_mod["records"] if r["kind"] == "transport-gen"]
        assert len(gen_recs) == 1 and gen_recs[0]["status"] == "rewritten"
        assert "def slot3 : Nat := 3" in patched_ds
        print(
            "      PASS: surgical 6-line mid-proof repair preserved `have hw`; "
            "declValEqns/whereDecls/structInstField repaired; #guard/#guard_msgs/pin retyped; transport:gen updated."
        )

        # ------------------------------------------------------------------
        # 3. `transport sensitivity` catching planted `typeSurvivor` vs `refuted`
        # ------------------------------------------------------------------
        print("[3/10] Testing `transport sensitivity` on weakened spec guard (`&& amt > 0` dropped)...")
        restore_sources(baseline)
        weakened_spec = """namespace Fixture.Spec

def checkTransfer (bal amt : Nat) : Bool :=
  amt ≤ bal

def boundedCheck (x : Nat) (cap : Nat := 5) : Bool :=
  x ≤ cap && x > 0

def unrelatedHelper (z : Nat) : Nat := z + 1

end Fixture.Spec
"""
        (work_root / "Fixture" / "Spec.lean").write_text(weakened_spec, encoding="utf-8")
        out3 = tmp_path / "out-sensitivity"
        c3 = transport("sensitivity", "Spec", out3)
        sens = c3["sensitivity"]
        assert "Fixture.Spec.checkTransfer" in sens["delta"]["bodyChanged"], (
            f"Expected checkTransfer in ΔC.bodyChanged, got {sens['delta']}"
        )
        type_survivors = {e["name"] for e in sens["typeSurvivors"]}
        refuted = {e["name"] for e in sens["refuted"]}
        orthogonal = {e["name"] for e in sens["orthogonal"]}

        assert "Fixture.SpecProofs.checkTransfer_le_only" in type_survivors, (
            f"Planted typeSurvivor missed! Got {type_survivors}"
        )
        assert "Fixture.SpecProofs.checkTransfer_pos" in refuted, (
            f"Expected checkTransfer_pos to be refuted, got {refuted}"
        )
        assert "Fixture.SpecProofs.unrelatedHelper_pos" in orthogonal, (
            f"Expected unrelatedHelper_pos to be orthogonal, got {orthogonal}"
        )
        md3 = (out3 / "census.md").read_text(encoding="utf-8")
        assert "SPEC-SENSITIVITY ALARM" in md3 and "checkTransfer_le_only" in md3
        print(
            "      PASS: `transport sensitivity` caught `checkTransfer_le_only` as typeSurvivor "
            "while classifying `checkTransfer_pos` as refuted and `unrelatedHelper_pos` as orthogonal."
        )

        # ------------------------------------------------------------------
        # 4. Kernel Statement & Axiom Ratchet rejecting axiom widening & type mutation
        # ------------------------------------------------------------------
        print("[4/10] Testing Kernel Statement & Axiom Ratchet rejecting dishonest candidates...")
        restore_sources(baseline)
        ratchet_spec = """namespace Fixture.Spec

def checkTransfer (bal amt : Nat) : Bool :=
  amt ≤ bal && amt != 1

def boundedCheck (x : Nat) (cap : Nat := 3) : Bool :=
  x > 0 && x ≤ cap

def unrelatedHelper (z : Nat) : Nat := z + 1

end Fixture.Spec
"""
        (work_root / "Fixture" / "Spec.lean").write_text(ratchet_spec, encoding="utf-8")
        out4 = tmp_path / "out-ratchet"
        c4 = transport("run", "Spec", out4, "--tactic", "apply unverifiedOracle", rc=1)
        p0 = {(f["rule"], f["decl"]) for f in c4["findings"] if f["severity"] == "P0"}
        assert ("ratchet.statement_changed", "Fixture.RatchetTarget.bounded_five_claim") in p0, p0
        assert ("ratchet.axiom_widened", "Fixture.RatchetTarget.strict_pos_claim") in p0, p0
        rt_mod = next(
            m for m in c4["modules"] if m["module"] == "Fixture.RatchetTarget"
        )
        rt_by_name = {r["name"]: r for r in rt_mod["records"]}

        ax_rec = rt_by_name["Fixture.RatchetTarget.strict_pos_claim"]
        assert ax_rec["status"] == "residual", (
            f"Axiom-widening repair should have been rejected! Got {ax_rec}"
        )
        assert any(
            "widened axioms" in rej and "unverifiedOracle" in rej
            for rej in ax_rec["ratchetRejections"]
        ), f"Expected axiom-widening rejection reason, got {ax_rec['ratchetRejections']}"

        ty_rec = rt_by_name["Fixture.RatchetTarget.bounded_five_claim"]
        assert ty_rec["status"] == "residual", (
            f"Type-mutating repair should have been rejected! Got {ty_rec}"
        )
        assert any(
            "mutated kernel statement type" in rej
            for rej in ty_rec["ratchetRejections"]
        ), f"Expected type-mutation rejection reason, got {ty_rec['ratchetRejections']}"
        print(
            "      PASS: Ratchet rejected both axiom-widening (`unverifiedOracle`) "
            "and silent kernel `Expr` statement-type drift (`boundedCheck` optParam mutation)."
        )

        # ------------------------------------------------------------------
        # 5. Maestro-Style Residual Goal Clustering (3 theorems -> 1 cluster)
        # ------------------------------------------------------------------
        print("[5/10] Testing Maestro-style residual goal clustering across modules...")
        restore_sources(baseline)
        broken_cluster_base = """namespace Fixture.ClusterBase

@[irreducible] def normalize (x : Nat) : Nat := x + 1

end Fixture.ClusterBase
"""
        (work_root / "Fixture" / "ClusterBase.lean").write_text(
            broken_cluster_base, encoding="utf-8"
        )
        out5 = tmp_path / "out-cluster"
        c5 = transport("run", "ClusterBase", out5, rc=1)
        clusters = c5["clusters"]
        assert len(clusters) == 1, (
            f"Expected 3 broken theorems to collapse onto 1 goal cluster, got {clusters}"
        )
        top = clusters[0]
        assert top["count"] == 3, f"Expected cluster count 3, got {top}"
        assert top["signature"] == "⊢ normalize v1 = v1", (
            f"Expected alpha-canonical signature '⊢ normalize v1 = v1', got {top['signature']}"
        )
        waiting = " ".join(top["waiting"])
        for expected_decl in (
            "Fixture.ClusterA:Fixture.ClusterA.norm_id_alpha@",
            "Fixture.ClusterA:Fixture.ClusterA.norm_id_beta@",
            "Fixture.ClusterB:Fixture.ClusterB.norm_id_gamma@",
        ):
            assert expected_decl in waiting, (
                f"Missing {expected_decl} in cluster waiting list: {top['waiting']}"
            )
        md5 = (out5 / "census.md").read_text(encoding="utf-8")
        assert "## Missing-Bridge-Lemma Clusters" in md5 and "⊢ normalize v1 = v1" in md5
        print(
            f"      PASS: Grouped 3 broken downstream theorems across 2 modules onto 1 cluster `{top['signature']}`."
        )

        assert all((p.stat().st_mtime_ns, p.stat().st_ino) == meta for p, meta in original.items())

        # Verify `--apply` + full `lake build` on repaired Scenario 2 tree, plus ParametricityTest.
        restore_sources(baseline)
        (work_root / "Fixture" / "Rep.lean").write_text(rep_widened, encoding="utf-8")
        transport("run", "Rep", tmp_path / "out-apply", "--apply", *iso)
        run_cmd(["lake", "build"], cwd=work_root, expect_rc=0)
        print("      PASS: `--apply` + `lake build` on repaired fixture tree compiled 100% green.")

        print("[6/10] Testing polarity through nested Prop definitions and the CI gate...")
        preds = work_root / "Fixture/Predicates.lean"
        proofs = work_root / "Fixture/PredicateProofs.lean"
        for trigger, old, new in [
            ("helperGuard", "n > 0 ∧ n ≤ 5", "n ≤ 5"),
            ("Spec", "helperGuard n ∧ n ≤ 10", "True ∧ n ≤ 10"),
        ]:
            restore_sources(baseline)
            preds.write_text(baseline[preds].replace(old, new))
            proofs.write_text(baseline[proofs].replace(
                "via_name : True := trivial", "via_name : True := missingProof"
            ))
            out = tmp_path / "out-predicates"
            audit = out / "ci" / "findings.json"
            c = transport("sensitivity", "Predicates", out, "--fail-on-survivors",
                          "--audit-json", str(audit), rc=1)
            sens = c["sensitivity"]
            root = "Fixture.Predicates." + trigger
            assert sens["delta"]["bodyChanged"] == [root], sens["delta"]
            hits = {e["name"].split(".")[-1]: e for e in sens["typeSurvivors"]}
            assert set(hits) == {"foo_sound", "foo_one", "double_flip", "both"}, hits
            for name, hit in hits.items():
                assert hit["inTypeCone"] and hit["triggers"] == [root], hit
                assert hit["positiveTriggers"] == ([] if name == "foo_sound" else [root]), hit
                assert hit["negativeTriggers"] == ([root] if name in {"foo_sound", "both"} else []), hit
            for category, name in [("proofSurvivors", "proof_only"), ("orthogonal", "unrelated"),
                                   ("collateral", "via_name")]:
                assert [e["name"] for e in sens[category]] == ["Fixture.PredicateProofs." + name], sens
            assert json.loads(audit.read_text()) == {"findings": c["findings"]}
            assert {f["decl"] for f in c["findings"]} == {e["name"] for e in hits.values()}
            assert all(f["severity"] == "P1" and f["rule"] == "sensitivity.type_survivor"
                       and root in f["detail"] for f in c["findings"])
        print("      PASS: both mutations revealed the guard, including double negation and iff.")

        print("[7/10] Rejecting sorry, imported axiom drift and a direct statement rewrite...")
        restore_sources(baseline)
        rules = work_root / "Fixture/Rules.lean"
        checks = work_root / "Fixture/RuleChecks.lean"
        rules.write_text(baseline[rules].replace(":= True", ":= False\naxiom newTrust : Contract")
                         .replace(":= trivial", ":= newTrust"))
        broken = baseline[checks].replace("exact certificate", "exact obsolete")
        checks.write_text(broken)
        c7 = transport("run", "Rules", tmp_path / "out-rules", "--apply",
                       "--rename", "obsolete=certificate", "--rewrite", "Contract ==> True",
                       "--tactic", "exact certificate", "--tactic", "sorry", rc=1)
        checks_mod = next(m for m in c7["modules"] if m["module"] == "Fixture.RuleChecks")
        records = checks_mod["records"]
        assert checks.read_text() == broken and not checks_mod["patched"], checks_mod
        for rec in records:
            assert rec["status"] == "residual" and not rec["edits"], rec
            assert any("sorryAx" in r for r in rec["ratchetRejections"]), rec
        assert any("newTrust" in r for r in records[0]["ratchetRejections"]), records[0]
        assert any("rewrite" in r and "mutated kernel statement" in r
                   for r in records[1]["ratchetRejections"]), records[1]
        print("      PASS: no rejected edit leaked into the applied source.")

        print("[8/10] Clustering an exact missing bridge across two modules...")
        restore_sources(baseline)
        model = work_root / "Fixture/Model.lean"
        bridges = work_root / "Fixture/Bridges.lean"
        model.write_text(baseline[model].replace(
            "def readBox (b : Box) := b.value + 1",
            "@[irreducible] def readBox (b : Box) := 1 + b.value",
        ))
        bridges.write_text(baseline[bridges].split("@[parametric]")[0] + "end Fixture.Bridges\n")
        rel = ["--rel", "Fixture.Bridges:Fixture.Bridges.Matches", "--lemma", "Fixture.Model.positive"]
        invalid = run_cmd(["lake", "env", str(TRANSPORT_BIN), "run", "--changed", "Fixture/Model.lean",
                           "--rel", rel[1]], cwd=work_root, expect_rc=2)
        assert "--lemma" in invalid.stderr
        out8 = tmp_path / "out-bridge"
        c8 = transport("run", "Model", out8, *rel, rc=1)
        cluster, = [cl for cl in c8["clusters"] if cl["kind"] == "parametric"]
        signature = cluster["signature"]
        assert cluster["bridge_verdict"] == "plausible" and cluster["tested_witnesses"] > 0, cluster
        assert cluster["closed_bridge_stmt"].endswith(signature.split(" : ", 1)[1]), cluster
        assert signature == (
            "@[parametric] theorem score_readBox_rel : Transport.Parametricity.Rel.arr "
            "Fixture.Bridges.Matches Eq Fixture.Model.score Fixture.Model.readBox"
        ), cluster
        targets = {f"Fixture.Transfer{mod}.read_pos" for mod in "AB"}
        assert cluster["count"] == 2 and {d["name"] for d in cluster["details"]} == targets
        for d in cluster["details"]:
            attempt, = d["transferFailures"]
            assert "transport_parametric" in attempt["tactic"] and attempt["missingBridges"] == [signature]
            assert d["remaining_goals"] and d["failure_scope"] == "local", d
            assert d["repair_proposal"] == signature and d["detail"], d
        assert signature in (out8 / "census.md").read_text()
        assert {f["decl"] for f in c8["findings"] if f["severity"] == "P2"
                and f["rule"] == "cluster.missing_bridge" and f["detail"] == signature} == targets
        print("      PASS: one precise signature for both waiting theorems.")

        print("[9/10] Replaying the emitted bridge via run, standalone worker and Lake...")
        # Supply a proof for exactly the suggested statement, without hand-editing it.
        bridges.write_text(bridges.read_text().replace("end Fixture.Bridges", signature + """ := by
  intro n b h
  change n = b.value at h
  unfold score readBox
  omega

end Fixture.Bridges"""))
        out9 = tmp_path / "out-transfer"
        c9 = transport("run", "Model", out9, "--apply", *rel)
        transfers = [r for m in c9["modules"] for r in m["records"] if r["name"] in targets]
        assert len(transfers) == 2 and not c9["clusters"], c9
        for rec in transfers:
            assert rec["status"] == "repaired" and "parametric:" in rec["edits"][0]["strategy"], rec
            assert rec["trustTier"] == rec["edits"][0]["trustTier"] == "certified", rec
            assert rec["inTypeCone"] and rec["sensitivity"] is None, rec
        target = work_root / "Fixture/TransferA.lean"
        patched = target.read_text()
        assert "import Fixture.Bridges" in patched and "transport_parametric" in patched
        run_cmd(["lake", "build"], cwd=work_root)
        # Re-run standalone on the original broken text with fresh upstream artifacts.
        target.write_text(baseline[target])
        report = tmp_path / "worker.json"
        standalone = tmp_path / "WorkerPatch.lean"
        run_cmd(["lake", "env", str(TRANSPORT_BIN), "worker", "Fixture.TransferA",
                 str(target), str(tmp_path / "Worker.olean"), str(report), str(standalone),
                 *rel], cwd=work_root)
        rec, = json.loads(report.read_text())["records"]
        assert rec["status"] == "repaired" and "parametric:" in rec["edits"][0]["strategy"], rec
        assert rec["trustTier"] == rec["edits"][0]["trustTier"] == "certified", rec
        assert standalone.read_text() == patched
        target.write_text(patched)
        audited = run_cmd(["lake", "env", "lean", "--stdin"], cwd=work_root,
                          stdin="import Fixture.TransferA\n#print axioms Fixture.TransferA.read_pos\n")
        assert "sorryAx" not in audited.stdout and "read_pos" in audited.stdout
        print("      PASS: applied and standalone patches agree and compile without sorry.")

        print("[extra] Checking type-directed iso edits and projections...")
        typed = tmp_path / "Typed.lean"
        typed.write_text("""structure Packet where
  value : Nat
theorem sectionLaw (x : Nat) : (Packet.mk x).value = x := rfl
structure Batch where
  items : List Nat
def send (x : Nat) : Packet := x
def receive (x : Packet) : Nat := x
def incoming (x : Option Packet) : Option Nat := x
def outgoing (x : List Nat) : List Packet := x
def items (batch : Batch) : List Packet := batch.items
def count (batch : Batch) := List.length (α := Packet) batch.items
def nested (x : Except Nat (Array Packet)) : Except Nat (Array Nat) := x
def bad (x : String) : Packet := x
""")
        report = tmp_path / "typed.json"
        patch = tmp_path / "TypedPatched.lean"
        checked = run_cmd(["lake", "env", str(TRANSPORT_BIN), "worker", "Typed",
                           str(typed), str(tmp_path / "Typed.olean"), str(report), str(patch),
                           "--iso", "Nat,Packet,Packet.mk,Packet.value,sectionLaw"], cwd=work_root)
        assert "backtrace:" not in checked.stderr, checked.stderr
        rows = {r["name"]: r for r in json.loads(report.read_text())["records"]}
        for name, conversion in [("send", "Packet.mk"), ("receive", "Packet.value"),
                                 ("incoming", "Option.map Packet.value"),
                                 ("outgoing", "List.map Packet.mk"),
                                 ("items", "List.map Packet.mk"), ("count", "List.map Packet.mk"),
                                 ("nested", "Except.map (Array.map Packet.value)")]:
            row = rows[name]
            assert row["status"] == "repaired" and row["trustTier"] == "tactic", row
            edit, = row["edits"]
            assert edit["trustTier"] == "tactic" and conversion in edit["new"], row
            assert edit["old"] == ("batch.items" if name in {"count", "items"} else "x"), row
        assert rows["bad"]["status"] == "residual" and not rows["bad"]["edits"]
        run_cmd(["lake", "env", "lean", "--stdin"], cwd=work_root,
                stdin=patch.read_text().split("def bad")[0])

        print("[extra] Screening true and false bridges after duplicate removal...")
        bridge = work_root / "Fixture/ScreenBase.lean"
        bridge.write_text("""namespace Fixture.Screen
def echo (xs : List Nat) := xs
def compact (xs : List Nat) := xs
end Fixture.Screen
""")
        (work_root / "Fixture/ScreenA.lean").write_text("""import Fixture.ScreenBase
open Fixture.Screen
theorem echo_ok (xs : List Nat) : echo xs = xs := by rfl
theorem length_ok : ∀ _unused : Nat, ∀ ys : List Nat, (compact ys).length = ys.length := by
  intro junk ys
  let xs := ys
  change (compact xs).length = xs.length
  try rfl
theorem guarded (xs : List Nat) (_h : False) : (compact xs).length = xs.length := by rfl
""")
        (work_root / "Fixture/ScreenB.lean").write_text("""import Fixture.ScreenBase
open Fixture.Screen
theorem also_ok (items : List Nat) : echo items = items := rfl
theorem by_tactic (items : List Nat) : echo items = items := by rfl
theorem another_length (items : List Nat) : (compact items).length = items.length := by rfl
""")
        run_cmd(["lake", "build", "Fixture.ScreenA", "Fixture.ScreenB"], cwd=work_root)
        bridge.write_text("""namespace Fixture.Screen
@[irreducible] def echo (xs : List Nat) := xs.reverse.reverse
@[irreducible] def compact (xs : List Nat) := xs.eraseDups
end Fixture.Screen
""")
        for mode, flags in [("broken", ["--no-repair"]), ("residual", [])]:
            out = tmp_path / ("out-screen-" + mode)
            c = transport("run", "ScreenBase", out, *flags, rc=1)
            bad, good, *other = c["clusters"]
            assert bad["rank"] == 1 and bad["count"] == 2 and good["count"] == 3
            assert bad["bridge_verdict"] == "falsified" and bad["refutation_checked"], bad
            assert bad["counterexample"] == "ys := [0, 0]", bad
            assert bad["closed_bridge_stmt"] == (
                "lemma missing_bridge_1 : ∀ (ys : List Nat), "
                "List.length (Fixture.Screen.compact ys) = List.length ys"
            ), bad
            assert {d["counterexample"] for d in bad["details"]} == {
                "ys := [0, 0]", "items := [0, 0]"
            }
            assert all(d["refutation_checked"] and d["status"] == mode for d in bad["details"])
            assert good["bridge_verdict"] == "plausible" and good["tested_witnesses"] > 0, good
            assert good["counterexample"] is None and not good["refutation_checked"]
            assert good["closed_bridge_stmt"] == (
                "lemma missing_bridge_2 : ∀ (xs : List Nat), Fixture.Screen.echo xs = xs"
            ), good
            if mode == "broken":
                guarded, = other
                assert guarded["signature"] == bad["signature"]
                assert guarded["bridge_verdict"] == "vacuous_sample"
                assert "False →" in guarded["closed_bridge_stmt"]
                assert guarded["tested_witnesses"] == 0 and guarded["counterexample"] is None
            rows = {r["name"]: r for m in c["modules"] for r in m["records"]}
            assert rows["length_ok"]["bridgeGoals"][0]["source"] == "goalsAfter"
            assert rows["also_ok"]["bridgeGoals"][0]["source"] == "probe"
            md = (out / "census.md").read_text()
            assert md.index("P0") < md.index("Spec-Sensitivity Analysis")
            assert "FALSIFIED" in md and "ys := [0, 0]" in md and "kernel checked" in md
            assert f"PLAUSIBLE ({good['tested_witnesses']} witnesses)" in md
            assert bad["closed_bridge_stmt"] in md and good["closed_bridge_stmt"] in md
        # Replay both types against the changed definitions using Lean core syntax.
        core_stmt, = [line for line in md.splitlines() if line.startswith("theorem missing_bridge_2 ")]
        replay = bridge.read_text() + core_stmt
        replay += " := by intro xs; unfold Fixture.Screen.echo; simp\n"
        replay += "example : ¬ (" + bad["closed_bridge_stmt"].split(" : ", 1)[1] + ") := by\n"
        replay += "  intro h\n  have := h [0, 0]\n  unfold Fixture.Screen.compact at this\n"
        replay += "  exact (by decide : ¬ (1 = 2)) this\n"
        run_cmd(["lake", "env", "lean", "--stdin"], cwd=work_root, stdin=replay)
        print("      PASS: replayed the true bridge and refuted the false one.")

        print("[10/10] Checking transitive import failure and shadow reuse...")
        rep = work_root / "Fixture/Rep.lean"
        rep.write_text("import Fixture.DoesNotExist\n" + rep.read_text())
        failed = transport("run", "Rep", out1, "--no-repair", rc=1)
        assert failed["reached"] == 3 and len(failed["modules"]) == 1, failed
        assert failed["modules"][0]["headerError"]
        assert failed["skipped"] == ["Fixture", "Fixture.Downstream"], failed
        assert not failed["sensitivity"]["delta"]["deleted"]
        assert not (out1 / "olean/Fixture/Downstream.olean").exists()
        assert not (out1 / "olean/Fixture.olean").exists()
        assert not (out1 / "reports/Fixture.Downstream.json").exists()
        target.write_text("import Fixture.DoesNotExist\n" + patched)
        failure = transport("sensitivity", "TransferA", out1, rc=1)
        assert failure["reached"] == 1 and failure["modules"][0]["headerError"]
        print("      PASS: stale artifacts could not hide a missing import.")

    print("[extra] Checking typed bridge screening and refutations...")
    run_cmd(["lake", "env", "lean", "tests/BridgeFalsifyTest.lean"], cwd=REPO_ROOT)

    print("[extra] Checking monadic refinement, program synthesis and proof axioms...")
    checked = run_cmd(["lake", "env", "lean", "tests/MonadAndAutorefTest.lean"], cwd=REPO_ROOT)
    assert "writeAll_writeSynth_rel" in checked.stdout and "replacePass" in checked.stdout
    assert not any(ax in checked.stdout for ax in ("sorryAx", "Classical.choice")), checked.stdout

    param_test = REPO_ROOT / "tests" / "ParametricityTest.lean"
    assert param_test.exists()
    print("[extra] Verifying `tests/ParametricityTest.lean`...")
    run_cmd(["lake", "env", "lean", str(param_test)], cwd=REPO_ROOT, expect_rc=0)
    print("      PASS: `tests/ParametricityTest.lean` verified.")

    print("[extra] Checking equational unification, search and one-sided transfer...")
    checked = run_cmd(["lake", "env", "lean", "tests/EUnifAndTransferTest.lean"], cwd=REPO_ROOT)
    assert "[OK] Transfer and search axioms" in checked.stdout, checked.stdout
    assert "sorryAx" not in checked.stdout and "uses `sorry`" not in checked.stdout
    print("      PASS: proof search and transfer verified.")

    print("[extra] Checking datatype derivation, lifting and dependency guards...")
    checked = run_cmd(["lake", "env", "lean", "tests/BnfAndLiftTest.lean"], cwd=REPO_ROOT)
    assert "[OK] Datatype and lifting axioms" in checked.stdout, checked.stdout
    assert "sorryAx" not in checked.stdout and "uses `sorry`" not in checked.stdout

    print("[extra] Checking indexed transport and choice-free coinduction...")
    checked = run_cmd(["lake", "env", "lean", "tests/IndexedAndCoinductiveTest.lean"], cwd=REPO_ROOT)
    audit = checked.stdout + checked.stderr
    for name in ("Vec.rel_comp", "HasType.rel_iff", "Step.rel_sim", "gpaco_cofix",
                 "streamEquiv", "divergingSimulation", "evalTransfer"):
        assert name in audit, audit
    assert not any(ax in audit for ax in ("sorryAx", "Classical.choice")), audit

    print("\nALL 10 END-TO-END TRANSPORT SUITES PASSED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())

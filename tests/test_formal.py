from __future__ import annotations

import os
import json
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest
from contextlib import contextmanager
from collections.abc import Iterator


ROOT = Path(__file__).resolve().parents[1]
CHECK = ROOT / "scripts" / "check_formal.py"


FAKE_LAKE = r'''#!/usr/bin/env python3
import os
import sys

args = sys.argv[1:]
log = os.environ.get("FAKE_LAKE_LOG")
if log:
    with open(log, "a", encoding="utf-8") as handle:
        handle.write(" ".join(args) + "\n")
if os.environ.get("FAKE_LAKE_MODE") == "fail-build" and args == ["build"]:
    print("simulated build failure")
    raise SystemExit(7)
if args == ["env", "lean", "--version"]:
    print("Lean (version " + os.environ.get("FAKE_LEAN_VERSION", "4.33.1") + ")")
elif args == ["env", "lean", "-DwarningAsError=true", "Contracts.lean"]:
    if os.environ.get("FAKE_LAKE_MODE") == "wrong-statement":
        raise SystemExit(3)
elif args == ["env", "lean", "AxiomAudit.lean"]:
    if os.environ.get("FAKE_LAKE_MODE") != "no-sweep":
        print("project declarations checked: 120")
    mode = os.environ.get("FAKE_LAKE_MODE")
    if mode != "missing-origin":
        source = {"wrong-origin": "Other", "shared": "FrontierResearch.Shared"}.get(mode, "FrontierResearch")
        print("origin FrontierResearch.infrastructure_smoke", source)
    if mode == "unexpected-axiom":
        print("'FrontierResearch.infrastructure_smoke' depends on axioms: [propext]")
    elif os.environ.get("FAKE_LAKE_MODE") == "sorry-axiom":
        print("'FrontierResearch.infrastructure_smoke' depends on axioms: [sorryAx]")
    elif os.environ.get("FAKE_LAKE_MODE") == "second-module":
        print("'FrontierResearch.infrastructure_smoke' does not depend on any axioms")
        print("origin ExtraModule.infrastructure_smoke ExtraModule")
        print("'ExtraModule.infrastructure_smoke' does not depend on any axioms")
    else:
        print("'FrontierResearch.infrastructure_smoke' does not depend on any axioms")
elif args == ["env", "leanchecker", "--fresh", "--verbose", "FrontierResearch"]:
    if os.environ.get("FAKE_LAKE_MODE") != "no-replay":
        print("replaying FrontierResearch with --fresh")
elif args == ["build"]:
    pass
else:
    print("unexpected fake lake command", args, file=sys.stderr)
    raise SystemExit(8)
'''


class FormalCheckTests(unittest.TestCase):
    @contextmanager
    def fixture(self, *, lake_mode: str = "", lean_version: str = "4.33.1") -> Iterator[tuple[Path, dict[str, str]]]:
        temporary = tempfile.TemporaryDirectory()
        root = Path(temporary.name)
        (root / "scripts").mkdir()
        (root / "formal").mkdir()
        shutil.copy2(CHECK, root / "scripts" / "check_formal.py")
        for name in (
            "AxiomAudit.lean",
            "Contracts.lean",
            "FrontierResearch.lean",
            "audit.json",
            "lakefile.toml",
            "lake-manifest.json",
            "lean-toolchain",
        ):
            shutil.copy2(ROOT / "formal" / name, root / "formal" / name)
        # Fake Lake simulates a single declaration, independent of the research inventory.
        (root / "formal" / "audit.json").write_text(json.dumps({
            "version": 1,
            "declarations": [{"name": "FrontierResearch.infrastructure_smoke",
                              "module": "FrontierResearch", "allowed_axioms": []}],
        }))
        fake_bin = root / "fake-bin"
        fake_bin.mkdir()
        lake = fake_bin / "lake"
        lake.write_text(FAKE_LAKE, encoding="utf-8")
        lake.chmod(lake.stat().st_mode | stat.S_IXUSR)
        lean = fake_bin / "lean"
        lean.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        lean.chmod(lean.stat().st_mode | stat.S_IXUSR)
        environment = os.environ.copy()
        environment["PATH"] = str(fake_bin) + os.pathsep + environment.get("PATH", "")
        environment["FAKE_LAKE_MODE"] = lake_mode
        environment["FAKE_LEAN_VERSION"] = lean_version
        try:
            yield root, environment
        finally:
            temporary.cleanup()

    def run_check(self, root: Path, environment: dict[str, str]) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, str(root / "scripts" / "check_formal.py")],
            cwd=root,
            env=environment,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            check=False,
        )

    def test_passes_with_isolated_fake_toolchain_and_runs_kernel_checker(self) -> None:
        with self.fixture() as (root, environment):
            log = root / "lake.log"
            environment["FAKE_LAKE_LOG"] = str(log)
            result = self.run_check(root, environment)
            self.assertEqual(result.returncode, 0, result.stdout)
            self.assertIn("kernel replay", result.stdout)
            self.assertIn("env leanchecker --fresh --verbose FrontierResearch", log.read_text(encoding="utf-8"))

    def test_rejects_an_unpinned_toolchain_without_touching_checkout(self) -> None:
        with self.fixture() as (root, environment):
            toolchain = root / "formal" / "lean-toolchain"
            toolchain.write_text("uncontrolled\n", encoding="utf-8")
            result = self.run_check(root, environment)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("must pin v4.33.1", result.stdout)

    def test_rejects_missing_lake(self) -> None:
        with self.fixture() as (root, environment):
            environment["PATH"] = str(root / "fake-bin") + os.pathsep + "/usr/bin"
            (root / "fake-bin" / "lake").unlink()
            result = self.run_check(root, environment)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("lake is required", result.stdout)

    def test_rejects_runtime_version_mismatch(self) -> None:
        with self.fixture(lean_version="4.32.0") as (root, environment):
            result = self.run_check(root, environment)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("runtime Lean version mismatch", result.stdout)

    def test_rejects_runtime_release_candidate(self) -> None:
        with self.fixture(lean_version="4.33.1-rc1") as (root, environment):
            result = self.run_check(root, environment)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("runtime Lean version mismatch", result.stdout)

    def test_rejects_build_command_failure(self) -> None:
        with self.fixture(lake_mode="fail-build") as (root, environment):
            result = self.run_check(root, environment)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("command failed (7): lake build", result.stdout)

    def test_rejects_unexpected_axiom(self) -> None:
        with self.fixture(lake_mode="unexpected-axiom") as (root, environment):
            result = self.run_check(root, environment)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("axiom audit failed", result.stdout)

    def test_checks_multiple_origins_and_replays_once(self) -> None:
        with self.fixture(lake_mode="second-module") as (root, environment):
            (root / "formal" / "ExtraModule.lean").write_text(
                "theorem ExtraModule.infrastructure_smoke (p : Prop) : p → p := id\n",
                encoding="utf-8",
            )
            audit_path = root / "formal" / "audit.json"
            inventory = json.loads(audit_path.read_text(encoding="utf-8"))
            inventory["declarations"].append(
                {
                    "name": "ExtraModule.infrastructure_smoke",
                    "module": "ExtraModule",
                    "allowed_axioms": [],
                }
            )
            audit_path.write_text(json.dumps(inventory), encoding="utf-8")
            log = root / "lake.log"
            environment["FAKE_LAKE_LOG"] = str(log)
            result = self.run_check(root, environment)
            self.assertEqual(result.returncode, 0, result.stdout)
            commands = log.read_text(encoding="utf-8")
            self.assertEqual(commands.count("env leanchecker --fresh --verbose FrontierResearch"), 1)

    def test_rejects_regressions_in_the_public_check_and_replay(self) -> None:
        for mode, message in (("wrong-statement", "Contracts.lean"),
                              ("no-replay", "missing fresh kernel replay"),
                              ("no-sweep", "missing project-wide axiom check")):
            with self.subTest(mode=mode), self.fixture(lake_mode=mode) as (root, environment):
                result = self.run_check(root, environment)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(message, result.stdout)

    def test_rejects_unlisted_module(self) -> None:
        with self.fixture() as (root, environment):
            source = root / "formal" / "FrontierResearch" / "Hidden.lean"
            source.parent.mkdir()
            source.write_text("theorem hidden : True := trivial\n")
            result = self.run_check(root, environment)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("modules missing from audit inventory", result.stdout)

    def test_new_axiom_cannot_be_allowlisted(self) -> None:
        with self.fixture() as (root, environment):
            path = root / "formal" / "audit.json"
            inventory = json.loads(path.read_text())
            inventory["declarations"][0]["allowed_axioms"] = ["Unproved.lemma"]
            path.write_text(json.dumps(inventory))
            result = self.run_check(root, environment)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("nonstandard axioms", result.stdout)

    def test_checks_origin_even_when_the_namespace_matches(self) -> None:
        for mode in ("wrong-origin", "missing-origin"):
            with self.subTest(mode=mode), self.fixture(lake_mode=mode) as (root, environment):
                result = self.run_check(root, environment)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("module audit failed", result.stdout)

    def test_shared_namespace_uses_the_defining_module(self) -> None:
        with self.fixture(lake_mode="shared") as (root, environment):
            source = root / "formal" / "FrontierResearch" / "Shared.lean"
            source.parent.mkdir()
            source.write_text("theorem FrontierResearch.infrastructure_smoke : True := trivial\n")
            path = root / "formal" / "audit.json"
            inventory = json.loads(path.read_text())
            inventory["declarations"][0]["module"] = "FrontierResearch.Shared"
            path.write_text(json.dumps(inventory))
            log = root / "lake.log"
            environment["FAKE_LAKE_LOG"] = str(log)
            result = self.run_check(root, environment)
            self.assertEqual(result.returncode, 0, result.stdout)
            self.assertIn("env leanchecker --fresh --verbose FrontierResearch", log.read_text())

    def test_sorry_axiom_cannot_be_allowlisted(self) -> None:
        with self.fixture(lake_mode="sorry-axiom") as (root, environment):
            audit_path = root / "formal" / "audit.json"
            inventory = json.loads(audit_path.read_text(encoding="utf-8"))
            inventory["declarations"][0]["allowed_axioms"] = ["sorryAx"]
            audit_path.write_text(json.dumps(inventory), encoding="utf-8")
            result = self.run_check(root, environment)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("sorryAx cannot be allowlisted", result.stdout)


if __name__ == "__main__":
    unittest.main()

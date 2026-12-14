"""Guard the reading routes, independently of the mathematical checks in Lean."""
from __future__ import annotations

import json
from pathlib import Path
import re
import unittest


ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"


def imports(entry: str) -> set[str]:
    """Project modules reachable from one entry, including that entry."""
    seen = set()
    pending = [entry]
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        source = FORMAL / "FrontierResearch" / (module.replace(".", "/") + ".lean")
        pending.extend(re.findall(r"^import FrontierResearch\.([\w.]+)", source.read_text(), re.M))
    return seen


class FiniteProofTests(unittest.TestCase):
    def test_claim_table(self):
        declarations = json.loads((FORMAL / "audit.json").read_text())["declarations"]
        inventory = {d["name"]: d["module"] for d in declarations}
        rows = [row for row in (ROOT / "README.md").read_text().splitlines()
                if row.startswith("|") and "sh scripts/replay.sh " in row]
        routes = set()
        for row in rows:
            with self.subTest(row=row):
                self.assertIn("(output/pdf/", row)
                link = re.search(r"\[`([\w.]+)`\]\((formal/[^)#]+\.lean)#L(\d+)\)", row)
                self.assertIsNotNone(link)
                name, source, line = link.groups()
                module = inventory["FrontierResearch." + name]
                self.assertEqual(source, "formal/" + module.replace(".", "/") + ".lean")
                self.assertIn("`sh scripts/replay.sh " + module.removeprefix("FrontierResearch.") + "`", row)
                target = (ROOT / source).read_text().splitlines()[int(line) - 1]
                self.assertRegex(target, r"^theorem " + re.escape(name.split(".")[-1]) + r"\b")
                routes.add(name)
        self.assertTrue({"HR.hr_all", "Tarski.sc_iff", "Family.reduction",
                         "Computability.restricted_undecidable", "Computability.restricted_neg",
                         "Recognition.search_iff", "Compiler.all_positive"} <= routes)

    def test_finite_routes_do_not_need_recursive_theories(self):
        for entry in ("HR", "Tarski.Validity", "Compiler.FiniteResults",
                      "Family.Boundary", "Family.Reverse"):
            with self.subTest(entry=entry):
                self.assertFalse({m for m in imports(entry)
                                  if m.startswith(("Recursive.", "Regular", "OneAtom.", "TwoNames."))})

    def test_separate_proof_directions(self):
        self.assertNotIn("Family.Markers", imports("Family.Synchronized"))
        self.assertNotIn("Family.Saturate", imports("Computability.FiniteTypes"))
        self.assertNotIn("Computability.Query", imports("Compiler.Finite"))
        self.assertNotIn("Compiler.Indexed", imports("Computability.Finite"))

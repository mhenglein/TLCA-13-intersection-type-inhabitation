"""Check the publication set and reproducible source archive without a TeX install."""
from hashlib import sha256
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile

from scripts import build_papers as papers


class PaperTests(unittest.TestCase):
    def test_edition(self):
        root = papers.ROOT
        texts = {p.stem: p.read_text() for p in (root / "paper").glob("*.tex")}
        published = {p.stem for p in (root / "output/pdf").glob("*.pdf")}
        self.assertEqual(set(texts), published)
        parts = re.findall(r"\\articlepart\{(\w+)\}", texts["inhabitation"])
        self.assertTrue(parts)
        self.assertEqual(len(set(parts)), len(parts))
        for name in parts:
            self.assertIn(r"\label{part:" + name + "}", texts[name])
        for name, text in texts.items():
            with self.subTest(article=name):
                self.assertIn(r"\documentclass[11pt,a4paper]{article}", text)
                self.assertIn(r"\usepackage{tlca}", text)
                self.assertIn(r"\begin{abstract}", text)
                self.assertIn(r"\bibliography{references}", text)
                self.assertNotRegex(text, r"\\(?:newpage|clearpage|pagebreak)\b")

    def test_source_package(self):
        original = papers.ROOT / "output" / papers.ARCHIVE
        with TemporaryDirectory() as folder:
            rebuilt = Path(folder) / papers.ARCHIVE
            papers.package(papers.ROOT, rebuilt)
            self.assertEqual(sha256(rebuilt.read_bytes()).digest(),
                             sha256(original.read_bytes()).digest())
        with ZipFile(original) as archive:
            self.assertIsNone(archive.testzip())
            for path in ["paper/inhabitation.tex", "paper/tlca.sty",
                         "paper/references.bib", "paper/BUILD.txt",
                         "scripts/build_papers.py", "LICENSE"]:
                self.assertIn("tlca13/" + path, archive.namelist())

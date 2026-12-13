#!/usr/bin/env python3
"""Compile each article and the collection, then package the editable sources."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile
from zipfile import ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = "tlca13-latex.zip"
# Inspect the final TeX pass. Missing references on the first pass are normal.
PROBLEMS = re.compile(
    r"Overfull \\[hv]box|Missing character:|(?:LaTeX|Package \S+|Class \S+|"
    r"LaTeX Font) Warning:|^Warning--|^! ",
    re.MULTILINE,
)


def sources(root: Path) -> list[Path]:
    files = [root / "LICENSE", root / "scripts/build_papers.py"]
    files += [p for p in (root / "paper").iterdir()
              if p.suffix in {".tex", ".bib", ".sty"} or p.name == "BUILD.txt"]
    return sorted(files)


def package(root: Path, destination: Path) -> None:
    """No caches or binaries. Fixed names, order, permissions and timestamps."""
    with ZipFile(destination, "w") as archive:
        for source in sources(root):
            entry = ZipInfo("tlca13/" + source.relative_to(root).as_posix())
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, source.read_bytes())


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only-cached", action="store_true",
                        help="use only packages already cached by Tectonic")
    parser.add_argument("--output", type=Path, help="new directory (default: under work/)")
    args = parser.parse_args()
    if args.output:
        output = args.output.resolve()
        output.mkdir(parents=True)
    else:
        work = ROOT / "work"
        work.mkdir(exist_ok=True)
        output = Path(tempfile.mkdtemp(prefix="TLCA-13-papers-", dir=work))
    command = ["tectonic", "-Z", "deterministic-mode", "--keep-logs", "-o", output]
    if args.only_cached:
        command.append("--only-cached")
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797120000", RAYON_NUM_THREADS="1")
    errors = []
    print(f"Writing to {output}", flush=True)
    for source in sorted((ROOT / "paper").glob("*.tex")):
        print(source.name, flush=True)
        result = subprocess.run([*command, source.name], cwd=source.parent, env=env,
                                capture_output=True, text=True, timeout=180)
        if result.returncode:
            raise SystemExit(result.stdout + result.stderr)
        for ext in (".log", ".blg"):
            log = output / source.with_suffix(ext).name
            for line in log.read_text(errors="replace").splitlines():
                if PROBLEMS.search(line):
                    errors.append(f"{log.name}: {line}")
    if errors:
        raise SystemExit("\n".join(errors))
    package(ROOT, output / ARCHIVE)
    print(f"Built all papers and {ARCHIVE} in {output}")


if __name__ == "__main__":
    main()

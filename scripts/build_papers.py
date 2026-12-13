#!/usr/bin/env python3
"""Build the editable papers and assemble the reading copy in a fresh directory."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from pypdf import PdfReader, PdfWriter

ROOT = Path(__file__).resolve().parents[1]
# Page order in the classification overview. The other papers stand alone.
PARTS = ("inhabitation", "hr", "boolean", "families", "twonames",
         "extensions", "recursive", "regular", "oneatom", "internal", "recognition", "compiler")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only-cached", action="store_true",
                        help="use only packages already cached by Tectonic")
    args = parser.parse_args()
    work = ROOT / "work"
    work.mkdir(exist_ok=True)
    output = Path(tempfile.mkdtemp(prefix="TLCA-13-papers-", dir=work))
    command = ["tectonic"]
    if args.only_cached:
        command.append("--only-cached")
    for source in sorted((ROOT / "paper").glob("*.tex")):
        subprocess.run([*command, "-o", output, source], check=True)

    # The first source is the two-page overview. Preserve the links on each
    # page without importing document-local destinations from other papers.
    writer = PdfWriter()
    for name in PARTS:
        reader = PdfReader(output / f"{name}.pdf", strict=True)
        for page in reader.pages:
            writer.add_page(page)
    writer.add_metadata({"/Title": "Closed inhabitation for intersection types"})
    writer.write(output / "inhabitation.pdf")
    print(f"Built all papers in {output}")


if __name__ == "__main__":
    main()

#!/bin/sh
# Re-elaborate each named source against its built imports.
# scripts/check_formal.py handles the project-wide fresh kernel replay.
set -eu
cd "$(dirname "$0")/../formal"
if [ "$#" -eq 0 ]; then
    echo "Usage: sh scripts/replay.sh HR [Tarski.Validity ...]" >&2
    exit 2
fi
for module do
    case "$module" in
        ''|*[!A-Za-z0-9_.]*|.*|*..*|*.) echo "Invalid module name $module" >&2; exit 2 ;;
    esac
    file="FrontierResearch/$(printf '%s' "$module" | tr . /).lean"
    if [ ! -f "$file" ]; then
        echo "Missing $file" >&2
        exit 2
    fi
    lake build "FrontierResearch.$module"
    lake env lean -DwarningAsError=true "$file"
    echo "Checked $file"
done

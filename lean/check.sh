#!/bin/sh
# Build every library, print the main statements, audit the axioms and run the examples.
# Run from this folder with 'sh check.sh'. Requires elan.
set -eu
cd "$(dirname "$0")"
lake exe cache get
lake --wfail build FixedPoint RationalLP RationalEAH Machine Legacy Duality
lake env lean scripts/Headlines.lean
lake env lean scripts/AxiomAudit.lean
for f in examples/*.lean; do
    echo "$f"
    lake env lean -DwarningAsError=true "$f" > /dev/null
done
echo "All checks passed."

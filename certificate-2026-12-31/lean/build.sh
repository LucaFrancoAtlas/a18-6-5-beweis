#!/bin/sh
# Checks the theorem, builds the program around the verified check and runs it on all cases.
# Run ../verify.sh first: it exports the list of cases. Tested with Lean 4.33.0. No Mathlib.
set -e
cd "$(dirname "$0")"
lean -c groupbound.c GroupBound.lean > axioms.txt
grep -qxF "'GroupBound.closed_sound' depends on axioms: [propext, Classical.choice, Quot.sound]" axioms.txt
if [ ! -x groupbound ]; then leanc -O3 -DNDEBUG -o groupbound groupbound.c; fi
./groupbound ../classes.txt ../work/cert ../work/links 0 2 > even.txt &
pid=$!
./groupbound ../classes.txt ../work/cert ../work/links 1 2 > odd.txt
wait $pid
total=$(awk '/^ACCEPTED/ {s += $2} END {print s}' even.txt odd.txt)
[ "$total" = 681509 ] && echo "PASS  verified check accepted $total cases" || { echo "FAIL  $total"; exit 1; }

#!/bin/bash
# Build this package with plain lean against a prebuilt Mathlib v4.37.1, without lake.
# Every module is compiled with warnings as errors, except Challenge.lean, which states the two
# theorems with `sorry` on purpose: there any message other than "declaration uses `sorry`" fails.
# Then print the axioms of the main theorems (any axiom other than propext, Classical.choice and
# Quot.sound fails) and replay every module in the kernel (leanchecker).
# The defaults are paths on the machine where the proof was checked; override LEAN, PKG or EXTRA.
#   LEAN   the lean 4.37.1 binary (leanchecker is taken from the same directory)
#   PKG    a directory whose subdirectories are built lake packages (mathlib, batteries, ...)
#   EXTRA  extra LEAN_PATH entries, each ending in ':'
set -eu
cd "$(dirname "$0")"
LEAN=${LEAN:-$HOME/.cache/oqm-lean/toolchains/lean-4.37.1-linux/bin/lean}
PKG=${PKG:-$HOME/.cache/oqm-lean/v4.37.1/.lake/packages}
EXTRA=${EXTRA:-}
export LEAN_PATH=$PWD/build:${EXTRA}$(ls -d "$PKG"/*/.lake/build/lib/lean | tr '\n' ':')
MODS="F17.Defs F17.CheckDisplacement F17.CheckBeamSplitter F17.Output F17.CheckColumns F17.Wigner
  F17.CheckConvex F17.CheckWigner F17.Perturbation F17.Checks F17.Main Challenge Solution"
mkdir -p build
for M in $MODS; do
  F=${M//.//}
  mkdir -p "build/$(dirname "$F")"
  if [ "$M" = Challenge ]; then
    if ! nice -n 19 "$LEAN" -j1 -DautoImplicit=false \
        -o "build/$F.olean" -i "build/$F.ilean" "$F.lean" > build/Challenge.out 2>&1; then
      cat build/Challenge.out; exit 1
    fi
    cat build/Challenge.out
    if grep -v '^Challenge\.lean:[0-9]*:[0-9]*: warning: declaration uses .sorry.$' \
        build/Challenge.out | grep -q .; then
      echo "Challenge: unexpected message"; exit 1
    fi
  else
    nice -n 19 "$LEAN" -j1 -DautoImplicit=false -DwarningAsError=true \
      -o "build/$F.olean" -i "build/$F.ilean" "$F.lean"
  fi
  echo "$M: ok"
done
cat > build/Axioms.lean <<'EOF'
import Solution
#check @F17.familyNotExtreme
#check @F17.beamSplitterExtremality_false
#print axioms F17.familyNotExtreme
#print axioms F17.beamSplitterExtremality_false
#print axioms F17.familyMidpoint
#print axioms F17.beamSplitterExtremality_false_midpoints
#print axioms F17.beamSplitterState_family
#print axioms F17.pert_mem
#print axioms F17.convex_wignerPositive
#print axioms F17.mem_extremePoints_iff_midpoint
#print axioms F17.IsState.hasSum_wigner
#print axioms F17.eq_displacement_iff
#print axioms F17.eq_beamSplitter_iff
#print axioms F17.wigner_ketBra_eq_source
#print axioms F17.displacement_orthonormal
#print axioms F17.beamSplitter_hongOuMandel
#print axioms F17.vacuum_wignerPositive
#print axioms F17.onePhoton_not_wignerPositive
EOF
if ! nice -n 19 "$LEAN" -j1 -DautoImplicit=false build/Axioms.lean > build/Axioms.out 2>&1; then
  cat build/Axioms.out; exit 1
fi
cat build/Axioms.out
N=$(grep -cE "^'F17\.[^']*' (depends on axioms: |does not depend on any axioms)" \
  build/Axioms.out || true)
[ "$N" = 16 ] || { echo "axioms: $N of 16 theorems reported"; exit 1; }
while IFS= read -r L; do
  case "$L" in
    "F17."*" : "*) ;;
    *" does not depend on any axioms") ;;
    *" depends on axioms: ["*"]")
      for A in $(echo "${L##*axioms: [}" | tr -d '],'); do
        case "$A" in
          propext|Classical.choice|Quot.sound) ;;
          *) echo "axioms: $A is not permitted"; exit 1 ;;
        esac
      done ;;
    *) echo "axioms: unexpected line: $L"; exit 1 ;;
  esac
done < build/Axioms.out
echo "axioms: ok"
for M in $MODS; do
  PATH=$(dirname "$LEAN"):$PATH nice -n 19 "$(dirname "$LEAN")/leanchecker" "$M"
done
echo "leanchecker: ok"

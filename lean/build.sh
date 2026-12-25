#!/bin/bash
# Build this package with plain lean against a prebuilt Mathlib v4.37.1, without lake.
# Every module is compiled with warnings as errors, except Challenge.lean, which states the 13
# theorems with `sorry` on purpose: there any message other than "declaration uses `sorry`" fails.
# Then print the axioms of the 13 compared theorems and of 14 others (any axiom other than propext,
# Classical.choice and Quot.sound fails) and replay every module in the kernel (leanchecker).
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
  F17.CheckConvex F17.CheckWigner F17.Perturbation F17.Checks F17.Main
  F17.DefsMore F17.MoreBeamSplitter F17.MoreConventions F17.MoreDisplacement F17.MoreWigner
  F17.MoreDensity F17.MoreUnitary F17.MoreBSPositive F17.MoreOperators F17.MoreMixture
  F17.MoreTrace F17.MoreBSL2 F17.MoreSeparable F17.MoreTwoMode F17.MoreTwoModeTrace
  F17.MoreTraceNorm F17.MoreTraceNormState F17.MoreClosure F17.MoreSqueezedNorm
  F17.MoreSqueezedOutput F17.MoreThermal F17.MoreSqueezed F17.MainMore Challenge Solution"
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
#check @F17.MainMore.beamSplitterIsExp
#check @F17.MainMore.beamSplitterConventions
#check @F17.MainMore.displacementIsExp
#check @F17.MainMore.wignerIsTrace
#check @F17.MainMore.statesAreDensityOperators
#check @F17.MainMore.wignerIsTraceForStates
#check @F17.MainMore.beamSplitterStatesWignerPositive
#check @F17.MainMore.beamSplitterStatesWignerPositiveL2
#check @F17.MainMore.separableBeamSplitterStatesWignerPositive
#check @F17.MainMore.separableClosureBeamSplitterStatesWignerPositive
#check @F17.MainMore.squeezedVacuaNotExtreme
#print axioms F17.familyNotExtreme
#print axioms F17.beamSplitterExtremality_false
#print axioms F17.MainMore.beamSplitterIsExp
#print axioms F17.MainMore.beamSplitterConventions
#print axioms F17.MainMore.displacementIsExp
#print axioms F17.MainMore.wignerIsTrace
#print axioms F17.MainMore.statesAreDensityOperators
#print axioms F17.MainMore.wignerIsTraceForStates
#print axioms F17.MainMore.beamSplitterStatesWignerPositive
#print axioms F17.MainMore.beamSplitterStatesWignerPositiveL2
#print axioms F17.MainMore.separableBeamSplitterStatesWignerPositive
#print axioms F17.MainMore.separableClosureBeamSplitterStatesWignerPositive
#print axioms F17.MainMore.squeezedVacuaNotExtreme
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
# Lean wraps a long axiom list onto lines that start with a space: join them first.
awk '/^ /{buf = buf $0; next} {if (NR > 1) print buf; buf = $0} END{print buf}' \
  build/Axioms.out > build/Axioms.joined
N=$(grep -cE "^'F17\.[^']*' (depends on axioms: |does not depend on any axioms)" \
  build/Axioms.joined || true)
[ "$N" = 27 ] || { echo "axioms: $N of 27 theorems reported"; exit 1; }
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
done < build/Axioms.joined
echo "axioms: ok"
for M in $MODS; do
  PATH=$(dirname "$LEAN"):$PATH nice -n 19 "$(dirname "$LEAN")/leanchecker" "$M"
done
echo "leanchecker: ok"

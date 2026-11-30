#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
    printf '%s\n' 'Usage: lean-replay.sh path-to-built-mathlib-checkout' >&2
    exit 2
fi
replay_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
replay_mathlib=$(CDPATH='' cd -- "$1" && pwd)
replay_deps="$replay_dir"
if [ ! -f "$replay_deps/Erdos64GluingWindows.lean" ]; then
    replay_deps=$(CDPATH='' cd -- "$replay_dir/../../lean" && pwd)
fi
replay_build=$(mktemp -d)
trap 'rm -rf "$replay_build"' EXIT
cd "$replay_mathlib"
lean --version
git rev-parse HEAD
export LEAN_PATH="$replay_build:$replay_mathlib/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"

for module in Erdos64GluingWindows Erdos64SmallCells Erdos64BridgelessWeights \
    Erdos64WeightedGluing Erdos64CellTemplates Erdos64ConcreteExpansion; do
    lean -R "$replay_deps" -o "$replay_build/$module.olean" "$replay_deps/$module.lean"
done
lean -R "$replay_dir" -o "$replay_build/Erdos64ShortTheta.olean" "$replay_dir/Erdos64ShortTheta.lean"
lean -R "$replay_dir" "$replay_dir/Erdos64ShortThetaContract.lean"
if [ -f "$replay_dir/Erdos64SquareChain.lean" ]; then
    lean -R "$replay_dir" "$replay_dir/Erdos64SquareChain.lean"
fi

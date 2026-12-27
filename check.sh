#!/bin/sh
# Builds the pinned inputs, checks both clauses, and replays named modules.
set -eu
cd "$(dirname "$0")/lean"
rev=25d68c071b4859f800ddbe07a3d51f37830104d2
mkdir -p .lake
source_path=${OPENAI_MATH_LEAN:-"$PWD/.lake/math-$rev.tar.gz"}
if [ ! -e "$source_path" ]; then
  if [ -n "${OPENAI_MATH_LEAN:-}" ]; then
    echo "OPENAI_MATH_LEAN must be a local archive or checkout's lean directory" >&2
    exit 1
  fi
  curl -fL "https://codeload.github.com/openai/math/tar.gz/$rev" -o "$source_path.part"
  mv "$source_path.part" "$source_path"
fi
python3 prepare.py "$source_path"
export LEAN_NUM_THREADS=1
lake exe cache get $(cat mathlib-modules.txt)
exec sh check.sh "$@"

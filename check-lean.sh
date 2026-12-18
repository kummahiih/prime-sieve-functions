#!/usr/bin/env bash
# Run from the project root. Replay every tracked source module, including
# the graph and arithmetic foundations, in the Lean kernel.
set -euo pipefail
lake build
modules=()
while IFS= read -r path; do
  name=${path#lean/}
  name=${name%.lean}
  modules+=("${name//\//.}")
done < <(find lean -name '*.lean' -type f | LC_ALL=C sort)
(( ${#modules[@]} > 0 ))
lake env leanchecker -v "${modules[@]}"

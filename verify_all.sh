#!/bin/sh
# verify_all.sh quick [options]   minutes: graph, orders 1-6, coverage audit, sample of leaves
# verify_all.sh full  [options]   hours:   the same, and every leaf of the first proof and of orders 7-9 of the
#                                 second proof solved again with checked proofs (order 10: --second-order-10, days)
# Needs: python3 (3.8+), a C and a C++17 compiler, cadical on PATH (or CADICAL=/path).
# If lrat-check is on PATH (or LRAT_CHECK=/path) it is used as a further proof checker.  Options: see README.md.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
mode=${1:-}
case "$mode" in quick|full) shift ;; *) echo "usage: verify_all.sh quick|full [options]"; exit 2 ;; esac
bin=$(mktemp -d "${TMPDIR:-/tmp}/maj3bin.XXXXXX")
trap 'rm -rf "$bin"' EXIT
trap 'exit 1' HUP INT TERM
${CC:-cc} -O2 -o "$bin/enumerate_graph" "$here/tools/enumerate_graph.c"
${CXX:-c++} -O2 -std=c++17 -o "$bin/small_orders" "$here/tools/small_orders.cpp"
${CXX:-c++} -O2 -std=c++17 -o "$bin/lrat_check" "$here/tools/lrat_check.cpp"
${PYTHON:-python3} -B ${PYTHON_OPTIONS:-} "$here/tools/verify.py" --mode "$mode" --bin "$bin" "$@"

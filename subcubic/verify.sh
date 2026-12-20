#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build Faster
report=$(lake env lean -DwarningAsError=true Faster.lean)
printf '%s\n' "$report"
for name in obstruction reset_or_sparse obstruction_to_subcubic cover_count finite_bound subcubic letter_subcubic spread_subcubic global_obstruction global_escape many_ranks find_gate persistent global_lock few_kills bundle_bound bundle_subcubic Separation.no_common_route
do
  printf '%s\n' "$report" | grep -Fxq "'Cerny.Bridge.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
done
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' Faster.lean Faster/*.lean Cerny.lean Cerny/*.lean; then
  echo 'Review flagged source.' >&2
  exit 1
fi
echo 'Passed. All eighteen declarations use only the three listed standard axioms.'

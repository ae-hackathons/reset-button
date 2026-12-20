#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build Faster
report=$(lake env lean -DwarningAsError=true Faster.lean)
printf '%s\n' "$report"
for name in window_choice save saving_pos reset_bound explicit_bound decimal_bound decimal_reset
do
  printf '%s\n' "$report" | grep -Fxq "'Cerny.Faster.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
done
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' Faster.lean Faster/*.lean Cerny.lean Cerny/*.lean; then
  echo 'Review flagged source.' >&2
  exit 1
fi
echo 'Passed. All seven declarations use only the three listed standard axioms.'

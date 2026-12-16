#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
mkdir -p logs
for mode in compression assembly published rank radial norm axis_tests chart oscillator unit two ordinary_short special_short other_rates null_laws slow_check; do
  name="$mode"
  if test "$mode" = unit; then name=unit_lean; fi
  if test "$mode" = radial; then name=radial_lean; fi
  python3 -B lean/verify.py "$mode" >"logs/$name.log" 2>&1 || { tail -20 "logs/$name.log"; exit 1; }
  tail -1 "logs/$name.log"
done
python3 -B lean/bridge.py --bridge >logs/bridge.log 2>&1 || { tail -18 logs/bridge.log; exit 1; }
tail -2 logs/bridge.log
python3 -B lean/slow_cert.py >logs/slow_cert.log 2>&1 || { tail -18 logs/slow_cert.log; exit 1; }
tail -1 logs/slow_cert.log

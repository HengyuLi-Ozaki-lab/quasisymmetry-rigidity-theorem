#!/bin/sh
set -eu
cd "$(dirname "$0")/../companion"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
mkdir -p logs
check(){
  key=$1
  shift
  if ! python3 -B -u "$@" >"logs/$key.log" 2>&1; then tail -15 "logs/$key.log"; exit 1; fi
  printf '%s  ' "$key"
  tail -1 "logs/$key.log"
}
case "$1" in
  quick)
    for f in tables read_tables read_radial simplex pencil slow_rank null_rank; do check "$f" "checks/$f.py"; done
    check emit lean/slow_cert.py --emit-only ;;
  algebra)
    python3 -c 'import sympy; print("SymPy",sympy.__version__)'
    for f in determinant radial pencil_exact axis_field ordinary radial_chart fibre_boundary fibre_base pinney pinney_projection unit equal bounded curve orbit orbit_sign orbit_rates transport slow null null_limits null_unit null_regular null_origin compare_null; do check "$f" "checks/$f.py"; done
    check fourth_row checks/fourth_row.py --tree
    check null_fourth checks/null_fourth.py
    check logarithmic checks/null_fourth.py --logarithmic
    check orbit_cert lean/orbit_cert.py ;;
  *) echo 'usage: sh scripts/check.sh quick|algebra' >&2; exit 2 ;;
esac

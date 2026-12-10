#!/bin/sh
# Rerun every free experiment of the paper after a router change.  Run from testbed/.
export PYTHONPATH=.
run() { echo "=== $1"; shift; "$@" || echo "FAILED: $*"; }
run conf_stress python scripts/conformance_run.py stress --verified > rerun_conf_stress_stdout.txt 2>&1
run conf_incidents python scripts/conformance_run.py incidents --verified > rerun_conf_incidents_stdout.txt 2>&1
run sweeps python scripts/rerun_sweeps.py > rerun_sweeps_stdout.txt 2>&1
run equiv python -m aegis_testbed.equiv > equiv_stdout.txt 2>&1
run clawback_long python scripts/clawback_long.py > clawback_long_stdout.txt 2>&1
run autoclose python scripts/autoclose.py > autoclose_stdout.txt 2>&1
run mc python scripts/rerun_mc.py full > rerun_mc_full_stdout.txt 2>&1
run mc_seeded python scripts/rerun_mc.py seeded > rerun_mc_stdout.txt 2>&1
run conf_mc python scripts/conformance_run.py mc --verified > rerun_conf_mc_stdout.txt 2>&1
run conf_mc_seeded python scripts/conformance_run.py mc --verified --seeded > rerun_conf_mc_seeded_stdout.txt 2>&1
run conf_mcfull python scripts/conformance_run.py mcfull --verified > rerun_conf_mcfull_stdout.txt 2>&1
run conf_mcfull_seeded python scripts/conformance_run.py mcfull --verified --seeded > rerun_conf_mcfull_seeded_stdout.txt 2>&1
run travian python -m aegis_testbed.gamegraph travian 200 > gamegraph_travian_stdout.txt 2>&1
run alienworlds python -m aegis_testbed.gamegraph alienworlds 200 > gamegraph_alienworlds_stdout.txt 2>&1
echo ALL DONE

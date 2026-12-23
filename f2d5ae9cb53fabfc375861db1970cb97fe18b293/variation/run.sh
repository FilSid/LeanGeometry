#!/usr/bin/env bash
set -eu
out=/workspace/P6-A/variation
cd /workspace/LeanGeometry
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -DautoImplicit=false --stdin < "$out/client.lean"

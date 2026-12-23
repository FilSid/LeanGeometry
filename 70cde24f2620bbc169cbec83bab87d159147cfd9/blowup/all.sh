#!/bin/bash
set -euo pipefail
cd /workspace/P6-BC/blowup
echo "B review clients"
sha256sum *.lean run.sh
bash run.sh density half cone edge endpoint densityAudit halfAudit coneAudit

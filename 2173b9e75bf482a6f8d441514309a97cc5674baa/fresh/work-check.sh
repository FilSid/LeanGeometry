set -euxo pipefail
git rev-parse HEAD
git status --porcelain
git diff --check f919e7f..HEAD
git diff --exit-code f919e7f..HEAD -- LeanGeometry LeanGeometry.lean lean-toolchain lake-manifest.json lakefile.toml docs/upstreams.json
python3 scripts/check_dependency_lock.py
python3 scripts/check_imports.py
python3 .agents/scripts/verify_repository.py
python3 -B -m unittest discover -s scripts -p 'test_*.py'
lake build --wfail LeanGeometry LeanGeometryTests
sed -n '/^    lake env bash .*LEAN_CHECKS/,/^LEAN_CHECKS$/p' scripts/ci_project.sh | bash -eo pipefail
git status --porcelain

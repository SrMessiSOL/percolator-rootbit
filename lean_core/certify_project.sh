set -euo pipefail
# Current proofs use an isolated checkout of the unified producer revision.
# The 23-selector historical control retains its original verification checkout.
verifier="${VERIFIER_DIR:-$PWD/rootbit-verifier}"
project="${PROJECT_DIR:-$RUNNER_TEMP/fill/project}"
dest="${CERT_DIR:-$RUNNER_TEMP/fill/cli-certificates}"
core="${CORE_DIR:-$PWD/port/lean_core}"
mkdir -p "$dest"
certify_fixed() {
  local tag="$1" kind="$2"
  shift 2
  python -I "$core/certify_linked_${kind}.py" "$verifier" "$@" "$dest/$tag" --project "$project" | tee "$dest/$kind.log" &&
    cmp "$project/program.elf" "$dest/$tag/full-core.elf" &&
    test -s "$dest/$tag/cli-scopes.json"
}
failed=0
certify_fixed 14 clock "$project/start_wind_down.root" || failed=1
certify_fixed 22 key "$project/set_matcher.root" || failed=1
certify_fixed 5 portfolio || failed=1
certify_fixed 16 resolution || failed=1
certify_fixed 2 market || failed=1
exit "$failed"

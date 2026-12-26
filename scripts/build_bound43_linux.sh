#!/usr/bin/env bash
# From lean/: bash ../scripts/build_bound43_linux.sh [--plan]
# Requires the pinned Linux toolchain, Mathlib cache and GNU time.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../lean"

plan=false
case "${1:-}" in
    --plan) plan=true ;;
    "") ;;
    *) echo "Usage: bash $0 [--plan]" >&2; exit 2 ;;
esac

# Bound both Lake's worker count and the number of independent heavy
# modules in each invocation. Use BOUND43_JOBS=2 for a smaller machine.
jobs=${BOUND43_JOBS:-3}
[[ $jobs =~ ^[123]$ ]] || { echo "BOUND43_JOBS must be 1, 2 or 3" >&2; exit 2; }
export LEAN_NUM_THREADS=$jobs
if ! "$plan"; then
    command -v lake >/dev/null
    [[ -x /usr/bin/time ]] || { echo "GNU time is missing" >&2; exit 1; }
    logdir=".lake/bound43-logs/$(date -u +%Y%m%dT%H%M%SZ)-$$"
    mkdir -p "$logdir"
    echo "Logging to $PWD/$logdir with LEAN_NUM_THREADS=$LEAN_NUM_THREADS"
fi

stage() {
    local label=$1
    shift
    printf '\n[%s]' "$label"
    printf ' %q' "$@"
    printf '\n'
    if "$plan"; then return; fi
    # GNU time reports the largest individual RSS, not the sum of workers.
    # pipefail preserves errors from Lake, leanchecker and the audit.
    /usr/bin/time -v "$@" 2>&1 | tee "$logdir/$label.log"
}

batches() {
    local label=$1 i=0
    shift
    while (( $# )); do
        (( ++i ))
        local n=$(( $# < jobs ? $# : jobs ))
        stage "$label-$i" lake build "${@:1:n}"
        shift "$n"
    done
}

# Use exactly the 39 imports selected by the theorem. Keep the old
# 5/211 slice data and unrelated default targets out of the build.
mapfile -t slices < <(sed -nE 's/^import (Erdos128\.Cert9\.(O8)?Checks[0-9]{3})$/\1/p' Erdos128/Bound43.lean)
[[ ${#slices[@]} == 39 ]] || { echo "Expected 39 slice check imports" >&2; exit 1; }
data=()
checks=()
for target in "${slices[@]}"; do
    lo=${target##*Checks}
    if [[ $target == *.O8Checks* ]]; then
        data+=("Erdos128.Cert9.O8Data$lo")
        checks+=("Erdos128.Cert9.O8Checks$lo")
    else
        data+=("Erdos128.Cert9.Data${lo}Even")
        checks+=("Erdos128.Cert9.Even$lo")
        for r in 7 1 3 5; do
            if grep -qxF "import Erdos128.Cert9.Shared$r" "Erdos128/Cert9/Combine$lo.lean"; then
                data+=("Erdos128.Cert9.Data${lo}R$r")
                checks+=("Erdos128.Cert9.Cache${lo}R$r")
            fi
        done
    fi
done
# 39 even blocks, 26 seven-root families and 18 triples of other odd roots.
[[ ${#data[@]} == 119 ]] || { echo "Incomplete certificate imports" >&2; exit 1; }
for target in "${slices[@]}" "${data[@]}" "${checks[@]}"; do
    [[ -f ${target//.//}.lean ]] || { echo "Missing $target" >&2; exit 1; }
done

batches base Erdos128.Middle Erdos128.Cert.{Rows,Finish,Sound}
batches eight-orbits Erdos128.Cert.Orbits{0..5}
batches eight-shared Erdos128.Cert.Shared
batches nine-base Erdos128.Cert9.{Scan,Extensions,Deletions}
batches layouts Erdos128.Cert9.{Marginal,Layout7,Layout5,Layout3,Layout1}
batches bridge Erdos128.Cert9.Bridge
batches roots Erdos128.Cert9.{Autos7,Lanes7,Dictionary7}
for r in 1 3 5; do
    batches "roots-$r" Erdos128.Cert9.{Autos,Lanes,Dictionary}"$r"
done
batches nine-orbits Erdos128.Cert9.Orbits7_{0..3} Erdos128.Cert9.Orbits{1,3,5}_{0..11}
batches nine-shared Erdos128.Cert9.Shared{1,3,5,7}

batches data "${data[@]}"
batches checks "${checks[@]}"
# Check the union of the numerical imports before loading any slice proofs.
batches numerical Erdos128.Cert9.Checks291
stage numerical-imports lake env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Erdos128.Cert9.Data291R7
import Erdos128.Cert9.Cache291R7
import Erdos128.Cert9.Checks291
import Erdos128.Cert9.Combine291
import Erdos128.Cert9.Even291
import Erdos128.Cert9.Orbits7_0
import Erdos128.Cert9.Orbits5_0
import Erdos128.Cert9.Lanes7
import Erdos128.Cert9.Autos7
import Erdos128.Cert9.Dictionary7
import Erdos128.Cert9.Layout7
import Erdos128.Cert9.Extensions
import Erdos128.Cert9.Deletions
import Erdos128.Cert9.O8Data221
import Erdos128.Cert9.O8Checks221

open Lean in
run_cmd do
  let mods := (← getEnv).header.moduleNames
  let bad := mods.filter (Name.isPrefixOf `Mathlib)
  unless bad.isEmpty do throwError "Unexpected Mathlib imports: {bad}"
  let project := mods.filter (Name.isPrefixOf `Erdos128)
  logInfo m!"Checked {project.size} Erdos128 modules. No Mathlib imports."
LEAN

batches slices "${slices[@]}"
stage bound lake build Erdos128.Bound43
stage replay lake env leanchecker --fresh Erdos128.Bound43
stage audit lake env lean AuditBound43.lean
if ! "$plan"; then echo "Bound43 build, fresh replay and audit passed. Logs in $PWD/$logdir"; fi

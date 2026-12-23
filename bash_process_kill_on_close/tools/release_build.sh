#!/usr/bin/env bash
# Run in bash_process_kill_on_close/ with ISABELLE set to the patched Isabelle.
set -euo pipefail
"$ISABELLE" build -b "$@" -d tests $(grep -v '^[[:space:]]*#' tools/required_sessions.txt)

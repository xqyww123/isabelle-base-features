#!/usr/bin/env bash
# Run in try0_interrupt_fix/ with ISABELLE set to the patched Isabelle.
set -euo pipefail
"$ISABELLE" build -b "$@" -d tests $(grep -v '^[[:space:]]*#' tools/required_sessions.txt)

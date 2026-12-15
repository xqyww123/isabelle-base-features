#!/usr/bin/env bash
# Builds conditional_function_code before a release (SKILL isabelle-patch-feature, 3.4 step 4): the
# sessions of tools/required_sessions.txt, with -d for the tests. Run in the package directory
# conditional_function_code/, with ISABELLE set to the isabelle to build with; extra arguments go to build.
set -euo pipefail
"$ISABELLE" build -b "$@" -d tests $(grep -v '^[[:space:]]*#' tools/required_sessions.txt)

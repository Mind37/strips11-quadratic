#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lake build
lake env lean Audit.lean

#!/bin/sh
set -eu
export LEAN_NUM_THREADS=1
lake env python3 reproduce.py "$@"

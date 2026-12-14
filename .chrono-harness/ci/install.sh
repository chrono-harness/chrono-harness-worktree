#!/bin/sh
case "$(/usr/bin/uname -sm)" in
    'Linux x86_64') asset=chrono-host-bootstrap-linux-x86_64 ;;
    'Darwin arm64') asset=chrono-host-bootstrap-macos-aarch64 ;;
    *) echo 'Unsupported runner platform' >&2; exit 1 ;;
esac
case $0 in */*) directory=${0%/*} ;; *) directory=. ;; esac
CHRONO_PUBLIC_SH_ENTRY=$0 "$directory/seeds/$asset" ci-install-component-v1 "$directory/component.json" "$@" || exit "$?"
# The installer exports the actual installation directory to CI. Local checks
# already use mise exec. Keep the generated link out of Verus PATH resolution.
if [ -L .chrono-harness/bin/verus ]; then
    unlink .chrono-harness/bin/verus
fi

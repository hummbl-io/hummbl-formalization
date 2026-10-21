#!/usr/bin/env bash
# Build an exporter compatible with this repository's .olean files.
set -euo pipefail

repo_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$repo_root"
repo_toolchain="$(tr -d '\r\n' < lean-toolchain)"

# Source pins verified against leanprover/lean4export tags on 2026-10-20.
# Upstream has no v4.34.1 tag: use the v4.34.0 source with the repository's
# v4.34.1 compiler. Do not fall back to a mutable, newer upstream branch.
case "$repo_toolchain" in
  leanprover/lean4:v4.34.0-rc2)
    exporter_revision="cacf989bd75f608700820f6afc595f32e7a99a4d" # v4.34.0-rc2
    ;;
  leanprover/lean4:v4.34.1)
    exporter_revision="076e8e57707e813375e8f9da8bf989799ace9680" # v4.34.0
    ;;
  *)
    echo "No reviewed lean4export source pin for $repo_toolchain; update build_lean4export.sh." >&2
    exit 1
    ;;
esac

exporter_dir=".cache/external/lean4export"
build_key="$repo_toolchain $exporter_revision"
cached_key="$(cat "$exporter_dir/.hummbl-build-key" 2>/dev/null || true)"
cached_revision="$(git -C "$exporter_dir" rev-parse HEAD 2>/dev/null || true)"
reuse_cache=false
# A matching HEAD does not prove that the checkout's build inputs are clean.
# Trust only the generated .lake cache and our marker; even ignored files
# elsewhere (for example an injected lakefile.lean) must trigger a rebuild.
if [[ "$cached_key" == "$build_key" && "$cached_revision" == "$exporter_revision" && -x "$exporter_dir/.lake/build/bin/lean4export" ]] \
  && git -C "$exporter_dir" diff --quiet --no-ext-diff --no-textconv HEAD -- \
  && cached_untracked="$(git -C "$exporter_dir" clean --dry-run -d -x -e /.lake/ -e /.hummbl-build-key)" \
  && [[ -z "$cached_untracked" ]]; then
  reuse_cache=true
fi
if [[ "$reuse_cache" != true ]]; then
  rm -rf -- "$exporter_dir"
  mkdir -p "$exporter_dir"
  git -C "$exporter_dir" init --quiet
  git -C "$exporter_dir" remote add origin https://github.com/leanprover/lean4export
  git -C "$exporter_dir" fetch --depth 1 origin "$exporter_revision"
  git -C "$exporter_dir" checkout --detach --quiet FETCH_HEAD
fi

# ELAN_TOOLCHAIN overrides the exporter's own lean-toolchain file. Without
# this, a warm runner can silently rebuild an old compiler's binary.
rm -f -- "$exporter_dir/.hummbl-build-key"
(
  cd "$exporter_dir"
  ELAN_TOOLCHAIN="$repo_toolchain" lake build
)
test -x "$exporter_dir/.lake/build/bin/lean4export"
printf '%s\n' "$build_key" > "$exporter_dir/.hummbl-build-key"


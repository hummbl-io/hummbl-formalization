#!/usr/bin/env bash
# Build the last upstream standalone official checker for this repository's Lean.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.."
revision=d6acf47ea266ec7032185800866e8449bee87c2f
external=.cache/external
mkdir -p -- "$external"
build_dir=$(mktemp -d "$external/arena-checker.XXXXXX")
trap 'rm -rf -- "$build_dir"' EXIT
checkout_dir="$build_dir/source"
git init --quiet "$checkout_dir"
git -C "$checkout_dir" fetch --quiet --depth 1 --no-tags https://github.com/leanprover/lean-kernel-arena "$revision"
git -C "$checkout_dir" checkout --quiet --detach FETCH_HEAD
test "$(git -C "$checkout_dir" rev-parse HEAD)" = "$revision"
checker_dir="$checkout_dir/checkers/official"
repo_toolchain=$(tr -d '\r\n' < lean-toolchain)
test "$(tr -d '\r\n' < "$checker_dir/lean-toolchain")" = "$repo_toolchain"
(cd -- "$checker_dir" && ELAN_TOOLCHAIN="$repo_toolchain" lake build)
test -x "$checker_dir/.lake/build/bin/kernel"
# The persistent runner might hold a binary from a different revision.
# Replace the checkout only after the clean build of the pinned source succeeds.
rm -rf -- "$external/lean-kernel-arena"
mv -- "$checkout_dir" "$external/lean-kernel-arena"

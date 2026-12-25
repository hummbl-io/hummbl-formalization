#!/usr/bin/env bash
# Fetch and build a pinned external kernel checker, failing visibly on any error.
# Used by .github/workflows/lean_action_ci.yml (issue #107).
set -euo pipefail

name=""
repo=""
commit=""
dir=""
binary=""
kind=""
subdir=""

fail_visible() {
  local reason="$1"
  echo "EXTERNAL CHECKER BUILD FAIL: ${name:-unknown} (${reason})" >&2
  if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
    {
      echo ""
      echo "### External Checker Build Failure"
      echo ""
      echo "> **Coverage Failure:** Failed to provision pinned external checker \`${name:-unknown}\`."
      echo ">"
      echo "> - **Repository:** \`${repo:-unknown}\`"
      echo "> - **Pinned commit:** \`${commit:-unset}\`"
      echo "> - **Reason:** ${reason}"
    } >> "$GITHUB_STEP_SUMMARY" || true
  fi
  exit 1
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --name)
      [[ $# -ge 2 ]] || fail_visible "missing value for --name"
      name="$2"
      shift 2
      ;;
    --repo)
      [[ $# -ge 2 ]] || fail_visible "missing value for --repo"
      repo="$2"
      shift 2
      ;;
    --commit)
      [[ $# -ge 2 ]] || fail_visible "missing value for --commit"
      commit="$2"
      shift 2
      ;;
    --dir)
      [[ $# -ge 2 ]] || fail_visible "missing value for --dir"
      dir="$2"
      shift 2
      ;;
    --binary)
      [[ $# -ge 2 ]] || fail_visible "missing value for --binary"
      binary="$2"
      shift 2
      ;;
    --kind)
      [[ $# -ge 2 ]] || fail_visible "missing value for --kind"
      kind="$2"
      shift 2
      ;;
    --subdir)
      [[ $# -ge 2 ]] || fail_visible "missing value for --subdir"
      subdir="$2"
      shift 2
      ;;
    *)
      fail_visible "unknown argument: $1"
      ;;
  esac
done

[[ -n "$name" ]] || fail_visible "--name is required"
[[ -n "$repo" ]] || fail_visible "--repo is required"
[[ -n "$dir" ]] || fail_visible "--dir is required"
[[ -n "$binary" ]] || fail_visible "--binary is required"
[[ "$kind" == "cargo" || "$kind" == "lake" ]] || fail_visible "--kind must be 'cargo' or 'lake' (got '${kind}')"
subdir="${subdir#/}"
subdir="${subdir%/}"

if ! [[ "$commit" =~ ^[0-9a-f]{40}$ ]]; then
  fail_visible "commit pin must be a full 40-character lowercase hex SHA (got '${commit}')"
fi

if ! command -v git >/dev/null 2>&1; then
  fail_visible "git unavailable on runner"
fi

repo_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$repo_root"

if [[ "$kind" == "cargo" ]]; then
  if ! command -v cargo >/dev/null 2>&1; then
    fail_visible "cargo unavailable on runner (required to build pinned checker)"
  fi
  tool_version="$(cargo --version 2>/dev/null || echo unknown)"
  if [[ -n "$subdir" ]]; then
    artifact_exclude="/${subdir}/target/"
  else
    artifact_exclude="/target/"
  fi
else
  if ! command -v lake >/dev/null 2>&1; then
    fail_visible "lake unavailable on runner (required to build pinned checker)"
  fi
  tool_version="$(tr -d '\r\n' < "$repo_root/lean-toolchain" 2>/dev/null || echo unknown)"
  if [[ -n "$subdir" ]]; then
    artifact_exclude="/${subdir}/.lake/"
  else
    artifact_exclude="/.lake/"
  fi
fi

build_key="${name} ${commit} ${kind} ${tool_version}"
cached_key="$(cat "$dir/.hummbl-build-key" 2>/dev/null || true)"
cached_revision="$(git -C "$dir" rev-parse HEAD 2>/dev/null || true)"
reuse_cache=false

if [[ "$cached_key" == "$build_key" && "$cached_revision" == "$commit" && -x "$dir/$binary" ]] \
  && git -C "$dir" diff --quiet --no-ext-diff --no-textconv HEAD -- \
  && cached_untracked="$(cd "$dir" && MSYS_NO_PATHCONV=1 git clean --dry-run -d -x -e "$artifact_exclude" -e /.hummbl-build-key)" \
  && [[ -z "$cached_untracked" ]]; then
  reuse_cache=true
fi

if [[ "$reuse_cache" == true ]]; then
  echo "EXTERNAL CHECKER OK: ${name} pinned=${commit} binary=${dir}/${binary} (cached)"
  exit 0
fi

rm -rf -- "$dir"
mkdir -p "$dir"

if ! git -C "$dir" init --quiet; then
  fail_visible "git init failed in ${dir}"
fi
if ! git -C "$dir" remote add origin "$repo"; then
  fail_visible "git remote add origin failed for ${repo}"
fi
if ! git -C "$dir" fetch --depth 1 origin "$commit"; then
  fail_visible "git fetch failed for ${repo} @ ${commit}"
fi
if ! git -C "$dir" checkout --detach --quiet FETCH_HEAD; then
  fail_visible "git checkout FETCH_HEAD failed for ${commit}"
fi

actual_rev="$(git -C "$dir" rev-parse HEAD 2>/dev/null || true)"
if [[ "$actual_rev" != "$commit" ]]; then
  fail_visible "checked-out HEAD '${actual_rev}' does not match pinned commit '${commit}'"
fi

build_dir="$dir"
if [[ -n "$subdir" ]]; then
  build_dir="${dir}/${subdir}"
fi
if [[ ! -d "$build_dir" ]]; then
  fail_visible "expected build directory '${build_dir}' missing at pinned commit ${commit}"
fi

rm -f -- "$dir/.hummbl-build-key"
if [[ "$kind" == "cargo" ]]; then
  cargo_args=(build --release)
  if [[ -f "$build_dir/Cargo.lock" ]]; then
    cargo_args+=(--locked)
  fi
  if ! (cd "$build_dir" && cargo "${cargo_args[@]}"); then
    fail_visible "cargo ${cargo_args[*]} failed in ${build_dir}"
  fi
else
  if ! (cd "$build_dir" && lake build); then
    fail_visible "lake build failed in ${build_dir}"
  fi
fi

if [[ ! -x "$dir/$binary" ]]; then
  fail_visible "expected executable binary '${dir}/${binary}' missing after build"
fi

printf '%s\n' "$build_key" > "$dir/.hummbl-build-key"
echo "EXTERNAL CHECKER OK: ${name} pinned=${commit} binary=${dir}/${binary} (built)"

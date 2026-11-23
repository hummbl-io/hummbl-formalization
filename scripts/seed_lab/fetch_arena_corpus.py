#!/usr/bin/env python3
"""Recover the reviewed corpus from a verified cache, live site, or pinned CI artifact."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from zipfile import ZipFile

LIVE = 'https://arena.lean-lang.org/lean-arena-tests.tar.gz'
# Public artifact from upstream run 39380933585, retained until 2027-01-18.
ARTIFACT_API = 'https://api.github.com/repos/leanprover/lean-kernel-arena/actions/artifacts/12247744107/zip'
ARTIFACT_MIRROR = 'https://nightly.link/leanprover/lean-kernel-arena/actions/artifacts/12247744107.zip'
ZIP_SHA256 = '7bc6a02345f818f139c5c3238c700ef9b23e307143eb52c63f1217c897740933'
MEMBER = 'lean-arena-tests.tar.gz'


def matches(path: Path, digest: str) -> bool:
    if not path.is_file():
        return False
    with path.open('rb') as f:
        return hashlib.sha256(f.read()).hexdigest() == digest


def download(url: str, path: Path, token: str = '') -> bool:
    # curl with --location drops Authorization across hosts (e.g. the API's
    # signed asset redirect). Only the GitHub API receives a credential.
    args = ['curl', '-q', '--fail', '--silent', '--show-error', '--location',
            '--proto', '=https', '--proto-redir', '=https', '--connect-timeout', '10',
            '--max-time', '90', '--retry', '1', '--max-filesize', '33554432', '--output', str(path)]
    if token:
        args.extend(['--header', '@-'])
    return subprocess.run(args + [url], input=f'Authorization: Bearer {token}\n' if token else '',
                          text=True).returncode == 0


def recover(cache: Path, digest: str, token: str) -> None:
    if matches(cache, digest):
        print('Verified the cached arena corpus.')
        return
    # Stage on the same filesystem. Preserve any cache until verified input is ready.
    cache.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='arena-download.', dir=cache.parent) as tmp:
        corpus = Path(tmp) / MEMBER
        if download(LIVE, corpus) and matches(corpus, digest):
            corpus.replace(cache)
            print('Recovered the reviewed arena corpus from the live site.')
            return
        archive = Path(tmp) / 'artifact.zip'
        if not download(ARTIFACT_API, archive, token):
            if not download(ARTIFACT_MIRROR, archive):
                raise RuntimeError('The pinned arena Actions artifact is unavailable from both routes.')
        if not matches(archive, ZIP_SHA256):
            raise ValueError('The pinned Actions artifact failed its ZIP checksum.')
        with ZipFile(archive) as z:
            if z.namelist() != [MEMBER] or z.getinfo(MEMBER).file_size != 3659679:
                raise ValueError('The pinned Actions artifact has an unexpected member or size.')
            with z.open(MEMBER) as src, corpus.open('wb') as dest:
                shutil.copyfileobj(src, dest)
        if not matches(corpus, digest):
            raise ValueError('The pinned artifact member failed the reviewed corpus checksum.')
        corpus.replace(cache)
        print('Recovered the reviewed arena corpus from upstream Actions artifact 12247744107.')


if __name__ == '__main__':
    try:
        # Remove the token from the environment inherited by every download subprocess.
        recover(Path(sys.argv[1]), os.environ['ARENA_TESTS_SHA256'], os.environ.pop('ARENA_ARTIFACT_TOKEN', ''))
    except (OSError, RuntimeError, ValueError) as e:
        sys.exit(str(e))

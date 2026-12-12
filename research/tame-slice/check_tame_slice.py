#!/usr/bin/env python3
"""Stdlib receipt for the tame-slice rationals. No third-party packages."""

from __future__ import annotations

import sys
from fractions import Fraction


def main() -> int:
    general = (Fraction(1, 5) - Fraction(1, 20)) * Fraction(3, 50) / (
        (1 - Fraction(3, 20)) * Fraction(4, 5)
        - Fraction(1, 20) * Fraction(3, 50)
        - (Fraction(4, 5) - Fraction(3, 50)) * Fraction(1, 5)
    )
    unbiased = (Fraction(1, 5) - Fraction(1, 20)) / (
        1 - Fraction(1, 20) - Fraction(3, 20)
    )
    reynolds = (Fraction(1226, 1000) * 10 * 1000) / Fraction(1796, 10**8)
    ok = (
        general == Fraction(9, 529)
        and unbiased == Fraction(3, 16)
        and reynolds == Fraction(306500000000, 449)
    )
    if not ok:
        print(
            f"FAIL general={general} unbiased={unbiased} reynolds={reynolds}",
            file=sys.stderr,
        )
        return 1
    print(f"OK general={general} unbiased={unbiased} reynolds={reynolds}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

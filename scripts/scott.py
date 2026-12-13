#!/usr/bin/env python3
"""Decide closed inhabitation in Sc. See research/claims/C010.md for the proof."""
from __future__ import annotations

import argparse
from functools import cache
from itertools import product
from typing import NamedTuple

Ty = str | tuple[str, "Ty", "Ty"]
Path = tuple[Ty, ...]


def parse(text: str) -> Ty:
    """Meet binds more tightly than the right-associative arrow."""
    for literal, short in (("->", "→"), ("ω", "w"), ("Ω", "T"), ("∩", "&")):
        text = text.replace(literal, short)
    tokens = iter(c for c in text if not c.isspace())
    current = next(tokens, None)

    def take(symbol: str) -> bool:
        nonlocal current
        if current != symbol:
            return False
        current = next(tokens, None)
        return True

    def atom() -> Ty:
        if take("w"):
            return "w"
        if take("T"):
            return "T"
        if take("("):
            result = arrow()
            if not take(")"):
                raise ValueError("missing closing parenthesis")
            return result
        raise ValueError(f"expected ω, Ω or a parenthesis, got {current!r}")

    def arrow() -> Ty:
        result = atom()
        while take("&"):
            result = ("&", result, atom())
        return ("→", result, arrow()) if take("→") else result

    result = arrow()
    if current is not None:
        raise ValueError(f"unexpected input at {current!r}")
    return result


@cache
def paths(t: Ty) -> tuple[Path, ...]:
    if t == "w":
        return ((),)
    if t == "T":
        return ()
    op, a, b = t
    if op == "&":
        return paths(a) + paths(b)
    return tuple((a,) + p for p in paths(b))


class Bound(NamedTuple):
    level: int
    count: int


class Cell(NamedTuple):
    level: int
    atoms: int
    atomless: bool


ZERO = Cell(-1, 0, False)
SUPPORT = Bound(0, 1)


def path_bound(p: Path) -> Bound:
    return Bound(max((bound(t).level for t in p), default=0),
                 max((bound(t).count for t in p), default=1))


@cache
def bound(t: Ty) -> Bound:
    bs = [path_bound(p) for p in paths(t)]
    if not bs:
        return SUPPORT
    if len(bs) == 1:
        return bs[0]
    return Bound(1 + max(b.level for b in bs), sum(b.count for b in bs))


def clip(x: Cell, b: Bound) -> Cell:
    if x.level >= b.level:
        return Cell(b.level, 1, False)
    return Cell(x.level, min(x.atoms, b.count), x.atomless)


def positive(level: int, count: int):
    for q in range(count + 1):
        if q:
            yield Cell(level, q, False)
        yield Cell(level, q, True)


def roots(b: Bound):
    for p in range(b.level):
        yield from positive(p, b.count)
    yield Cell(b.level, 1, False)


def add(x: Cell, y: Cell) -> Cell:
    if x.level != y.level:
        return max(x, y)
    return Cell(x.level, x.atoms + y.atoms, x.atomless or y.atomless)


def candidates(parent: Cell, b: Bound):
    yield ZERO
    for p in range(parent.level):
        yield from positive(p, b.count)
    for x in positive(parent.level, parent.atoms):
        if parent.atomless or not x.atomless:
            yield x


@cache
def partitions(t: Ty, x: Cell) -> tuple[tuple[Cell, ...], ...]:
    """Possible child profiles after a split of one positive cell."""
    bs = tuple(path_bound(p) for p in paths(t))
    if not bs:
        return ()
    if len(bs) == 1:
        return ((clip(x, bs[0]),),)
    out = set()
    for parts in product(*(candidates(x, b) for b in bs)):
        total = ZERO
        for part in parts:
            total = add(total, part)
        if total == x:
            out.add(tuple(clip(c, b) for c, b in zip(parts, bs, strict=True)))
    return tuple(sorted(out))


@cache
def good(column: tuple[tuple[Ty, Cell], ...]) -> bool:
    """Evaluate G on nonzero pieces, clipped at their respective bounds."""
    if any(not paths(t) for t, _ in column):
        return True
    ps = tuple(p for t, _ in column for p in paths(t))
    width = max(map(len, ps), default=0)
    if width == 0:
        return False
    for split in product(*(partitions(t, x) for t, x in column)):
        chosen = [(p, x) for p, x in zip(ps, (c for row in split for c in row), strict=True)
                  if x != ZERO]
        for k in range(width):
            if any(k >= len(p) for p, _ in chosen):
                continue  # A nonzero piece of Ω makes this input pass.
            child = tuple((p[k], clip(x, bound(p[k]))) for p, x in chosen)
            if not good(child):
                break
        else:
            return False
    return True


def counterexample(t: Ty) -> Cell | None:
    """Return a refuting invariant, or None if every algebra passes."""
    for x in roots(bound(t)):
        if not good(((t, x),)):
            return x
    return None


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("type", help="Use ω, Ω, ∩ and → or w, T, & and ->. Meet binds tighter.")
    args = parser.parse_args()
    try:
        t = parse(args.type)
    except ValueError as err:
        parser.error(str(err))
    bad = counterexample(t)
    print("INHABITED" if bad is None else "UNINHABITED")
    if bad is not None:
        print(f"Refuting Boolean algebra invariant {tuple(map(int, bad))}")


if __name__ == "__main__":
    main()

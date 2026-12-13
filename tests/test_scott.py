"""Independent controls for the Scott evaluator."""
import itertools
import unittest

from scripts import scott as s


def rows_hold(rows):
    """Literal paths in a finite powerset algebra. No invariant arithmetic."""
    def alternatives(t):
        if t == "T":
            return []
        if t == "w":
            return [[]]
        op, a, b = t
        if op == "&":
            return alternatives(a) + alternatives(b)
        return [[a, *p] for p in alternatives(b)]

    for selection in itertools.product(*(alternatives(t) for t in rows)):
        columns = itertools.zip_longest(*selection, fillvalue="T")
        if all(rows_hold(col) for col in columns):
            return False
    return True


def chain(row):
    result = "w"
    for a in reversed(row):
        result = ("→", a, result)
    return result


Q = "(T -> w -> w) & (w -> T -> w)"
NO_ATOMS = f"(T -> ({Q}) -> w) & (w -> (w -> w -> w) -> w)"
ATOM_EXISTS = f"({NO_ATOMS}) -> w"


class ScottTests(unittest.TestCase):
    def test_notation(self):
        self.assertEqual(s.parse("ω ∩ Ω → ω → ω"), s.parse("(w & T) -> (w -> w)"))
        for invalid in ("", "φ", "w T", "w ->", "w &", "(T", "w)"):
            with self.assertRaises(ValueError):
                s.parse(invalid)

    def test_controls(self):
        for text in ["T", "w -> w", "w -> T -> w", "(T -> w) -> w",
                     "((w -> w) -> w) -> w", "T & (T -> (w -> w))",
                     "(w -> w) & (w -> T -> w)", "(T -> T) & (w -> w)"]:
            self.assertIsNone(s.counterexample(s.parse(text)), text)
        for text in ["w", "T -> w", "(w -> w) -> w", Q, f"(({Q}) -> w) -> w"]:
            self.assertIsNotNone(s.counterexample(s.parse(text)), text)

    def test_common_position(self):
        rows = [p for n in range(4) for p in itertools.product("wT", repeat=n)]
        for a, b in itertools.product(rows, repeat=2):
            query = ("&", chain(a), chain(b))
            expected = any(x == y == "w" for x, y in zip(a, b))
            self.assertEqual(s.counterexample(query) is None, expected, (a, b))
        self.assertIsNotNone(s.counterexample(s.parse(
            "(T→w→w→w) & (w→T→w→w) & (w→w→T→w)")))

    def test_against_finite_powersets(self):
        ts = ["w", "T", "w -> w", "T -> w", Q, NO_ATOMS,
              ATOM_EXISTS, f"(({Q}) -> w) -> w", "((w -> T) & w) -> w"]
        for text in ts:
            t = s.parse(text)
            for n in range(1, 6):
                x = s.clip(s.Cell(0, n, False), s.bound(t))
                self.assertEqual(s.good(((t, x),)), rows_hold([t] * n), (text, n))
        family = [s.parse(t) for t in ts[:5]]
        for a, b in itertools.product(family, repeat=2):
            for n, m in [(1, 1), (2, 1), (1, 3)]:
                col = tuple((t, s.clip(s.Cell(0, k, False), s.bound(t)))
                            for t, k in ((a, n), (b, m)))
                self.assertEqual(s.good(col), rows_hold([a] * n + [b] * m))

    def test_infinite_countermodel(self):
        t = s.parse(ATOM_EXISTS)
        self.assertEqual(s.counterexample(t), s.Cell(0, 0, True))
        for q in (1, 2, 10, 10000):
            self.assertTrue(s.good(((t, s.clip(s.Cell(0, q, False), s.bound(t))),)))

    def test_capped_parent(self):
        for text in [Q, NO_ATOMS, "(w -> w) & (T -> w) & w"]:
            t = s.parse(text)
            cap = s.bound(t)
            for p in range(cap.level + 2):
                for x in s.positive(p, cap.count + 2):
                    self.assertEqual(s.partitions(t, x), s.partitions(t, s.clip(x, cap)), x)

    def test_all_trees_through_four_leaves_on_small_powersets(self):
        def types(n):
            if n == 1:
                return ["w", "T"]
            return [(op, a, b) for k in range(1, n)
                    for a in types(k) for b in types(n-k) for op in ("&", "→")]

        total = 0
        for leaves in range(1, 5):
            for t in types(leaves):
                for n in range(1, 4):
                    expected = rows_hold([t] * n)
                    x = s.clip(s.Cell(0, n, False), s.bound(t))
                    self.assertEqual(s.good(((t, x),)), expected, (t, n))
                    if not expected:
                        self.assertIsNotNone(s.counterexample(t), (t, n))
                    total += 1
        self.assertEqual(total, 2142)

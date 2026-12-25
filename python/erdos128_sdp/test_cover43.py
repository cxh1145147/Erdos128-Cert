"""Negative controls for the closed 1/43 cover."""
from fractions import Fraction as F
import unittest

from .certificate import read
from .route_b_cover43_replay import LEFT, OUT, RIGHT, Replay, coverage


class TestIntervals(unittest.TestCase):
    def test_chain(self):
        mid = (LEFT + RIGHT) / 2
        eps = F(1, 10**30)
        coverage([(LEFT, mid), (mid, RIGHT)])
        coverage([(LEFT, mid + eps), (mid, RIGHT)])
        for bad in ([], [(LEFT + eps, RIGHT)], [(LEFT, RIGHT - eps)],
                    [(LEFT, mid), (mid + eps, RIGHT)], [(RIGHT, LEFT)]):
            with self.subTest(chain=bad), self.assertRaises(ValueError):
                coverage(bad)


class TestWitnesses(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.replay = Replay()
        cls.files = {}
        for path in sorted(OUT.glob("*.json.gz")):
            cls.files.setdefault(read(path)["tier"], path)

    def test_corrupted_raw_square(self):
        d = read(self.files["order9_odd"])
        _, rows = next(pair for pair in d["cert"]["sos"]
                       if self.replay.band9.pool[pair[0]][1].root[0] == 5)
        rows[0][0] += 10**30
        with self.assertRaisesRegex(ValueError, "failed strict negativity"):
            self.replay.check(d)

    def test_wrong_tier(self):
        d = read(self.files["order9_odd"])
        with self.assertRaisesRegex(ValueError, "invalid block"):
            self.replay.check(dict(d, tier="order9_r7"))

    def test_negative_multiplier(self):
        d = read(self.files["order9_r7"])
        d["cert"]["ge"][0][1] *= -1
        with self.assertRaisesRegex(ValueError, "invalid scalar"):
            self.replay.check(d)

    def test_claim_does_not_replace_replay(self):
        d = read(self.files["order8"])
        d["checked"]["bound"] = "1/44"
        with self.assertRaisesRegex(ValueError, "stale check data"):
            self.replay.check(d)


if __name__ == "__main__":
    unittest.main()

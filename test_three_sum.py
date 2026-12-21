import itertools
import random
import unittest

from three_sum import Solution, three_sum


def oracle(nums: list[int]) -> set[tuple[int, int, int]]:
    return {
        tuple(sorted((a, b, c)))
        for a, b, c in itertools.combinations(nums, 3)
        if a + b + c == 0
    }


class ThreeSumTests(unittest.TestCase):
    def check_case(self, nums: list[int]) -> None:
        before = nums.copy()
        result = three_sum(nums)
        triples = [tuple(t) for t in result]
        self.assertEqual(set(triples), oracle(nums), nums)
        self.assertEqual(len(triples), len(set(triples)), nums)
        self.assertTrue(all(list(t) == sorted(t) for t in triples), nums)
        self.assertEqual(nums, before)

    def test_examples_and_multiplicities(self) -> None:
        for nums in (
            [], [0], [0, 0], [0, 0, 0], [0, 0, 0, 0],
            [-1, 0, 1, 2, -1, -4], [0, 1, 1],
            [-2, 1, 1], [-1, -1, 2], [1, 2, 3], [-3, -2, -1],
            [-10**100, 0, 10**100],
        ):
            self.check_case(nums)
        self.assertEqual(Solution().threeSum([0, 0, 0]), [[0, 0, 0]])

    def test_exhaustive_small_arrays(self) -> None:
        # 97,656 arrays: all lengths 0..7 over five integer values.
        for length in range(8):
            for values in itertools.product(range(-2, 3), repeat=length):
                self.check_case(list(values))

    def test_random_arrays(self) -> None:
        rng = random.Random(20261029)
        for _ in range(500):
            self.check_case([rng.randrange(-20, 21) for _ in range(rng.randrange(31))])


if __name__ == "__main__":
    unittest.main()

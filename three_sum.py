"""Three Sum: expected O(n^2) time, O(n + r) space for r results."""


def three_sum(nums: list[int]) -> list[list[int]]:
    result: list[list[int]] = []
    emitted: set[tuple[int, int, int]] = set()

    for i, a in enumerate(nums):
        seen: set[int] = set()
        for j, b in enumerate(nums):
            if j == i:
                continue

            # Before processing j: seen = {nums[k] | k < j and k != i}.
            c = -a - b
            if a <= b and a <= c and c in seen:
                triple = (a, min(b, c), max(b, c))
                if triple not in emitted:
                    emitted.add(triple)
                    result.append(list(triple))

            seen.add(b)

    return result


class Solution:
    def threeSum(self, nums: list[int]) -> list[list[int]]:
        return three_sum(nums)


if __name__ == "__main__":
    print(three_sum([-1, 0, 1, 2, -1, -4]))

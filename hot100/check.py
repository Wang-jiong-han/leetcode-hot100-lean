"""Offline regression suite. Every catalog entry must have a passing case."""

from collections import Counter
from itertools import permutations, product
from math import prod
from pathlib import Path
from random import Random
from statistics import median

from .solutions import (
    ListNode,
    LRUCache,
    MedianFinder,
    MinStack,
    Node,
    Solution,
    TreeNode,
    Trie,
    nodes,
)


def chain(*xs):
    head = None
    for x in reversed(xs):
        head = ListNode(x, head)
    return head


def values(head):
    return [x.val for x in nodes(head)]


def examples():
    s = Solution()
    passed = Counter()

    def check(i, actual, expected):
        if actual != expected:
            raise AssertionError((i, actual, expected))
        passed[i] += 1

    def mutate(i, fn, a, expected, *args):
        check(i, fn(a, *args), None)
        check(i, a, expected)

    check(1, s.twoSum([3, 3], 6), [0, 1])
    check(
        49,
        s.groupAnagrams(["eat", "tea", "tan", "ate", "nat", "bat"]),
        [["eat", "tea", "ate"], ["tan", "nat"], ["bat"]],
    )
    check(128, s.longestConsecutive([100, 4, 200, 1, 3, 2, 2]), 4)
    mutate(283, s.moveZeroes, [0, 1, 0, 3, 12], [1, 3, 12, 0, 0])
    check(11, s.maxArea([1, 8, 6, 2, 5, 4, 8, 3, 7]), 49)
    check(15, sorted(s.threeSum([-1, 0, 1, 2, -1, -4])), [[-1, -1, 2], [-1, 0, 1]])
    check(42, s.trap([4, 2, 0, 3, 2, 5]), 9)
    check(3, s.lengthOfLongestSubstring("abcabcbb"), 3)
    check(438, s.findAnagrams("cbaebabacd", "abc"), [0, 6])
    check(560, s.subarraySum([1, -1, 0], 0), 3)
    check(239, s.maxSlidingWindow([1, 3, -1, -3, 5, 3, 6, 7], 3), [3, 3, 5, 5, 6, 7])
    check(76, s.minWindow("ADOBECODEBANC", "ABC"), "BANC")
    check(53, s.maxSubArray([-2, 1, -3, 4, -1, 2, 1, -5, 4]), 6)
    check(56, s.merge([[1, 3], [2, 6], [8, 10], [10, 15]]), [[1, 6], [8, 15]])
    mutate(189, s.rotate189, [1, 2, 3, 4], [4, 1, 2, 3], 5)
    check(238, s.productExceptSelf([1, 2, 0, 4]), [0, 0, 8, 0])
    check(41, s.firstMissingPositive([3, 4, -1, 1]), 2)
    mutate(73, s.setZeroes, [[1, 0], [3, 4]], [[0, 0], [3, 0]])
    check(54, s.spiralOrder([[1, 2, 3], [4, 5, 6]]), [1, 2, 3, 6, 5, 4])
    mutate(48, s.rotate48, [[1, 2], [3, 4]], [[3, 1], [4, 2]])
    check(240, s.searchMatrix240([[1, 4], [2, 5]], 2), True)
    shared = chain(8, 9)
    a = ListNode(1, shared)
    b = ListNode(1, ListNode(7, shared))
    check(160, s.getIntersectionNode(a, b), shared)
    check(160, s.getIntersectionNode(chain(1), chain(1)), None)
    check(206, values(s.reverseList(chain(1, 2, 3))), [3, 2, 1])
    check(234, s.isPalindrome(chain(1, 2, 2, 1)), True)
    check(141, s.hasCycle(a), False)
    shared.next.next = shared
    check(141, s.hasCycle(a), True)
    check(142, s.detectCycle(a), shared)
    shared.next.next = None
    check(21, values(s.mergeTwoLists(chain(1, 4), chain(2, 3))), [1, 2, 3, 4])
    check(2, values(s.addTwoNumbers(chain(9, 9), chain(1))), [0, 0, 1])
    check(19, values(s.removeNthFromEnd(chain(1, 2, 3), 3)), [2, 3])
    check(24, values(s.swapPairs(chain(1, 2, 3))), [2, 1, 3])
    check(25, values(s.reverseKGroup(chain(1, 2, 3, 4, 5), 3)), [3, 2, 1, 4, 5])
    x = Node(1, Node(2))
    x.random = x.next
    x.next.random = x
    y = s.copyRandomList(x)
    check(138, values(y), [1, 2])
    check(138, {x, x.next}.isdisjoint({y, y.next}), True)
    check(138, (y.random, y.next.random), (y.next, y))
    check(148, values(s.sortList(chain(4, 2, 1, 3))), [1, 2, 3, 4])
    check(
        23,
        values(s.mergeKLists([chain(1, 4), chain(1, 3), None, chain(2)])),
        [1, 1, 2, 3, 4],
    )
    cache = LRUCache(2)
    cache.put(1, 3)
    cache.put(2, 4)
    check(146, cache.get(1), 3)
    cache.put(3, 5)
    check(146, cache.get(2), -1)
    t = TreeNode(2, TreeNode(1), TreeNode(3))
    check(94, s.inorderTraversal(t), [1, 2, 3])
    check(104, s.maxDepth(t), 2)
    check(226, s.inorderTraversal(s.invertTree(t)), [3, 2, 1])
    s.invertTree(t)
    check(101, s.isSymmetric(TreeNode(2, TreeNode(1), TreeNode(1))), True)
    check(543, s.diameterOfBinaryTree(t), 2)
    check(102, s.levelOrder(t), [[2], [1, 3]])
    check(108, s.levelOrder(s.sortedArrayToBST([1, 2, 3])), [[2], [1, 3]])
    check(98, s.isValidBST(t), True)
    check(98, s.isValidBST(TreeNode(1, TreeNode(1))), False)
    check(230, s.kthSmallest(t, 2), 2)
    check(199, s.rightSideView(t), [2, 3])
    check(
        105,
        s.levelOrder(s.buildTree([3, 9, 20, 15, 7], [9, 3, 15, 20, 7])),
        [[3], [9, 20], [15, 7]],
    )
    check(437, s.pathSum(t, 3), 2)
    check(236, s.lowestCommonAncestor(t, t.left, t.right), t)
    check(124, s.maxPathSum(t), 6)
    check(124, s.maxPathSum(TreeNode(-5)), -5)
    p, q = t.left, t.right
    check(114, s.flatten(t), None)
    check(
        114,
        (t.left, p.left, q.left, t.right, p.right, q.right),
        (None, None, None, p, q, None),
    )
    check(200, s.numIslands([list("101"), list("100")]), 2)
    check(994, s.orangesRotting([[2, 1, 1], [1, 1, 0], [0, 1, 1]]), 4)
    check(994, s.orangesRotting([[2, 0, 1]]), -1)
    check(207, s.canFinish(2, [[1, 0], [0, 1]]), False)
    check(207, s.canFinish(2, [[1, 0]]), True)
    trie = Trie()
    trie.insert("abc")
    check(
        208,
        (trie.search("abc"), trie.search("ab"), trie.startsWith("ab")),
        (True, False, True),
    )
    check(46, s.permute([1, 2]), [[1, 2], [2, 1]])
    check(78, sorted(s.subsets([1, 2])), [[], [1], [1, 2], [2]])
    check(17, s.letterCombinations("23"), "ad ae af bd be bf cd ce cf".split())
    check(39, s.combinationSum([2, 3, 6, 7], 7), [[2, 2, 3], [7]])
    check(
        22, s.generateParenthesis(3), ["((()))", "(()())", "(())()", "()(())", "()()()"]
    )
    check(79, s.exist([list("AB"), list("CD")], "ABD"), True)
    check(79, s.exist([list("AB")], "ABA"), False)
    check(131, s.partition("aab"), [["a", "a", "b"], ["aa", "b"]])
    check(
        51,
        s.solveNQueens(4),
        [[".Q..", "...Q", "Q...", "..Q."], ["..Q.", "Q...", "...Q", ".Q.."]],
    )
    check(35, s.searchInsert([1, 3, 5], 4), 2)
    check(74, s.searchMatrix74([[1, 2], [3, 4]], 3), True)
    check(34, s.searchRange([5, 7, 7, 8, 8, 10], 8), [3, 4])
    check(33, s.search([4, 5, 6, 7, 0, 1, 2], 0), 4)
    check(153, s.findMin([3, 4, 5, 1, 2]), 1)
    check(4, s.findMedianSortedArrays([1, 2], [3, 4]), 2.5)
    check(20, s.isValid("([)]"), False)
    stack = MinStack()
    stack.push(3)
    stack.push(1)
    check(155, stack.getMin(), 1)
    stack.pop()
    check(155, stack.top(), 3)
    check(394, s.decodeString("3[a2[c]]"), "accaccacc")
    check(
        739,
        s.dailyTemperatures([73, 74, 75, 71, 69, 72, 76, 73]),
        [1, 1, 4, 2, 1, 1, 0, 0],
    )
    check(84, s.largestRectangleArea([2, 1, 5, 6, 2, 3]), 10)
    check(215, s.findKthLargest([3, 2, 1, 5, 6, 4], 2), 5)
    check(347, sorted(s.topKFrequent([1, 1, 1, 2, 2, 3], 2)), [1, 2])
    stream = MedianFinder()
    stream.addNum(1)
    stream.addNum(2)
    check(295, stream.findMedian(), 1.5)
    stream.addNum(3)
    check(295, stream.findMedian(), 2)
    check(121, s.maxProfit([7, 1, 5, 3, 6, 4]), 5)
    check(55, s.canJump([3, 2, 1, 0, 4]), False)
    check(45, s.jump([2, 3, 1, 1, 4]), 2)
    check(763, s.partitionLabels("ababcbacadefegdehijhklij"), [9, 7, 8])
    check(70, s.climbStairs(5), 8)
    check(118, s.generate(4), [[1], [1, 1], [1, 2, 1], [1, 3, 3, 1]])
    check(198, s.rob([2, 7, 9, 3, 1]), 12)
    check(279, s.numSquares(12), 3)
    check(322, s.coinChange([1, 2, 5], 11), 3)
    check(322, s.coinChange([2], 3), -1)
    check(139, s.wordBreak("leetcode", ["leet", "code"]), True)
    check(300, s.lengthOfLIS([10, 9, 2, 5, 3, 7, 101, 18]), 4)
    check(152, s.maxProduct([2, 3, -2, 4]), 6)
    check(416, s.canPartition([1, 5, 11, 5]), True)
    check(32, s.longestValidParentheses(")()())"), 4)
    check(62, s.uniquePaths(3, 7), 28)
    check(64, s.minPathSum([[1, 3, 1], [1, 5, 1], [4, 2, 1]]), 7)
    check(5, s.longestPalindrome("babad"), "bab")
    check(1143, s.longestCommonSubsequence("abcde", "ace"), 3)
    check(72, s.minDistance("horse", "ros"), 3)
    check(136, s.singleNumber([4, 1, 2, 1, 2]), 4)
    check(169, s.majorityElement([3, 2, 3]), 3)
    mutate(75, s.sortColors, [2, 0, 1, 0], [0, 0, 1, 2])
    mutate(31, s.nextPermutation, [1, 3, 2], [2, 1, 3])
    check(287, s.findDuplicate([1, 3, 4, 2, 2]), 2)

    catalog = (
        Path(__file__).with_name("index.tsv").read_text(encoding="utf-8").splitlines()
    )
    ids = {int(row.split()[0]) for row in catalog}
    if len(ids) != 100 or ids != passed.keys():
        raise AssertionError(ids ^ passed.keys())
    print("Examples:", len(passed), "problems,", passed.total(), "assertions")

    for n in range(1, 6):
        for tup in product(range(3), repeat=n):
            a = list(tup)
            spans = [a[i:j] for i in range(n) for j in range(i + 1, n + 1)]
            check(
                42,
                s.trap(a),
                sum(min(max(a[: i + 1]), max(a[i:])) - x for i, x in enumerate(a)),
            )
            check(84, s.largestRectangleArea(a), max(len(t) * min(t) for t in spans))
            check(11, s.maxArea(a), max((len(t) - 1) * min(t[0], t[-1]) for t in spans))
            check(
                238,
                s.productExceptSelf(a),
                [prod(a[:i] + a[i + 1 :]) for i in range(n)],
            )
            check(
                41,
                s.firstMissingPositive(a.copy()),
                next(i for i in range(1, n + 2) if i not in a),
            )
            check(560, s.subarraySum(a, 2), sum(sum(t) == 2 for t in spans))
            check(121, s.maxProfit(a), max(t[-1] - t[0] for t in spans))
            mutate(75, s.sortColors, a.copy(), sorted(a))
            perms = sorted(set(permutations(a)))
            mutate(
                31,
                s.nextPermutation,
                a.copy(),
                list(perms[(perms.index(tup) + 1) % len(perms)]),
            )
            for k in range(1, n + 1):
                check(
                    239,
                    s.maxSlidingWindow(a, k),
                    [max(t) for t in spans if len(t) == k],
                )
                check(
                    25,
                    values(s.reverseKGroup(chain(*a), k)),
                    [
                        v
                        for i in range(0, n, k)
                        for v in (a[i : i + k][::-1] if i + k <= n else a[i:])
                    ],
                )
    rng = Random(100)
    for _ in range(400):
        a = [rng.randint(-10, 10) for _ in range(rng.randrange(1, 25))]
        i = rng.randrange(len(a) + 1)
        check(4, s.findMedianSortedArrays(sorted(a[:i]), sorted(a[i:])), median(a))
        stream = MedianFinder()
        for j, x in enumerate(a):
            stream.addNum(x)
            check(295, stream.findMedian(), median(a[: j + 1]))
        spans = [a[i:j] for i in range(len(a)) for j in range(i + 1, len(a) + 1)]
        check(53, s.maxSubArray(a), max(map(sum, spans)))
        check(152, s.maxProduct(a), max(map(prod, spans)))
    print("Total including exhaustive and seeded checks:", passed.total())


if __name__ == "__main__":
    examples()

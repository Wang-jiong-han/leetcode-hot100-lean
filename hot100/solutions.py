"""Run from the project root. Methods use LeetCode names except the
two rotate and searchMatrix overloads, named by problem number below.
"""

from bisect import bisect_left, bisect_right
from collections import Counter, OrderedDict, defaultdict, deque
from heapq import heappop, heappush, nlargest
from itertools import pairwise, permutations, product
from math import comb, inf, isqrt

from three_sum import three_sum


class ListNode:
    def __init__(self, val=0, next=None):
        self.val, self.next = val, next


class Node(ListNode):
    def __init__(self, x, next=None, random=None):
        super().__init__(x, next)
        self.random = random


class TreeNode:
    def __init__(self, val=0, left=None, right=None):
        self.val, self.left, self.right = val, left, right


def nodes(head):
    while head:
        yield head
        head = head.next


def postorder(root):
    stack = [(root, False)]
    while stack:
        x, seen = stack.pop()
        if x is not None:
            if seen:
                yield x
            else:
                stack.extend([(x, True), (x.right, False), (x.left, False)])


def neighbors(grid, i, j):
    for u, v in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1)):
        if 0 <= u < len(grid) and 0 <= v < len(grid[0]):
            yield u, v


class Solution:
    def twoSum(self, nums, target):
        seen = {}
        for i, x in enumerate(nums):
            if target - x in seen:
                return [seen[target - x], i]
            seen[x] = i
        return []

    def groupAnagrams(self, strs):
        groups = defaultdict(list)
        for s in strs:
            groups[tuple(sorted(s))].append(s)
        return list(groups.values())

    def longestConsecutive(self, nums):
        pool = set(nums)
        ans = 0
        for x in pool:
            if x - 1 not in pool:
                y = x + 1
                while y in pool:
                    y += 1
                ans = max(ans, y - x)
        return ans

    def moveZeroes(self, nums):
        j = 0
        for i, x in enumerate(nums):
            if x:
                nums[j], nums[i] = nums[i], nums[j]
                j += 1

    def maxArea(self, height):
        l, r = 0, len(height) - 1
        ans = 0
        while l < r:
            ans = max(ans, (r - l) * min(height[l], height[r]))
            if height[l] < height[r]:
                l += 1
            else:
                r -= 1
        return ans

    def threeSum(self, nums):
        return three_sum(nums)

    def trap(self, height):
        i, j = 0, len(height) - 1
        left = right = ans = 0
        while i <= j:
            if left <= right:
                left = max(left, height[i])
                ans += left - height[i]
                i += 1
            else:
                right = max(right, height[j])
                ans += right - height[j]
                j -= 1
        return ans

    def lengthOfLongestSubstring(self, s):
        last = {}
        l = best = 0
        for i, c in enumerate(s):
            l = max(l, last.get(c, -1) + 1)
            best = max(best, i - l + 1)
            last[c] = i
        return best

    def findAnagrams(self, s, p):
        want, window = Counter(p), Counter()
        ans = []
        for i, c in enumerate(s):
            window[c] += 1
            if i >= len(p):
                window[s[i - len(p)]] -= 1
            if window == want:
                ans.append(i + 1 - len(p))
        return ans

    def subarraySum(self, nums, k):
        freq = Counter({0: 1})
        ans = total = 0
        for x in nums:
            total += x
            ans += freq[total - k]
            freq[total] += 1
        return ans

    def maxSlidingWindow(self, nums, k):
        q = deque()
        ans = []
        for i, x in enumerate(nums):
            while q and q[0] <= i - k:
                q.popleft()
            while q and nums[q[-1]] <= x:
                q.pop()
            q.append(i)
            if i + 1 >= k:
                ans.append(nums[q[0]])
        return ans

    def minWindow(self, s, t):
        if not t:
            return ""
        need = Counter(t)
        missing = len(t)
        start = l = 0
        size = inf
        for r, c in enumerate(s, 1):
            missing -= need[c] > 0
            need[c] -= 1
            while not missing:
                if r - l < size:
                    start, size = l, r - l
                need[s[l]] += 1
                missing += need[s[l]] > 0
                l += 1
        return "" if size == inf else s[start : start + size]

    def maxSubArray(self, nums):
        best = end = nums[0]
        for i in range(1, len(nums)):
            end = max(end, 0) + nums[i]
            best = max(end, best)
        return best

    def merge(self, intervals):
        out = []
        for a, b in sorted(intervals):
            if out and a <= out[-1][1]:
                out[-1][1] = max(b, out[-1][1])
            else:
                out.append([a, b])
        return out

    def rotate189(self, nums, k):
        def rev(l, r):
            while l < r:
                nums[l], nums[r] = nums[r], nums[l]
                l += 1
                r -= 1

        if not nums:
            return
        k %= len(nums)
        rev(0, len(nums) - 1)
        rev(0, k - 1)
        rev(k, len(nums) - 1)

    def productExceptSelf(self, nums):
        out = []
        p = 1
        for x in nums:
            out.append(p)
            p *= x
        p = 1
        for i in reversed(range(len(nums))):
            out[i] *= p
            p *= nums[i]
        return out

    def firstMissingPositive(self, nums):
        n = len(nums)
        for i in range(n):
            while 1 <= nums[i] <= n and nums[nums[i] - 1] != nums[i]:
                j = nums[i] - 1
                nums[i], nums[j] = nums[j], nums[i]
        return next((i for i, x in enumerate(nums, 1) if i != x), n + 1)

    def setZeroes(self, matrix):
        m, n = len(matrix), len(matrix[0])
        row = 0 in matrix[0]
        col = any(r[0] == 0 for r in matrix)
        for i in range(1, m):
            for j in range(1, n):
                if not matrix[i][j]:
                    matrix[i][0] = matrix[0][j] = 0
        for i in range(1, m):
            for j in range(1, n):
                if not matrix[i][0] or not matrix[0][j]:
                    matrix[i][j] = 0
        if row:
            for j in range(n):
                matrix[0][j] = 0
        if col:
            for r in matrix:
                r[0] = 0

    def spiralOrder(self, matrix):
        a, b, c, d = 0, len(matrix) - 1, 0, len(matrix[0]) - 1
        out = []
        while a <= b and c <= d:
            out.extend(matrix[a][c : d + 1])
            for i in range(a + 1, b + 1):
                out.append(matrix[i][d])
            if a < b:
                out.extend(reversed(matrix[b][c:d]))
            if c < d:
                for i in range(b - 1, a, -1):
                    out.append(matrix[i][c])
            a += 1
            b -= 1
            c += 1
            d -= 1
        return out

    def rotate48(self, matrix):
        matrix.reverse()
        for i in range(len(matrix)):
            for j in range(i):
                matrix[i][j], matrix[j][i] = matrix[j][i], matrix[i][j]

    def searchMatrix240(self, matrix, target):
        i, j = 0, len(matrix[0]) - 1
        while i < len(matrix) and j >= 0:
            v = matrix[i][j]
            if v == target:
                return True
            if v > target:
                j -= 1
            else:
                i += 1
        return False

    def getIntersectionNode(self, headA, headB):
        a, b = headA, headB
        while a is not b:
            a = a.next if a else headB
            b = b.next if b else headA
        return a

    def reverseList(self, head):
        prev = None
        while head:
            nxt = head.next
            head.next = prev
            prev, head = head, nxt
        return prev

    def isPalindrome(self, head):
        vals = [n.val for n in nodes(head)]
        return vals == vals[::-1]

    def hasCycle(self, head):
        return self.detectCycle(head) is not None

    def detectCycle(self, head):
        slow = fast = head
        while fast and fast.next:
            slow = slow.next
            fast = fast.next.next
            if slow is fast:
                while head is not slow:
                    head = head.next
                    slow = slow.next
                return head
        return None

    def mergeTwoLists(self, a, b):
        tail = dummy = ListNode()
        while a and b:
            if a.val > b.val:
                a, b = b, a
            tail.next = a
            tail, a = a, a.next
        tail.next = a or b
        return dummy.next

    def addTwoNumbers(self, a, b):
        tail = dummy = ListNode()
        carry = 0
        while a or b or carry:
            if a:
                carry += a.val
                a = a.next
            if b:
                carry += b.val
                b = b.next
            carry, x = divmod(carry, 10)
            tail.next = ListNode(x)
            tail = tail.next
        return dummy.next

    def removeNthFromEnd(self, head, n):
        slow = fast = dummy = ListNode(0, head)
        for _ in range(n):
            fast = fast.next
        while fast.next:
            fast = fast.next
            slow = slow.next
        slow.next = slow.next.next
        return dummy.next

    def swapPairs(self, head):
        return self.reverseKGroup(head, 2)

    def reverseKGroup(self, head, k):
        prev = dummy = ListNode(0, head)
        while True:
            end = prev
            for _ in range(k):
                end = end.next
                if not end:
                    return dummy.next
            tail = prev.next
            for _ in range(k - 1):
                moved = tail.next
                tail.next = moved.next
                moved.next = prev.next
                prev.next = moved
            prev = tail

    def copyRandomList(self, head):
        clone = {x: Node(x.val) for x in nodes(head)}
        for x, y in clone.items():
            y.next = clone.get(x.next)
            y.random = clone.get(x.random)
        return clone.get(head)

    def sortList(self, head):
        if not head or not head.next:
            return head
        slow, fast = head, head.next
        while fast and fast.next:
            slow = slow.next
            fast = fast.next.next
        mid = slow.next
        slow.next = None
        return self.mergeTwoLists(self.sortList(head), self.sortList(mid))

    def mergeKLists(self, lists):
        heap = []
        for i, x in enumerate(lists):
            if x:
                heappush(heap, (x.val, i, x))
        tail = dummy = ListNode()
        while heap:
            _, i, x = heappop(heap)
            tail.next = x
            tail = x
            if x.next:
                heappush(heap, (x.next.val, i, x.next))
        return dummy.next

    def inorderTraversal(self, root):
        stack = []
        out = []
        while root or stack:
            while root:
                stack.append(root)
                root = root.left
            root = stack.pop()
            out.append(root.val)
            root = root.right
        return out

    def maxDepth(self, root):
        heights = {None: 0}
        for x in postorder(root):
            heights[x] = 1 + max(heights[x.left], heights[x.right])
        return heights[root]

    def invertTree(self, root):
        for x in postorder(root):
            x.left, x.right = x.right, x.left
        return root

    def isSymmetric(self, root):
        q = [(root, root)]
        while q:
            a, b = q.pop()
            if not a or not b:
                if a is not b:
                    return False
                continue
            if a.val != b.val:
                return False
            q.extend([(a.left, b.right), (a.right, b.left)])
        return True

    def diameterOfBinaryTree(self, root):
        heights = {None: 0}
        ans = 0
        for x in postorder(root):
            a, b = heights[x.left], heights[x.right]
            ans = max(ans, a + b)
            heights[x] = 1 + max(a, b)
        return ans

    def levelOrder(self, root):
        level = [root] if root else []
        ans = []
        while level:
            ans.append([x.val for x in level])
            level = [y for x in level for y in (x.left, x.right) if y]
        return ans

    def sortedArrayToBST(self, nums):
        def make(i, j):
            if i >= j:
                return None
            m = (i + j) // 2
            return TreeNode(nums[m], make(i, m), make(m + 1, j))

        return make(0, len(nums))

    def isValidBST(self, root):
        vals = self.inorderTraversal(root)
        return all(a < b for a, b in pairwise(vals))

    def kthSmallest(self, root, k):
        stack = []
        while root or stack:
            while root:
                stack.append(root)
                root = root.left
            root = stack.pop()
            k -= 1
            if not k:
                return root.val
            root = root.right

    def rightSideView(self, root):
        return [row[-1] for row in self.levelOrder(root)]

    def flatten(self, root):
        stack = [root] if root else []
        while stack:
            x = stack.pop()
            if x.right:
                stack.append(x.right)
            if x.left:
                stack.append(x.left)
            x.left = None
            x.right = stack[-1] if stack else None

    def buildTree(self, preorder, inorder):
        if not preorder:
            return None
        root = TreeNode(preorder[0])
        stack = [root]
        j = 0
        for v in preorder[1:]:
            x = TreeNode(v)
            if stack[-1].val != inorder[j]:
                stack[-1].left = x
            else:
                while stack and stack[-1].val == inorder[j]:
                    parent = stack.pop()
                    j += 1
                parent.right = x
            stack.append(x)
        return root

    def pathSum(self, root, targetSum):
        sums = Counter({0: 1})
        ans = 0
        stack = [(root, 0, False)]
        while stack:
            x, s, leaving = stack.pop()
            if not x:
                continue
            if leaving:
                sums[s] -= 1
                continue
            s += x.val
            ans += sums[s - targetSum]
            sums[s] += 1
            stack.extend([(x, s, True), (x.left, s, False), (x.right, s, False)])
        return ans

    def lowestCommonAncestor(self, root, p, q):
        parents = {root: None}
        stack = [root]
        while p not in parents or q not in parents:
            x = stack.pop()
            for y in (x.left, x.right):
                if y:
                    parents[y] = x
                    stack.append(y)
        path = set()
        while p:
            path.add(p)
            p = parents[p]
        while q not in path:
            q = parents[q]
        return q

    def maxPathSum(self, root):
        gains = {None: 0}
        best = -inf
        for x in postorder(root):
            a, b = gains[x.left], gains[x.right]
            best = max(best, a + b + x.val)
            gains[x] = max(0, x.val + max(a, b))
        return best

    def numIslands(self, grid):
        ans = 0
        for i, row in enumerate(grid):
            for j, val in enumerate(row):
                if val != "1":
                    continue
                ans += 1
                stack = [(i, j)]
                grid[i][j] = "0"
                while stack:
                    for u, v in neighbors(grid, *stack.pop()):
                        if grid[u][v] == "1":
                            grid[u][v] = "0"
                            stack.append((u, v))
        return ans

    def orangesRotting(self, grid):
        q = deque()
        fresh = 0
        for i, row in enumerate(grid):
            for j, x in enumerate(row):
                if x == 2:
                    q.append((i, j, 0))
                fresh += x == 1
        time = 0
        while q:
            i, j, time = q.popleft()
            for u, v in neighbors(grid, i, j):
                if grid[u][v] == 1:
                    grid[u][v] = 2
                    fresh -= 1
                    q.append((u, v, time + 1))
        return -1 if fresh else time

    def canFinish(self, numCourses, prerequisites):
        deg = [0] * numCourses
        edges = [[] for _ in deg]
        for a, b in prerequisites:
            edges[b].append(a)
            deg[a] += 1
        q = [i for i, d in enumerate(deg) if not d]
        for u in q:
            for v in edges[u]:
                deg[v] -= 1
                if not deg[v]:
                    q.append(v)
        return len(q) == numCourses

    def permute(self, nums):
        return list(map(list, permutations(nums)))

    def subsets(self, nums):
        out = [[]]
        for x in nums:
            out += [s + [x] for s in out]
        return out

    def letterCombinations(self, digits):
        keys = ["", "", "abc", "def", "ghi", "jkl", "mno", "pqrs", "tuv", "wxyz"]
        if not digits:
            return []
        return ["".join(p) for p in product(*(keys[int(d)] for d in digits))]

    def combinationSum(self, candidates, target):
        coins = sorted(candidates)
        ans = []

        def dfs(i, left, path):
            if left == 0:
                ans.append(path.copy())
                return
            for j in range(i, len(coins)):
                if coins[j] > left:
                    break
                path.append(coins[j])
                dfs(j, left - coins[j], path)
                path.pop()

        dfs(0, target, [])
        return ans

    def generateParenthesis(self, n):
        out = []

        def dfs(s, l, r):
            if r == n:
                out.append(s)
                return
            if l < n:
                dfs(s + "(", l + 1, r)
            if r < l:
                dfs(s + ")", l, r + 1)

        dfs("", 0, 0)
        return out

    def exist(self, board, word):
        seen = set()

        def dfs(i, j, k):
            if (i, j) in seen or board[i][j] != word[k]:
                return False
            if k == len(word) - 1:
                return True
            seen.add((i, j))
            ok = any(dfs(u, v, k + 1) for u, v in neighbors(board, i, j))
            seen.remove((i, j))
            return ok

        return any(dfs(i, j, 0) for i, row in enumerate(board) for j in range(len(row)))

    def partition(self, s):
        out = []

        def dfs(i, path):
            if i == len(s):
                out.append(path.copy())
                return
            for j in range(i + 1, len(s) + 1):
                t = s[i:j]
                if t == t[::-1]:
                    path.append(t)
                    dfs(j, path)
                    path.pop()

        dfs(0, [])
        return out

    def solveNQueens(self, n):
        ans = []
        mask = (1 << n) - 1

        def dfs(cols, left, right, rows):
            if cols == mask:
                ans.append(rows.copy())
                return
            free = mask & ~(cols | left | right)
            while free:
                bit = free & -free
                free -= bit
                i = bit.bit_length() - 1
                rows.append("." * i + "Q" + "." * (n - i - 1))
                dfs(cols | bit, (left | bit) << 1, (right | bit) >> 1, rows)
                rows.pop()

        dfs(0, 0, 0, [])
        return ans

    def searchInsert(self, nums, target):
        return bisect_left(nums, target)

    def searchMatrix74(self, matrix, target):
        n = len(matrix[0])
        lo, hi = 0, len(matrix) * n
        while lo < hi:
            mid = (lo + hi) // 2
            x = matrix[mid // n][mid % n]
            if x == target:
                return True
            if x < target:
                lo = mid + 1
            else:
                hi = mid
        return False

    def searchRange(self, nums, target):
        i = bisect_left(nums, target)
        if i == len(nums) or nums[i] != target:
            return [-1, -1]
        return [i, bisect_right(nums, target) - 1]

    def search(self, nums, target):
        lo, hi = 0, len(nums) - 1
        while lo <= hi:
            mid = (lo + hi) // 2
            if nums[mid] == target:
                return mid
            if nums[lo] <= nums[mid]:
                go_left = nums[lo] <= target < nums[mid]
            else:
                go_left = not nums[mid] < target <= nums[hi]
            if go_left:
                hi = mid - 1
            else:
                lo = mid + 1
        return -1

    def findMin(self, nums):
        l, r = 0, len(nums) - 1
        while l < r:
            mid = (l + r) // 2
            if nums[mid] > nums[r]:
                l = mid + 1
            else:
                r = mid
        return nums[l]

    def findMedianSortedArrays(self, a, b):
        if len(a) > len(b):
            a, b = b, a
        m, n = len(a), len(b)
        lo, hi = 0, m
        while lo <= hi:
            i = (lo + hi) // 2
            j = (m + n + 1) // 2 - i
            al = a[i - 1] if i else -inf
            ar = a[i] if i < m else inf
            bl = b[j - 1] if j else -inf
            br = b[j] if j < n else inf
            if al > br:
                hi = i - 1
            elif bl > ar:
                lo = i + 1
            elif (m + n) % 2:
                return max(al, bl)
            else:
                return (max(al, bl) + min(ar, br)) / 2

    def isValid(self, s):
        stack = []
        close = {"(": ")", "[": "]", "{": "}"}
        for c in s:
            if c in close:
                stack.append(close[c])
            elif not stack or stack.pop() != c:
                return False
        return not stack

    def decodeString(self, s):
        stack = []
        text = []
        k = 0
        for c in s:
            if c.isdigit():
                k = k * 10 + int(c)
            elif c == "[":
                stack.append((text, k))
                text = []
                k = 0
            elif c == "]":
                prev, n = stack.pop()
                prev.append("".join(text) * n)
                text = prev
            else:
                text.append(c)
        return "".join(text)

    def dailyTemperatures(self, temperatures):
        ans = [0] * len(temperatures)
        stack = []
        for i, x in enumerate(temperatures):
            while stack and temperatures[stack[-1]] < x:
                j = stack.pop()
                ans[j] = i - j
            stack.append(i)
        return ans

    def largestRectangleArea(self, heights):
        ans = 0
        stack = [-1]
        for i, x in enumerate(heights + [0]):
            while stack[-1] != -1 and heights[stack[-1]] > x:
                h = heights[stack.pop()]
                ans = max(ans, h * (i - 1 - stack[-1]))
            stack.append(i)
        return ans

    def findKthLargest(self, nums, k):
        return nlargest(k, nums)[-1]

    def topKFrequent(self, nums, k):
        buckets = [[] for _ in range(len(nums) + 1)]
        for x, f in Counter(nums).items():
            buckets[f].append(x)
        out = []
        for b in reversed(buckets):
            out.extend(b)
            if len(out) >= k:
                return out[:k]
        return out

    def maxProfit(self, prices):
        low = inf
        ans = 0
        for p in prices:
            low = min(p, low)
            ans = max(ans, p - low)
        return ans

    def canJump(self, nums):
        far = 0
        for i, x in enumerate(nums):
            if i > far:
                return False
            far = max(far, i + x)
        return True

    def jump(self, nums):
        end = far = ans = 0
        for i in range(len(nums) - 1):
            far = max(far, i + nums[i])
            if i == end:
                end = far
                ans += 1
        return ans

    def partitionLabels(self, s):
        last = {c: i for i, c in enumerate(s)}
        start = end = 0
        ans = []
        for i, c in enumerate(s):
            end = max(end, last[c])
            if i == end:
                ans.append(i - start + 1)
                start = i + 1
        return ans

    def climbStairs(self, n):
        a, b = 1, 1
        for _ in range(n):
            a, b = b, a + b
        return a

    def generate(self, numRows):
        ans = []
        row = [1]
        for _ in range(numRows):
            ans.append(row)
            row = [a + b for a, b in zip([0] + row, row + [0])]
        return ans

    def rob(self, nums):
        prev, cur = 0, 0
        for x in nums:
            prev, cur = cur, max(cur, prev + x)
        return cur

    def numSquares(self, n):
        dp = [0]
        for i in range(1, n + 1):
            dp.append(1 + min(dp[i - j * j] for j in range(1, isqrt(i) + 1)))
        return dp[n]

    def coinChange(self, coins, amount):
        dp = [0] + [inf] * amount
        for x in coins:
            for i in range(x, amount + 1):
                dp[i] = min(dp[i], dp[i - x] + 1)
        return dp[-1] if dp[-1] != inf else -1

    def wordBreak(self, s, wordDict):
        words = set(wordDict)
        sizes = {len(w) for w in words}
        dp = [True]
        for i in range(1, len(s) + 1):
            dp.append(
                any(i >= k and dp[i - k] and s[i - k : i] in words for k in sizes)
            )
        return dp[-1]

    def lengthOfLIS(self, nums):
        tails = []
        for x in nums:
            i = bisect_left(tails, x)
            if i == len(tails):
                tails.append(x)
            else:
                tails[i] = x
        return len(tails)

    def maxProduct(self, nums):
        low = high = ans = nums[0]
        for i in range(1, len(nums)):
            x = nums[i]
            low, high = min(x, low * x, high * x), max(x, low * x, high * x)
            ans = max(ans, high)
        return ans

    def canPartition(self, nums):
        total = sum(nums)
        if total % 2:
            return False
        reachable = 1
        for x in nums:
            reachable |= reachable << x
        return bool((reachable >> (total // 2)) & 1)

    def longestValidParentheses(self, s):
        stack = [-1]
        ans = 0
        for i, c in enumerate(s):
            if c == "(":
                stack.append(i)
            else:
                stack.pop()
                if not stack:
                    stack.append(i)
                else:
                    ans = max(ans, i - stack[-1])
        return ans

    def uniquePaths(self, m, n):
        return comb(m + n - 2, m - 1)

    def minPathSum(self, grid):
        dp = [inf] * len(grid[0])
        dp[0] = 0
        for row in grid:
            for i, x in enumerate(row):
                dp[i] = x + min(dp[i], dp[i - 1] if i else inf)
        return dp[-1]

    def longestPalindrome(self, s):
        a = b = 0
        for i in range(2 * len(s) - 1):
            l, r = i // 2, (i + 1) // 2
            while l >= 0 and r < len(s) and s[l] == s[r]:
                l -= 1
                r += 1
            if r - l - 1 > b - a:
                a, b = l + 1, r
        return s[a:b]

    def longestCommonSubsequence(self, a, b):
        dp = [0] * (len(b) + 1)
        for x in a:
            diagonal = 0
            for j, y in enumerate(b, 1):
                old = dp[j]
                dp[j] = diagonal + 1 if x == y else max(old, dp[j - 1])
                diagonal = old
        return dp[-1]

    def minDistance(self, a, b):
        dp = list(range(len(b) + 1))
        for i, x in enumerate(a, 1):
            diagonal = dp[0]
            dp[0] = i
            for j, y in enumerate(b, 1):
                old = dp[j]
                dp[j] = diagonal if x == y else 1 + min(diagonal, old, dp[j - 1])
                diagonal = old
        return dp[-1]

    def singleNumber(self, nums):
        ans = 0
        for x in nums:
            ans ^= x
        return ans

    def majorityElement(self, nums):
        votes = 0
        for x in nums:
            if not votes:
                candidate = x
            votes += 1 if x == candidate else -1
        return candidate

    def sortColors(self, nums):
        l = i = 0
        r = len(nums) - 1
        while i <= r:
            if nums[i] == 2:
                nums[i], nums[r] = nums[r], nums[i]
                r -= 1
            else:
                if nums[i] == 0:
                    nums[i], nums[l] = nums[l], nums[i]
                    l += 1
                i += 1

    def nextPermutation(self, nums):
        i = len(nums) - 2
        while i >= 0 and nums[i] >= nums[i + 1]:
            i -= 1
        if i >= 0:
            j = len(nums) - 1
            while nums[j] <= nums[i]:
                j -= 1
            nums[i], nums[j] = nums[j], nums[i]
        l, r = i + 1, len(nums) - 1
        while l < r:
            nums[l], nums[r] = nums[r], nums[l]
            l += 1
            r -= 1

    def findDuplicate(self, nums):
        slow = fast = 0
        while True:
            slow = nums[slow]
            fast = nums[nums[fast]]
            if slow == fast:
                break
        slow = 0
        while slow != fast:
            slow = nums[slow]
            fast = nums[fast]
        return slow


class LRUCache:
    def __init__(self, capacity):
        self.data = OrderedDict()
        self.capacity = capacity

    def get(self, key):
        if key not in self.data:
            return -1
        self.data.move_to_end(key)
        return self.data[key]

    def put(self, key, value):
        self.data[key] = value
        self.data.move_to_end(key)
        if len(self.data) > self.capacity:
            self.data.popitem(last=False)


class Trie:
    def __init__(self):
        self.root = {}

    def insert(self, word):
        t = self.root
        for c in word:
            t = t.setdefault(c, {})
        t[None] = True

    def _find(self, word):
        t = self.root
        for c in word:
            if c not in t:
                return None
            t = t[c]
        return t

    def search(self, word):
        t = self._find(word)
        return t is not None and None in t

    def startsWith(self, prefix):
        return self._find(prefix) is not None


class MinStack:
    def __init__(self):
        self.stack = []

    def push(self, val):
        self.stack.append((val, min(val, self.getMin()) if self.stack else val))

    def pop(self):
        self.stack.pop()

    def top(self):
        return self.stack[-1][0]

    def getMin(self):
        return self.stack[-1][1]


class MedianFinder:
    def __init__(self):
        self.lo = []
        self.hi = []

    def addNum(self, num):
        heappush(self.lo, -num)
        heappush(self.hi, -heappop(self.lo))
        if len(self.hi) > len(self.lo):
            heappush(self.lo, -heappop(self.hi))

    def findMedian(self):
        if len(self.lo) > len(self.hi):
            return -self.lo[0]
        return (self.hi[0] - self.lo[0]) / 2

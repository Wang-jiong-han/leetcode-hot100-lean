# LeetCode 热题 100 验证记录

题目范围取自[力扣中国学习计划](https://leetcode.cn/studyplan/top-100-liked/)，[题号快照](index.tsv)含 17 组、100 个互异题号。日期为 2026-12-19。测试在本地运行，未向力扣提交。

| 项目 | 本次结果 |
|---|---|
| [Python 代码](solutions.py)与[测试](check.py) | 96 个方法、4 个设计类。100 题、120 项样例断言。加上穷举与固定种子对照共 13,769 项通过 |
| [Lean 入口](../CodewithProve/Hot100.lean) | [算法表](PROGRESS.md)覆盖 100 个题号的功能规格与计费界。复跑 [120 条算法样例](Examples.lean)及 101 条原参考样例 |
| [依赖审计](audit.py) | 484 个定理入口的依赖限于标准逻辑公理。脚本检查题号、证明入口、附加公理、占位证明及 `native_decide` |
| 竞争算法下界 | 100 题均有 `lower` 定理。结论涵盖探测、比较、深度和显式写入，各题限制见表 |

**请先看[逐题算法与下界](PROGRESS.md)**。其中 7 个标量循环经 Python AST 提取，另 93 个是独立 Lean 实现，包含第 15 题已有工作。两种实现有时采用不同策略。没有证明这 93 个 Python 实现与 Lean 等价，也没有验证 CPython 语义。下方旧表列出原参考规格和局部计数，Python 时间栏是手工分析。只有在相同任务和计算模型下，上下界匹配才能推出相应的最优性。

## 复现

在项目根目录用 PowerShell 运行下列命令。使用项目自带 Lean 4.35.0 和本机 Python 3.14，运行测试只需 Python 标准库。首次构建后 Lake 会缓存模块，审计会另建临时 Lean 文件重跑主样例。

```powershell
.\Verify-Hot100.ps1
```

也可以分开运行。

```powershell
. .\Activate-Lean.ps1
python -m hot100.extract
lake build CodewithProve.Hot100
python -m hot100.audit
python -m hot100.report
python -m hot100.differential
python -m hot100.check
python -m unittest test_three_sum
```

[题单刷新程序](catalog.py)仅在手动运行时访问公开题单并更新快照。常规验证离线读取快照。原有 [第 15 题实现](../three_sum.py) 和 [Lean 工作量模型](../COMPLEXITY.md)保持不变。方法名冲突时附加 48、189、74、240 题号。Python 里的 `ListNode`、`Node`、`TreeNode` 供本地运行使用。

## 如何核对原参考证明

- [公共引理](../CodewithProve/Hot100/Core.lean)证明 `scan` 的输出和调用次数。最优见证的 `Best` 要求返回一个合法候选且所有合法候选的分数都不更高，返回空则无合法候选。最小化用负分数。筛选、计数、存在性和映射分别证明与过滤列表、其长度、存在量词和逐点映射一致。另证索引对、定长词、子序列枚举的成员条件和数量。
- [补充规格](../CodewithProve/Hot100/Refine.lean)把部分候选结论还原到任意下标或子序列上。[枚举证明](../CodewithProve/Hot100/Enumerate.lean)进一步检查全排列、括号、N 皇后、填零组合及回文切分的成员和无重复性质。其余题仍须逐项检查候选编码、合法性判断与题意是否等价。
- [答案转换](../CodewithProve/Hot100/Answers.lean)把部分见证还原成分数、子串、坐标或字符序列。区间编码为起点与长度减一，数字链表低位在前，中位数存二倍值，设计类的查询结果逆序积累。转换函数没有全部纳入 `correct`。
- 树递推按中序、前序、逐层、深度和路径递归规格检查。[树构造](../CodewithProve/Hot100/Balance.lean)另证互异节点重建原树及中点构造的高度平衡。链表用值列表、节点 ID 访问序列或偏移指针建模，环形访问记录须包含第一次重复。内存共享、可变对象身份、原地修改和 Python 堆分配仅由本地测试部分检查。
- 转移题的 `Executes` 保证任意命令历史按明示的单步规则运行。[第 20 题](../CodewithProve/Hot100/Brackets.lean)另证接受语言与三种括号的递归文法等价。[不变量证明](../CodewithProve/Hot100/Invariants.lean)覆盖第 56 题合并区间的严格分离和半整数格点覆盖等价、第 2 题数位范围与长度上界，以及第 200、994 题按轮数的四邻接可达性。新的历史证明覆盖[最小栈和 Trie](../CodewithProve/Hot100/Histories.lean)、[双堆中位数](../CodewithProve/Hot100/StreamMedian.lean)和 [LRU](../CodewithProve/Hot100/LogLRU.lean)。最后一项在单位字典操作模型下为均摊常数时间，访问日志最坏占用 O(q) 空间。
- [计量引理](../CodewithProve/Hot100/Refine.lean) `measured_bound` 证明若每个回调至多花 B，则长度 n 的扫描至多花 nB。候选生成、排序、查表、字符串复制、嵌套递归和答案转换的开销需另计。例如第 4 题的“2”只计两个中位下标的取值，第 118 题的“n 行”也不代表运行时间为线性。表中计数是精确次数或上界。

### 上下界可以怎样比较

1. 第 15 题复用 [已有证明](../CodewithProve/ThreeSumComplexity.lean)。在显式输出、规定的原语成本下，任何正确枚举器都不能严格次二次。该结论不涉及只输出真假的判断版。
2. 第 53 题在 [Fast.lean](../CodewithProve/Hot100/Fast.lean) 中还有 `kadane`。对非空列表证明所得和可达且最优，每个元素读取一次。[查询下界](../CodewithProve/Hot100/Bounds.lean)证明判定是否存在正和连续段最坏需读 n 项。正确求最大值即可回答这一判定。此处的最优性只涉及确定性单格探测次数。
3. 第 35 题的 `bisect` 在单调阈值假设下返回插入位置，n < 2^q 时最多判断 q 次。深度 q 的二元树若在指定有序数组和 n+1 个目标上正确，则 n+1 ≤ 2^q。该模型每次分支只给一比特，结果必须来自叶子的固定值。
4. [显式输出及比较树](../CodewithProve/Hot100/Bounds.lean)与[探测下界](../CodewithProve/Hot100/Probes.lean)针对所有满足定理前提的竞争算法。新建结果的写入下界不自动适用于原地操作或共享结果。部分下界只形式化了困难输入族上的判定或输出计数，原题到这个子问题的归约由表中说明给出。未涉及随机化、并行或跨模型无条件下界。

5. [第 295 题的批量比较下界](../CodewithProve/Hot100/MedianBound.lean)使用 n 个不同键和 n−1 个较小的哨兵。第一次查询后，每次追加两个较大的哨兵再查询。第 i 个中位数给出原始键中第 i 小的元素。若叶子按原位置返回结果，深度 q 的二元树须满足 n! ≤ 2^q。取 n = 2k 可得 q ≥ k⌊log₂ k⌋。这是整批操作的比较下界，无法单独限制某一次更新。

## 原参考模型和 Python 分析

点题名查看原题，点方法名、规格、下界标签查看对应代码。**已证**仅修饰链接中写明的命题，同行的补充推断仍需单独验证。

Python 列给出 O 量级，按单位算术和期望常数时间哈希估算，字符串切片按长度收费。n、m 是输入长度或行列数，L 是词长或最大词长，S 是字符总数或数值总和，N 是多链表总长，u 是不同值数，g 是分组数，h 是树高，d 是和的十进制位数，q 是命令数或判断次数，T 是目标，R 是展开长度，W 是位集字宽，Cₙ 是卡特兰数。固定字符表用于第 438 题。第 62 题给出按组合数乘除次数估计的宽松界，未分析 Python 大整数实现。渐近讨论把平台有限输入上限自然放宽。

### 哈希

| 题目 | Python | 时间 O | Lean 规格 | Lean 计数 | 下界及限制 |
|---|---|---|---|---|---|
| [1 两数之和](https://leetcode.cn/problems/two-sum/) | [`twoSum`](solutions.py#L54) | n | [最优见证](../CodewithProve/Hot100/Arrays.lean#L14) | n² 对 | [已证](../CodewithProve/Hot100/Probes.lean#L8) · 唯一解。首位固定2，其余仅一处1，目标3。判定1在哪一半要读至少⌊n/2⌋格 |
| [49 字母异位词分组](https://leetcode.cn/problems/group-anagrams/) | [`groupAnagrams`](solutions.py#L62) | S·log(L+2)+n | [映射](../CodewithProve/Hot100/Arrays.lean#L35) | g 组 | [已证](../CodewithProve/Hot100/Bounds.lean#L17) · 新建结果至少写g个组，未证明字符排序必要 |
| [128 最长连续序列](https://leetcode.cn/problems/longest-consecutive-sequence/) | [`longestConsecutive`](solutions.py#L68) | n | [最优见证](../CodewithProve/Hot100/Arrays.lean#L53) | n² 段 | [已证](../CodewithProve/Hot100/Probes.lean#L69) · 固定0，余项全0或单个1，最长长度区分1和2 |

### 双指针

| 题目 | Python | 时间 O | Lean 规格 | Lean 计数 | 下界及限制 |
|---|---|---|---|---|---|
| [283 移动零](https://leetcode.cn/problems/move-zeroes/) | [`moveZeroes`](solutions.py#L79) | n | [映射](../CodewithProve/Hot100/Arrays.lean#L74) | n 项 | [已证](../CodewithProve/Hot100/Bounds.lean#L22) · 新建结果n项，原地版可另用前半零后半非零 |
| [11 盛最多水的容器](https://leetcode.cn/problems/container-with-most-water/) | [`maxArea`](solutions.py#L86) | n | [最优见证](../CodewithProve/Hot100/Arrays.lean#L92) | n² 对 | [已证](../CodewithProve/Hot100/Probes.lean#L128) · 固定末墙1，其他高度为0或1，正面积判定需线性查询 |
| [15 三数之和](https://leetcode.cn/problems/3sum/) | [`threeSum`](solutions.py#L97) | n² | [专用](../CodewithProve/Hot100/State.lean#L6) | n² 抽象工作 | [已证](../CodewithProve/Hot100/Bounds.lean#L10) · 显式去重三元组输出Ω(n²)，与仓库工作量上界匹配 |
| [42 接雨水](https://leetcode.cn/problems/trapping-rain-water/) | [`trap`](solutions.py#L100) | n | [映射](../CodewithProve/Hot100/Arrays.lean#L113) | n 列 | [已证](../CodewithProve/Hot100/NumericBounds.lean#L33) · 两侧为 1 的水槽，内部 n 个二值柱的体积是否小于 n，需 n 次探测 |

### 滑动窗口

| 题目 | Python | 时间 O | Lean 规格 | Lean 计数 | 下界及限制 |
|---|---|---|---|---|---|
| [3 无重复字符的最长子串](https://leetcode.cn/problems/longest-substring-without-repeating-characters/) | [`lengthOfLongestSubstring`](solutions.py#L114) | n | [最优见证](../CodewithProve/Hot100/Arrays.lean#L131) | n² 段 | [已证](../CodewithProve/Hot100/StringBounds.lean#L49) · 固定首字符，判是否存在不同相邻字符，需 n 次探测 |
| [438 找到字符串中所有字母异位词](https://leetcode.cn/problems/find-all-anagrams-in-a-string/) | [`findAnagrams`](solutions.py#L123) | n+m | [筛选](../CodewithProve/Hot100/Arrays.lean#L152) | n 起点 | [已证](../CodewithProve/Hot100/Enumerate.lean#L92) · 文本全a且模式为a时写n个位置 |

### 子串

| 题目 | Python | 时间 O | Lean 规格 | Lean 计数 | 下界及限制 |
|---|---|---|---|---|---|
| [560 和为 K 的子数组](https://leetcode.cn/problems/subarray-sum-equals-k/) | [`subarraySum`](solutions.py#L134) | n | [计数](../CodewithProve/Hot100/Arrays.lean#L170) | n² 段 | [已证](../CodewithProve/Hot100/Probes.lean#L80) · 目标1，全0与单1的答案分别为零和正 |
| [239 滑动窗口最大值](https://leetcode.cn/problems/sliding-window-maximum/) | [`maxSlidingWindow`](solutions.py#L143) | n | [映射](../CodewithProve/Hot100/Arrays.lean#L188) | n+1−k 窗口 | [已证](../CodewithProve/Hot100/Bounds.lean#L27) · 新建结果n−k+1项，取k=1得到线性最坏界 |
| [76 最小覆盖子串](https://leetcode.cn/problems/minimum-window-substring/) | [`minWindow`](solutions.py#L156) | n+m | [最优见证](../CodewithProve/Hot100/Arrays.lean#L206) | n² 段 | [已证](../CodewithProve/Hot100/StringBounds.lean#L60) · 单字符目标的覆盖是否存在，需 n 次探测 |

### 普通数组

| 题目 | Python | 时间 O | Lean 规格 | Lean 计数 | 下界及限制 |
|---|---|---|---|---|---|
| [53 最大子数组和](https://leetcode.cn/problems/maximum-subarray/) | [`maxSubArray`](solutions.py#L174) | n | [最优见证](../CodewithProve/Hot100/Arrays.lean#L227) | n²或n 段/读 | [已证](../CodewithProve/Hot100/Bounds.lean#L245) · Kadane上界与正和判定的n次查询匹配 |
| [56 合并区间](https://leetcode.cn/problems/merge-intervals/) | [`merge`](solutions.py#L181) | n·log(n+1) | [转移](../CodewithProve/Hot100/State.lean#L36) | n 合并 | [已证](../CodewithProve/Hot100/Writes.lean#L6) · n 个间隔开的单点区间至少写 n 项，未证排序必要 |
| [189 轮转数组](https://leetcode.cn/problems/rotate-array/) | [`rotate189`](solutions.py#L190) | n | [映射](../CodewithProve/Hot100/Arrays.lean#L248) | n 项 | [已证](../CodewithProve/Hot100/Bounds.lean#L32) · 新建结果n项，原地取互异元素移1位需改全部位置 |
| [238 除了自身以外数组的乘积](https://leetcode.cn/problems/product-of-array-except-self/) | [`productExceptSelf`](solutions.py#L204) | n | [映射](../CodewithProve/Hot100/Arrays.lean#L266) | n 项 | [已证](../CodewithProve/Hot100/Bounds.lean#L37) · 新建结果n项 |
| [41 缺失的第一个正数](https://leetcode.cn/problems/first-missing-positive/) | [`firstMissingPositive`](solutions.py#L216) | n | [最优见证](../CodewithProve/Hot100/Arrays.lean#L284) | n 候选值 | [已证](../CodewithProve/Hot100/Bounds.lean#L230) · 答案大于1当且仅当出现1 |

### 矩阵

| 题目 | Python | 时间 O | Lean 规格 | Lean 计数 | 下界及限制 |
|---|---|---|---|---|---|
| [73 矩阵置零](https://leetcode.cn/problems/set-matrix-zeroes/) | [`setZeroes`](solutions.py#L224) | mn | [映射](../CodewithProve/Hot100/Arrays.lean#L305) | m 行 | [已证](../CodewithProve/Hot100/Bounds.lean#L42) · 已证新建m行。首行全0、其余全1可迫使改写Ω(mn)格 |
| [54 螺旋矩阵](https://leetcode.cn/problems/spiral-matrix/) | [`spiralOrder`](solutions.py#L243) | mn | [映射](../CodewithProve/Hot100/Lists.lean#L168) | mn 格 | [已证](../CodewithProve/Hot100/Bounds.lean#L77) · 显式展开全部格 |
| [48 旋转图像](https://leetcode.cn/problems/rotate-image/) | [`rotate48`](solutions.py#L261) | n² | [映射](../CodewithProve/Hot100/Arrays.lean#L323) | n 行 | [已证](../CodewithProve/Hot100/Bounds.lean#L47) · 已证新建n行。互异方阵除中心外都移动 |
| [240 搜索二维矩阵 II](https://leetcode.cn/problems/search-a-2d-matrix-ii/) | [`searchMatrix240`](solutions.py#L267) | m+n | [存在性](../CodewithProve/Hot100/Arrays.lean#L341) | m 行 | [已证](../CodewithProve/Hot100/NumericBounds.lean#L52) · 单调方阵反对角线 n 个独立位置，查 1 需 n 次探测 |

### 链表

| 题目 | Python | 时间 O | Lean 规格 | Lean 计数 | 下界及限制 |
|---|---|---|---|---|---|
| [160 相交链表](https://leetcode.cn/problems/intersection-of-two-linked-lists/) | [`getIntersectionNode`](solutions.py#L279) | n+m | [最优见证](../CodewithProve/Hot100/Lists.lean#L36) | n A位置 | [已证](../CodewithProve/Hot100/Chains.lean#L162) · 顺序边记录需读到末端才能区分相交或为空 |
| [206 反转链表](https://leetcode.cn/problems/reverse-linked-list/) | [`reverseList`](solutions.py#L286) | n | [专用](../CodewithProve/Hot100/Lists.lean#L244) | n 追加 | [已证](../CodewithProve/Hot100/Bounds.lean#L86) · 新建结果n项，参考实现列表追加有额外成本 |
| [234 回文链表](https://leetcode.cn/problems/palindrome-linked-list/) | [`isPalindrome`](solutions.py#L294) | n | [专用](../CodewithProve/Hot100/Lists.lean#L253) | n 追加 | [已证](../CodewithProve/Hot100/Chains.lean#L126) · 顺序前缀模型须读完 n+2 项 |
| [141 环形链表](https://leetcode.cn/problems/linked-list-cycle/) | [`hasCycle`](solutions.py#L298) | n | [存在性](../CodewithProve/Hot100/Lists.lean#L57) | n 访问记录 | [已证](../CodewithProve/Hot100/Chains.lean#L143) · 顺序边记录须读到末指针才能判环 |
| [142 环形链表 II](https://leetcode.cn/problems/linked-list-cycle-ii/) | [`detectCycle`](solutions.py#L301) | n | [最优见证](../CodewithProve/Hot100/Lists.lean#L75) | n 访问记录 | [已证](../CodewithProve/Hot100/Chains.lean#L154) · 顺序边记录须读到末指针才能确定入口 |
| [21 合并两个有序链表](https://leetcode.cn/problems/merge-two-sorted-lists/) | [`mergeTwoLists`](solutions.py#L313) | n+m | [排序](../CodewithProve/Hot100/Lists.lean#L364) | (n+m)² 比较 | [已证](../CodewithProve/Hot100/Bounds.lean#L90) · 新建结果n+m项。复用节点要另计指针改写 |
| [2 两数相加](https://leetcode.cn/problems/add-two-numbers/) | [`addTwoNumbers`](solutions.py#L323) | n+m | [专用](../CodewithProve/Hot100/Lists.lean#L261) | d 数位 | [已证](../CodewithProve/Hot100/Writes.lean#L23) · 表示 10ⁿ 的合法十进制链表至少写 n+1 位 |
| [19 删除链表的倒数第 N 个结点](https://leetcode.cn/problems/remove-nth-node-from-end-of-list/) | [`removeNthFromEnd`](solutions.py#L338) | n | [映射](../CodewithProve/Hot100/Lists.lean#L96) | n−1 项 | [已证](../CodewithProve/Hot100/Bounds.lean#L57) · 已证新建n−1项。删除尾部需走到倒数第二个节点 |
| [24 两两交换链表中的节点](https://leetcode.cn/problems/swap-nodes-in-pairs/) | [`swapPairs`](solutions.py#L348) | n | [映射](../CodewithProve/Hot100/Lists.lean#L114) | n 项 | [已证](../CodewithProve/Hot100/Bounds.lean#L62) · 新建结果n项。指针模型几乎每条边都要改 |
| [25 K 个一组翻转链表](https://leetcode.cn/problems/reverse-nodes-in-k-group/) | [`reverseKGroup`](solutions.py#L351) | n | [映射](../CodewithProve/Hot100/Lists.lean#L132) | n 项 | [已证](../CodewithProve/Hot100/Bounds.lean#L67) · 新建结果n项。k=2时可用换边下界 |
| [138 随机链表的复制](https://leetcode.cn/problems/copy-list-with-random-pointer/) | [`copyRandomList`](solutions.py#L367) | n | [映射](../CodewithProve/Hot100/Lists.lean#L150) | n 节点副本 | [已证](../CodewithProve/Hot100/Bounds.lean#L72) · 新建n个副本，地址须与旧节点分离 |
| [148 排序链表](https://leetcode.cn/problems/sort-list/) | [`sortList`](solutions.py#L374) | n·log(n+1) | [排序](../CodewithProve/Hot100/Lists.lean#L371) | n² 比较 | [已证](../CodewithProve/Hot100/Bounds.lean#L94) · 已证新建n项，比较排序更强下界可由n!种次序推导 |
| [23 合并 K 个升序链表](https://leetcode.cn/problems/merge-k-sorted-lists/) | [`mergeKLists`](solutions.py#L385) | k+N·log(k+1) | [排序](../CodewithProve/Hot100/Lists.lean#L378) | N² 比较 | [已证](../CodewithProve/Hot100/Bounds.lean#L98) · 已证新建N项。等长链的交织数给出更强比较下界方向 |
| [146 LRU 缓存](https://leetcode.cn/problems/lru-cache/) | [`LRUCache`](solutions.py#L1052) | 1/操作 | [转移](../CodewithProve/Hot100/State.lean#L50) | q 操作 | [已证](../CodewithProve/Hot100/Writes.lean#L80) · 容量 1，放入后 q 次命中至少写 q 项 |

### 二叉树

| 题目 | Python | 时间 O | Lean 规格 | Lean 计数 | 下界及限制 |
|---|---|---|---|---|---|
| [94 二叉树的中序遍历](https://leetcode.cn/problems/binary-tree-inorder-traversal/) | [`inorderTraversal`](solutions.py#L399) | n | [树递推](../CodewithProve/Hot100/Trees.lean#L58) | n 节点 | [已证](../CodewithProve/Hot100/Bounds.lean#L109) · 新建中序列表n项 |
| [104 二叉树的最大深度](https://leetcode.cn/problems/maximum-depth-of-binary-tree/) | [`maxDepth`](solutions.py#L411) | n | [树递推](../CodewithProve/Hot100/Trees.lean#L67) | n 节点 | [已证](../CodewithProve/Hot100/Depth.lean#L51) · 根视图模型，长度相差 1 的深链要求查看超过 n 层 |
| [226 翻转二叉树](https://leetcode.cn/problems/invert-binary-tree/) | [`invertTree`](solutions.py#L417) | n | [树递推](../CodewithProve/Hot100/Trees.lean#L76) | n 节点 | [已证](../CodewithProve/Hot100/Depth.lean#L103) · 物化镜像树需写 n 个节点，不涵盖原地修改 |
| [101 对称二叉树](https://leetcode.cn/problems/symmetric-tree/) | [`isSymmetric`](solutions.py#L422) | n | [树递推](../CodewithProve/Hot100/Trees.lean#L112) | n 节点 | [已证](../CodewithProve/Hot100/Depth.lean#L78) · 两条镜像深链，根视图须超过 n+1 层 |
| [543 二叉树的直径](https://leetcode.cn/problems/diameter-of-binary-tree/) | [`diameterOfBinaryTree`](solutions.py#L435) | n | [树递推](../CodewithProve/Hot100/Trees.lean#L85) | n 节点 | [已证](../CodewithProve/Hot100/Depth.lean#L57) · 根视图须超过 n+1 层才能分辨直径 |
| [102 二叉树的层序遍历](https://leetcode.cn/problems/binary-tree-level-order-traversal/) | [`levelOrder`](solutions.py#L444) | n | [树递推](../CodewithProve/Hot100/Trees.lean#L94) | n 节点 | [已证](../CodewithProve/Hot100/Depth.lean#L116) · 单链的 n+1 个层列表须逐一输出 |
| [108 将有序数组转换为二叉搜索树](https://leetcode.cn/problems/convert-sorted-array-to-binary-search-tree/) | [`sortedArrayToBST`](solutions.py#L452) | n | [树递推](../CodewithProve/Hot100/Trees.lean#L251) | n 节点 | [已证](../CodewithProve/Hot100/Bounds.lean#L117) · 新树恰有n个节点。另证高度平衡 |
| [98 验证二叉搜索树](https://leetcode.cn/problems/validate-binary-search-tree/) | [`isValidBST`](solutions.py#L461) | n | [树递推](../CodewithProve/Hot100/Trees.lean#L120) | n 节点 | [已证](../CodewithProve/Hot100/Depth.lean#L162) · 严格有序与深层重复值，根视图须超过 n+1 层 |
| [230 二叉搜索树中第 K 小的元素](https://leetcode.cn/problems/kth-smallest-element-in-a-bst/) | [`kthSmallest`](solutions.py#L465) | h+k | [树递推](../CodewithProve/Hot100/Trees.lean#L128) | n 节点 | [已证](../CodewithProve/Hot100/Depth.lean#L152) · 无子树索引，在左链取最小值须查看超过 n 层 |
| [199 二叉树的右视图](https://leetcode.cn/problems/binary-tree-right-side-view/) | [`rightSideView`](solutions.py#L477) | n | [树递推](../CodewithProve/Hot100/Trees.lean#L136) | n 节点 | [已证](../CodewithProve/Hot100/Depth.lean#L120) · 单链每层输出一个值，共 n+1 个 |
| [114 二叉树展开为链表](https://leetcode.cn/problems/flatten-binary-tree-to-linked-list/) | [`flatten`](solutions.py#L480) | n | [树递推](../CodewithProve/Hot100/Trees.lean#L103) | n 节点 | [已证](../CodewithProve/Hot100/Bounds.lean#L113) · 已证新建前序列表n项。原地左链需改写各指针 |
| [105 从前序与中序遍历序列构造二叉树](https://leetcode.cn/problems/construct-binary-tree-from-preorder-and-inorder-traversal/) | [`buildTree`](solutions.py#L491) | n | [树递推](../CodewithProve/Hot100/Trees.lean#L258) | n 节点 | [已证](../CodewithProve/Hot100/Bounds.lean#L121) · 输出n个节点。另证互异节点树可重建 |
| [437 路径总和 III](https://leetcode.cn/problems/path-sum-iii/) | [`pathSum`](solutions.py#L509) | n | [树递推](../CodewithProve/Hot100/Trees.lean#L153) | n 节点 | [已证](../CodewithProve/Hot100/Chains.lean#L68) · 深链末值影响零和路径数，根视图须超过 n 层 |
| [236 二叉树的最近公共祖先](https://leetcode.cn/problems/lowest-common-ancestor-of-a-binary-tree/) | [`lowestCommonAncestor`](solutions.py#L526) | n | [树递推](../CodewithProve/Hot100/Trees.lean#L192) | n 节点 | [已证](../CodewithProve/Hot100/Chains.lean#L17) · 互异标签树上两节点的公共祖先，根视图须超过 n 层 |
| [124 二叉树中的最大路径和](https://leetcode.cn/problems/binary-tree-maximum-path-sum/) | [`maxPathSum`](solutions.py#L543) | n | [树递推](../CodewithProve/Hot100/Trees.lean#L177) | n 节点 | [已证](../CodewithProve/Hot100/Chains.lean#L102) · 非正路径和树上是否存在零和路径，根视图须超过 n 层 |

### 图论

| 题目 | Python | 时间 O | Lean 规格 | Lean 计数 | 下界及限制 |
|---|---|---|---|---|---|
| [200 岛屿数量](https://leetcode.cn/problems/number-of-islands/) | [`numIslands`](solutions.py#L552) | mn | [计数](../CodewithProve/Hot100/Lists.lean#L204) | mn 种子格 | [已证](../CodewithProve/Hot100/Probes.lean#L144) · 单行网格有岛等价于有陆地，线性探测 |
| [994 腐烂的橘子](https://leetcode.cn/problems/rotting-oranges/) | [`orangesRotting`](solutions.py#L568) | mn | [最优见证](../CodewithProve/Hot100/Lists.lean#L222) | mn+1 时间候选 | [已证](../CodewithProve/Hot100/Probes.lean#L154) · 单行无腐烂源，有新鲜橘子即无解 |
| [207 课程表](https://leetcode.cn/problems/course-schedule/) | [`canFinish`](solutions.py#L586) | V+E | [存在性](../CodewithProve/Hot100/Search.lean#L192) | V^V 排列候选 | [已证](../CodewithProve/Hot100/Families.lean#L89) · n 组独立课程约束的可行性需要 n 次探测 |
| [208 实现 Trie (前缀树)](https://leetcode.cn/problems/implement-trie-prefix-tree/) | [`Trie`](solutions.py#L1070) | L/操作 | [转移](../CodewithProve/Hot100/State.lean#L70) | q 操作 | [已证](../CodewithProve/Hot100/StringBounds.lean#L77) · 词典仅含全零词，等长查询需 n 次字符探测 |

### 回溯

| 题目 | Python | 时间 O | Lean 规格 | Lean 计数 | 下界及限制 |
|---|---|---|---|---|---|
| [46 全排列](https://leetcode.cn/problems/permutations/) | [`permute`](solutions.py#L600) | n·n! | [筛选](../CodewithProve/Hot100/Search.lean#L48) | n^n 词 | [已证](../CodewithProve/Hot100/Generation.lean#L138) · 互异输入显式写出至少 n·n! 项 |
| [78 子集](https://leetcode.cn/problems/subsets/) | [`subsets`](solutions.py#L603) | n·2^n | [筛选](../CodewithProve/Hot100/Search.lean#L66) | 2^n 子序列 | [已证](../CodewithProve/Hot100/Bounds.lean#L82) · 已证至少2^n个结果。全展开还需累计元素数 |
| [17 电话号码的字母组合](https://leetcode.cn/problems/letter-combinations-of-a-phone-number/) | [`letterCombinations`](solutions.py#L609) | n·4^n | [筛选](../CodewithProve/Hot100/Search.lean#L84) | 4^n 词 | [已证](../CodewithProve/Hot100/Enumerate.lean#L72) · 全7产生4^n个长度n的字符串 |
| [39 组合总和](https://leetcode.cn/problems/combination-sum/) | [`combinationSum`](solutions.py#L615) | (n+T)·(n+1)^(1+T) | [筛选](../CodewithProve/Hot100/Search.lean#L102) | (n+1)^T 词 | [已证](../CodewithProve/Hot100/Writes.lean#L34) · 候选仅含 1，目标 T 强制写出 T 项 |
| [22 括号生成](https://leetcode.cn/problems/generate-parentheses/) | [`generateParenthesis`](solutions.py#L633) | n²·Cₙ | [筛选](../CodewithProve/Hot100/Search.lean#L120) | 2^(2n) 词 | [已证](../CodewithProve/Hot100/Families.lean#L74) · 2n 对括号可编码 n 比特，至少写出 4n·2ⁿ 个字符，未证紧界 |
| [79 单词搜索](https://leetcode.cn/problems/word-search/) | [`exist`](solutions.py#L648) | mn·3^L | [存在性](../CodewithProve/Hot100/Search.lean#L138) | (mn)^L 路径候选 | [已证](../CodewithProve/Hot100/StringBounds.lean#L70) · 单字符词在 n 格中的存在性需 n 次探测 |
| [131 分割回文串](https://leetcode.cn/problems/palindrome-partitioning/) | [`partition`](solutions.py#L663) | n²·2^n | [筛选](../CodewithProve/Hot100/Search.lean#L156) | 2^(n−1) 切分 | [已证](../CodewithProve/Hot100/Enumerate.lean#L85) · 全a有2^(n−1)种切分 |
| [51 N 皇后](https://leetcode.cn/problems/n-queens/) | [`solveNQueens`](solutions.py#L680) | n²·n! | [筛选](../CodewithProve/Hot100/Search.lean#L174) | n^n 列向量 | [已证](../CodewithProve/Hot100/Writes.lean#L45) · 每个显式棋盘写 n² 格，未证明解数或搜索量 |

### 二分查找

| 题目 | Python | 时间 O | Lean 规格 | Lean 计数 | 下界及限制 |
|---|---|---|---|---|---|
| [35 搜索插入位置](https://leetcode.cn/problems/search-insert-position/) | [`searchInsert`](solutions.py#L700) | log(n+1) | [计数](../CodewithProve/Hot100/Arrays.lean#L377) | n或二分 比较 | [已证](../CodewithProve/Hot100/Bounds.lean#L182) · 二元判断树须n+1≤2^q，阈值二分达到此界 |
| [74 搜索二维矩阵](https://leetcode.cn/problems/search-a-2d-matrix/) | [`searchMatrix74`](solutions.py#L703) | log(mn+1) | [存在性](../CodewithProve/Hot100/Arrays.lean#L359) | mn 格 | [已证](../CodewithProve/Hot100/Comparison.lean#L46) · 等距有序键的阈值比较树满足 n ≤ 2^q |
| [34 在排序数组中查找元素的第一个和最后一个位置](https://leetcode.cn/problems/find-first-and-last-position-of-element-in-sorted-array/) | [`searchRange`](solutions.py#L717) | log(n+1) | [筛选](../CodewithProve/Hot100/Arrays.lean#L395) | n 位置 | [已证](../CodewithProve/Hot100/Bounds.lean#L190) · 互异有序数组命中时首位置有n种，二元树需2^q≥n |
| [33 搜索旋转排序数组](https://leetcode.cn/problems/search-in-rotated-sorted-array/) | [`search`](solutions.py#L723) | log(n+1) | [最优见证](../CodewithProve/Hot100/Arrays.lean#L413) | n 位置 | [已证](../CodewithProve/Hot100/Bounds.lean#L186) · 旋转零位的合法子族即可产生n种不同答案 |
| [153 寻找旋转排序数组中的最小值](https://leetcode.cn/problems/find-minimum-in-rotated-sorted-array/) | [`findMin`](solutions.py#L739) | log(n+1) | [最优见证](../CodewithProve/Hot100/Arrays.lean#L434) | n 候选 | [已证](../CodewithProve/Hot100/Comparison.lean#L73) · n 个旋转的最小位置不同，二元选择树满足 n ≤ 2^q |
| [4 寻找两个正序数组的中位数](https://leetcode.cn/problems/median-of-two-sorted-arrays/) | [`findMedianSortedArrays`](solutions.py#L749) | log(min(m,n)+2) | [映射](../CodewithProve/Hot100/Lists.lean#L186) | 2 中位下标 | [已证](../CodewithProve/Hot100/Comparison.lean#L89) · 合并后 2n−1 个键，二元选择树须区分 n 种中位数 |

### 栈

| 题目 | Python | 时间 O | Lean 规格 | Lean 计数 | 下界及限制 |
|---|---|---|---|---|---|
| [20 有效的括号](https://leetcode.cn/problems/valid-parentheses/) | [`isValid`](solutions.py#L770) | n | [转移](../CodewithProve/Hot100/State.lean#L115) | n 字符 | [已证](../CodewithProve/Hot100/Brackets.lean#L126) · n对圆括号中更改任一个右括号即失衡，需查询至少n位 |
| [155 最小栈](https://leetcode.cn/problems/min-stack/) | [`MinStack`](solutions.py#L1096) | 1/操作 | [转移](../CodewithProve/Hot100/State.lean#L85) | q 操作 | [已证](../CodewithProve/Hot100/Writes.lean#L98) · 一次压栈后 q 次取最小值至少写 q 项 |
| [394 字符串解码](https://leetcode.cn/problems/decode-string/) | [`decodeString`](solutions.py#L780) | n·(R+1) | [转移](../CodewithProve/Hot100/State.lean#L129) | n 字符 | [已证](../CodewithProve/Hot100/Writes.lean#L129) · n 层二重复的展开词至少写 2ⁿ 个字符，未证解析器归约 |
| [739 每日温度](https://leetcode.cn/problems/daily-temperatures/) | [`dailyTemperatures`](solutions.py#L799) | n | [映射](../CodewithProve/Hot100/Arrays.lean#L455) | n 位置 | [已证](../CodewithProve/Hot100/Bounds.lean#L52) · 新建等待天数数组n项 |
| [84 柱状图中最大的矩形](https://leetcode.cn/problems/largest-rectangle-in-histogram/) | [`largestRectangleArea`](solutions.py#L809) | n | [最优见证](../CodewithProve/Hot100/Arrays.lean#L473) | n² 段 | [已证](../CodewithProve/Hot100/Probes.lean#L116) · 二值高度存在正面积当且仅当某个位置为1 |

### 堆

| 题目 | Python | 时间 O | Lean 规格 | Lean 计数 | 下界及限制 |
|---|---|---|---|---|---|
| [215 数组中的第K个最大元素](https://leetcode.cn/problems/kth-largest-element-in-an-array/) | [`findKthLargest`](solutions.py#L819) | n·log(k+1) | [最优见证](../CodewithProve/Hot100/Arrays.lean#L494) | n 候选 | [已证](../CodewithProve/Hot100/Bounds.lean#L242) · k=1时最大值是否为正需读n格，未证明堆选择最优 |
| [347 前 K 个高频元素](https://leetcode.cn/problems/top-k-frequent-elements/) | [`topKFrequent`](solutions.py#L822) | n | [筛选](../CodewithProve/Hot100/Arrays.lean#L515) | u 候选 | [已证](../CodewithProve/Hot100/Families.lean#L128) · 两值频数差 1，求前一名需线性探测 |
| [295 数据流的中位数](https://leetcode.cn/problems/find-median-from-data-stream/) | [`MedianFinder`](solutions.py#L1113) | log(q+1)/插入、1/查询 | [转移](../CodewithProve/Hot100/State.lean#L101) | q 操作 | [已证](../CodewithProve/Hot100/Writes.lean#L116) · 插入一次后 q 次查询至少写 q 项，未证更新代价 |

### 贪心算法

| 题目 | Python | 时间 O | Lean 规格 | Lean 计数 | 下界及限制 |
|---|---|---|---|---|---|
| [121 买卖股票的最佳时机](https://leetcode.cn/problems/best-time-to-buy-and-sell-stock/) | [`maxProfit`](solutions.py#L833) | n | [最优见证](../CodewithProve/Hot100/Arrays.lean#L533) | n² 对 | [已证](../CodewithProve/Hot100/Probes.lean#L52) · 固定首价0，后方单个1即产生正利润 |
| [55 跳跃游戏](https://leetcode.cn/problems/jump-game/) | [`canJump`](solutions.py#L841) | n | [存在性](../CodewithProve/Hot100/Search.lean#L210) | 2^n 子序列 | [已证](../CodewithProve/Hot100/NumericBounds.lean#L76) · 单位步长族判是否存在阻断位置，需 n 次探测 |
| [45 跳跃游戏 II](https://leetcode.cn/problems/jump-game-ii/) | [`jump`](solutions.py#L849) | n | [最优见证](../CodewithProve/Hot100/Search.lean#L228) | 2^n 子序列 | [已证](../CodewithProve/Hot100/NumericBounds.lean#L65) · 单步或双步族判是否能跳过一格，需 n 次探测 |
| [763 划分字母区间](https://leetcode.cn/problems/partition-labels/) | [`partitionLabels`](solutions.py#L858) | n | [最优见证](../CodewithProve/Hot100/Search.lean#L249) | 2^(n−1) 切分 | [已证](../CodewithProve/Hot100/StringBounds.lean#L158) · 判固定边界族能否合法拆成两段，需 n 次探测 |

### 动态规划

| 题目 | Python | 时间 O | Lean 规格 | Lean 计数 | 下界及限制 |
|---|---|---|---|---|---|
| [70 爬楼梯](https://leetcode.cn/problems/climbing-stairs/) | [`climbStairs`](solutions.py#L869) | n | [计数](../CodewithProve/Hot100/Search.lean#L270) | 3^n 词 | [已证](../CodewithProve/Hot100/Writes.lean#L137) · 2n 阶精确结果需要超过 n 比特，未证单位算术下界 |
| [118 杨辉三角](https://leetcode.cn/problems/pascals-triangle/) | [`generate`](solutions.py#L875) | n² | [映射](../CodewithProve/Hot100/Search.lean#L288) | n 行 | [已证](../CodewithProve/Hot100/Bounds.lean#L138) · 已证输出格总数n(n+1)/2 |
| [198 打家劫舍](https://leetcode.cn/problems/house-robber/) | [`rob`](solutions.py#L883) | n | [最优见证](../CodewithProve/Hot100/Search.lean#L306) | 2^n 子序列 | [已证](../CodewithProve/Hot100/NumericBounds.lean#L88) · 全零或单个 1，判收益能否为正需 n 次探测 |
| [279 完全平方数](https://leetcode.cn/problems/perfect-squares/) | [`numSquares`](solutions.py#L889) | n·√n | [最优见证](../CodewithProve/Hot100/Search.lean#L327) | (n+1)^n 词 | [已证](../CodewithProve/Hot100/Families.lean#L166) · 大平方数附近的低 k 位需 k 次比特探测，不适用整字读取 |
| [322 零钱兑换](https://leetcode.cn/problems/coin-change/) | [`coinChange`](solutions.py#L895) | nT | [最优见证](../CodewithProve/Hot100/Search.lean#L348) | (n+1)^T 词 | [已证](../CodewithProve/Hot100/Families.lean#L99) · 目标为 1 时判是否存在面值 1，需 n 次探测 |
| [139 单词拆分](https://leetcode.cn/problems/word-break/) | [`wordBreak`](solutions.py#L902) | S+n·L² | [存在性](../CodewithProve/Hot100/Search.lean#L369) | 2^(n−1) 切分 | [已证](../CodewithProve/Hot100/StringBounds.lean#L99) · 词典仅含单字符，能否分词需 n 次探测 |
| [300 最长递增子序列](https://leetcode.cn/problems/longest-increasing-subsequence/) | [`lengthOfLIS`](solutions.py#L912) | n·log(n+1) | [最优见证](../CodewithProve/Hot100/Search.lean#L387) | 2^n 子序列 | [已证](../CodewithProve/Hot100/NumericBounds.lean#L118) · 判是否存在严格递增二元子序列需 n 次探测 |
| [152 乘积最大子数组](https://leetcode.cn/problems/maximum-product-subarray/) | [`maxProduct`](solutions.py#L922) | n | [最优见证](../CodewithProve/Hot100/Arrays.lean#L554) | n² 段 | [已证](../CodewithProve/Hot100/NumericBounds.lean#L130) · 判是否存在正积连续段需 n 次探测 |
| [416 分割等和子集](https://leetcode.cn/problems/partition-equal-subset-sum/) | [`canPartition`](solutions.py#L930) | n·⌈S/W⌉ | [存在性](../CodewithProve/Hot100/Search.lean#L408) | 2^n 子序列 | [已证](../CodewithProve/Hot100/NumericBounds.lean#L151) · 单项从 2 改为 3 使总和为奇数，至少 n 次探测 |
| [32 最长有效括号](https://leetcode.cn/problems/longest-valid-parentheses/) | [`longestValidParentheses`](solutions.py#L939) | n | [最优见证](../CodewithProve/Hot100/Search.lean#L426) | n² 段 | [已证](../CodewithProve/Hot100/StringBounds.lean#L152) · n 对括号判全串合法需 n 次探测 |

### 多维动态规划

| 题目 | Python | 时间 O | Lean 规格 | Lean 计数 | 下界及限制 |
|---|---|---|---|---|---|
| [62 不同路径](https://leetcode.cn/problems/unique-paths/) | [`uniquePaths`](solutions.py#L953) | m+n | [计数](../CodewithProve/Hot100/Search.lean#L447) | 2^(m+n−2) 词 | [已证](../CodewithProve/Hot100/Families.lean#L32) · (n+1) 方形网格精确路径数需要超过 n 比特 |
| [64 最小路径和](https://leetcode.cn/problems/minimum-path-sum/) | [`minPathSum`](solutions.py#L956) | mn | [最优见证](../CodewithProve/Hot100/Search.lean#L465) | 2^(m+n−2) 词 | [已证](../CodewithProve/Hot100/NumericBounds.lean#L168) · 单行网格判路径和是否为正需 n 次探测 |
| [5 最长回文子串](https://leetcode.cn/problems/longest-palindromic-substring/) | [`longestPalindrome`](solutions.py#L964) | n² | [最优见证](../CodewithProve/Hot100/Arrays.lean#L575) | n² 段 | [已证](../CodewithProve/Hot100/StringBounds.lean#L85) · 固定后半段为零，判全串回文需 n 次探测 |
| [1143 最长公共子序列](https://leetcode.cn/problems/longest-common-subsequence/) | [`longestCommonSubsequence`](solutions.py#L975) | mn | [最优见证](../CodewithProve/Hot100/Search.lean#L486) | 2^m 子序列 | [已证](../CodewithProve/Hot100/StringBounds.lean#L114) · 等长串判公共子序列能否达到全长需 n 次探测，未证乘积界 |
| [72 编辑距离](https://leetcode.cn/problems/edit-distance/) | [`minDistance`](solutions.py#L985) | mn | [最优见证](../CodewithProve/Hot100/Search.lean#L507) | 4^(m+n) 对齐词 | [已证](../CodewithProve/Hot100/StringBounds.lean#L126) · 对齐代价是否可为零需 n 次探测，未证乘积界 |

### 技巧

| 题目 | Python | 时间 O | Lean 规格 | Lean 计数 | 下界及限制 |
|---|---|---|---|---|---|
| [136 只出现一次的数字](https://leetcode.cn/problems/single-number/) | [`singleNumber`](solutions.py#L996) | n | [最优见证](../CodewithProve/Hot100/Arrays.lean#L596) | n 候选 | [已证](../CodewithProve/Hot100/Families.lean#L145) · 改变单例归属需线性探测 |
| [169 多数元素](https://leetcode.cn/problems/majority-element/) | [`majorityElement`](solutions.py#L1002) | n | [最优见证](../CodewithProve/Hot100/Arrays.lean#L617) | n 候选 | [已证](../CodewithProve/Hot100/Families.lean#L121) · 两值频数差 1，翻转多数一项，需线性探测 |
| [75 颜色分类](https://leetcode.cn/problems/sort-colors/) | [`sortColors`](solutions.py#L1010) | n | [排序](../CodewithProve/Hot100/Lists.lean#L385) | n² 比较 | [已证](../CodewithProve/Hot100/Bounds.lean#L102) · 已证新建结果n项。逆序色块迫使线性次原地改写 |
| [31 下一个排列](https://leetcode.cn/problems/next-permutation/) | [`nextPermutation`](solutions.py#L1023) | n | [最优见证](../CodewithProve/Hot100/Search.lean#L528) | u^n 词 | [已证](../CodewithProve/Hot100/Writes.lean#L58) · 偶数长降序回绕，若每个改变位置须写入，至少写 2k 格 |
| [287 寻找重复数](https://leetcode.cn/problems/find-the-duplicate-number/) | [`findDuplicate`](solutions.py#L1038) | n | [最优见证](../CodewithProve/Hot100/Arrays.lean#L638) | n 候选 | [已证](../CodewithProve/Hot100/Collision.lean#L115) · 自适应探测，n≥2 时甚至只判断重复数是否为 1 也要 n+1 次 |

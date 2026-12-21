# 三数之和：Python 实现与 Lean 正确性证明

后续补充的复杂度上界、输出规模下界及最优性证明见 [COMPLEXITY.md](COMPLEXITY.md)。

## 使用

Python 代码位于 `three_sum.py`，可直接使用 LeetCode 接口 `Solution.threeSum`。

```powershell
python three_sum.py
python -m unittest -v test_three_sum.py
. .\Activate-Lean.ps1
lake build
lake env lean VerifyThreeSum.lean
```

示例输入 `[-1, 0, 1, 2, -1, -4]` 输出 `[[-1, 0, 1], [-1, -1, 2]]`。
答案列表的顺序不影响正确性，每个三元组内部按数值升序排列。

## 算法

外层枚举第一个下标 `i`，令 `a = nums[i]`。内层枚举 `j`，跳过 `i`。
处理 `j` 之前，`seen` 包含且仅包含满足 `k < j` 且 `k != i` 的 `nums[k]`。
令 `b = nums[j]`、`c = -a-b`。当 `c in seen` 时，已找到不同下标的三数之和。
额外要求 `a <= b` 且 `a <= c`，这样只在外层元素是三元组最小值时输出。
用 `(a, min(b,c), max(b,c))` 统一三元组表示，再用 `emitted` 去重。

内层检查完成后才把 `b` 加入 `seen`，因此不会把当前下标使用两次。

若一个合法三元组的有序数值是 `a <= b <= c`，固定其中承载 `a` 的下标作为 `i`。
另外两个不同下标必有一个先被扫描，另一个后被扫描。扫描后者时，前者的数值已在
`seen` 中，因此一定能找到这个三元组。这也覆盖重复数值，例如 `[0,0,0]`。

Python 版本在哈希集合操作期望常数时间、整数运算视为常数时间的常规模型下，
时间复杂度为 O(n²)，辅助空间为 O(n)，包含 r 个结果时总空间为 O(n+r)。
不修改输入数组。任意精度整数的位运算成本另计。

## Lean 证明

完整源码：`CodewithProve/ThreeSum.lean`，只依赖 Lean 标准库，不需要 Mathlib。

`Valid nums t` 是独立的题目规格，表示：

1. 三元组数值按升序排列。
2. 三个数之和为零。
3. 存在三个两两不同的合法数组下标，分别取到三元组的三个数值。

`ThreeSum.implementation_correct` 的完整结论为：

```lean
theorem implementation_correct (nums : Array Int) :
    (run nums).Nodup ∧ ∀ t, t ∈ run nums ↔ Valid nums t
```

`Nodup` 保证无重复；等价式的正向保证没有错误答案，反向保证没有遗漏答案。
定理对所有有限整数数组成立，不是对测试样例的断言。

证明分层如下：

- `mem_prefixValues`：精确定义此前出现过的合法下标和值。
- `prefix_initial`、`prefix_step`：证明 `seen` 的初始化和更新不变式。
- `scan`：显式传递 `seen` 状态，按下标逐步检查、插入，证明递归终止。
- `mem_scan`：证明状态扫描恰好枚举所有满足条件的下标对。
- `implementation_refines_model`：证明状态实现与声明式枚举模型的结果成员相同。
- `sound`：证明每个输出都满足题目规格。
- `complete`：证明任意满足规格的有序三元组都会输出。
- `eraseDups_nodup`：证明去重结果没有重复。
- `implementation_correct`：组合得到完整正确性定理。

证明范围：Lean 内核验证的是与 Python 算法对应的 Lean 可执行模型，未直接解析或验证
Python 源码、CPython 解释器或哈希集合的底层实现。模型以列表成员关系表达集合语义；
Python 的 `set` 实现相同的成员查询和插入语义。Python 的 `emitted` 在线去重与模型中
`eraseDups` 的去重作用对应。Lean 模型没有声称具有 Python 的 O(n²) 运行复杂度。

`VerifyThreeSum.lean` 还执行了样例检查及 `#print axioms` 审计。
最终定理仅依赖 Lean 标准逻辑公理 `propext`、`Classical.choice`、`Quot.sound`，
无 `sorryAx` 或自行添加的公理。

## 验证结果

- `lake build`：全部通过。
- `lake env lean VerifyThreeSum.lean`：全部样例断言与公理审计通过。
- Python：穷举所有长度 0 到 7、取值范围 -2 到 2 的数组，共 97,656 个。
- Python：额外对照 500 个固定随机种子的数组，以及空数组、重复值、大整数等边界样例。

Python 对照算法使用 `itertools.combinations(nums, 3)`，独立枚举不同下标的三个元素，
检查输出集合、重复项、内部排序以及输入是否保持原样。

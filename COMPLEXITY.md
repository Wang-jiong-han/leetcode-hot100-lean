# 三数之和：时间复杂度与最优性证明

两部分证明已由 Lean 4.35.0 检查通过，均只依赖标准库。

## 计算模型与证明范围

上界采用抽象单位成本模型：整数/RAM 操作、哈希集合的查询和插入都按有界常数成本计费。
这正是分析 Python 算法时使用的常规抽象；不表示任意精度整数或 CPython 哈希表在所有输入
上的实际最坏耗时都是常数。Lean 模型中的列表表示集合语义，其线性查询的实际执行时间不在
该上界结论内。

本次完成的是这个成本模型中的确定性计费证明，没有形式化 CPython、具体哈希函数，或随机
哈希的概率空间与期望。因此，真实 Python 的期望 O(n²) 还需要“集合操作期望成本有界”这一
运行时假设。本文件不将单位成本证明冒充为随机哈希实现的期望耗时证明。

下界采用显式输出模型：一个结果以一个三元组为单位写入输出，每写一个三元组至少收费一个
单位。它允许任意正确算法，甚至允许答案中有重复，只要求所有正确答案都存在且没有错误
答案。下界不适用于只判断存在性或压缩表示答案的任务。

## 第一部分：当前算法的 O(n²) 上界

源码：`CodewithProve/ThreeSumComplexity.lean`。

`scanTimed` 与 `outerTimed` 在执行原扫描状态转换的同时返回 `(结果, 成本)`。
`runTimed_value` 证明加上计费后输出不变：

```lean
theorem runTimed_value (nums : Array Int) : (runTimed nums).1 = run nums
```

收费表为：内层每步基础费用 2，非跳过分支额外费用 20，每个候选答案额外费用 4（覆盖在线
去重与输出），每个外层步骤费用 3，内外循环的结束检查各收费 1，最终返回再收费 1。
这些是保守的抽象费用，不是 CPU 指令数或纳秒数；调整任何固定费用不会改变渐近阶数。

每次内层循环最多产生一个候选答案，因此每步最多收费 26。证明得到：

```lean
theorem work_explicit_bound (nums : Array Int) :
    work nums ≤ 26 * (nums.size * nums.size) + 4 * nums.size + 2
```

当 n ≥ 1 时，进一步得到 `work nums ≤ 32 * n²`，即：

```lean
theorem current_algorithm_quadratic_upper : QuadraticUpper work
```

`QuadraticUpper T` 明确定义为存在常数 C、N，使所有长度 n ≥ N 的输入都满足 `T ≤ C*n²`。
证明给出的见证为 C=32、N=1。

`upper_transfers_to_bounded_primitive_costs` 还证明：若某个实际或其他抽象成本 T 至多为
`B * work`，其中 B 为固定常数，则 T 同样具有二次上界。该条件作为定理参数公开给出。

`eraseDups` 仅表示 Python 在线 `emitted` 集合的去重语义；候选答案触发的集合操作已在内层
额外费用中计入。没有把 Lean 列表去重的实际执行成本偷偷算作常数。

## 第二部分：任意正确枚举算法的 Ω(n²) 下界

源码：`CodewithProve/ThreeSumLowerBound.lean`。

为了用矩形网格直接计数，采用以下输入族，替代先前解释中的三角形计数；常数改变，但阶数
相同：

```text
[-1, -2, ..., -3m, 1, 2, ..., 2m] ++ [若干个 0]
```

数组长度为 `5m + padding`。任取 `0 ≤ x,y < m`，都得到一个合法的有序答案：

```text
[-(m+x+y+2), x+1, m+y+1]
```

第二个数在 [1,m]，第三个数在 [m+1,2m]，第一个数来自负数段。三个下标不同、和为零。
从第二和第三个数可以唯一恢复 x、y，所以共有 m² 个不同答案。

Lean 证明了合法性、映射单射、见证列表无重复、长度为 m²，进而对任意正确求解器 solve 得到：

```lean
theorem hard_output_lower_bound ... :
    m * m ≤ (solve (hardInput m padding)).length
```

然后用公开的 `OutputCost solve time` 假设将答案数量下界转为时间下界。
对任意 n ≥ 5，取 `m=n/5`、`padding=n%5`，得到恰好长为 n 的输入，并证明：

```text
n² ≤ 100 * time(input)
```

这不是只在无穷子序列上的下界，而是在每个 n ≥ 5 都有见证输入。最终结论：

```lean
theorem every_correct_solver_quadratic_lower
    (solve : Array Int → List Triple) (time : Array Int → Nat)
    (correct : CorrectSolver solve) (output : OutputCost solve time) :
    QuadraticLower time

theorem no_subquadratic_correct_solver
    (solve : Array Int → List Triple) (time : Array Int → Nat)
    (correct : CorrectSolver solve) (output : OutputCost solve time) :
    ¬StrictlySubquadratic time
```

`QuadraticLower T` 定义为存在正数 C 和阈值 N，使每个 n ≥ N 都存在长度为 n 的输入满足
`n² ≤ C*T`。证明给出的见证为 C=100、N=5。

`StrictlySubquadratic T` 定义为对每个正整数 K，都存在阈值 N，使所有足够长的输入满足
`K*T < n²`。这是用整数不等式表达统一的 o(n²) 上界；上述定理排除了这样的算法。

## 合并结论

`current_work_covers_output` 证明当前计费也满足输出收费条件，而不是将其作为未证假设。
结合此前的功能正确性定理，得到当前模型的二次下界以及最终定理：

```lean
theorem current_algorithm_optimal :
    QuadraticUpper work ∧ QuadraticLower work ∧
      ∀ (solve : Array Int → List Triple) (T : Array Int → Nat),
        CorrectSolver solve → OutputCost solve T → ¬StrictlySubquadratic T
```

即当前算法在声明的成本模型下具有最坏 Θ(n²) 复杂度，而所有满足显式输出模型的正确算法
都无法达到统一的 o(n²) 时间上界。结论仍允许常数优化、空间优化或特殊输入上的更快执行。

## 复现与公理审计

```powershell
. .\Activate-Lean.ps1
lake build
lake env lean VerifyComplexity.lean
```

`VerifyComplexity.lean` 包含运行样例和四个核心结论的 `#print axioms` 审计。
全部检查通过；仅依赖 Lean 标准逻辑公理 `propext`、`Classical.choice`、`Quot.sound`，
没有 `sorryAx` 或自定义公理。证明对所有输入或所有满足条件的求解器量化，不依靠样例推断。

# LeetCode Hot 100 · Python 与 Lean 4

按力扣热题 100 题号整理的 Python 解法、可执行 Lean 模型、功能规格、时间上界与复杂度下界。

**[逐题查看算法与证明](hot100/PROGRESS.md)** · [Python 解法](hot100/solutions.py) · [Lean 入口](CodewithProve/Hot100.lean) · [样例](hot100/Examples.lean) · [测试和计费说明](hot100/README.md)

## 证明范围

题单使用[本地快照](hot100/index.tsv)。7 道题从 Python 语法树提取循环模型，其余 93 道题采用独立的 Lean 实现。提取前端、解释器与 CPython 的等价性未形式化。各题的操作计费、输入假设和算法差异见逐题索引。

100 题都有下界定理。定理分别使用显式输出、输入探测、比较树等模型，部分仅针对特定输入族或判定子问题。下界与上界在相同问题、相同模型下匹配时，才能据此推出对应的渐近最优性。

- [三数之和](THREE_SUM.md)及其[显式输出下界](COMPLEXITY.md)
- [二分查找与二元决策树](CodewithProve/Hot100/Fast.lean)
- [寻找重复数的自适应探测下界](CodewithProve/Hot100/Collision.lean)
- [数据流中位数的批量比较下界](CodewithProve/Hot100/MedianBound.lean)

## 本地复现

准备 Python 3.14 和 [elan](https://lean-lang.org/install/)，确保 `python`、`lake` 可在命令行调用。仓库通过 [lean-toolchain](lean-toolchain) 固定 Lean 4.35.0。首次使用时 elan 可能需要下载工具链。项目仅依赖 Python 与 Lean 标准库。

**PowerShell** 在仓库根目录执行

```powershell
.\Verify-Hot100.ps1
```

**其他终端** 依次执行

```sh
python -m hot100.extract
lake build CodewithProve.Hot100
python -m hot100.audit
python -m hot100.report
python -m hot100.differential
python -m hot100.check
python -m unittest test_three_sum
```

审计程序核对全部题号、重跑 Lean 样例，并检查列出的定理依赖。常规测试使用仓库内的题单，无需登录力扣。

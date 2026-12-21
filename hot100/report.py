"""Generate the per-problem proof index with links to code and assumptions."""
import re
import sys

from .audit import SOURCE, INDEX, inventory
from .coverage import TASKS, DETAILS, SPECIAL, entry

HERE = INDEX.resolve().parent


def locations():
    result = {}
    names = set(SPECIAL.values()) | {"source", "verified", "lower", "batch_lower"}
    for path in SOURCE.glob("*.lean"):
        scope = None
        for line, s in enumerate(path.read_text(encoding="utf-8-sig").splitlines(), 1):
            if m := re.fullmatch(r"namespace (?:Hot100\.)?P(\d+)", s):
                scope = int(m[1])
            if re.fullmatch(r"end (?:Hot100\.)?P\d+", s):
                scope = None
            if m := re.match(r"theorem (?:P(\d+)\.)?(\w+)\b", s):
                i = int(m[1]) if m[1] else scope
                if i is not None and m[2] in names:
                    if (i, m[2]) in result:
                        raise ValueError(f"ambiguous proof location {i}.{m[2]}")
                    result[i, m[2]] = f"../CodewithProve/Hot100/{path.name}#L{line}"
    return result


def reference_rows(loc):
    rows = {}
    source = (HERE / "solutions.py").read_text(encoding="utf-8-sig").splitlines()
    for s in (HERE / "README.md").read_text(encoding="utf-8").splitlines():
        if not (m := re.match(r"\| \[(\d+) ", s)):
            continue
        i = int(m[1])
        problem, method, _, _, _, bound = s.strip("| ").split(" | ")
        definition, lineno = re.fullmatch(r"\[`(\w+)`\]\(solutions.py#L(\d+)\)", method).groups()
        if not re.search(rf"(def|class) {definition}\b", source[int(lineno)-1]):
            raise ValueError(f"bad source location for {i}")
        if loc[i, "lower"] not in bound or i in rows:
            raise ValueError(f"bad reference row for {i}")
        rows[i] = problem, method, bound.split(" · ", 1)[1]
    return rows


def generate():
    loc = locations()
    refs = reference_rows(loc)
    ids, _, _ = inventory()
    if not (TASKS.keys() <= DETAILS.keys() == refs.keys() == set(ids)):
        raise ValueError("invalid coverage")
    rows = [f"""# Hot 100 算法、功能规格与时间界

每行可打开原题、Python 源码、Lean 功能与时间定理及下界原命题。{len(DETAILS)} 题各有一项算法证明入口和一项下界入口。点击[算法样例](Examples.lean)可查看输入格式和输出约定。原始枚举模型与 Python 复杂度分析保留在[参考表](README.md)。

## 证明范围

- **提取的 {len(TASKS)} 题**　[前端](extract.py)读取 Python 方法的 AST，翻译成[按操作计费的循环语言](../CodewithProve/Hot100/Machine.lean)。脚本核对[生成文件](../CodewithProve/Hot100/Extracted.lean)并运行[差分测试](differential.py)。前端和输入编码属于信任边界，未形式化 CPython。第 53、152 题要求非空输入，第 121 题用不小于首价的整数模拟正无穷初值，第 136 题用 32 位异或，第 169 题假设存在严格多数。第 70 题用长度 n 的输入表示 n 次迭代。
- **独立 Lean 实现的 {len(DETAILS)-len(TASKS)} 题**　定理针对所链接的 Lean 算法及其输入约束。尚无 Python 源码到这些模型的等价证明。部分策略不同，例如第 62 题在 Lean 中用滚动数组，在 Python 中用组合数。矩阵及链表常按返回值、坐标或节点编号建模，原地更新和对象身份须另行核对。
- **时间单位**　数字对应定理中的计费单位。下标访问、字长算术、哈希操作通常按常数计费。部分定理计栈转移、节点访问或采用独立的成本递推。计数器和证明辅助计算不计入被分析的算法。未验证解释器、编译器、底层容器的实际开销或任意精度运算成本。n、m 为输入规模，q 为命令数或比较深度，L 为词长，S 为总字符数或数值和，T 为目标，R 为展开长度。各题具体变量见定理。
- **最优性**　最后一列标出具体模型。探测、比较、根视图深度、前缀长度、输出写入和位数不能直接互换。部分证明只处理困难输入族上的判定或输出规模，一般求解器到该问题的归约尚未全部形式化。第 295 题另有[整批比较下界]({loc[295,'batch_lower']})。100 个下界入口不能解释为 100 个最优算法。

| 题目 | Python | 功能与时间证明 | 算法及结论 | 下界及限制 |
|---|---|---|---|---|"""]
    for i in ids:
        problem, method, note = refs[i]
        kind = '提取' if i in TASKS else 'Lean'
        proof = f"[{kind}]({loc[i, entry(i)]})"
        lower = f"[命题]({loc[i,'lower']}) · {note}"
        if i == 295:
            lower += f"。另有[比较下界]({loc[i,'batch_lower']})"
        rows.append(f"| {problem} | {method} | {proof} | {DETAILS[i]} | {lower} |")
    return "\n".join(rows) + "\n"


if __name__ == "__main__":
    path = HERE / "PROGRESS.md"
    expected = generate()
    if sys.argv[1:] == ["--write"]:
        path.write_text(expected, encoding="utf-8")
    elif path.read_text(encoding="utf-8") != expected:
        raise SystemExit("Proof index changed. Run python -m hot100.report --write")
    print(f"Reviewed algorithm entries: {len(DETAILS)}, including {len(TASKS)} extracted loops")

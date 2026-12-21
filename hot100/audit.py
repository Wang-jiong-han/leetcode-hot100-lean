"""Re-run Lean cases even on cache hits, and audit all public proof entries."""

from collections import Counter
from pathlib import Path
import re
import subprocess
import tempfile

from .catalog import INDEX
from .coverage import DETAILS, entry

ROOT = INDEX.resolve().parents[1]
SOURCE = ROOT / "CodewithProve" / "Hot100"
EXTRA = """mem_pairs mem_subsets mem_words length_pairs length_subsets length_words
P1.solution P11.maximum P53.kadane_correct P53.kadane_cost P35.bisect_correct
P35.bisect_cost P35.threshold_optimal P78.enumerates P78.universal P105.reconstruct
P108.balance P118.cells P300.longest P1143.longest P416.partition P74.membership
P240.membership measured_bound words_unique P46.permutations P22.enumerates P51.boards P39.padded P131.splits P56.union_correct P2.length_bound P2.digit_range expand_iff P20.grammar
Py.Program.time Py.Program.value P53.source P70.exact_paths P70.source P121.source
P136.source P152.source P169.source P198.source P46.complete P46.gen_size P78.flat_lower
P46.gen_correct P46.workBound subset_cells monotoneGrid Duplicate.legal Duplicate.force
DP.table Net.finish P51.marked P416.limbs P208.update P208.costs P146.refines
Floyd.finite Floyd.detects P300.maintain P79.paths P31.advances P207.kahn_ok P207.released
Leftist.cells Leftist.meld_ok Leftist.both_ok P295.add_ok P295.read_ok P295.process_ok
P32.verified P32.skipValid P215.verified P215.keep_ok P347.verified P347.collect_ok
P295.odd_rank P295.next_rank P295.identify P295.comparisons P295.batch_lower
P146.verified P146.evicted P146.perform_ok P146.loop_ok P155.verified P208.verified""".split()
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def inventory():
    ids = [
        int(row.split()[0]) for row in INDEX.read_text(encoding="utf-8").splitlines()
    ]
    cases = {}
    lower = {}
    for path in sorted(SOURCE.glob("*.lean")):
        src = path.read_text(encoding="utf-8-sig")
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", src):
            raise ValueError(f"review untrusted proof construct: {path}")
        for match in re.finditer(
            r"^namespace P(\d+)\n(.*?)^end P\1$", src, re.M | re.S
        ):
            i = int(match[1])
            guards = re.findall(r"^#guard .+$", match[2], re.M)
            if not guards or "theorem correct " not in match[2]:
                continue
            if i in cases:
                raise ValueError(f"duplicate problem {i}")
            cases[i] = (path.name, guards)
        for i in re.findall(r"^theorem P(\d+)\.lower\b", src, re.M):
            if int(i) in lower:
                raise ValueError(f"duplicate lower bound {i}")
            lower[int(i)] = path.name
    if len(ids) != 100 or len(set(ids)) != 100 or set(ids) != cases.keys():
        raise ValueError(("catalog mismatch", set(ids) ^ cases.keys()))
    for label, table in (("algorithm", DETAILS), ("lower bound", lower)):
        if set(ids) != table.keys():
            raise ValueError((label, set(ids) ^ table.keys()))
    return ids, cases, lower


def main():
    ids, cases, lower = inventory()
    samples = (INDEX.parent / "Examples.lean").read_text(encoding="utf-8-sig")
    blocks = re.findall(r"^namespace P(\d+)\n((?:#guard .+\n)+)end P\1$", samples, re.M)
    if Counter(int(i) for i, _ in blocks) != Counter(ids):
        raise ValueError("expected one nonempty Lean example section per algorithm")
    extra_cases = sum(len(guards.splitlines()) for _, guards in blocks)
    lines = [samples, "namespace Hot100", "open Tree"]
    names = []
    for i in ids:
        lines.extend([f"namespace P{i}", *cases[i][1], f"end P{i}"])
        for kind in ["correct", "cost", "lower"]:
            names.append(f"P{i}.{kind}")
    names.extend(EXTRA)
    for i in DETAILS:
        name = f"P{i}.{entry(i)}"
        if name not in names:
            names.append(name)
    names.append("P230.verified")
    lines.extend(f"#print axioms Hot100.{n}" for n in names)
    lines.append("end Hot100")
    with tempfile.TemporaryDirectory(dir=ROOT) as d:
        path = Path(d) / "Audit.lean"
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        result = subprocess.run(
            ["lake", "env", "lean", str(path)],
            cwd=ROOT,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            encoding="utf-8",
            errors="replace",
        )
    log = result.stdout
    if result.returncode:
        print("\n".join(x for x in log.splitlines() if "axioms" not in x))
        raise SystemExit(result.returncode)
    records = re.findall(
        r"'Hot100\.([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        log,
    )
    if Counter(k for k, _ in records) != Counter(names):
        raise ValueError(("incomplete axiom audit", log[:800]))
    deps = {a.strip() for _, group in records for a in group.split(",") if a.strip()}
    if deps - ALLOWED:
        raise ValueError(("unexpected axioms", deps - ALLOWED))
    print(
        f"Lean: {len(cases)} problems, {sum(len(g) for _, g in cases.values())} reference "
        f"examples, {extra_cases} algorithm examples, "
        f"{len(lower)} problem-specific lower bounds, {len(names)} axiom audits"
    )
    print("Dependencies:", sorted(deps))


if __name__ == "__main__":
    main()


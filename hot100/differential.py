"""Cross-check actual Python calls and extracted Lean evaluation, offline."""
from random import Random
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess

from .extract import TASKS, HERE
from .solutions import Solution


def cases(i, rng):
    if i == 70:
        yield from range(1, 46)
        return
    if i == 136:
        yield from [[-2**31], [2**31 - 1], [0, -1, -1]]
    for n in range(1, 13):
        for _ in range(4):
            a = [rng.randint(-4, 4) for _ in range(n)]
            if i == 169:
                a[:n//2+1] = [a[0]] * (n//2+1)
                rng.shuffle(a)
            if i == 136:
                v, *rest = rng.sample(range(-1000, 1001), n)
                a = [v] + rest * 2
                rng.shuffle(a)
            if i in (121, 198):
                a = list(map(abs, a))
            yield a


def main():
    out = ['import CodewithProve.Hot100', 'open Hot100.Py']
    sol, rng = Solution(), Random(20261219)
    for i, (name, _, _, shape) in TASKS.items():
        for a in cases(i, rng):
            if shape == "count":
                initial, xs = 0, [0]*a
            elif shape == "tail":
                initial, xs = a[0], a[1:]
            else:
                initial, xs = (max(a) if i == 121 else 0), a
            ans = getattr(sol, name)(a)
            out.append(f'#guard (code{i}.run ({initial}) {xs}).1 == ({ans})')
    with TemporaryDirectory(dir=HERE.parent) as tmp:
        path = Path(tmp) / 'Differential.lean'
        path.write_text('\n'.join(out) + '\n', encoding='utf-8')
        subprocess.run(['lake', 'env', 'lean', str(path)], cwd=HERE.parent, check=True)
    print(f'Python / Lean differential: {len(out)-2} checks on {len(TASKS)} methods')


if __name__ == '__main__':
    main()

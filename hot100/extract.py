"""Trusted, fail-closed frontend for a small scalar fragment of solutions.py.

Lower syntax, not expected answers. Unknown statements, inputs, locals, ranges
or arithmetic operators must be rejected before a Lean build. Run with --write
only after reviewing changes to the Python source, then recheck the theorems.
"""
import ast
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
DEST = HERE.parent / 'CodewithProve' / 'Hot100' / 'Extracted.lean'
# name, expected argument, register ordering, iteration shape
TASKS = {
    53: ('maxSubArray', 'nums', 'end best', 'tail'),
    70: ('climbStairs', 'n', 'a b', 'count'),
    121: ('maxProfit', 'prices', 'low ans', 'all'),
    136: ('singleNumber', 'nums', 'ans', 'all'),
    152: ('maxProduct', 'nums', 'low high ans', 'tail'),
    169: ('majorityElement', 'nums', 'votes candidate', 'all'),
    198: ('rob', 'nums', 'prev cur', 'all'),
}
OPS = {ast.Add:'add', ast.Sub:'sub', ast.Mult:'mul', ast.BitXor:'xor32'}


def require(cond, obj):
    if not cond:
        raise ValueError(ast.dump(obj) if isinstance(obj, ast.AST) else obj)


def lower(fn, num):
    name, arg, names, shape = TASKS[num]
    registers = dict(zip(names.split(), ['.a', '.b', '.c']))
    require(fn.name == name and ast.unparse(fn.args) == 'self, ' + arg and not fn.decorator_list, fn)
    *init, loop, ret = fn.body
    require(isinstance(loop, ast.For) and not loop.orelse, loop)
    require(isinstance(ret, ast.Return) and isinstance(ret.value, ast.Name), ret)
    source = {'all':arg, 'count':'range(n)', 'tail':'range(1, len(nums))'}[shape]
    require(ast.unparse(loop.iter) == source and isinstance(loop.target, ast.Name), loop)
    it = loop.target.id
    require(it not in registers and it not in (arg, 'min', 'max', 'range', 'len', 'inf'), it)
    body = list(loop.body)
    item = it if shape == 'all' else None
    if shape == 'tail' and ast.unparse(body[0]) == f'x = nums[{it}]':
        require(it != 'x', loop)
        body.pop(0)
        item = 'x'

    defined = set()

    def expr(t, inside):
        text = ast.unparse(t)
        if text in registers:
            require(text in defined, t)
            return f'(.reg {registers[text]})'
        if inside and (text == item or (shape == 'tail' and text == f'nums[{it}]')):
            return '.input'
        if not inside and ((shape == 'tail' and text == 'nums[0]') or
                           (num == 121 and text == 'inf')):
            return '.input'
        if text in ('-1', '0', '1'):
            return f'(.lit ({text}))'
        if isinstance(t, ast.BinOp):
            op = OPS[type(t.op)]
            return f'(.bin .{op} {expr(t.left, inside)} {expr(t.right, inside)})'
        if isinstance(t, ast.Call) and not t.keywords and len(t.args) >= 2:
            op = {'min':'lo', 'max':'hi'}[ast.unparse(t.func)]
            e = expr(t.args[0], inside)
            for a in t.args[1:]:
                e = f'(.bin .{op} {e} {expr(a, inside)})'
            return e
        if isinstance(t, ast.IfExp):
            c = t.test
            require(isinstance(c, ast.Compare) and len(c.ops)==1 and isinstance(c.ops[0], ast.Eq), c)
            return '(.iteEq ' + ' '.join(expr(a, inside) for a in
                    (c.left, c.comparators[0], t.body, t.orelse)) + ')'
        raise ValueError(text)

    def translate(block, inside):
        out = []
        for stmt in block:
            if isinstance(stmt, ast.Assign):
                if len(stmt.targets)==1 and isinstance(stmt.targets[0], ast.Tuple):
                    lhs = stmt.targets[0].elts
                    require(isinstance(stmt.value, ast.Tuple) and len(lhs)==len(stmt.value.elts)==2, stmt)
                    regs = ' '.join(registers[t.id] for t in lhs)
                    rhs = ' '.join(expr(e, inside) for e in stmt.value.elts)
                    out.append(f'.pair {regs} {rhs}')
                    defined.update(t.id for t in lhs)
                else:
                    require(len(stmt.targets)==1 or (not inside and ast.unparse(stmt.value)=='nums[0]'), stmt)
                    for t in stmt.targets:
                        out.append(f'.assign {registers[t.id]} {expr(stmt.value, inside)}')
                        defined.add(t.id)
            elif isinstance(stmt, ast.AugAssign):
                require(stmt.target.id in defined, stmt)
                reg = registers[stmt.target.id]
                op = OPS[type(stmt.op)]
                out.append(f'.assign {reg} (.bin .{op} (.reg {reg}) {expr(stmt.value, inside)})')
            elif num == 169 and ast.unparse(stmt) == 'if not votes:\n    candidate = x':
                # Here the problem promises a nonempty strict majority.
                # The first iteration must initialize the candidate.
                require(inside and item == 'x' and not out and
                        len(init) == 1 and ast.unparse(init[0]) == 'votes = 0', stmt)
                out.append('.assign .b (.iteEq (.reg .a) (.lit 0) .input (.reg .b))')
                defined.add('candidate')
            else:
                raise ValueError(ast.unparse(stmt))
        return ',\n      '.join(out)

    start = translate(init, False)
    initialized = defined.copy()
    actions = translate(body, True)
    require(ret.value.id in initialized or (num == 169 and ret.value.id in defined), ret)
    return f"""-- Solution.{name}, {shape}
def code{num} : Program where
  init := [{start}]
  body := [{actions}]
  result := {registers[ret.value.id]}
"""


def generate():
    src = ast.parse((HERE/'solutions.py').read_text(encoding='utf-8-sig'))
    cls, = [n for n in src.body if isinstance(n, ast.ClassDef) and n.name == 'Solution']
    entries = []
    for i, (name, *_) in TASKS.items():
        fn, = [n for n in cls.body if isinstance(n, ast.FunctionDef) and n.name == name]
        entries.append(lower(fn, i))
    return ('import CodewithProve.Hot100.Machine\n-- Generated by python -m hot100.extract --write\n'
            'namespace Hot100.Py\n\n' + '\n'.join(entries) + '\nend Hot100.Py\n')


if __name__ == '__main__':
    expected = generate()
    if sys.argv[1:] == ['--write']:
        DEST.write_text(expected, encoding='utf-8')
    elif DEST.read_text(encoding='utf-8') != expected:
        raise SystemExit('solutions.py differs from Extracted.lean; review and regenerate')
    print('Matched scalar loop ASTs:', *TASKS)

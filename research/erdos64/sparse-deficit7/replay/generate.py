#!/usr/bin/env python3
"""Generate independent Lean kernel-check modules from a census transition log."""

import argparse
import ast
import gzip
from itertools import combinations
from pathlib import Path
from tempfile import NamedTemporaryFile


def replace_if_changed(path, text):
    if path.exists() and path.read_text() == text:
        return
    with NamedTemporaryFile(mode='w', dir=path.parent, delete=False) as temporary:
        temporary.write(text)
    Path(temporary.name).replace(path)


def packed_step(next_pattern, route):
    assert len(route) < 16 and all(0 <= i < 16 for i in route)
    successor = 0 if next_pattern is None else next_pattern + 1
    assert successor < 4096
    arrangement = sum(i << (4 * j) for j, i in enumerate(route))
    return successor + (len(route) << 12) + (arrangement << 16)


def pattern_text(order, pattern):
    edges, steps = pattern
    edge_text = ','.join(f'({a},{b})' for a, b in edges)
    lookup = {tuple(row): packed_step(next_pattern, route) for row, next_pattern, route in steps}
    rows = [row for size in range(3) for row in reversed(list(combinations(range(order), size)))]
    codes = ','.join(str(lookup.get(row, 0)) for row in rows)
    return f'  ⟨[{edge_text}], decodePackedSteps {order} [{codes}]⟩'


def tree_text(blocks):
    if len(blocks) == 1:
        _, name = blocks[0]
        return f'(.leaf {name})'
    split = len(blocks) // 2
    left = blocks[:split]
    right = blocks[split:]
    return f'(.node {sum(n for n, _ in left)} {tree_text(left)} {tree_text(right)})'


def write_modules(deficit, output, source, block_size, batch_size):
    name = {7: 'Seven', 8: 'Eight'}[deficit]
    prefix = f'Erdos64Sparse{name}'
    namespace = f'Erdos64Sparse.{name}Certificate'
    setup = f'\nnamespace {namespace}\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    end = f'\nend {namespace}\n'
    outputs = []
    stop = {7: 14, 8: 16}[deficit]
    output.mkdir(parents=True, exist_ok=True)

    def put(module, ext):
        replace_if_changed(output / f'{module}.lean', ext)

    with gzip.open(source, 'rt') as entries:
        for order in range(1, stop + 1):
            data = ast.literal_eval(next(entries)) if order < stop else []
            blocks = [data[i:i+block_size] for i in range(0, len(data), block_size)] or [[]]
            names = [f'block{order}_{i}' for i in range(len(blocks))]
            lines = ['import Erdos64SparsePackedRoutes', 'import Erdos64SparseTable', setup]
            for block, block_name in zip(blocks, names):
                text = ',\n'.join(pattern_text(order, pattern) for pattern in block)
                lines.append(f'def {block_name} : List Pattern := [\n{text}]\n')
            lines.extend([
                f'def tree{order} : PatternTree := {tree_text(list(zip(map(len, blocks), names)))}',
                f'def level{order} : List Pattern := tree{order}.items',
                f'theorem valid{order} : tree{order}.valid = true := by decide +kernel',
                end,
            ])
            put(f'{prefix}Data{order}', '\n'.join(lines))
            outputs.append(len(blocks))

    for order, blocks in enumerate(outputs[:-1], 1):
        batches = []
        for start in range(0, blocks, batch_size):
            module = f'{prefix}Check{order}_{start // batch_size}'
            batches.append(module)
            lines = [
                'import Erdos64SparseFast',
                f'import {prefix}Data{order}',
                f'import {prefix}Data{order+1}',
                setup,
            ]
            for i in range(start, min(start + batch_size, blocks)):
                lines.extend([
                    f'theorem checked{order}_{i} :',
                    f'    checkLevelFast {deficit} {order} block{order}_{i} tree{order+1} = true := by',
                    '  decide +kernel',
                    '',
                ])
            lines.append(end)
            put(module, '\n'.join(lines))
        lines = [*(f'import {module}' for module in batches), setup,
                 f'theorem checked{order} : checkLevelAt {deficit} {order} level{order} level{order+1} = true := by',
                 f'  apply checkLevelFast_sound _ _ _ _ valid{order+1}',
                 f'  simp only [level{order},tree{order},PatternTree.items,checkLevelFast_append,']
        lines.extend(f'    checked{order}_{i},' for i in range(blocks))
        lines.extend(['    Bool.and_self]', end])
        put(f'{prefix}Level{order}', '\n'.join(lines))

    lines = [*(f'import {prefix}Level{order}' for order in range(1, stop)), setup,
             'def levels : ℕ → List Pattern',
             *(f'  | {order} => level{order}' for order in range(1, stop+1)),
             '  | _ => []',
             '',
             f'def certificate : GrowthCertificate {deficit} {stop} where',
             '  levels := levels',
             '  first := ⟨level1[0], List.Mem.head _, rfl⟩',
             '  next n pos small := by',
             '    interval_cases n',
             *(f'    · exact checked{order}' for order in range(1, stop)),
             '  empty := rfl',
             end]
    put(f'{prefix}Certificate', '\n'.join(lines))
    replace_if_changed(output / f'{name}.levels', '\n'.join(map(str, outputs)) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('deficit', type=int, choices=[7, 8])
    parser.add_argument('output', type=Path)
    parser.add_argument('--block-size', type=int, default=8)
    parser.add_argument('--batch-size', type=int, default=5)
    args = parser.parse_args()
    source = Path(__file__).with_name(f'deficit{args.deficit}.txt.gz')
    write_modules(args.deficit, args.output, source, args.block_size, args.batch_size)


if __name__ == '__main__':
    main()

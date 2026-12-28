"""Audit declaration coverage and axiom lists in both PC-90969 build logs."""
from collections import Counter
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Assertions are required")
root = Path(__file__).resolve().parent
sources = sorted((root / 'submission').glob('*.lean'))
names = []
for src in sources:
    code = src.read_text(encoding='utf-8')
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b', code), src
    for m in re.finditer(r'^theorem ([\w.]+)', code, re.M):
        before = code[:m.start()]
        prefix = 'Example.' if before.count('namespace Example') > before.count('end Example') else ''
        names.append(prefix + m[1])
assert len(names) == len(set(names))
assert {'pc90969', 'pc90969_expanded', 'strictPressure', 'extremalExists',
        'Example.capValueLower', 'RimConvergence.forcedCubic', 'RimConvergence.notCubicLoss'} <= set(names)
assert len(sources) == 212 and len(names) == 872
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
pattern = re.compile(r"'Rhombus\.([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.M)
for file in sys.argv[1:] or ['check_output.txt', 'lake_output.txt']:
    log = (root / file).read_text(encoding='utf-8')
    assert not re.search('error:|sorryAx', log), file
    warnings = [line for line in log.splitlines() if 'warning:' in line]
    for line in warnings:
        assert re.fullmatch(r"warning: submission/\w+\.lean: imports `Mathlib\.[\w.]+` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file", line), line
    print(f'{len(warnings)} Lake module-style suggestions')
    entries = pattern.findall(log)
    assert Counter(name for name, _ in entries) == Counter(names), file
    for name, deps in entries:
        assert not deps or set(deps.split(', ')) <= allowed, (name, deps)
    print(f'{file} checked {len(entries)} axiom reports for {len(sources)} modules')

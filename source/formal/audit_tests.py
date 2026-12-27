"""Re-read the same report in fresh processes and ensure malformed reports fail closed."""
import pathlib
import re
import subprocess
import sys

if not __debug__:
    raise RuntimeError('Python assertions are required.')
orig = pathlib.Path(sys.argv[1]).read_text()
mods = sys.argv[2:]
pair = re.search(r"depends on axioms:\s*\[([^\]]+)\]", orig)
assert pair
i, j = pair.span(1)
end = orig.index('\n', j) + 1
mid = orig.index("'Four.")
tests = [
    ('normal', orig, True),
    ('linebreak', orig[:i] + '\n' + orig[i:], True),
    ('wrong', orig[:i] + 'propext,\nsorryAx' + orig[j:], False),
    ('unexpected', orig[:i] + 'propext,\nExtraAssumption' + orig[j:], False),
    ('truncated', orig[:j], False),
    ('missing', orig[:orig.rfind("'Four.")], False),
    ('missing type', orig[mid:], False),
    ('duplicated', orig[:end] + orig, False),
    ('wrong order', orig[end:] + orig[:end], False),
    ('orphan', orig + 'stray line\n', False),
    ('normal again', orig, True)
]
if "'Four.union_clip''" in orig:
    tests.append(('lost prime', orig.replace("'Four.union_clip''","'Four.union_clip'"), False))
for label, text, ok in tests:
    r = subprocess.run([sys.executable, '-IB', 'audit.py', 'check', *mods], input=text,
                       text=True, capture_output=True)
    assert (r.returncode == 0) == ok, (label, r.stdout, r.stderr)
    print(label, 'accept' if ok else 'reject')

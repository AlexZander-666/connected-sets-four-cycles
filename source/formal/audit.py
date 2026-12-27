"""Emit and verify checks for the public theorems in this project's source style."""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent
ALLOW = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = re.compile(r'\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|run_tac|implemented_by)\b')
DECL = re.compile(r"^(?:@\[simp\] )?(?:theorem|lemma) ([^\s({:\[]+)", re.M)


def audit(files):
    result = []
    for name in files:
        assert re.fullmatch(r'[A-Z][a-zA-Z0-9_]*', name)
        source = (ROOT / (name + '.lean')).read_text()
        names = DECL.findall(source)
        assert not FORBIDDEN.search(source), name
        assert ('namespace Four' in source) or (name == 'Base42' and not names)
        result += ['Four.' + local for local in names]
    assert len(set(result)) == len(result) > 0
    return result


def verify(s, names):
    # The exact Lean names come from the sources. A prime inside a name is legal.
    assert not re.search(r'\b(?:sorryAx|error|warning)\b', s)
    pos = 0
    for n in names:
        key = re.escape(n)
        header = re.compile(key + r'(?:\.\{[^\n}]*\})?(?=[ \n])([^\n]*(?:\n[ \t][^\n]*)*)\n')
        ty = header.match(s, pos)
        assert ty and ':' in ty[1] and ty[1].split(':')[-1].strip(), ('missing type', n, pos)
        row = re.compile("'" + key + r"' (?:depends on axioms:\s*\[([^\]]+)\]|does not depend on any axioms)\n")
        axioms = row.match(s, ty.end())
        assert axioms, ('missing or misordered axiom record', n, ty.end())
        if axioms[1] is not None:
            used = [i.strip() for i in axioms[1].split(',')]
            assert set(used) <= ALLOW and len(used) == len(set(used)), (n, used)
        pos = axioms.end()
    assert pos == len(s), ('unread output', pos, len(s))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Do not use Python optimization during verification.')
    mode, *mods = sys.argv[1:]
    names = audit(mods)
    if mode == 'build':
        for m in mods:
            print('import', m)
        for n in names:
            print('#check', n)
            print('#print axioms', n)
    elif mode == 'check':
        verify(sys.stdin.read(), names)
        print(len(mods), 'modules,', len(names), 'theorems checked in order. '
              'No axiom outside propext, Classical.choice, Quot.sound.')
    else:
        raise SystemExit(3)

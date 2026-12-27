"""Read-only verification of the compiler, Lake lock and local module order."""
import json
import os
import pathlib
import platform
import re
import subprocess
import sys
import tomllib

P = pathlib.Path
if not __debug__:
    raise RuntimeError('Python assertions are required.')
root = P(__file__).resolve().parent
assert root == P.cwd()
base = P(sys.argv[1]).resolve(strict=True)
env = dict(os.environ, GIT_OPTIONAL_LOCKS='0')
def read(*cmd):
    return subprocess.check_output(cmd, text=True, env=env).strip()

lock = json.loads(P('lake-manifest.json').read_text())
config = tomllib.loads(P('lakefile.toml').read_text())
version = P('lean-toolchain').read_text().strip().split(':v')[1]
compiler = read('lean', '--version')
print(platform.machine(), 'Python', platform.python_version(), read('git', '--version'))
print(compiler)
print(read('lake', '--version'))
print('One thread. Reusing compiled dependencies at', base)
assert f'version {version},' in compiler
assert lock['name'] == config['name']
assert (base/'mathlib/lean-toolchain').read_bytes() == P('lean-toolchain').read_bytes()
ref = json.loads((base/'mathlib/lake-manifest.json').read_text())
pins = {d['name']: d for d in lock['packages']}
assert len(pins) == len(lock['packages'])
assert {d['name'] for d in ref['packages']} | {'mathlib'} == set(pins)
for old in ref['packages']:
    for f in ['rev', 'url', 'type', 'configFile']:
        assert old[f] == pins[old['name']][f]
req, = config['require']
assert req['name'] == 'mathlib' and req['rev'] == pins['mathlib']['rev']
assert req['git'] == pins['mathlib']['url']
for name, d in pins.items():
    assert d['type'] == 'git' and re.fullmatch(r'[a-zA-Z0-9_]+', name)
    repo = base / name
    assert (repo / d['configFile']).is_file()
    built = (repo / '.lake/build/lib/lean').is_dir()
    if not built:
        print(name, 'locked source only, no cached library on the search path')
        assert name == 'Cli', name
    git = ('git', '-C', repo, '-c', 'core.fsmonitor=false')
    got = read(*git, 'rev-parse', 'HEAD')
    assert got == d['rev'], (repo.name, got, d['rev'])
    assert not read(*git, 'status', '--porcelain', '--untracked-files=no'), repo.name
    print(name, got, 'tracked checkout clean')
names = P('full.modules').read_text().split()
assert names == config['lean_lib'][0]['roots']
assert len(set(names)) == len(names)
assert set(names) == {p.stem for p in root.glob('*42.lean')}
seen = set()
for name in names:
    text = P(name + '.lean').read_text()
    for key in re.findall(r'^import (\S+)', text, re.M):
        if key.startswith('Mathlib.'):
            obj = (base / 'mathlib/.lake/build/lib/lean').joinpath(*key.split('.')).with_suffix('.olean')
            assert obj.is_file(), obj
        else:
            assert key in seen, (name, key)
    seen.add(name)
reachable = set()
def visit(name):
    if name not in reachable:
        reachable.add(name)
        for key in re.findall(r'^import (\S+)', P(name + '.lean').read_text(), re.M):
            if key in seen:
                visit(key)
visit('FourCycles42')
assert reachable == seen, seen - reachable
print(len(names), 'local modules, all reachable via FourCycles42')

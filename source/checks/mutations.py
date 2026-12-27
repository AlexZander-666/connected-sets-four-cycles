#!/usr/bin/env python3
"""Recheck the public statement and one-edit controls. Run from a fresh proof build."""
from pathlib import Path
import os, subprocess, sys, re, hashlib

root = Path(__file__).resolve().parent
assert len(sys.argv) == 2 and re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',sys.argv[1])
out = root / sys.argv[1]
out.mkdir(mode=0o700)
env = dict(os.environ, LEAN_PATH=str(out)+os.pathsep+os.environ['LEAN_PATH'],
           LEAN_NUM_THREADS="1",TMPDIR=str(out))
src = (root / 'Contract.lean').read_text()
assert "sorry" not in src and "admit" not in src
(out / 'Contract.lean').write_text(src)
def run(name, args, good=True):
    p = subprocess.run(args, cwd=out, env=env, stderr=subprocess.STDOUT,
                       stdout=subprocess.PIPE, text=True, timeout=120)
    (out / (name+'.log')).write_text(p.stdout)
    print(name,p.returncode,hashlib.sha256(p.stdout.encode()).hexdigest(), flush=True)
    if good:
        assert p.returncode==0 and 'sorryAx' not in p.stdout and 'error:' not in p.stdout, p.stdout[:600]
    else:
        assert p.returncode==1 and p.stdout.count('error:')==1, p.stdout[:600]
        assert 'error: Type mismatch' in p.stdout and 'stated n' in p.stdout and 'but is expected' in p.stdout, p.stdout[:600]
    return p.stdout

flags=['lean','-j1','-DwarningAsError=true']
r=run('Contract', flags+['-o','Contract.olean','Contract.lean'])
assert r.count("depends on axioms: [propext, Classical.choice, Quot.sound]")==5, r
run("Kernel",['leanchecker','-v','Contract'])
statement=src.split("theorem stated (n : ℕ) :",1)[1].split(" :=\n  by",1)[0]
cases=[
    ('Plain','',''),
    ('DropSingles','(G.induce (↑S : Set (Fin n))).Connected','2 ≤ S.card ∧ (G.induce (↑S : Set (Fin n))).Connected'),
    ('LongCycles','3 ≤ w.length','4 ≤ w.length'),
    ('ThreeCycles','R).card = 4','R).card = 3'),
    ('FirstOrder','((∃ G, ok G) ↔ 6 ≤ n)','((∃ G, ok G) ↔ 5 ≤ n)'),
    ('WrongSplit','V 1 1)','V 2 1)'),
    ('Bound','num G ≤ 2 ^ (n - 1) + n + 3','num G ≤ 2 ^ (n - 1) + n + 2'),
    ('Equality','(ok G ∧ num G = 2 ^ (n - 1) + n + 3) ↔','(ok G ∧ num G = 2 ^ (n - 1) + n + 4) ↔'),
    ('Exceptional','.exceptional => n = 7','.exceptional => n = 8'),
    ('Cactus','.cactus => 9 ≤ n','.cactus => 8 ≤ n'),
    ('Iso','(Nonempty (G ≃g H) ↔ i = j)','(Nonempty (G ≃g H) ↔ i ≠ j)'),
    ('LabelCount','then 2 else 1','then 1 else 2'),
    ('Again','','')]
for name,a,b in cases:
    assert not a or statement.count(a)==1, (name, statement.count(a))
    target=statement.replace(a,b,1) if a else statement
    body='import Contract\nopen Finset SimpleGraph Four\nopen scoped Classical\nexample (n : ℕ) :'+target+' :=\n  Readback.stated n\n'
    (out/(name+'.lean')).write_text(body)
    run(name,flags+[name+'.lean'],not a)
print("CONTROL_OK 5 readbacks, kernel replay, 2 unchanged accepted, 11 single edits rejected")

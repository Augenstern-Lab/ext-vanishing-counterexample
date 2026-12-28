"""Rebuild and check the rational witness, project audit and kernel replay.
Use Python 3.10+ and the pinned Lean toolchain. No extra Python packages.
"""
from pathlib import Path
import argparse, subprocess, re, hashlib, os, time, json, sys
from collections import Counter
if not __debug__: raise SystemExit("Run without -O")
root = Path(__file__).resolve().parents[1]
lean = root / 'Lean'
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--threads',type=int,default=4,help="Build workers. Kernel replay always uses one.")
p.add_argument('--logs',type=Path,default=root/'.verification')
p.add_argument('--stage',choices=['all','build','audit','witness','fresh','replay'],default='all')
a=p.parse_args()
if a.threads < 1: raise SystemExit("Invalid thread count")
out=a.logs.resolve()
out.mkdir(parents=True,exist_ok=True)
env=os.environ.copy()
for k in ['LEAN_PATH','LEAN_SRC_PATH']:env.pop(k,None)
def log(s):
    print(s,flush=True)
    with (out/'commands.log').open('a',encoding='utf8',newline='\n') as f:f.write(s+'\n')
def hashes():
    items=(root/'audit/manifests/core.sha256').read_text().splitlines()
    assert len(items)==119
    for line in items:
        expected,name=line.split('  ')
        assert hashlib.sha256((root/name).read_bytes()).hexdigest()==expected, name
hashes()
def git(pkg,*args):
    return subprocess.check_output(['git','--no-optional-locks','-C',str(pkg),*args],encoding='utf8',env=env).strip()
def versions():
    for x in ['lean','lake','git']:
        msg=subprocess.check_output([x,'--version'],cwd=lean,env=env,encoding='utf8').strip()
        if x=='lean': assert '4.37.1' in msg and '6be762c' in msg
        log(msg)
    log('Python '+sys.version.split()[0])
    log('Initial project build directory: '+('present' if (lean/'.lake/build').exists() else 'absent'))
def revisions():
    for pkg in json.loads((lean/'lake-manifest.json').read_bytes())['packages']:
        repo=lean/'.lake/packages'/pkg['name']
        head=git(repo,'rev-parse','HEAD')
        assert head==pkg['rev'],pkg['name']
        assert not git(repo,'status','--porcelain','--untracked-files=normal'),pkg['name']
        log(f"{pkg['name']} {head} matches lock, clean Git status")
versions()
if all((lean/'.lake/packages'/k['name']/'.git').exists() for k in json.loads((lean/'lake-manifest.json').read_bytes())['packages']):revisions()
mods=['Ext12']+['Ext12.'+p.stem for p in sorted((lean/'Ext12').glob('*.lean'))]
assert len(mods)==115
ax="[propext, Classical.choice, Quot.sound]"
def check(stage,txt):
    assert not re.search(r"(?i)(sorryAx|error:|uses 'sorry'|declaration uses .sorry.)",txt)
    if stage=='build':
        assert 'Build completed successfully' in txt
        built=re.findall(r'\bBuilt (Ext12[.\w]*) ',txt)
        log(f'Fresh project module builds: {len(built)}')
        if start_clean:assert Counter(built)==Counter(mods)
    if stage=='audit':
        assert Counter(re.findall(r'^MODULE (\S+) ',txt,re.M))==Counter(mods)
        assert 'AUDIT_OK modules=115 declarations=2662 theorems=1910' in txt
        assert re.findall(r'depends on axioms: (.*)',txt)==[ax]*59
    if stage=='witness':
        for name in ['rational_witness']+['Ext12.Explicit.'+s for s in ['main','refutation','hilbert_function','fixed_bijection','fixed_tensor_dimension','infinite_dimension','fixed_first','fixed_second']]:
            assert "'"+name+"' depends on axioms: "+ax in txt,name
    if stage=='fresh':
        assert 'FRESH_CLOSURE_OK' in txt and 'safe root entries=2660' in txt
        assert 'unsafe=0 partial=0' in txt
    if stage=='replay':
        assert Counter(re.findall(r"^replaying (\S+)",txt,re.M))==Counter(mods)
start_clean=not (lean/'.lake/build').exists()
for stage,command in [('build','lake build Ext12'),('audit','lake env lean Audit.lean'),
                       ('witness','lake env lean RationalWitness.lean'),
                       ('fresh','lake env lean FreshClosure.lean'),('replay','lake env leanchecker -v Ext12')]:
    if a.stage not in ['all',stage]:continue
    env['LEAN_NUM_THREADS']=str(a.threads if stage=='build' else 1)
    log('LEAN_NUM_THREADS='+env['LEAN_NUM_THREADS']+' '+command)
    started=time.monotonic()
    target=out/(stage+'.log')
    with target.open('wb') as f:
        proc=subprocess.run(command.split(),cwd=lean,env=env,stdout=f,stderr=subprocess.STDOUT)
    log(f'{stage}: exit={proc.returncode} elapsed={time.monotonic()-started:.1f}s')
    txt=target.read_text(encoding='utf-8-sig')
    if proc.returncode:
        print(txt[-3500:])
        raise SystemExit(proc.returncode)
    check(stage,txt)
    hashes()
    if stage=='build':revisions()
    log(stage.upper()+' PASS')
log('VERIFICATION PASS: '+a.stage)


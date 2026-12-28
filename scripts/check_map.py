"""Check paper numbering, selected bilingual statements and Lean declaration links."""
from pathlib import Path
import re,sys,subprocess,os
from collections import Counter
if not __debug__:raise SystemExit('Run without -O')
root=Path(__file__).resolve().parents[1]
def read(p):return (root/p).read_text(encoding='utf-8-sig')
mp=read('FORMALIZATION_MAP.md')
en=read('paper/TwoVanishings/main.tex')
cn=read('paper/Chinese_proof.tex')
zh=read('RESULT_ZH.md')
supp=read('paper/characteristic_two.tex')
def numbered(tex):
    section=counter=0
    records=[]
    for m in re.finditer(r'\\section\{|\\begin\{(theorem|lemma|proposition|remark|corollary)\}(?:\\label\{([^}]+)\})?',tex):
        if m[0]==r'\section{':
            section+=1
            counter=0
        else:
            counter+=1
            records.append((str(section)+'.'+str(counter),m[1],m[2]))
    return records
ids=numbered(en)
labels=['thm:main','thm:range','lem:criterion','prop:short','lem:trace','lem:five','lem:maps',
        'lem:quadrank','prop:ring','lem:gen','lem:correction','prop:onto','lem:third','lem:fourth',
        'lem:fifth','prop:thirdnonzero','prop:jump','prop:rational',None,None,'rem:odd','prop:grid']
types={'thm':'theorem','lem':'lemma','prop':'proposition','rem':'remark'}
assert [l for num,k,l in ids]==labels
assert all(k==(types[l.split(':')[0]] if l else 'corollary') for num,k,l in ids)
assert [n for n,k,l in ids]==[f'{s}.{i+1}' for s,c in enumerate([2,2,2,1,1,2,2,5,5],1) for i in range(c)]
assert [(k,l) for _,k,l in numbered(supp)]==[('theorem',None),('lemma','lem:rank')]
assert r'\newtheorem{lemma}[theorem]' in supp and r'\newtheorem{theorem}{Theorem}' in supp
rows=[line for line in mp.splitlines() if re.match(r'^\| .+? \| [ABCDE] \| ',line)]
names=[l.split('|')[1].strip() for l in rows]
assert len(names)==len(set(names)) and len(names)==38
assert set(n for n,k,l in ids).union(['Companion 1','Companion 2','A.1','A.2'])<=set(names)
print('English: 22 numbered results, 2 appendix examples. Companion: 2 numbered results.')
for txt in [en,cn,zh]:
    for val in ['2596297','583884','262080','1750329','1014439130292','966777','224797','2596231']:
        assert val in re.sub(r'[,\\\s]','',txt),val
    assert r'a\in\{1,2\}' in txt and r'i\ge2' in txt and 'injdim' in txt
for txt in [cn,zh]:
    assert '固定同调次数' in txt and '对每个 $i\\ge2$，由维移' in txt
    assert '循环最终全被消去' not in txt and '对原复形任一循环' not in txt
    assert '扩张' in txt and '[l:k]a_i' in txt and '统一' in txt
assert 'powers' in read('Lean/Ext12/Explicit.lean') and 'higher' in en
print('Bilingual values, bounds and restrictions PASS.')
pairs=set()
for line in rows:
    grade=line.split('|')[2].strip()
    links=re.findall(r'\[`([^`]+)`\]\((Lean/[^)]+\.lean)\)',line)
    assert bool(links)==(grade in 'AB'),line
    for n,f in links:
        suffix=n.split('.')[-1]
        assert re.search(r'\b(?:def|theorem|abbrev|lemma)\s+'+re.escape(suffix)+r'(?=\s|:|\{)',read(f)),(n,f)
        pairs.add((n,f))
assert len(set(n for n,f in pairs))==len(pairs)
print('Coverage rows',len(rows),dict(sorted(Counter(l.split('|')[2].strip() for l in rows).items())))
extra=root/'.verification'
extra.mkdir(exist_ok=True)
checks=extra/'MapChecks.lean'
checks.write_text(read('Lean/RationalWitness.lean')+'\n'+'\n'.join('#check '+n for n,f in sorted(pairs))+'\n',encoding='utf8')
env=os.environ.copy()
env.pop('LEAN_PATH',None)
env.pop('LEAN_SRC_PATH',None)
env['LEAN_NUM_THREADS']='1'
r=subprocess.run(['lake','env','lean',str(checks)],cwd=root/'Lean',env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
(extra/'map-types.log').write_bytes(r.stdout)
if r.returncode:
    print('\n'.join(l for l in r.stdout.decode('utf8','replace').splitlines() if 'error' in l))
    raise SystemExit(r.returncode)
print('Lean: checked',len(pairs),'distinct linked declarations including rational_witness.')
print('MAP PASS. Textual checks do not establish semantic equivalence.')


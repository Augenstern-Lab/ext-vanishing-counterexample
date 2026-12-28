"""Compile the three standalone sources without replacing the distributed PDFs."""
import argparse,re,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--only-cached', action='store_true',help="Tectonic has the required files locally")
a=p.parse_args()
root=Path(__file__).resolve().parents[1]
out=root/'.verification/paper'
out.mkdir(parents=True,exist_ok=True)
print(subprocess.check_output(['tectonic','--version'],encoding='utf8').strip(),flush=True)
for name in ['TwoVanishings/main','Chinese_proof','characteristic_two']:
    f=root/'paper'/(name+'.tex')
    cmd=['tectonic']+(['--only-cached'] if a.only_cached else [])+['--keep-logs','--outdir',str(out),f.name]
    r=subprocess.run(cmd,cwd=f.parent,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (out/(f.stem+'.console')).write_bytes(r.stdout)
    if r.returncode:
        print(r.stdout.decode('utf8','replace')[-2000:])
        raise SystemExit(r.returncode)
    l=(out/(f.stem+'.log')).read_text(encoding='utf8',errors='replace')
    if re.search('undefined (references|citations)|multiply defined|Missing character:',l,re.I):
        raise SystemExit('Check references and glyphs for '+name)
    pdf=out/(f.stem+'.pdf')
    if not pdf.read_bytes().startswith(b'%PDF-'):raise SystemExit('PDF missing')
    print(name, 'PASS', 'overfull boxes',l.count('Overfull'),flush=True)

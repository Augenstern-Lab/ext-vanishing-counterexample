"""Repack only the v0.1.0 inventory. Refuses to overwrite an existing archive."""
from pathlib import Path
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import hashlib,sys
from check_release import root,check,parse
if not __debug__:raise SystemExit("Run without -O")
if len(sys.argv)!=2:raise SystemExit('Usage: python -B scripts/pack.py NEW_ARCHIVE.zip')
out=Path(sys.argv[1]).resolve()
if out.is_relative_to(root) or out.suffix.lower()!='.zip' or out.exists():raise SystemExit('Use a new ZIP path outside the repository')
check()
files=parse('SHA256SUMS.txt')
files['SHA256SUMS.txt']=hashlib.sha256((root/'SHA256SUMS.txt').read_bytes()).hexdigest()
prefix='ext-vanishing-counterexample/'
with ZipFile(out,'x') as z:
    for name,digest in sorted(files.items()):
        payload=(root/name).read_bytes()
        assert hashlib.sha256(payload).hexdigest()==digest
        i=ZipInfo(prefix+name,(1980,1,1,0,0,0))
        i.create_system=3
        i.external_attr=0o100644<<16
        z.writestr(i,payload,compress_type=ZIP_DEFLATED,compresslevel=9)
with ZipFile(out) as z:
    assert z.testzip() is None and sorted(z.namelist())==[prefix+k for k in sorted(files)]
    for k,v in files.items(): assert hashlib.sha256(z.read(prefix+k)).hexdigest()==v
print('Verified archive members:',len(files))
print(hashlib.sha256(out.read_bytes()).hexdigest(),out.name)

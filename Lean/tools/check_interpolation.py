"""Reproduce both interpolation certificates without changing the Lean sources."""
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
with tempfile.TemporaryDirectory(dir=root, prefix="interp-") as tmp:
    base = Path(tmp).resolve()
    if base.parent != root or not base.name.startswith("interp-"):
        raise RuntimeError("Unexpected temporary directory")
    (base/"tools").mkdir()
    (base/"Ext12").mkdir()
    shutil.copyfile(root/"tools/interpolation.py",base/"tools/interpolation.py")
    result = subprocess.run([sys.executable,"tools/interpolation.py","2","3"],
                            cwd=base,check=True,stdout=subprocess.PIPE,encoding="utf8")
    text = result.stdout
    for stem in ("GridTwo","GridThree"):
        p = Path(f"Ext12/{stem}.lean")
        data = (base/p).read_bytes()
        if data != (root/p).read_bytes().replace(b"\r\n",b"\n"):
            raise RuntimeError(f"Mismatch in {p}")
        text += f"{sha256(data).hexdigest()}  {p.as_posix()}\n"
    text += "INTERPOLATION_OK (UTF-8, LF)\n"
    print(text,end="")
    (root/"reports").mkdir(exist_ok=True)
    (root/"reports/interpolation.txt").write_text(text,encoding="utf8",newline="\n")

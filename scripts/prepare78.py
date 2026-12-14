"""Materialize the exact Pan Arabica overlay, with the upstream hash check."""
import hashlib, shutil
from pathlib import Path
root=Path('dependencies/order67')
out=Path('dependencies/order78')
out.mkdir(exist_ok=True)
records=(root/'order78/PROJECT.sha256').read_text().splitlines()
assert len(records)==429
for line in records:
    digest,name=line.split('  ',1)
    assert Path(name).name==name
    src=root/'order78/overlay'/name
    if not src.exists():
        src=root/'lean'/name
    assert hashlib.sha256(src.read_bytes()).hexdigest()==digest
    shutil.copyfile(src,out/name)
print('All 429 upstream source hashes matched.')

"""Materialize pinned upstream inputs without modifying a shared source tree."""
from pathlib import Path
import hashlib
import sys
import tarfile
import urllib.request

REV = '25d68c071b4859f800ddbe07a3d51f37830104d2'
ROOT = Path(__file__).resolve().parent
DEST = ROOT / '.lake' / 'upstream'
PINS = {p: digest for digest, p in (line.split() for line in
        (ROOT / 'sources.sha256').read_text().splitlines())}

OVERRIDE = 'OAI/NumberTheory/Transcendence/Geo/Deligne/MixedLog.lean'
REPLACEMENT = '06976676497c7741866c9ace4ee9a90f9c9c194225e70eec5304626bf82cba0f'

def put(rel, data):
    if hashlib.sha256(data).hexdigest() != PINS[rel]:
        raise ValueError(f'Wrong source version for {rel}')
    if rel == OVERRIDE:
        data = (ROOT / 'overrides' / rel).read_bytes()
        if hashlib.sha256(data).hexdigest() != REPLACEMENT:
            raise ValueError(f'Unexpected local adaptation of {rel}')
    dest = DEST / rel
    dest.parent.mkdir(exist_ok=True, parents=True)
    if not dest.is_file() or dest.read_bytes() != data:
        dest.write_bytes(data)

def main():
    pending = set(PINS)
    if len(sys.argv) == 1:
        for rel in sorted(pending):
            target = DEST / rel
            if rel != OVERRIDE and target.is_file() and hashlib.sha256(target.read_bytes()).hexdigest() == PINS[rel]:
                continue
            url = f'https://raw.githubusercontent.com/openai/math/{REV}/lean/{rel}'
            with urllib.request.urlopen(url, timeout=90) as response:
                put(rel, response.read())
    elif len(sys.argv) == 2:
        source = Path(sys.argv[1])
        if source.is_dir():
            for rel in sorted(pending):
                put(rel, (source / rel).read_bytes())
        else:
            with tarfile.open(source, 'r|gz', bufsize=2**20) as archive:
                for info in archive:
                    rel = info.name.removeprefix(f'math-{REV}/lean/')
                    if rel in pending and info.isfile():
                        put(rel, archive.extractfile(info).read())
                        pending.remove(rel)
                        if not pending:
                            break
            if pending:
                raise ValueError(f'Archive lacks {len(pending)} required files')
    else:
        raise SystemExit('Usage: python3 prepare.py [openai/math/lean directory or .tar.gz]')
    if OVERRIDE in PINS:
        print(f'Using the pinned local proof adaptation for {OVERRIDE}')
    print(f'{len(PINS)} OpenAI sources verified at {REV}')

if __name__ == '__main__':
    main()

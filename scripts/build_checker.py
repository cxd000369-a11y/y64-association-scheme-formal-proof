#!/usr/bin/env python3
"""Prepare a separate, pinned Lean4Lean checkout for the optional replay.

Usage: python3 scripts/build_checker.py ../lean4lean-y64
The destination must not exist. No source is downloaded during lake build
of the Y64 library beyond its normal dependencies.
"""
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys

REV = '93abda080b30139fa84ae92a16367cfeff5639f5'
BATTERIES = '8da40b72fece29b7d3fe3d768bac4c8910ce9bee'
EXPECTED = {
    'Main.lean': 'a13dd044e49eca227074a91026c6f46b4568c28e28a74b7911d23a24d9e9aa8b',
    'Lean4Lean/Environment/Basic.lean': '845c98f4049c30c7b7acbff7dcf70a7d44c685d98351acfb9e8f756f771ed2b7',
    'lean-toolchain': '42779d67b81608af8a12aa4328d2ab47ca201925b3b2bd68369587b5340bb434',
    'lake-manifest.json': 'b1386037c09234b5dae3b293936e1e4655c555d38a6a1766650c6d1eb16f3327',
    'lakefile.toml': 'ede5c0ea3fd76a2a6a0b7d9e880b49d8006c311db4eeefd14ecd20aa311f79c0',
}


def change(file, old, new):
    text = file.read_text('utf-8')
    if text.count(old) != 1:
        raise SystemExit('Unexpected checker source in ' + file.name)
    file.write_text(text.replace(old,new),encoding='utf-8')


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    dest = Path(sys.argv[1]).resolve()
    dest.mkdir(parents=True,exist_ok=False)
    subprocess.run(['git','clone','-q','--no-checkout','https://github.com/digama0/lean4lean.git','.'],
                   cwd=dest,check=True)
    subprocess.run(['git','checkout','-q','--detach',REV],cwd=dest,check=True)
    print('Lean4Lean base',REV,flush=True)
    for f in ['lean-toolchain', 'lakefile.toml']:
        change(dest/f, 'v4.23.0', 'v4.24.0')
    manifest = dest/'lake-manifest.json'
    data = json.loads(manifest.read_text('utf-8'))
    update = data['packages'][0]
    if update['name'] != 'batteries':
        raise SystemExit('Unexpected package list')
    update.update(rev=BATTERIES,inputRev='v4.24.0')
    manifest.write_text(json.dumps(data,indent=1),encoding='utf-8')

    # The 4.24 ImportedModule accessor must be opened as a private name.
    basic = dest/'Lean4Lean/Environment/Basic.lean'
    change(basic, 'parts toEffectiveImport\n', 'parts toEffectiveImport mainModule?\n')
    change(basic, 'mod.mainModule?', 'mainModule? mod')
    # The upstream --fresh driver passes an empty import array. Pass the
    # requested module so that its full transitive import closure is replayed.
    change(dest/'Main.lean', 'Lean.withImportModules #[] {}',
           'Lean.withImportModules #[{module := module}] {}')
    for name, digest in EXPECTED.items():
        actual = sha256((dest/name).read_bytes()).hexdigest()
        if actual != digest:
            raise SystemExit('Unexpected file hash for ' + name)
        print(actual,name,flush=True)
    subprocess.run(['lake','build','lean4lean'],cwd=dest,check=True)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Run the package build, an external Lean consumer and two Python checks.

Default mode streams results without overwriting the recorded validation.
Pass --record NEW_DIRECTORY to keep a fresh set of logs.
"""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}


def run(args):
    cp = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                        text=True, encoding='utf-8')
    return cp.returncode, cp.stdout


def log(path, name, text):
    sys.stdout.write(text)
    sys.stdout.flush()
    if path is not None:
        (path / name).write_text(text, encoding='utf-8')


def stage(path, name, args):
    print('$', shlex.join(args), flush=True)
    status, text = run(args)
    log(path, name, text)
    if status:
        raise SystemExit(f'{name} failed with exit code {status}')
    return text


def check_audit(text):
    expected = set(re.findall(r'^#print axioms (\S+)', (ROOT / 'Audit.lean').read_text('utf-8'), re.M))
    required = {'Y64.nonunique', 'Y64.witnesses', 'Y64.nonisomorphic',
                'Y64.first_scheme', 'Y64.second_scheme', 'Y64.paper_entries'}
    seen = set()
    for s in text.splitlines():
        m = re.fullmatch(r"'(Y64\.[^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", s)
        if m:
            seen.add(m[1])
            deps = set(m[2].split(', ')) if m[2] else set()
            if deps - ALLOWED:
                raise SystemExit(f'Unexpected axioms for {m[1]}: {deps - ALLOWED}')
    if not required <= seen or seen != expected:
        raise SystemExit(f'Missing or unexpected audit lines: {sorted((expected | required) ^ seen)}')
    return f'PASS: {len(seen)} axiom reports, all within {sorted(ALLOWED)}.\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', type=Path, help='create this new directory for logs')
    parser.add_argument('--lean-only', action='store_true', help='omit the Python computations')
    args = parser.parse_args()
    dest = args.record
    if dest is not None:
        dest.mkdir(parents=True, exist_ok=False)
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text('utf-8'))
    meta = [datetime.now(timezone.utc).isoformat(), 'Python ' + sys.version.split()[0]]
    for cmd in (['lean', '--version'], ['lake', '--version']):
        status, out = run(cmd)
        if status:
            raise SystemExit(out)
        meta.append(out.strip())
    for package in manifest['packages']:
        meta.append(package['name'] + ' ' + package['rev'])
    log(dest, 'versions.log', '\n'.join(meta) + '\n')
    out = stage(dest, 'build.log', ['lake', 'build'])
    if 'declaration uses ' in out or 'warning:' in out or 'error:' in out:
        raise SystemExit('Inspect build diagnostics')
    out = stage(dest, 'axioms.log', ['lake', 'env', 'lean', 'Audit.lean'])
    if 'warning:' in out or 'error:' in out:
        raise SystemExit('Inspect the consumer diagnostics')
    result = check_audit(out)
    if not args.lean_only:
        stage(dest, 'generator.log', ['python3', '-B', 'scripts/make_data.py'])
        stage(dest, 'enumeration.log', ['python3', '-B', 'scripts/independent_check.py'])
        result += 'PASS: generator and independent enumeration.\n'
    result += 'PASS: package build and consumer. All commands exited 0.\n'
    log(dest, 'result.log', result)


if __name__ == '__main__':
    main()

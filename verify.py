"""Replay the published sources in an empty build directory. No Python packages required."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--core', action='store_true', help='check only the four proof files')
parser.add_argument('--log', type=Path, help='save full theorem output')
args = parser.parse_args()
lean = shutil.which(os.environ.get('LEAN', 'lean'))
if not lean:
    raise SystemExit('Install Lean 4.12.0 or set LEAN to its executable.')
# Preserve elan proxy name; run in the directory with the pinned toolchain.
lean = os.path.abspath(lean)
version = subprocess.check_output([lean, '--version'], cwd=ROOT, text=True).strip()
if not version.startswith('Lean (version 4.12.0,'):
    raise SystemExit('Expected Lean 4.12.0; got ' + version)
print(version)
manifest = {}
for line in (ROOT / 'sources.sha256').read_text().splitlines():
    digest, name = line.split('  ')
    manifest[name] = digest
folders = ['proof'] if args.core else ['slim', 'proof', 'experiments', 'checks', 'archive']
paths = [p for folder in folders for p in sorted((ROOT / folder).glob('*.lean'))]
if not args.core:
    paths.extend(ROOT / 'archive/0.1' / name for name in ['UPBPaper.lean', 'Appendix.lean'])
expected = {k: v for k, v in manifest.items() if k.split('/')[0] in folders}
actual = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
if actual != expected:
    raise SystemExit('Source mismatch. Check sources.sha256 against the published version.')
pending = {p.stem: p for p in paths}
if len(pending) != len(paths):
    raise SystemExit('Module name collision')
log = ['Lean 4.12.0']
counts = {folder: 0 for folder in folders}
with tempfile.TemporaryDirectory() as temp:
    for path in paths:
        shutil.copyfile(path, Path(temp) / path.name)
    while pending:
        for mod, path in list(pending.items()):
            src = path.read_text()
            if any(m in pending for m in re.findall(r'^import (\w+)', src, re.M)):
                continue
            if re.search(r'\b(sorry|admit|axiom)\b', re.sub(r'--.*', '', src)):
                raise SystemExit('Unexpected placeholder or axiom: ' + path.name)
            run = subprocess.run([lean, '-DwarningAsError=true', '-o', f'{temp}/{mod}.olean',
                                  '--root=' + temp, str(Path(temp) / path.name)], cwd=ROOT,
                                 env={**os.environ, 'LEAN_PATH': temp}, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            checks = src.count('#print axioms ')
            if run.returncode or 'depends on axioms' in run.stdout or run.stdout.count('does not depend on any axioms') != checks:
                raise SystemExit(path.name + '\n' + run.stdout)
            counts[path.relative_to(ROOT).parts[0]] += checks
            log.extend(['## ' + path.relative_to(ROOT).as_posix(), run.stdout])
            del pending[mod]
        else:
            if not pending:
                break
            # Acyclic local imports must leave at least one buildable module.
            if all(any(m in pending for m in re.findall(r'^import (\w+)', p.read_text(), re.M)) for p in pending.values()):
                raise SystemExit('Cyclic dependencies: ' + ', '.join(pending))
if counts['proof'] != 27 or (not args.core and (counts['experiments'] != 230 or counts['checks'] != 86)):
    raise SystemExit('Unexpected audit counts: ' + repr(counts))
summary = f'PASS: {len(paths)} Lean files; {sum(counts.values())} axiom checks; no axiom dependencies.'
print(summary)
if args.log:
    args.log.write_text('\n'.join(log + [summary]) + '\n')

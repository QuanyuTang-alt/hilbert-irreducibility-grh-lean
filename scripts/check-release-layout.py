"""Check the source part of the proposed Palomar layout."""
from pathlib import Path
import json
import re
import subprocess

EXPECTED = {
    'challenge_module': 'Challenge',
    'solution_module': 'Solution',
    'theorem_names': [
        'Hilbert326.Revised.exceptional_specializations',
        'Hilbert326.Revised.prime_specialization',
    ],
    'permitted_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
}

def first_command(source):
    remaining = source.lstrip()
    while remaining.startswith(('--', '/-')):
        if remaining.startswith('--'):
            remaining = remaining.partition('\n')[2].lstrip()
            continue
        depth = 1
        for delimiter in re.finditer(r'/\-|-/', remaining[2:]):
            depth += 1 if delimiter[0] == '/-' else -1
            if depth == 0:
                remaining = remaining[2 + delimiter.end():].lstrip()
                break
        else:
            return ''
    return remaining.split('\n', 1)[0].partition('--')[0].strip()

missing = [name for name in ('Challenge.lean', 'Solution.lean', 'comparator.json',
                             'formalization.yaml', 'lean-toolchain', 'lake-manifest.json')
           if not Path(name).is_file()]
if missing:
    raise SystemExit(f'Missing release files: {", ".join(missing)}')
if sum(Path(name).is_file() for name in ('lakefile.toml', 'lakefile.lean')) != 1:
    raise SystemExit('Expected exactly one Lake configuration.')
license_names = {'license', 'licence', 'copying', 'unlicense', 'ofl'}
license_extensions = {'', '.md', '.markdown', '.txt'}
licenses = [path for path in Path('.').iterdir()
            if path.is_file() and not path.is_symlink()
            and path.stem.lower() in license_names
            and path.suffix.lower() in license_extensions]
if len(licenses) != 1:
    raise SystemExit('Expected one author-approved licence file at repository root.')
if not licenses[0].read_text(encoding='utf-8').strip():
    raise SystemExit('The root licence file must contain licence text.')
if json.loads(Path('comparator.json').read_text()) != EXPECTED:
    raise SystemExit('Comparator settings do not match the two 3.26 declarations.')

challenge = Path('Challenge.lean').read_bytes()
if len(challenge) > 100 * 1024 or len(challenge.splitlines()) > 1000:
    raise SystemExit('Challenge exceeds the Palomar limit of 100 KiB or 1,000 lines.')

tracked_paths = subprocess.check_output(['git', 'ls-files', '-z', '--', '*.lean', '*3.26_v3.tex'])
for name in tracked_paths.decode().split('\0'):
    if not name:
        continue
    path = Path(name)
    if path.name == '3.26_v3.tex':
        raise SystemExit(f'Original manuscript is tracked: {path}')
    if path.is_symlink():
        raise SystemExit(f'Lean source is a symlink: {path}')
    body = path.read_text(encoding='utf-8')
    if len(body.splitlines()) > 10000:
        raise SystemExit(f'Lean source exceeds 10,000 lines: {path}')
    if path.name != 'lakefile.lean' and first_command(body) != 'module':
        raise SystemExit(f'Lean source lacks a module header: {path}')
print('Release source layout checks passed.')

"""Typeset from a clean directory with Python 3.11+ and TeX Live."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SOURCES = ['main.tex', 'body.tex', 'entrances.tex', 'game.tex',
           'supplement.tex', 'references.bib']
ENV = dict(os.environ, SOURCE_DATE_EPOCH='1798675200', FORCE_SOURCE_DATE='1',
           TZ='UTC')
for name in ['TEXINPUTS', 'BIBINPUTS', 'BSTINPUTS', 'TEXMFOUTPUT']:
    ENV.pop(name, None)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args, cwd, log):
    result = subprocess.run(args, cwd=cwd, env=ENV, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, check=False)
    (cwd / log).write_bytes(result.stdout)
    if result.returncode:
        sys.exit(f"{args[0]} failed, see {cwd / log}")
    return result.stdout.decode('utf8', errors='replace')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='new or empty directory')
    parser.add_argument('--compare', action='store_true',
                        help='require byte equality with the included main.pdf')
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(exist_ok=True, parents=True)
    if any(out.iterdir()):
        sys.exit('Please specify a new or empty output directory.')
    for name in SOURCES:
        shutil.copyfile(ROOT / name, out / name)
    info = {'source_sha256': {f: sha(out / f) for f in SOURCES},
            'platform': platform.platform(), 'python': platform.python_version(),
            'source_date_epoch': ENV['SOURCE_DATE_EPOCH']}
    for prog in ('pdflatex', 'bibtex'):
        version = run([prog, '--version'], out, prog + '-version.txt')
        info[prog] = version.splitlines()[0]
    latex = ['pdflatex', '-no-shell-escape', '-halt-on-error',
             '-file-line-error', '-interaction=nonstopmode', '-recorder', 'main.tex']
    commands = [latex, ['bibtex', 'main'], latex, latex]
    for index, cmd in enumerate(commands, 1):
        run(cmd, out, f'pass{index}.txt')
    info['commands'] = commands
    logs = '\n'.join((out / f).read_text(encoding='utf8', errors='replace')
                     for f in ['main.log', 'main.blg', 'pass2.txt'])
    info['diagnostics'] = [line for line in logs.splitlines() if re.search(
        r'\bwarning(?:s)?(?:[: ]|--|$)|undefined|Overfull|Underfull|'
        r'Missing character|multiply defined|unresolved|^! |^Error', line, re.I)]
    info['output_sha256'] = {f: sha(out / f) for f in ['main.pdf', 'main.bbl']}
    if args.compare:
        info['identical'] = sha(ROOT / 'main.pdf') == sha(out / 'main.pdf')
    (out / 'build.json').write_text(json.dumps(info, indent=2) + '\n', encoding='utf8')
    print(json.dumps(info, indent=2))
    if info['diagnostics'] or info.get('identical') is False:
        sys.exit(1)


if __name__ == '__main__':
    main()

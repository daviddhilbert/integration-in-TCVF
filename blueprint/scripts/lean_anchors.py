#!/usr/bin/env python3
"""Index the declarations and imports of the four TCVF libraries and their providers."""
from pathlib import Path
from urllib.parse import quote
import json
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
REPOSITORY = 'https://github.com/daviddhilbert/integration-in-TCVF'
SECTIONS = range(2, 6)
PROVIDERS = {f'generalized_euler_section{n}': n for n in SECTIONS}
SHARED = 'hilbert-mathlib'  # generic modules, in the library HilbertMathlib at its root
SHARED_LIBRARY = 'HilbertMathlib'
ROOT_MODULES = [f'TCVFSection{n}' for n in SECTIONS]
KEYWORDS = 'theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom|alias'
DECL = re.compile(
    r'^(?:@\[[^\]]*\]\s*)*'
    r'(?:(?:public|private|protected|noncomputable|partial|unsafe|nonrec|meta)\s+)*'
    r'(' + KEYWORDS + r')\s+'
    r'(?!:)([\w.\u2070-\u209f\u0300-\u036f\u1d2c-\u1dbf\'!?]+|«[^»]+»)')
NAMESPACE = re.compile(r'^namespace\s+(\S+)')
SECTION = re.compile(r'^(?:(?:public|noncomputable|meta)\s+)*section(?:\s+(\S+))?\s*$')
END = re.compile(r'^end(?:\s+(\S+))?\s*$')
IMPORT = re.compile(r'^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(.+)$')
COMMENT_OR_STRING = re.compile(r'/\-|-\/|--|"(?:[^"\\]|\\.)*"')


def strip_comments(lines):
    """Yield pairs of 1-based line numbers and source, preserving string literals."""
    depth = 0
    for number, line in enumerate(lines, 1):
        parts = []
        i = 0
        while i < len(line):
            if depth:
                marker = re.search(r'/\-|-\/', line[i:])
                if marker is None:
                    break
                depth += 1 if marker[0] == '/-' else -1
                i += marker.end()
            else:
                marker = COMMENT_OR_STRING.search(line, i)
                if marker is None:
                    parts.append(line[i:])
                    break
                parts.append(line[i:marker.start()])
                i = marker.end()
                if marker[0] == '--':
                    break
                if marker[0] == '/-':
                    depth += 1
                else:
                    parts.append(marker[0])
        yield number, ''.join(parts)


def scan(path):
    """Return declared names with source lines, and imported module names."""
    stack, found, imports = [], {}, []
    for number, text in strip_comments(path.read_text(encoding='utf-8-sig').splitlines()):
        text = text.strip()
        if match := NAMESPACE.match(text):
            stack.append(match[1].split('.'))
        elif SECTION.match(text):
            stack.append([])
        elif END.match(text) and stack:
            stack.pop()
        elif match := IMPORT.match(text):
            imports.extend(match[1].split())
        elif match := DECL.match(text):
            name = match[2]
            parts = name.split('.')[1:] if name.startswith('_root_.') else [
                *[component for namespace in stack for component in namespace], name
            ]
            qualified = '.'.join(part.removeprefix('«').removesuffix('»') for part in parts)
            found.setdefault(qualified, number)
    return found, imports


def provider_pins():
    """Read the resolved provider pins and compare them with the Lake requirements.

    The third entry of a pin is the directory of its sources in the repository.
    """
    section = ROOT / 'section 2'
    data = json.loads((section / 'lake-manifest.json').read_text(encoding='utf-8'))
    pins = {
        package['name'].strip('«»'): (package['url'], package['rev'], package.get('subDir'))
        for package in data['packages'] if package['name'].strip('«»') in (*PROVIDERS, SHARED)
    }
    config = (section / 'lakefile.toml').read_text(encoding='utf-8')
    requirements = {}
    for block in re.findall(r'^\[\[require\]\][^\S\n]*\n(.*?)(?=^\[|\Z)', config, re.M | re.S):
        fields = dict(re.findall(r'^\s*(name|git|rev|subDir)\s*=\s*"([^"]+)"', block, re.M))
        if fields.get('name') in (*PROVIDERS, SHARED):
            requirements[fields['name']] = (fields.get('git'), fields.get('rev'), fields.get('subDir'))
    if set(pins) != {*PROVIDERS, SHARED} or pins != requirements:
        raise ValueError('provider pins differ between section 2/lakefile.toml and its Lake manifest')
    if len({pins[name][:2] for name in PROVIDERS}) != 1:
        raise ValueError('the generalized-Euler packages must share one repository and revision')
    pins[SHARED] = (*pins[SHARED][:2], SHARED_LIBRARY)
    return pins


def packages_dir():
    path = Path(os.environ.get('BLUEPRINT_PACKAGES', 'section 2/.lake/packages'))
    return ROOT / path


def source_root(provider):
    if provider is None:
        return ROOT
    base = packages_dir()
    separate = base / provider
    return separate if separate.is_dir() or provider == SHARED else base / 'generalized-Euler'


def linked_paths(revision, pins):
    """Files present at the source-link commits, including their section directories."""
    def tree(provider, commit, subdirs):
        return set(subprocess.check_output(
            ['git', '-C', str(source_root(provider)), 'ls-tree', '-r', '--name-only', '-z', commit, '--', *subdirs],
            text=True,
        ).rstrip('\0').split('\0'))

    paths = {None: tree(None, revision, [f'section {n}' for n in SECTIONS])}
    paths.update({name: tree(name, rev, [subdir]) for name, (_, rev, subdir) in pins.items()})
    return paths


def provider_errors(pins):
    """Verify that the provider sources you are about to link match the pinned commit."""
    for provider, (_, revision, subdir) in pins.items():
        root = source_root(provider)
        if not (root / subdir).is_dir():
            yield f'Missing sources for {provider} in {root}; see blueprint/README.md'
            continue
        git = ['git', '--no-optional-locks', '-C', str(root)]
        head = subprocess.run(git + ['rev-parse', '--verify', 'HEAD'], capture_output=True, text=True)
        if head.returncode or head.stdout.strip() != revision:
            yield f'{provider} in {root} is not checked out at {revision}'
            continue
        diff = subprocess.run(
            git + ['diff', '--no-ext-diff', '--quiet', revision, '--', f':(glob){subdir}/**/*.lean']
        )
        if diff.returncode:
            yield f'Lean sources for {provider} differ from {revision}'


def module_paths():
    """Yield (module, provider or None, file relative to its repository)."""
    for provider in (None, *PROVIDERS):
        root = source_root(provider)
        for n in SECTIONS if provider is None else (PROVIDERS[provider],):
            subdir = root / f'section {n}'
            library = f'TCVFSection{n}' if provider is None else f'Section{n}'
            paths = [subdir / f'{library}.lean', *sorted((subdir / library).rglob('*.lean'))]
            for path in paths:
                module = '.'.join(path.relative_to(subdir).with_suffix('').parts)
                yield module, provider, path.relative_to(root).as_posix()
    root = source_root(SHARED)
    for path in sorted((root / SHARED_LIBRARY).rglob('*.lean')):
        yield '.'.join(path.relative_to(root).with_suffix('').parts), SHARED, path.relative_to(root).as_posix()


def index():
    """Return the declaration locations and the transitive root-import closure."""
    found, imports, locations = {}, {}, {}
    for module, provider, file in module_paths():
        declarations, imports[module] = scan(source_root(provider) / file)
        locations[module] = (provider, file)
        for name, line in declarations.items():
            found.setdefault(name, []).append((provider, file, line))

    reachable, pending = set(), ROOT_MODULES.copy()
    while pending:
        module = pending.pop()
        if module in reachable or module not in imports:
            continue
        reachable.add(module)
        pending.extend(imports[module])
    return found, {locations[module] for module in reachable}


def resolve(locations, imported):
    """Prefer a defining module in the root-import closure."""
    return min(locations, key=lambda loc: (loc[:2] not in imported, loc[0] is not None, loc[1], loc[2]))


def line_matches(provider, file, line, name):
    text = (source_root(provider) / file).read_text(encoding='utf-8-sig').splitlines()[line - 1]
    short = re.escape(name.rsplit('.', 1)[-1])
    return re.search(r'\b(?:' + KEYWORDS + r')\s+(?:\S*\.)?«?'
                     + short + r'»?(?![\w.\'!?])', text) is not None


def url(provider, file, line, revision, pins):
    base, rev = (REPOSITORY, revision) if provider is None else pins[provider][:2]
    return f'{base.removesuffix(".git")}/blob/{rev}/{quote(file)}#L{line}'

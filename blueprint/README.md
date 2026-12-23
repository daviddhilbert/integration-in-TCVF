# Blueprint

This blueprint follows the final text of Yimu Yin’s *Integration in power-bounded T-convex valued
fields*. It includes every numbered item printed in Sections 2–5. The Introduction has no
numbered items. Each node links first to the Lean statement of the item in the paper's form, in the
namespace `IntegrationTCVF.Section<N>.Paper` (for a definition or notation, to its encoding), and
then to a few underlying declarations. Its Lean status is `formalized` when that statement says what
the paper says, exactly or by a faithful encoding, and `partial` otherwise; a scope note says how
the Lean statement reads the paper where the text leaves a choice. Question 4.15, which the paper
leaves open, is `not formalized`: Lean states it as a proposition, without proof.
[Paper source](../paper/integration-tcvf.tex) · [Published blueprint](https://daviddhilbert.github.io/integration-in-TCVF/) · [Dependency graph](https://daviddhilbert.github.io/integration-in-TCVF/dependency-graph.svg)

## Files

- `nodes.json` records the paper’s numbering, statements, proof outlines, dependencies, Lean
  status and source anchors.
- `sections.json` contains the section titles and introductions.
- `src/common.tex` is generated from the paper’s preamble. `src/content.tex` and
  `src/source-links.tsv` are generated from the registry and section introductions.
- `proof-source-manifest.json` records the commit used for this repository’s source links, the
  generalized-Euler and hilbert-mathlib pins, and fingerprints of the paper and section package inputs.

## Build and check

Run the commands from the repository root. The source check uses Python 3, Git and the
sources of generalized-Euler and hilbert-mathlib. By default it reads `section 2/.lake/packages`, which can contain the
four Lake checkouts `generalized_euler_section2` through `generalized_euler_section5` or a single
checkout named `generalized-Euler`, and a checkout named `hilbert-mathlib`. Set `BLUEPRINT_PACKAGES` to use a different packages directory.

For these checkouts, use the commits pinned in `section 2/lakefile.toml`.

```sh
git clone --no-checkout https://github.com/daviddhilbert/generalized-Euler.git \
  "section 2/.lake/packages/generalized-Euler"
git -C "section 2/.lake/packages/generalized-Euler" checkout --detach \
  12da2d79e1a008f1259a6836e2d118c720ea28b9
git clone --no-checkout https://github.com/daviddhilbert/hilbert-mathlib.git \
  "section 2/.lake/packages/hilbert-mathlib"
git -C "section 2/.lake/packages/hilbert-mathlib" checkout --detach \
  cc6cace1f1b0b1319259318269ae39a800ad93a8
python3 blueprint/scripts/check.py
```

The check compares the nodes with the numbered paper items and verifies their dependency graph,
the generated files and the input fingerprints. It checks that each linked declaration is at the
recorded file and line in a module reachable from one of `TCVFSection2` through `TCVFSection5`.
It also compares the local Lean sources with the linked commit and the provider sources with
their pinned commit. A Git checkout containing the linked commit is needed for these checks.

After editing the registry or section introductions, regenerate the macros, TeX and links and
refresh the anchors and fingerprints.

```sh
python3 blueprint/scripts/make_common.py .
python3 blueprint/scripts/check.py --write
python3 blueprint/scripts/check.py
```

Use `--write --revision <commit>` to move this repository’s links to a commit whose Lean sources
and package inputs match the checkout.

To render locally, install Graphviz and its development headers, a LaTeX distribution and the
Python dependencies. Then build and check the rendered site.

```sh
python3 -m pip install -r blueprint/requirements.txt
leanblueprint web
python3 blueprint/scripts/check.py --rendered
```

Open `blueprint/web/index.html` to browse the statements and dependency graph. Run
`leanblueprint pdf` to build the print version from `blueprint/src/print.tex`. The blueprint
workflow runs the source and rendered checks on pushes to `main` that touch its inputs and
publishes the web version through GitHub Pages. The repository's Pages source is **GitHub Actions**.
[Workflow](../.github/workflows/blueprint.yml)

## Reuse and attribution

The scaffold adapts the Fourier-ACVF blueprint, which credits diamond-integral, Fubini-theorems,
ACVF-QE and special-transformations. The clickable graph helper in `src/dependency_graph.py`
retains its MIT notice. The renderer is Patrick Massot’s `leanblueprint` 0.0.20.
[Fourier-ACVF blueprint](https://github.com/daviddhilbert/Fourier-ACVF/tree/main/blueprint)

The statements and proof outlines are drawn from Yimu Yin’s paper and are covered by the
repository’s Apache-2.0 license. [License](../LICENSE)

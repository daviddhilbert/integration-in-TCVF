# Integration in power-bounded T-convex valued fields

Lean 4 formalization of the paper *Integration in power-bounded T-convex valued fields*. The paper
builds Hrushovski–Kazhdan style motivic integration with volume forms over the generalized Euler
characteristic of the first paper, whose formalization is
[generalized-Euler](https://github.com/daviddhilbert/generalized-Euler).

## Paper

The paper in its final form is in [`paper/`](paper): the source
[`integration-tcvf.tex`](paper/integration-tcvf.tex) and the PDF
[`integration-tcvf.pdf`](paper/integration-tcvf.pdf). Its numbering is the one used by the section
READMEs and the Lean names.

## Layout

There is one Lake package for each section of the paper, in Lean 4.35.0 with Mathlib.

| Folder | Section of the paper |
| --- | --- |
| [`section 1`](section%201) | Introduction (nothing to formalize) |
| [`section 2`](section%202) | Definability in T-convex valued fields |
| [`section 3`](section%203) | Grothendieck semirings |
| [`section 4`](section%204) | Special covariant bijections |
| [`section 5`](section%205) | Integration |

Each package requires the previous one. The `section 2` package requires Mathlib and the four
packages of generalized-Euler (its sections 2–5), each by git at the commit of tag v1.0.4, the
revision that formalization uses. Build everything from the `section 5` folder:

```sh
lake exe cache get
lake build TCVFSection2 TCVFSection3 TCVFSection4 TCVFSection5
```

The axiom audit checks that every declaration of the given packages uses only `propext`,
`Classical.choice` and `Quot.sound`. Run it from the repository root after building:

```sh
python3 scripts/axiom_audit.py "section 2" "section 3" "section 4" "section 5"
```

## Status

Sections 2–5 are formalized, with no `sorry`; every declaration passes the axiom audit. Each
section README lists every numbered statement of its section with the Lean declarations and
modules that prove it, the conventions of the Lean statements, and the inputs: results of the
first paper (with the canonical models in which its formalization derives them), results of earlier
sections, and results from the literature that the paper cites. Where a Lean statement differs
from the paper's, the README says how.

## Blueprint

The blueprint follows the paper's numbering, shows the dependencies between items, and links
the Lean declarations to their source lines. [Published blueprint](https://daviddhilbert.github.io/integration-in-TCVF/) ·
[Build and verification instructions](blueprint/README.md)

## Licence

Everything in this repository is licensed under the [Apache License 2.0](LICENSE).

# Integration in power-bounded T-convex valued fields

Lean 4 formalization of the paper *Integration in power-bounded T-convex valued fields*. The paper
builds Hrushovski–Kazhdan style motivic integration with volume forms over the generalized Euler
characteristic of the first paper, whose formalization is
[generalized-Euler](https://github.com/daviddhilbert/generalized-Euler).

## Layout

There is one Lake package for each section of the paper, in Lean 4.35.0 with Mathlib.

| Folder | Section of the paper |
| --- | --- |
| [`section 1`](section%201) | Introduction (nothing to formalize) |
| [`section 2`](section%202) | Definability in T-convex valued fields |
| [`section 3`](section%203) | Grothendieck semirings |
| [`section 4`](section%204) | Special covariant bijections |
| [`section 5`](section%205) | Integration |

Each package requires the previous one. The `section 2` package requires the `section 5` package of
generalized-Euler at tag v1.0.4, which brings in that formalization and the Mathlib revision it
uses. Build everything from the `section 5` folder:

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

Section 2 is formalized except Lemma 2.38. Its new statements are proved in Lean in the canonical
models of the first paper, from the first paper's results and the literature inputs that the first
paper also uses; the statements it cites from the first paper are matched with that paper's Lean
declarations. The [section README](section%202/README.md) lists every statement with its modules
and the inputs. Sections 3–5 are not started.

## Licence

Everything in this repository is licensed under the [Apache License 2.0](LICENSE).

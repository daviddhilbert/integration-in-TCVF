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

Each package requires the previous one. The `section 2` package requires, each by git, Mathlib,
[hilbert-mathlib](https://github.com/daviddhilbert/hilbert-mathlib) and the four packages of
generalized-Euler (its sections 2–5) at commit `12da2d7`, which is tag v1.0.4 with seven generic
modules moved to hilbert-mathlib. hilbert-mathlib also owns `EulerIntegration`, `GradedTensor`,
`BlockSign` and the generic part of `WeightedCuts` of section 3; the files here import them, with
names and types unchanged. Build everything from the `section 5` folder:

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

Every numbered statement of Sections 2–5 has a Lean statement in the form the paper gives it. These
are collected in the modules `TCVFSection<N>/PaperStatements*.lean`, namespace
`IntegrationTCVF.Section<N>.Paper`, and each section README has a table from items to them. There is
no `sorry`, and every declaration passes the axiom audit. Question 4.15 is open; it is stated as a
proposition, without proof.

The paper statements assume only the paper's standing hypotheses and the literature it cites:

- `Section2Standing` (section 2): a sufficiently saturated model of the theory, formalized as a model
  saturated in its own cardinality (the usual monster-model convention), with the first paper's
  hypotheses;
- `Section2Literature` and `PaperLiterature` (sections 2 and 3): the results from the literature
  that the paper cites, each field with its source. One of them goes slightly beyond the wording of
  its source: the bounded Euler characteristic of Kageyama and Fujita. Its family and Fubini
  properties are short consequences of their Proposition 19, not stated there, and their Bounded
  Condition, which they check for divisible ordered abelian groups, holds for `|Γ|` as an ordered
  vector space over the field of exponents by the same argument;
- `PaperModel` (section 4), which holds `Section2Standing`, and `TCVFModel` (section 5), which adds
  `PaperLiterature`;
- `IsStandingBase` and `IsSmallBase`: from Section 3 on, the base is VF-generated, small, and has
  nontrivial value group.

No result of this paper is taken as a hypothesis. Where the paper's text leaves a choice, the
section READMEs and the blueprint say how the Lean statement reads it. Examples are the
regularization that the paper substitutes tacitly, the recoding of RV coordinates, and morphisms as
essential bijections.

## Blueprint

The blueprint follows the paper's numbering, shows the dependencies between items, and links
the Lean declarations to their source lines. [Published blueprint](https://daviddhilbert.github.io/integration-in-TCVF/) ·
[Build and verification instructions](blueprint/README.md)

## Licence

Everything in this repository is licensed under the [Apache License 2.0](LICENSE).

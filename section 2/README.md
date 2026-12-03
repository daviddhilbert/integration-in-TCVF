# Section 2 · Definability in T-convex valued fields

Lean 4 formalization of Section 2 of the paper. Run the following commands from this directory.

```sh
lake exe cache get
lake build
```

The package requires Mathlib and the formalization of the first paper (the `section 5` package of [generalized-Euler](https://github.com/daviddhilbert/generalized-Euler), tag v1.0.4). Import `TCVFSection2` for the public declarations, which are in the namespace `IntegrationTCVF.Section2`.

Subsections:

- 2.1 Preliminaries
- 2.2 Further auxiliaries
- 2.3 Of continuity and differentiability

## Conventions

The statements cited from the first paper are formalized there; the table names the modules of
generalized-Euler (`Section2.…` to `Section5.…`) and the numbers of the first paper. As in the
first paper, the value group is Mathlib's multiplicative value group `O.ValueGroup`, in which `∞`
is `0` and the order is reversed: a smaller radius is a smaller disc, the box `[γ, ∞]^n` of the
paper is `{x : x i ≤ γ}` and the box `[-γ, γ]^n` is `{x : γ ≤ x i ≤ γ⁻¹}`.

The lemmas of §2.3 are about sets definable with parameters ("we shall enlarge `S` so that all
the relevant parametrically definable sets become definable"). Lean states them with Mathlib's
`Set.Definable` in a first-order language on the field with all elements as parameters; for the
field sort this is the language `L_convex` of the first paper (Corollary 2.18 there). The
model-theoretic steps of the proofs are collected as follows.

- `Section2Inputs` collects what Section 2 uses from the first paper about the field sort of a
  canonical model; `CanonicalQEModel.section2Inputs` derives it, under the hypotheses of
  `CanonicalQEModel.curveInputs` described in the next item.
  Its parts are the curve inputs, the first paper's monotonicity theorem with definable pure
  branches, its o-minimal calculus input for functions definable in the language of `T`,
  o-minimality of the field, and a nonzero element of the maximal ideal. From these, `OMinimalFacts`
  derives square roots and hence the density of the value group.
- `CurveInputs` (Lemmas 2.33 and 2.35–2.38): the order and subtraction are definable; definable
  families indexed by a definable set of field elements have definable choice functions (the "by
  compactness" steps); bounded definable curves have limits at `+∞` and at `0⁺`. These are
  derived, not assumed, for the field sort of a canonical model of the first paper
  (`CanonicalQEModel.curveInputs`, module `CanonicalCurveInputs`): choice from the first paper's
  `definable_field_choice_of_elementary` and the elementarity of generated bases
  (`canonical_elementary_field_bases`, Corollary 2.17 there), with the parameters of a definition
  turned into extra input variables over a fixed base; limits from its monotonicity theorem
  (`holly_monotonicity_of_uniform_finiteness`, Corollary 3.4 there) and the o-minimality of `T`
  (`IsOMinimalFieldTheory`), which gives suprema of bounded definable sets (`CurveLimits`). The
  hypotheses of `CanonicalQEModel.curveInputs` are those with which the first paper proves its
  theorems in canonical models: its literature inputs for `T` and `T_convex` (quantifier
  elimination and o-minimality of `T`, its continuous presentation, the universal axiomatization
  of `T_convex`, van den Dries–Lewenberg, Tyne, the Wilkie inequality, van den Dries 1997,
  Proposition 7.6, power functions, exchange) and its o-minimal calculus input
  (`PureSmoothPartition`, Remark 3.29 there); in addition, as in the paper, the model is
  saturated and the base `S` is small, `VF`-generated and has a nontrivial value. Lemmas 2.33 and
  2.35 also use that the order of values is definable (`def_valuation_lt`, from the first paper's
  `valuationLEFormula`).
- Lemma 2.31, and through it the general cases of Lemmas 2.33 and 2.35, is derived in canonical
  models (`DoublyBoundedImageDerived`, `FiberwiseBounds`) from Lemma 2.10 of the first paper in
  its coordinate presentation of `RV` by values and residues (`RVValueSection`,
  `separated_rv_pullback`), under the hypotheses of `CanonicalQEModel.curveInputs` that the first
  paper uses for quantifier elimination and this presentation. Its literature inputs are the fields
  of `ValueGroupLiterature`: power functions with positive exponent are strictly increasing in
  models of `T` (van den Dries; the hypothesis `hmono` of the first paper's main theorem), which
  makes the value group an ordered vector space over the field of exponents; and every set
  definable with parameters in the ordered value language is semilinear (van den Dries 1997,
  Theorem B, with quantifier elimination for ordered vector spaces, van den Dries, *Tame topology*,
  Chapter 1, §7; the first conjunct of the first paper's `CanonicalEulerGeometryLiterature`, for
  the base of all parameters).
- Lemma 2.41: the o-minimal first steps of the proof on each interval `B_a` (strict
  monotonicity, the intermediate value property, the common value of the difference quotients)
  are derived from `Section2Inputs` (`DiscToDiscDerived`).
- Lemma 2.42: the finite set off which `f` is `C¹`, the discs around its points and the slopes are
  derived from `Section2Inputs` (`AdjustC1Derived`).
- Lemma 2.38: definable choice and the continuity of definable unary functions off a finite set are
  derived from `Section2Inputs` (`FiberContinuity`).
- In Lemma 2.43, the existence of one-sided limits in `R ∪ {±∞}` (o-minimal monotonicity, van den
  Dries, *Tame topology*); the lemma is about o-minimal fields, and this is the literature result
  its proof cites.

Two short private lemmas of the first paper are copied here with their proofs
(`uniform_finiteness_of_saturation` and `powers_continuous`). The module `Unfoldings` states the
bodies of four definitions of the first paper that its modules do not expose
(`IsOMinimalFieldTheory`, `HasOrderDerivativeAt`, `linearTest` and the coordinate presentation
`canonicalCoordinatePresentation`); it is the only module with `import all`.

## Coverage

The module `Cited` gives the main Lean form of each statement cited from the first paper as an
alias under its number here (`Cited.lemma_2_6`, …), so that the names below are checked by the
compiler and covered by the axiom audit.

| Manuscript | Lean modules | Checked content |
| --- | --- | --- |
| Notation 2.1, Terminology 2.7, Convention 2.4, Notation 2.13, Terminology 2.22 | — | Notation. Coordinates are functions on finite index types; Convention 2.4 is Definition 3.1 of the first paper (`Section3.TopTerms`). |
| Remark 2.2 | first paper `Section2.SignedValue`, `Section2.LeadingTerm` | First paper, Remark 2.8: the signed valuation `signedValuation`, the unsigned value `unsignedValue`, and the isomorphism of signed values modulo `±1` with unsigned values (`unsignedValueQuotientEquiv`, `signedToUnsigned_signedValue`). |
| Theorem 2.3 | first paper `Section2.PaperTCVFBridge`, `Section2.CanonicalRecovery`, `Section2.HollyNormalForm`, `Section2.CanonicalHollyNormalForm` | Quantifier elimination is the first paper's Theorem 2.16 (`tcvfAxioms_exists_qf_equivalent`, `exists_qf_equivalent_of_proper_tconvex_inputs`), with the van den Dries–Lewenberg inputs as hypotheses. Weak o-minimality is the Holly normal form of definable subsets of `VF` (`existsUnique_hollyDecomposition`, `CanonicalQEModel.canonical_unaryValuativeSet`), with van den Dries, Proposition 7.6, as the hypothesis `VanDenDries1997Proposition76`. |
| Remark 2.5 | first paper `Section2.Dimension`, `Section2.WeaklyOMinimalTheory`, `Section5.FixedBaseVFArity`, `Section5.CanonicalRVProjectionLaws` | First paper, Definition 2.25, Lemma 2.26 and Remark 2.27: `vfDimension`, `projectionDimension`, `leastVFArity_of_vfProjectionRank`, `rvInduced_hasWeaklyOMinimalTheory`; the Macpherson–Marker–Steinhorn dimension theory of the `RV`-sort is a hypothesis there. |
| Lemma 2.6 | first paper `Section5.CanonicalValueFiberDimension`, `Section2.ValueFiberTopology` | First paper, Lemma 2.28: `canonical_value_fiber_dimension`, `signedValue_fiber_dimension`. |
| Remark 2.8 | first paper `Section2.ElementaryGenerated`, `Section5.CanonicalPreparation`, `Section3.CanonicalDiscParameters` | First paper, Lemma 3.19 and Hypothesis 5.11: `S` is definably closed, and a `VF`-generated `S` with nontrivial `Γ(S)` is an elementary substructure (`elementary_iff_nontrivial_of_vfGenerated`, `canonical_elementary_field_bases`). |
| Remark 2.9 | — | Van den Dries, Theorems A and B. The first paper uses them as hypotheses: Theorem A through the residue structure of its canonical models, Theorem B as the semilinearity hypothesis of `signedAffinePartitions_of_semilinearity` in `Section4.SignedAffinePartitions`, stated with `SemilinearOver` of `Section4.SemilinearBoxDecomposition`. Here Theorem B is the field `semilinear` of `ValueGroupLiterature` (Lemma 2.31). |
| Lemma 2.10 | first paper `Section2.ValueResidueOrthogonality` | Van den Dries, Proposition 5.8; first paper, Lemma 2.23: `finite_ranges_of_crossSortRVGraph`, in a value and residue coordinate presentation of `RV`. |
| Remark 2.11 | first paper `Section2.ResidueCells`, `Section2.RVInvariants` | First paper, Remark 2.30: cells and the Euler characteristic of a set with a single value tuple through a translate `U/u` (`isResidueCell_rvNormalize_iff`, `finiteValueRVEulerCharacteristic_eq_rvNormalize`, which assume one value tuple), and `finiteValueRVEulerCharacteristic` for a finite value image. |
| Theorem 2.12 | first paper `Section2.RVInvariants` | Van den Dries, *Tame topology*, 8.2.11; first paper, Theorem 2.31: `rvDefinablyEquivalent_iff_projectionDimension_euler`. |
| Definitions 2.14, 2.15 | first paper `Section2.ValuativeDisc`, `Section2.DiscCodes`, `Section2.ValuativeInterval`; `OPartition` | First paper, Definitions 2.32 and 2.37: `openDisc`, `closedDisc`, `PolydiscDescription`, `rvHull`, `thinAnnulus`, `IsValuativeInterval`. Here `openPolydisc` is the open polydisc `𝔬(a, γ)` with all radii `γ`, with its centers, nesting and intersections. |
| Remark 2.16 | first paper `Section2.HollyNormalForm`, `Section2.DefinableHolly`, `Section2.CanonicalHollyNormalForm` | First paper, Remark 2.38: `existsUnique_hollyDecomposition`, `exists_definable_holly_decomposition`. |
| Lemma 2.17 | first paper `Section3.PiecewiseFunctions`, `Section3.CanonicalPureBranches` | First paper, Lemma 3.3: `piecewise_field_functions_of_qe`, `canonical_pure_branches_of_valued_definability`. |
| Corollary 2.18 | first paper `Section5.CanonicalHollyMonotonicity`, `Section3.HollyMonotonicity` | First paper, Corollary 3.4: `canonical_holly_monotonicity`. |
| Lemma 2.19 | first paper `Section5.CanonicalRVValuePoints` | First paper, Lemma 3.6: `canonical_elementary_extension_rv_points_over_signed_values`. |
| Lemma 2.20 | first paper `Section3.ClosedDiscPoints`, `Section3.DefinablePoints` | First paper, Lemma 3.20: `definable_closed_disc_has_base_point`, `closedDisc_meets_base`. |
| Lemma 2.21 | first paper `Section5.CanonicalClosedDiscPoints`, `Section3.CutDiscPoints` | First paper, Corollary 3.21: `canonical_elementary_extension_disc_cut_points`, `cut_disc_meets_base`. |
| Definition 2.23 | first paper `Section3.DiscMaps` | First paper, Definition 3.23: `ConcentricOn`, `DiscToDiscOn`. |
| Lemma 2.24 | first paper `Section3.MixedPartitions`, `Section5.CanonicalNamedDiscComparison` | First paper, Lemma 3.24: `definable_mixed_discToDisc_partition`, `canonical_elementary_extension_named_disc_results`. |
| Definition 2.25 | first paper `Section3.Contraction` | First paper, Definition 3.25: `rvBoundary`, `rvInterior`, `rvBoundary_eq_empty_iff`. |
| Lemma 2.26 | first paper `Section3.CanonicalBoundary` | First paper, Lemma 3.26: `canonical_rv_boundary_dimension_lt`. |
| Definition 2.27 | first paper `Section3.Contraction` | First paper, Definition 3.27: `Contractible`, `contractible_iff_unique_contraction`. |
| Lemma 2.28 | first paper `Section3.CanonicalContraction` | First paper, Lemma 3.28: `canonical_almost_contraction`, with the exceptional set in `RV_0^n`. |
| Lemma 2.29 | first paper `Section4.PiecewiseValueLift`, `Section4.SignedAffinePartitions` | First paper, Lemma 4.12: `lemma_4_12`, `lemma_4_12_tagged`. |
| Terminology 2.30 | `Bounded` | `IsBoundedBy`, `IsDoublyBoundedBy`, `IsValueBounded`, `IsDoublyValueBounded` for tuples of values, and for sets of field, `RV`- and mixed tuples through `absGamma` (`|A|_Γ`). Doubly bounded sets avoid `∞` and are those bounded on both sides; finite unions; for a proper order-convex valuation ring, bounded field sets are the order-bounded ones (`isBoundedVF_iff_abs_le`). |
| Lemma 2.31 | `DoublyBoundedImage`, `DoublyBoundedImageDerived` | `CanonicalQEModel.lemma_2_31_value` (codomain `Γ`) and `CanonicalQEModel.lemma_2_31_rv` (codomain `RV`), in a canonical model, for functions whose graphs are definable with parameters, with the literature inputs `ValueGroupLiterature`. The proof does not use the induction on `k`. Both follow from `CanonicalQEModel.value_bound_of_fibers`: if `D ⊆ RV^(k+1)` is definable, `U ⊆ RV^k` is doubly bounded and above every `t ∈ U` the values of the points of `D` form a doubly bounded set, then all these values together form a doubly bounded set. Its proof: Lemma 2.10 for `RV^(k+1)` writes `D` in value and residue coordinates as a finite union of products, so fixing the residue coordinates leaves finitely many sets of values (`separatedSets_exists_finite_slices`); above the values of `t` the slice through a point `s` of `D` has a bounded fiber containing the value of `s`; by Theorem B the slice is semilinear, so the value of `s` lies between two of finitely many affine functions of the values of `t` (`semilinear_bounds_of_bounded_fiber`), which are bounded on a box (`semilinear_exists_bound_of_bounded_fiber`). Values are written additively in the unsigned value group; `isAbsBounded_iff_isDoublyValueBounded` identifies the boundedness used there with Terminology 2.30. |
| Notation (`R^•`), Lemma 2.32 | first paper `Section2.DiscCodes`, `Section3.CanonicalDiscParameters` | First paper, Notation 2.33 and Lemma 3.8: `DiscCode`, `canonical_elementary_extension_disc_parameter_field_closure`, for codes of discs of finite radius. |
| Lemma 2.33 | `InvariantBounded`, `FiberwiseBounds`, `InvariantBoundedDerived` | `CanonicalQEModel.lemma_2_33`, in a canonical model, with `Section2Inputs` and the hypotheses of Lemma 2.31; the constancy on the open polydiscs of radius `γ` is `IsConstOnDiscs`, fiber by fiber over `RV`. The case without `RV`-coordinates is `IsConstOnDiscs.isDoublyValueBounded`. Its proof differs from the paper's, which reduces to `n = 1` and argues with Holly normal form, end-discs and their codes, Lemmas 2.6, 2.19, 2.20 and Theorem B: Lean uses the argument of Lemma 2.35 for every `n`. If `f(A)` is not bounded away from `∞`, definable choice gives a definable curve `g` into `A` with `f(g(x)) < |val(x)|` as `x → 0⁺`; its limit `a` exists since `A` is bounded, eventually `g(x)` lies in the open polydisc of radius `γ` around `a`, where `f` is constant, a contradiction (`IsConstOnDiscs.exists_le`); if `f(A)` is not bounded, the same with a curve on `(0, +∞)` and its limit at `+∞` (`IsConstOnDiscs.exists_ge`). As the radius `γ` is fixed, `a` need not lie in `A`. The general case applies this to every fiber `A_t` and then `CanonicalQEModel.isDoublyValueBounded_of_fibers`, the core of Lemma 2.31, as in Lemma 2.35. |
| Definition 2.34 | `OPartition` | `IsOPartitionVF`, `IsOPartition` (with further coordinates, restricted to fibers by `IsOPartition.fiber`) and `IsOPartition₁`. The discs of an `𝔬`-partition are equal or disjoint (`disc_eq_or_disjoint`). A property of open discs that passes to subdiscs and holds near every point holds on the discs of some `𝔬`-partition (`exists_isOPartitionVF_of_local`, `exists_isOPartition₁_of_local`); this is the first step of the proof of Lemma 2.41. Definability of `p` is a separate hypothesis where it is used. |
| Lemma 2.35 | `OPartitionBounded`, `CanonicalCurveInputs`, `FiberwiseBounds`, `OPartitionBoundedDerived` | `CanonicalQEModel.lemma_2_35`, in a canonical model, with `Section2Inputs` and the hypotheses of Lemma 2.31. The case without `RV`-coordinates, which carries the argument, is `IsOPartitionVF.isDoublyValueBounded`, from `CurveInputs` (derived in canonical models by `CanonicalQEModel.curveInputs`) and `def_valuation_lt`: the upper bound uses only boundedness of `A`; the lower bound uses `CurveInputs`, definability of the order of values and of the graph of `p`, and a nonzero element of the maximal ideal; one one-sided limit suffices. The general case applies it to every fiber `A_t`, whose graph of `p` is definable in the field sort with `t` as parameter (`CanonicalQEModel.def_fiber_graph`), and then `CanonicalQEModel.isDoublyValueBounded_of_fibers`: the core of Lemma 2.31 (`CanonicalQEModel.value_bound_of_fibers`) applied to the set of `(t, s)` with `|vrv(s)|` a value of `p` above `t`. |
| Lemma 2.36 | `DefinableTerms`, `ClosedBoundedImage`, `CurveLimits`, `CanonicalCurveInputs` | `isClosed_and_isOrderBounded_image` and, with boundedness as in Terminology 2.30, `isClosed_and_isBoundedVF_image`, from `CurveInputs`, which hold in canonical models (`CanonicalQEModel.curveInputs`): the definable choice of a curve along which `f` grows or approaches a missing limit point, its limit in `A`, and continuity of `f` there. |
| Corollary 2.37 | `ClosedBoundedImage` | `exists_homeomorph_image`: Lemma 2.36 applied to the closed bounded sets `A ∩ {a : aᵢ ≤ l}` and `A ∩ {a : u ≤ aᵢ}` gives continuity of the inverse coordinate by coordinate. |
| Lemma 2.38 | `FiberContinuity` | `lemma_2_38`, with `Section2Inputs`: if `f : A → VF`, `A ⊆ VF^(n+1)`, is definable and continuous on every fiber `A_a`, the set `B` of first coordinates of the points at which `f` is not continuous is finite, and `f` is continuous on `A` away from the fibers over `B`; every finite set is definable with parameters. The proof differs from the paper's, which uses the dimension of the set of discontinuity points, curves approaching it made continuous by van den Dries–Lewenberg, Lemma 1.5, and curves in the fibers. Lean uses definable choice and the continuity of definable unary functions off a finite set (`exists_finite_not_continuousAt`, from the first paper's monotonicity theorem and calculus input): if `B` were infinite it would contain an open interval, along which definable choice gives a bad point `(a, z(a))`, a jump `ε(a)` of `f` there, `η(a)` with `2η(a) < ε(a)`, `v(a) = f(a, z(a))` and a radius `ρ(a)` on which `f_a` stays within `η(a)` of `v(a)`; at a point `a₀` where these functions are continuous, the jump of `f` at `(a₀, z(a₀))` contradicts the bounds on the nearby fibers. The definable sets used are built in `def_jump` and `def_fiber_bound`; continuity is read in boxes (`continuousWithinAt_iff_box`). The proof does not use that the fibers `A_a` are open, which the paper assumes. |
| Definition 2.39 | `ValuativeDerivative` | `HasValDerivAt`, with the value of a tuple `tupleValue`. The linear map is unique when the valuation is nontrivial (`HasValDerivAt.unique`). In one variable the definition is the convergence of the difference quotients in the order topology (`hasValDerivAt₁_iff_tendsto`), since the open discs form a basis of the order topology (`nhds_hasBasis_openDisc`). |
| 2.40 | — | The number is not used. |
| Lemma 2.41 | `DiscToDisc`, `OMinimalFacts`, `DiscToDiscDerived` | `exists_isOPartition₁_discToDisc_of_derivative`: the lemma with the hypotheses of the paper (a continuous definable injection on an open set, every derivative on `B_a ∖ a` of one value) and `Section2Inputs`. Its proof: on each side of `a`, monotone pieces and the calculus input give the mean value theorem and intermediate values for a pure branch (`side_data`); continuity at `a` glues the two sides (`glue_at_point`), where the paper's bounds `b < f' < b'` are replaced by the sign of `f(y) - f(a)` and `f(a) - f(x)`, which is the same since `f` is monotone. The estimate: `image_openDisc_eq_of_quotients`: if the difference quotients of `f` on `B` have value `α`, and `f` is strictly monotone with the intermediate value property on `B`, then `f(𝔬(c, ρ)) = 𝔬(f(c), ρα)` for every open disc in `B`; hence dtdp on such discs (`discToDiscOn_of_quotients`), and `exists_isOPartition₁_discToDisc` gives the `𝔬`-partition of the lemma. A quotient between two positive elements of one value has that value (`valuation_eq_of_mem_Icc`, `valuation_sub_eq_of_quotients`), which turns the bounds `b < f' < b'` of the proof into the hypothesis on quotients. |
| Lemma 2.42 | `AdjustC1`, `AdjustC1Derived` | `adjust_C1_of_derivative`: with the hypotheses of Lemma 2.41 and `Section2Inputs`, finitely many pairwise disjoint open discs in `A` and a definable bijection `f*` from `A` onto `f(A)` with a continuous derivative on `A`, equal to `f` off the discs, with constant derivative on each disc and the value of `f'` wherever `f'` exists. The exceptional points are finite (`exists_finite_nonC1`): they are end points of the monotone pieces of `f`, of the calculus cells of their pure branches, and of the calculus cells of the derivatives of the branches, which are definable (`derivFun_definableFun`, from the first paper's `definable_order_derivative_family`); a monotone function with intermediate values is continuous (`continuousAt_of_monotonePiece_ivt`). The discs are those of Lemma 2.41, with radii below the distances between the points; the derivative at a centre has the value of the difference quotients (`valuation_deriv_eq_of_quotients`). The construction itself is `adjust_C1` and `adjust_C1_deriv`. The paper takes the slope `dᵢ` to be the limit of `f'` at `aᵢ⁺`; any slope of the value of `f'` near `aᵢ` gives the same conclusion, since the discs are open and closed, and Lean chooses the slope by its value. |
| Lemma 2.43 | `Darboux` | `continuousOn_of_darboux`: on an open subset of an ordered field, a function with the Darboux property on closed intervals whose one-sided limits exist in `R ∪ {±∞}` is continuous. |
| Normalized derivatives and Jacobians after Lemma 2.43 | first paper `Section2.TorsorMapDerivative` | First paper, Definition 2.36: `HasTorDerivAt`, `torDeriv`. The Jacobians of this section are not formalized. |
| Lemma 2.44 | first paper `Section3.CanonicalDifferentialPolynomial` | First paper, Corollary 3.32: `canonical_residue_differential_polynomial`. |

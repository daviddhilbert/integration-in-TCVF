module

public import Section2.PaperTCVFBridge
public import Section2.ElementaryGenerated
public import Section2.ValueResidueOrthogonality
public import Section2.ResidueCells
public import Section2.RVInvariants
public import Section2.HollyNormalForm
public import Section3.PiecewiseFunctions
public import Section3.CanonicalPureBranches
public import Section3.ClosedDiscPoints
public import Section3.MixedPartitions
public import Section3.CanonicalBoundary
public import Section3.CanonicalContraction
public import Section3.CanonicalDiscParameters
public import Section3.CanonicalDifferentialPolynomial
public import Section4.PiecewiseValueLift
public import Section5.CanonicalValueFiberDimension
public import Section5.CanonicalPreparation
public import Section5.CanonicalHollyMonotonicity
public import Section5.CanonicalRVValuePoints
public import Section5.CanonicalClosedDiscPoints

/-!
# The statements of Section 2 cited from the first paper

Each statement of Section 2 that is cited from the first paper is formalized in generalized-Euler.
The aliases below give its main Lean form under the number it has here, so that the
correspondence of the README is checked by the compiler and the axiom audit of this package
covers these declarations. The numbers of the first paper are in the comments; the README lists
further declarations for each statement and the hypotheses under which they are proved.
-/

public section

namespace IntegrationTCVF.Section2.Cited

/-- Theorem 2.3, quantifier elimination (first paper, Theorem 2.16). -/
alias theorem_2_3 := GeneralizedEuler.Section2.tcvfAxioms_exists_qf_equivalent

/-- Lemma 2.6 (first paper, Lemma 2.28). -/
alias lemma_2_6 := GeneralizedEuler.Section5.canonical_value_fiber_dimension

/-- Remark 2.8: a `VF`-generated base with nontrivial value group is elementary (first paper,
Corollary 2.17 and Hypothesis 5.11). -/
alias remark_2_8 := GeneralizedEuler.Section2.elementary_iff_nontrivial_of_vfGenerated

/-- Remark 2.8 in the canonical model (first paper, Hypothesis 5.11). -/
alias remark_2_8_canonical := GeneralizedEuler.Section5.canonical_elementary_field_bases

/-- Lemma 2.10 (van den Dries, Proposition 5.8; first paper, Lemma 2.23). -/
alias lemma_2_10 := GeneralizedEuler.Section2.finite_ranges_of_crossSortRVGraph

/-- Remark 2.11, the Euler characteristic of a set with one value tuple (first paper,
Remark 2.30). -/
alias remark_2_11 := GeneralizedEuler.Section2.finiteValueRVEulerCharacteristic_eq_rvNormalize

/-- Theorem 2.12 (van den Dries, *Tame topology*, 8.2.11; first paper, Theorem 2.31). -/
alias theorem_2_12 := GeneralizedEuler.Section2.rvDefinablyEquivalent_iff_projectionDimension_euler

/-- Remark 2.16, Holly normal form (first paper, Remark 2.38). -/
alias remark_2_16 := GeneralizedEuler.Section2.existsUnique_hollyDecomposition

/-- Lemma 2.17 (first paper, Lemma 3.3). -/
alias lemma_2_17 := GeneralizedEuler.Section3.piecewise_field_functions_of_qe

/-- Lemma 2.17 in the canonical model (first paper, Lemma 3.3). -/
alias lemma_2_17_canonical := GeneralizedEuler.Section3.canonical_pure_branches_of_valued_definability

/-- Corollary 2.18, monotonicity (first paper, Corollary 3.4). -/
alias corollary_2_18 := GeneralizedEuler.Section5.canonical_holly_monotonicity

/-- Lemma 2.19 (first paper, Lemma 3.6). -/
alias lemma_2_19 := GeneralizedEuler.Section5.canonical_elementary_extension_rv_points_over_signed_values

/-- Lemma 2.20 (first paper, Lemma 3.20). -/
alias lemma_2_20 := GeneralizedEuler.Section3.definable_closed_disc_has_base_point

/-- Lemma 2.21 (first paper, Corollary 3.21). -/
alias lemma_2_21 := GeneralizedEuler.Section5.canonical_elementary_extension_disc_cut_points

/-- Lemma 2.24 (first paper, Lemma 3.24). -/
alias lemma_2_24 := GeneralizedEuler.Section3.definable_mixed_discToDisc_partition

/-- Lemma 2.26 (first paper, Lemma 3.26). -/
alias lemma_2_26 := GeneralizedEuler.Section3.canonical_rv_boundary_dimension_lt

/-- Lemma 2.28 (first paper, Lemma 3.28). -/
alias lemma_2_28 := GeneralizedEuler.Section3.canonical_almost_contraction

/-- Lemma 2.29 (first paper, Lemma 4.12). -/
alias lemma_2_29 := GeneralizedEuler.Section4.lemma_4_12

/-- Lemma 2.32 (first paper, Lemma 3.8). -/
alias lemma_2_32 := GeneralizedEuler.Section3.canonical_elementary_extension_disc_parameter_field_closure

/-- Lemma 2.44 (first paper, Corollary 3.32). -/
alias lemma_2_44 := GeneralizedEuler.Section3.canonical_residue_differential_polynomial

end IntegrationTCVF.Section2.Cited

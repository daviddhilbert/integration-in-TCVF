module

public import Section5.FixedBaseRVFiberDimension
public import Section4.FixedBaseFiberPartition
public import Section4.ValueParameterFiberPartition
public import Section5.CanonicalValueParameterFiberPartition

/-!
# The statements of Section 3 cited from the first paper

Lemmas 3.2 and 3.16 are Lemmas 4.2 and 4.17 of the first paper, formalized in generalized-Euler.
The aliases give their main Lean forms under the numbers they have here. Compiling them checks
that the target declarations exist and gives each alias the type of its target; it does not check
the descriptions in the README or its other declaration references. The hypotheses under which
the targets are proved are those of the first paper.
-/

public section

namespace IntegrationTCVF.Section3.Cited

/-- Lemma 3.2 (first paper, Lemma 4.2): a definable bijection preserves the `RV`-fiber
dimension. The dimension laws of the `RV`-sort are the hypothesis `OrdinaryRVProjectionLaws`
(Macpherson–Marker–Steinhorn). -/
alias lemma_3_2 := GeneralizedEuler.Section5.fixed_base_mixed_RV_fiber_dimension

/-- Lemma 3.16 (first paper, Lemma 4.17), over the fixed base: if `A ⊆ RV^k × Γ^l` is definable
and `vrv(A_RV)` is finite then `A_RV` has a definable finite partition on whose pieces the
fibers `A_t` are constant. -/
alias lemma_3_16 := GeneralizedEuler.Section4.fixed_base_fiber_partition

/-- Lemma 3.16 (first paper, Lemma 4.17) for sets definable over a tuple `α` in `Γ`: the
partition is `α`-definable. -/
alias lemma_3_16_parameters := GeneralizedEuler.Section4.value_parameter_fiber_partition

/-- Lemma 3.16 (first paper, Lemma 4.17) with parameters in `Γ`, in a canonical model. -/
alias lemma_3_16_canonical := GeneralizedEuler.Section5.canonical_value_parameter_fiber_partition

end IntegrationTCVF.Section3.Cited

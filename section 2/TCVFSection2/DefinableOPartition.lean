module

public import TCVFSection2.OPartition
public import Section2.SortedModelTheory
public import Section2.SortedStructure
public import Section2.DefinableCharts

/-!
# Definition 2.34 with definability

`IsOPartition` (module `OPartition`) states the geometric conditions of Definition 2.34: nonzero
radii and constancy on the open polydiscs inside the fibers over `RV`. The paper also asks an
`𝔬`-partition to be a definable function. `IsDefinableOPartition` adds that the graph of `p`,
encoded by a field representative of each radius, is definable over a given base `B` in the
canonical two-sorted structure.
-/

public section

namespace IntegrationTCVF.Section2

open FirstOrder GeneralizedEuler.Section2

variable {L : Language} {E : Type*} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [L.Structure K] (O : ValuationSubring K) [L.Structure (Residue O)]

/-- **Definition 2.34.** `p` is an `𝔬`-partition of `A ⊆ VF^n × RV^m` (nonzero radii, constant
on the polydiscs of its radii inside the fibers over `RV`) whose graph
`{(a, b, t) : (a, t) ∈ A, val(b) = p(a, t)}` is definable over the base `B`. -/
@[expose]
def IsDefinableOPartition (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)
    (B : ∀ s, Set (CanonicalSort O s)) {n m : ℕ} (A : Set ((Fin n → K) × (Fin m → RV0 O)))
    (p : (Fin n → K) × (Fin m → RV0 O) → O.ValueGroup) : Prop :=
  IsOPartition O A p ∧
    SortedDefinableOver (canonicalStructure (L := L) O hO power) B
      {x : ∀ s, MixedVariables (n + 1) (Fin m) s → CanonicalSort O s |
        (Fin.init (x .vf), x .rv) ∈ A ∧ O.valuation (x .vf (Fin.last n)) = p (Fin.init (x .vf), x .rv)}

end IntegrationTCVF.Section2

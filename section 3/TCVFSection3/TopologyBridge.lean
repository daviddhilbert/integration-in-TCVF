module

public import TCVFSection3.SetObjects
import all Section2.ResidueTopology

/-!
# The order topology of the residue field

The first paper's `residueOrderTopology` and the scoped instance `residueTopology` of this
section are both the order topology of the residue field for its order `residueLinearOrder`; the
first is not exposed outside its module, so their equality is recorded here.
-/

public section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

theorem residueTopology_eq_residueOrderTopology :
    (residueTopology : TopologicalSpace (Residue O)) =
      GeneralizedEuler.Section2.residueOrderTopology O hO.out := by
  unfold GeneralizedEuler.Section2.residueOrderTopology residueTopology
  rfl

end IntegrationTCVF.Section3

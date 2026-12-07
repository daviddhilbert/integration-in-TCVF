module

public import TCVFSection5.PaperInputsRV
public import TCVFSection4.GammaFormLifts
public import TCVFSection4.PaperSetting

/-!
# Signed value-form lifts over small bases

Over a base of the paper, the inputs for lifting signed value-group forms to `RV`
(`GammaLiftInputs`) hold: Section 4's `PaperModel.gammaLiftInputs`, from a compatible value
section, the induced residue and value structures, semilinearity and saturation.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5.TCVFModel

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section4 FirstOrder FirstOrder.Language Set

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)} {T : L.Theory}
  [T.IsUniversal] {Tv : (convexLanguage L).Theory}

set_option linter.style.haveILetI false in
/-- Over a base of the paper, the inputs for lifting signed value-group forms to `RV`. -/
theorem gammaLiftInputs (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)},
      M.IsPaperBase S → GammaLiftInputs S := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS
  exact M.toPaperModel.gammaLiftInputs M.literature hS.1 hS.2

end IntegrationTCVF.Section5.TCVFModel

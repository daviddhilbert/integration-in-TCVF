module

public import TCVFSection4.PaperSetting
public import TCVFSection4.SimultaneousSpecial
import all TCVFSection4.PaperSetting
import all Section5.CanonicalPreparation
import all Section5.CanonicalSmallBase

/-!
# Positioning charts in the paper's setting

The first paper's positioning charts (`PositioningChartHypotheses`), used in Lemma 4.31, hold
over every small base in the paper's setting (`PaperModel.positioningCharts`): saturation over the
base and its finite extensions, recovery of unary types, quantifier elimination, the bounds on
critical sets, the Holly normal form and the one-variable calculus of `T`
(`canonical_positioning_charts`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set Cardinal

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)}
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace PaperModel

variable (M : PaperModel T Tv F powerGraph K)

/-- **Positioning charts** (the first paper's `PositioningChartHypotheses`) over a small base in
the paper's setting. -/
theorem positioningCharts (lit : PaperLiterature M.d) :
    letI := M.d.field
    letI := M.d.order
    letI := M.d.orderedRing
    letI := M.d.languageStructure
    letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure
      (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)},
      IsSmallBase M.toSection2Standing S → PositioningChartHypotheses S := by
  letI instField := M.d.field
  letI instOrder := M.d.order
  letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure
  letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  letI instValued := convexStructure M.d.ring L
  letI instModels := M.d.models
  letI instTopology := Preorder.topology K
  letI instOrderTopology : OrderTopology K := ⟨rfl⟩
  intro S hSmall
  have hS : #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ M.μ := hSmall
  let R := quotientRealizer M
  have calculus := (lit.geometry M.d M.tcvf).2.2.2
  have eps : ∃ x : K, 0 < x ∧ M.d.ring.valuation x < 1 := by
    obtain ⟨x, hx, hs⟩ :=
      (Valuation.isNontrivial_iff_exists_lt_one M.d.ring.valuation).mp M.nontrivial
    exact ⟨|x|, abs_pos.mpr hx, by rwa [valuation_abs]⟩
  have critical {Q : Type u} (U : Finset (L.Term (Option Q))) :=
    critical_family_of_ominimality F M.d.orderedTerms U (M.omin K _ M.d.orderedTerms)
      (canonical_continuity_cells M.d M.omin calculus)
      (canonical_uniform_finiteness M.d M.aleph0_le (fieldSaturation M) R S hS)
  exact canonical_positioning_charts M.d (adjunctionInputs M) M.omin M.qe M.only
    (fun φ => sortedQE M φ) M.aleph0_le (fieldSaturation M) (detectNewRV M M.d M.tcvf) R eps
    (fun U => critical U) (holly M) calculus S hS

end PaperModel

end IntegrationTCVF.Section4

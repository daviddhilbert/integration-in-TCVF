module

public import TCVFSection5.Lemma523
public import TCVFSection5.Lemma521Certified
public import TCVFSection5.Lemma522Certified
public import TCVFSection5.PaperInputsRV

/-! Field-fixed recoding by the terminal tags of a certified pseudo contraction. -/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

section

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {m : ℕ}

/-- A field-fixed morphism recodes a planar pair as one whose two certified pseudo contraction
orders have equal measured classes. The recoding represents the morphism on its essential domain. -/
theorem ContractionPair.lemma_5_23_paper (I : RVAlgebraInputs S)
    {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    (charts : PositioningChartHypotheses S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (pts : BaseVFPoints S) (chart : ChartsAtMixedBases S 0) (A : ContractionPair S 2 m 0) :
    ∃ (r : ℕ) (B : ContractionPair S 2 r 0) (f : A.sharp.Hom B.sharp)
      (g : PreparationPoint O (Fin 2) (Fin (m + 1)) → PreparationPoint O (Fin 2) (Fin (r + 1))),
      (∀ x : f.toEssential.domain, g (mixedTuple x.val) = mixedTuple (f.toEssential.equiv x).val) ∧
      (∀ i : Fin 2, RelativelyUnaryOn i (fromSorted f.toEssential.domain) g) ∧
      B.HasEqualMeasuredOrdersPaper := by
  let instTopology := Preorder.topology K
  obtain ⟨σ, C, hC⟩ := lemma_5_21_paper Icov head chart A
  have cells := terminalTagged_isTwoCellFamily C.val hC
  obtain ⟨f, hf⟩ := exists_terminalTagged_hom Icov charts head C.val cells
  refine ⟨C.val.arity, terminalTagged C.val, f, terminalTagMap C.val, hf, fun _ p _ j _ => ?_,
    lemma_5_22_tag_form_paper I Icov charts head pts _ cells (terminalTagged_form C.val)⟩
  exact congrFun (terminalTagMap_fst C.val p) j

end

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {T : L.Theory} [T.IsUniversal]
  {Tv : (convexLanguage L).Theory} {powerGraph : E → L.Formula (Fin 2)}

/-- Over an admissible base, field-fixed recoding yields two certified contraction orders
with the same measured degree-two class. -/
theorem TCVFModel.lemma_5_23_paper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {m : ℕ} (A : ContractionPair S 2 m 0),
      ∃ (r : ℕ) (B : ContractionPair S 2 r 0) (f : A.sharp.Hom B.sharp)
        (g : PreparationPoint M.d.ring (Fin 2) (Fin (m + 1)) →
          PreparationPoint M.d.ring (Fin 2) (Fin (r + 1))),
        (∀ x : f.toEssential.domain, g (mixedTuple x.val) = mixedTuple (f.toEssential.equiv x).val) ∧
        (∀ i : Fin 2, RelativelyUnaryOn i (fromSorted f.toEssential.domain) g) ∧
        B.HasEqualMeasuredOrdersPaper := by
  let instField := M.d.field
  let instOrder := M.d.order
  let instRing := M.d.orderedRing
  let instStructure := M.d.languageStructure
  let instResidueStructure := M.d.residueStructure
  let instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS m A
  obtain ⟨I, _⟩ := M.exists_rvAlgebraInputs hS
  let prep := M.preparationInputs hS
  obtain ⟨t, ht⟩ := prep.minusOne
  obtain ⟨f, hf⟩ := prep.fieldTerms
  let head : HeadPreparationHypotheses (L := L) M.d.ring M.d.convex M.d.rvPowers.pow S :=
    ⟨t, ht, f, hf, prep.sat, prep.immediate⟩
  exact ContractionPair.lemma_5_23_paper I M.toPaperModel.covarianceInputs
    (M.positioningCharts hS.2) head (M.toPaperModel.baseVFPoints hS.1) (M.chartsAtMixedBases hS 0) A

end IntegrationTCVF.Section5

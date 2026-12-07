module

public import TCVFSection5.PaperSetting
public import TCVFSection5.DefinableFunctions
public import TCVFSection5.RVMorphismAlgebra
import all Section2.ResidueTopology
import all Section3.FieldCalculusDefinability
import all Section3.TorsorRegularity
import all Section5.CanonicalPreparation
import all Section5.CanonicalFiberLemmas

/-!
# Dimension and morphism inputs over small bases

Adjoining finitely many field elements preserves admissibility. Over each admissible base,
the valued-field dimension and the regularity of `μVF` and `μRV` morphisms come from the
saturated canonical model.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5.TCVFModel

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder FirstOrder.Language Cardinal Set

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E]
  {K : Type u} {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)}
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}

set_option linter.style.haveILetI false

/-- Adjoining a finite field tuple to a small, `VF`-generated base with nontrivial value group
preserves those three properties. -/
theorem isPaperBase_baseAt (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex
      M.d.rvPowers.pow)}, M.IsPaperBase S → ∀ {n : ℕ} (a : Fin n → K),
      M.IsPaperBase (baseAt S a) := by
  letI instField := M.d.field
  letI instOrder := M.d.order
  letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure
  letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n a
  let p := fieldTupleAssignment (X := CanonicalSort M.d.ring) a
  refine ⟨⟨canonical_generated_field_base M.d M.qe M.residues S hS.1.vfGenerated n p,
    ?_⟩, ?_⟩
  · obtain ⟨t, ht, hv⟩ := hS.1.nontrivial
    exact ⟨⟨t.val, le_baseAt a .rv t.property⟩, ht, hv⟩
  · exact small_sorted_base_of_field_generators M.d M.qe M.residues M.aleph0_le M.functions_le
      (card_named_tuple_le S (MixedVariables n Empty) M.aleph0_le hS.2) (namedTuple S p)

/-- Recovery from unary types, the projection rank theorem, and saturation over named `RV`
fibers give the `VF`-dimension inputs over a small base. -/
theorem vfDimensionInputs (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex
      M.d.rvPowers.pow)}, M.IsPaperBase S → VFDimensionInputs S := by
  letI instField := M.d.field
  letI instOrder := M.d.order
  letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure
  letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  letI instModel := M.d.models
  letI instValued := convexStructure M.d.ring L
  letI instTopology := Preorder.topology K
  letI instOrderTopology : OrderTopology K := ⟨rfl⟩
  intro S hS
  have sat : ∀ Names : Type u, #Names ≤ M.μ →
      RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names :=
    fun Names hNames => M.saturated Names hNames
  obtain ⟨R, repVF, repRV, _⟩ := M.d.realizes_interpretedTheory M.tcvf M.presentation
  have sortedQE {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧
        ∀ v, ψ.realize M.d.structureOn v ↔ φ.realize M.d.structureOn v := by
    obtain ⟨ψ, hψ, eq⟩ := M.qeSorted φ
    refine ⟨ψ, hψ, fun v => ?_⟩
    exact (eq (⟨CanonicalSort M.d.ring, M.d.structureOn, v,
      fun s => by cases s <;> exact ⟨0⟩, M.model⟩ : M.Tc.PointedModel W)).symm
  have adjunction : M.d.hasAdjunctionInputs M.d :=
    M.d.adjunctionInputs_of_residue_sections M.d M.qe M.tcvf M.tcvf M.pullback M.wilkie M.exchange
  have detect := detects_new_RV_of_tyne F M.d.orderedTerms M.d.ring (M.tyne M.d M.tcvf)
  have closureExchange := termClosure_exchange M.qe F.zero (M.exchange K)
  have hSvf : #(S.carrier .vf : Type u) ≤ M.μ :=
    (Cardinal.mk_le_of_injective
      (f := fun y : S.carrier .vf => (⟨.vf, y⟩ : TaggedVar (fun s => (S.carrier s : Type u))))
      (fun _ _ h => by cases h; rfl)).trans hS.2
  have satMixed (n : ℕ) (I : Type) (hI : Finite I) :
      RealizesFinitelySatisfiableTypes M.d.structureOn
        (WithBase S.carrier (MixedVariables n I)) (BaseAssignments S.carrier (MixedVariables n I)) := by
    letI instFinite := hI
    exact realizes_fixed_base_types_of_field_saturation R M.aleph0_le sat S.carrier hS.2
      (MixedVariables n I)
  have recovery := canonical_unary_recovery M.d adjunction M.omin M.qe sortedQE M.aleph0_le
    M.functions_le M.nontrivial sat detect closureExchange S hSvf satMixed
  have dclSub := canonical_convex_dcl_subset_closure M.d adjunction M.omin M.qe sortedQE M.aleph0_le
    M.functions_le M.residues M.nontrivial sat detect closureExchange R
  have weak := canonical_weak_of_holly M.d (M.d.canonical_unaryValuativeSet M.tcvf M.presentation
    M.residueModel M.powers M.tyne M.vanDenDries)
  have hκ : ℵ₀ ≤ Cardinal.mk K := M.aleph0_le.trans M.small.le
  refine ⟨recovery, hasVFProjectionRankBySingletons_of_mms M.mms44 M.mms412 R repVF repRV F
    M.d.orderedTerms M.saturatedModel hκ M.nontrivial weak closureExchange dclSub, ?_⟩
  intro n m y
  letI instFinite := finite_tagged_variables (RVVariables (Fin m))
  exact realizes_generated_base_types_of_field_saturation R M.aleph0_le sat S hS.2
    (rvTermAssignment (Z := CanonicalSort M.d.ring) y) (MixedVariables n Empty)

/-- The `VF`-dimension inputs and generic smoothness give the regularity inputs for
`μVF` morphisms over every admissible base. -/
theorem muVFInputs_of_paperBase (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex
      M.d.rvPowers.pow)}, M.IsPaperBase S → MuVFInputs S := by
  letI instField := M.d.field
  letI instOrder := M.d.order
  letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure
  letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS
  exact MuVFInputs.of_smoothness (M.vfDimensionInputs hS) M.d.orderedTerms M.toPaperModel.smooth

/-- An admissible base has the `RV`-dimension and regularity inputs for `μRV` morphisms. The
value section and residue–value separation are taken together, and the terms are those of the
canonical ordered field. -/
theorem exists_rvAlgebraInputs (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex
      M.d.rvPowers.pow)}, M.IsPaperBase S → ∃ R : RVAlgebraInputs S, R.terms = F := by
  letI instField := M.d.field
  letI instOrder := M.d.order
  letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure
  letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  letI instModel := M.d.models
  letI instUniversal := M.universal
  letI instValued := convexStructure M.d.ring L
  letI instTopology := Preorder.topology K
  letI instOrderTopology : OrderTopology K := ⟨rfl⟩
  letI instRVOrder := rvLinearOrder M.d.ring M.d.convex
  letI instRVTopology := rvOrderTopology M.d.ring M.d.convex
  letI instResidueOrder := residueLinearOrder M.d.ring M.d.convex
  letI instResidueOrderedRing := residue_isOrderedRing M.d.ring M.d.convex
  letI instResidueTopology := residueOrderTopology M.d.ring M.d.convex
  letI instResidueOrderTopology : OrderTopology (Residue M.d.ring) := ⟨rfl⟩
  intro S hS
  have sat : ∀ Names : Type u, #Names ≤ M.μ →
      RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names :=
    fun Names hNames => M.saturated Names hNames
  obtain ⟨R, _, repRV, _⟩ := M.d.realizes_interpretedTheory M.tcvf M.presentation
  obtain ⟨induced, residueTame, ambientCells, smoothPartition⟩ := M.geometry M.d M.tcvf
  have holly := M.d.canonical_unaryValuativeSet M.tcvf M.presentation M.residueModel M.powers
    M.tyne M.vanDenDries
  have weak := canonical_weak_of_holly M.d holly
  have hκ : 0 < Cardinal.mk K :=
    Cardinal.aleph0_pos.trans_le (M.aleph0_le.trans M.small.le)
  have laws := ordinaryRVProjectionLaws_of_mms R repRV F M.d.orderedTerms M.saturatedModel hκ
    weak M.mms44 M.mms47
  obtain ⟨neg, ⟨integration⟩, _⟩ := canonical_fixed_base_integration_of_saturation M.d M.tcvf
    M.qe M.qev M.universalPart M.axioms M.omin M.presentation M.pair M.residueModel M.powers M.pullback
    M.wilkie M.exchange M.tyne M.only M.aleph0_le M.functions_le sat induced residueTame
    ambientCells holly smoothPartition S hS.2 hS.1.vfGenerated hS.1.nontrivial
  obtain ⟨section_, separate⟩ := canonical_separation M.d M.tcvf M.powers S neg integration
  have generic (n : ℕ) : HasGenericResidueContinuity (L := L) M.d.ring n := by
    have model : Residue M.d.ring ⊨ T := M.tcvf.1.residueModel
    have smooth : HasOMinimalGenericSmoothness L (Residue M.d.ring) :=
      (M.omCalculus (Residue M.d.ring) model (M.d.residueOrderedTerms M.tcvf)).1
    intro g hg
    let f (x : Fin n → Residue M.d.ring) (_ : Fin 1) := g x
    have df : (univ : Set (Residue M.d.ring)).DefinableMap L f := fun _ => hg
    obtain ⟨U, hU, ho, ht, ⟨J⟩⟩ := smooth 0 f df
    refine ⟨U, hU, ho, residueTame n Uᶜ hU.compl ht, ?_⟩
    have hc := J.continuous [] (by simp)
    rw [J.base] at hc
    exact (continuous_apply (0 : Fin 1)).comp_continuousOn hc
  have rdi := CanonicalQEModel.residueDifferentialInputs M.d M.tcvf M.qe M.qev M.omin M.presentation
    M.pair M.residueModel M.powers M.pullback M.wilkie M.exchange M.tyne M.only weak
    (M.pureCalculus K M.tcvf.1.fieldModel M.d.orderedTerms) induced residueTame
    (canonical_continuity_cells M.d M.omin smoothPartition) generic
    (canonical_uniform_finiteness M.d M.aleph0_le sat R S hS.2)
  exact ⟨{
    laws := laws
    sat := fun {n} D => realizes_descending_rv_family S (integration.rvSaturation n) D
    tsmooth := CanonicalQEModel.torsorGenericSmoothness M.d M.tcvf M.omCalculus induced
    section_ := section_
    separate := fun D hD => separate D hD
    rdi := rdi
    pure := CanonicalQEModel.residueUnaryCalculus M.d M.tcvf M.pureCalculus
    terms := F
    interpret := M.d.orderedTerms }, rfl⟩

end IntegrationTCVF.Section5.TCVFModel

module

public import TCVFSection5.IntegralsGammaDiamondChange
public import TCVFSection5.PaperInputsRV
import all TCVFSection5.IntegralsGammaDiamondChange
import TCVFSection4.FormGraph

/-! Pointwise uniqueness of proper signed Jacobian weights. -/

public section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

section Weights

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n : ℕ}

/-- One radius works for both carrier invariance and signed form constancy at fixed RV coordinates. -/
theorem MuGammaVFObject.IsProperInvariantObject.exists_form_radius
    {X : MuGammaVFObject (canonicalStructure (L := L) O hO.out P) S n}
    (h : MuGammaVFObject.IsProperInvariantObject X) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ x ∈ fromSorted X.carrier, ∀ b ∈ openPolydisc O x.1 γ,
      (b, x.2) ∈ fromSorted X.carrier ∧
        MuGammaVFObject.formExt X (b, x.2) = MuGammaVFObject.formExt X x := by
  obtain ⟨α, hα, hcarrier⟩ := h.1.radius
  obtain ⟨β, hβ, hform⟩ := h.2.1
  refine ⟨min α β, (lt_min (zero_lt_iff.mpr hα) (zero_lt_iff.mpr hβ)).ne', ?_⟩
  rintro ⟨a, t⟩ ha b hb
  have hmem : (b, t) ∈ fromSorted X.carrier :=
    (isInvariant_const_iff hα).mp (hcarrier t) a ha
      (openPolydisc_mono a (min_le_left _ _) hb)
  exact ⟨hmem, hform (a, t) ha b (openPolydisc_mono a (min_le_right _ _) hb) hmem⟩

variable {A B : Set (Fin n → K)}

/-- A proper signed weight is constant on source polydiscs of a single radius. -/
theorem DefFnGammaWeight.exists_form_radius (σ : DefFnGammaWeight S B)
    (h : MuGammaVFObject.IsProperInvariantObject σ.object) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ a ∈ B, ∀ b ∈ openPolydisc O a γ,
      b ∈ B ∧ σ.val b = σ.val a := by
  obtain ⟨γ, hγ, hradius⟩ := MuGammaVFObject.IsProperInvariantObject.exists_form_radius h
  refine ⟨γ, hγ, fun a ha b hb => ?_⟩
  obtain ⟨hbB, hconst⟩ := hradius (a, Fin.elim0) ha b hb
  have hval (v : Fin n → K) (hv : v ∈ B) :
      MuGammaVFObject.formExt σ.object (v, Fin.elim0) = σ.val v :=
    (extendFormByZero_eq (fun y => (σ.object.form y : WithZero (SignedValueGroup O)))
      (mixedPoint v Fin.elim0) (show mixedPoint v Fin.elim0 ∈ σ.object.carrier from hv)).trans
      (WithZero.coe_unzero _)
  exact ⟨hbB, (hval b hbB).symm.trans (hconst.trans (hval a ha))⟩

local instance gammaWeightPreorderTopology : TopologicalSpace K := Preorder.topology K

/-- Two proper Γ-weights for the same diamond change agree at every source point. A common
polydisc of constancy meets the complement of the two Jacobian exceptional sets. -/
theorem DefFnGammaWeight.eq_of_admissible_diamond
    {F : OrderedFieldTerms L} (cov : CovarianceInputs (L := L) O P F) (I : MuVFInputs S)
    {φ : DefFnGammaBijection S B A} {σ τ : DefFnGammaWeight S B}
    (hσ : IsDiamondChangeGamma φ σ) (hτ : IsDiamondChangeGamma φ τ) :
    ∀ b ∈ B, σ.val b = τ.val b := by
  obtain ⟨U, hU, dU, jσ⟩ := hσ.representsVFJacobian I
  obtain ⟨V, hV, dV, jτ⟩ := hτ.representsVFJacobian I
  have hsmall := DefFnRep.exceptional_union I.toVFDimensionInputs hU hV dU dV
  have hthin : interior (U ∪ V) = ∅ := by
    have h := IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT hsmall Fin.elim0
    have he : sortedFiber (mixedTuple '' {x : SortedAssignment (CanonicalSort O)
        (MixedVariables n (Fin 0)) | x .vf ∈ U ∪ V}) Fin.elim0 = U ∪ V := by
      ext v
      change (v, Fin.elim0) ∈ mixedTuple '' _ ↔ v ∈ U ∪ V
      constructor
      · rintro ⟨x, hx, he⟩
        have hxv : x .vf = v := congrArg Prod.fst he
        exact hxv ▸ hx
      · exact fun hv => ⟨mixedPoint v Fin.elim0, hv, rfl⟩
    simpa only [he] using h
  obtain ⟨f, _⟩ := hσ
  obtain ⟨g, _⟩ := hτ
  obtain ⟨α, hα, hσα⟩ := σ.exists_form_radius (gammaDiamondChain_source_proper f.chain)
  obtain ⟨β, hβ, hτβ⟩ := τ.exists_form_radius (gammaDiamondChain_source_proper g.chain)
  obtain ⟨c, hc₀, hc⟩ := cov.section2.nontrivial
  intro b hb
  let γ := min α β
  have hγ : γ ≠ 0 := (lt_min (zero_lt_iff.mpr hα) (zero_lt_iff.mpr hβ)).ne'
  have hγopen := isOpen_openPolydisc hc₀ hc b hγ
  have hnear : ∃ a ∈ openPolydisc O b γ, a ∉ U ∪ V := by
    by_contra! hsub
    have h := interior_maximal hsub hγopen (mem_openPolydisc_self hγ b)
    rw [hthin] at h
    exact h.elim
  obtain ⟨a, ha, haUV⟩ := hnear
  obtain ⟨haB, hσab⟩ := hσα b hb a (openPolydisc_mono b (min_le_left _ _) ha)
  have hτab := (hτβ b hb a (openPolydisc_mono b (min_le_right _ _) ha)).2
  obtain ⟨J, hJ, hσJ⟩ := jσ a haB (fun h => haUV (Or.inl h))
  obtain ⟨J', hJ', hτJ'⟩ := jτ a haB (fun h => haUV (Or.inr h))
  rw [← hσab, ← hτab, hσJ, hτJ', hasVFJacobianAt_unique hJ hJ']

end Weights

namespace TCVFModel

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)}
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}

set_option linter.style.haveILetI false in
/-- Over an admissible base of the saturated model, a Γ-diamond change has a unique signed weight
on its source. -/
theorem gammaWeight_eq_of_admissible_diamond (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)},
      M.IsPaperBase S → ∀ {n : ℕ} {A B : Set (Fin n → K)}
      {φ : DefFnGammaBijection S B A} {σ τ : DefFnGammaWeight S B},
      IsDiamondChangeGamma φ σ → IsDiamondChangeGamma φ τ → ∀ b ∈ B, σ.val b = τ.val b := by
  letI instField := M.d.field
  letI instOrder := M.d.order
  letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure
  letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n A B φ σ τ hσ hτ
  exact DefFnGammaWeight.eq_of_admissible_diamond M.toPaperModel.covarianceInputs
    (M.muVFInputs_of_paperBase hS) hσ hτ

end TCVFModel

end IntegrationTCVF.Section5

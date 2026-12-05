module

public import TCVFSection5.Integrals
public import TCVFSection5.IntegralsGamma
public import TCVFSection5.DefFnRight
public import TCVFSection5.DefinableFunctions

/-! Pointwise uniqueness of proper Jacobian weights. -/

public section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {F : OrderedFieldTerms L} {n : ℕ} {A B : Set (Fin n → K)}

local instance instWeightTopology : TopologicalSpace K := Preorder.topology K

/-- Two admissible proper Jacobian weights agree on the entire source. Each common polydisc of
constancy meets the complement of the smaller-dimensional Jacobian exceptional sets. -/
theorem DefFnWeight.eq_of_admissible_diamond
    (cov : CovarianceInputs (L := L) O P F) (I : MuVFInputs S)
    {φ : DefFnBijection S B A} {σ τ : DefFnWeight S B}
    (hσ : IsDiamondChange φ σ) (hτ : IsDiamondChange φ τ) :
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
      · rintro ⟨u, hu, he⟩
        have huv : u .vf = v := congrArg Prod.fst he
        exact huv ▸ hu
      · exact fun hv => ⟨mixedPoint v Fin.elim0, hv, rfl⟩
    simpa only [he] using h
  obtain ⟨α, hα, hσα⟩ := σ.exists_form_radius cov hσ.source_target_proper.1
  obtain ⟨β, hβ, hτβ⟩ := τ.exists_form_radius cov hτ.source_target_proper.1
  obtain ⟨c, hc₀, hc⟩ := cov.section2.nontrivial
  intro b hb
  let γ := min α β
  have hγ : γ ≠ 0 := (lt_min (zero_lt_iff.mpr hα) (zero_lt_iff.mpr hβ)).ne'
  have hγopen := IntegrationTCVF.Section4.isOpen_openPolydisc hc₀ hc b hγ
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

end IntegrationTCVF.Section5

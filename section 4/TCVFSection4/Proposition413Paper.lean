module

public import TCVFSection4.RelativePaperSpecial
public import TCVFSection4.Proposition413PaperCore
public import TCVFSection4.Proposition413PaperPreparation

import all TCVFSection4.ChainContinuity

/-!
# Proposition 4.13 · Continuous descending preparation

A single lifted chain prepares a finite cover of a proper invariant RV-pullback. Its centers
read only the live field coordinates and the retained RV coordinates. In field arity zero
the identity prepares the cover.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

/-- **Proposition 4.13.** A finite definable cover of an RV-pullback by proper invariant sets
admits a common proper special covariant bijection with continuous foci and continuous field
fibers. Its restrictions are proper special covariant bijections onto doubly bounded
RV-pullbacks. -/
theorem proposition_4_13_paper (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) (pts : BaseVFPoints S) {n r : ℕ}
    {ι : Type*} [Finite ι] {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (hHpb : rvHull O H = H)
    (A : ι → Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
    (hA : ∀ i, MixedPred (J := L) S (fun v t => (v, t) ∈ A i))
    (hAi : ∀ i, Section4.IsProperInvariant O (A i)) (hcov : ⋃ i, A i = H) :
    ∃ (r' : ℕ) (f : ((Fin (n + 1) → K) × (Fin r → RV0 O)) →
        ((Fin (n + 1) → K) × (Fin r' → RV0 O))),
      IsPaperProperSpecialCovariant S
        (fun {_} T B => Section4.Centripetal.FocusContinuousOn T B) H f ∧
      (∀ s s', ContinuousOn (Section4.fiberMap f s) (Section4.fiberDom H f s s')) ∧
      (∀ i, IsPaperProperSpecialCovariant S
        (fun {_} T B => Section4.Centripetal.FocusContinuousOn T B) (A i) f) ∧
      ∀ i, rvHull O (f '' A i) = f '' A i ∧
        IsDoublyBoundedVF O (Prod.fst '' (f '' A i)) ∧
        IsDoublyBoundedRV O (Prod.snd '' (f '' A i)) := by
  classical
  have hF := I.section2.terms
  have hHi : Section4.IsProperInvariant O H := hcov ▸ Section4.properInvariant_iUnion hAi
  have hAH : ∀ i, A i ⊆ H := fun i => hcov ▸ subset_iUnion A i
  have hH : MixedPred (J := L) S (fun v t => (v, t) ∈ H) :=
    hcov ▸ Section4.mixedPred_iUnion hA
  obtain ⟨b, hb, hb0, hbH, hbA⟩ :=
    Section4.exists_paper_preparation_point hF pts hH hHi A hA hAi
  let D := Section4.paperPreparationSingleton hH hHi hb hb0 hbH
  let D' i := Section4.paperPreparationSingleton (hA i) (hAi i) hb hb0 (hbA i)
  let prepar := Section4.partitionPreparation D
  let H' := prepar '' H
  let B i := Section4.partitionPreparation (D' i) '' A i
  have hprep i : EqOn prepar (Section4.partitionPreparation (D' i)) (A i) :=
    Section4.partitionPreparation_singleton_congr D (D' i) (hAH i) rfl
  have himg i : prepar '' A i = B i := (hprep i).image_eq
  have hBH i : B i ⊆ H' := himg i ▸ image_mono (hAH i)
  have hH' := Section4.mixedPred_image (Section4.mixedPred_partitionPreparation_graph hF D)
  have hB i := Section4.mixedPred_image (Section4.mixedPred_partitionPreparation_graph hF (D' i))
  obtain ⟨hH'i, hH'db⟩ := Section4.partitionPreparation_image_bounds D
  have hH'pb := Section4.partitionPreparation_singleton_rvHull D hHpb
  let tag (i : Fin (n + 1)) : Fin (r + (n + 1) + 1) := (Fin.natAdd r i).castSucc
  let J (t : Fin (r + (n + 1) + 1) → RV0 O) :=
    Finset.univ.filter (fun i => t (tag i) = rv O 1)
  have hJ (y : (Fin (n + 1) → K) × (Fin (r + (n + 1) + 1) → RV0 O)) :
      J y.2 = Section4.partitionPreparationMask D y := rfl
  have hBsat i y (hy : y ∈ B i) z (hpol : polydiscRVMap O z = polydiscRVMap O y)
      (hLive : ∀ j ∈ J y.2, z.1 j = y.1 j) : z ∈ B i := by
    have ht := congrArg Prod.snd hpol
    have hv := congrArg Prod.fst hpol
    exact Section4.partitionPreparation_singleton_saturated (D' i) hy ht
      hLive (fun j _ => congrFun hv j)
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨r', ℓ, g, J', _, _, _, _, _, hchain, hdesc, _, _, _, htarget, _⟩ :=
    Section4.exists_paper_frozen_chain I Pin pts hb tag hH' hH'i hH'db hH'pb
      (fun y hy i hi => Section4.partitionPreparation_singleton_forgotten_rv D hy
        (hJ y ▸ hi)) (n + 1) 0 (by simp) b hb hb0
      (Section4.partitionPreparation_singleton_invariant D)
      (fun _ => Section4.partitionPreparation_singleton_valuation_le D)
      (ι := Fin N) (p := fun _ => 0) (fun l _ => B (e.symm l))
      (fun l => (hB (e.symm l)).comap id Sum.inl)
      (fun l _ => ⟨hBH _, Section4.partitionPreparation_singleton_invariant (D' (e.symm l))⟩)
      (fun l _ y hy z hp hl => hBsat (e.symm l) y hy z hp
        (fun j hj => hl j hj (Nat.zero_le _)))
  have hgC : IsContSpecialCovariant S .proper H' g :=
    Section4.IsSpecialCovariantFor.toCont hchain (fun _ _ _ h => h.2)
  obtain ⟨hgi, hgdb⟩ := Section4.IsSpecialCovariant.isProperInvariant_image I
    (Section4.IsContSpecialCovariant.toSpecial hgC) hH'i hH'db
  have hDescH := hdesc H' ⟨Subset.rfl, Section4.partitionPreparation_singleton_invariant D⟩
    hH' ⟨hH'i, hH'db, hH'i.doublyBounded⟩
  refine ⟨r', g ∘ prepar, .prepared D
    (Section4.IsDescendingSpecialOfLength.mono_good hDescH (fun _ _ h => h.2)) (fun _ _ => rfl),
    ?_, ?_, ?_⟩
  · intro s s'
    obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
    exact (Section4.fiber_components_comp
      (Section4.partitionPreparation_singleton_continuousOn_fiber hc0 hc D s)
      (Section4.IsContSpecialCovariant.continuousOn_fiber I hgC hH'i hH'db)).1.mono
      (fun _ ha => ha.1)
  · intro i
    obtain ⟨hi, hidb⟩ := Section4.partitionPreparation_image_bounds (D' i)
    have hiDesc := hdesc (B i)
      ⟨hBH i, Section4.partitionPreparation_singleton_invariant (D' i)⟩
      (hB i) ⟨hi, hidb, hi.doublyBounded⟩
    exact .prepared (D' i)
      (Section4.IsDescendingSpecialOfLength.mono_good hiDesc (fun _ _ h => h.2))
      (fun _ hy => congrArg g ((hprep i hy).symm))
  · intro i
    have hsub : g '' B i ⊆ g '' H' := image_mono (hBH i)
    have hp : rvHull O (g '' B i) = g '' B i := by
      simpa only [Equiv.symm_apply_apply] using htarget (e i) Fin.elim0
    rw [image_comp, himg i]
    exact ⟨hp, Section4.isDoublyBoundedVF_mono hgdb (image_mono hsub),
      Section4.isDoublyBoundedRV_mono hgi.doublyBounded (image_mono hsub)⟩

/-- **Proposition 4.13, field arity zero.** The identity is special covariant on the ambient
set and every proper invariant member of the cover. Its field fibers are continuous and the
members are doubly bounded RV-pullbacks. -/
theorem proposition_4_13_paper_zero {S : SortedSubstructure M₀}
    {r : ℕ} {ι : Type*} {H : Set ((Fin 0 → K) × (Fin r → RV0 O))}
    (A : ι → Set ((Fin 0 → K) × (Fin r → RV0 O)))
    (hAi : ∀ i, Section4.IsProperInvariant O (A i)) :
    IsPaperSpecialCovariantZero (S := S) H id ∧
      (∀ s s', ContinuousOn (Section4.fiberMap id s) (Section4.fiberDom H id s s')) ∧
      (∀ i, IsPaperSpecialCovariantZero (S := S) (A i) id) ∧
      ∀ i, rvHull O (id '' A i) = id '' A i ∧
        IsDoublyBoundedVF O (Prod.fst '' (id '' A i)) ∧
        IsDoublyBoundedRV O (Prod.snd '' (id '' A i)) := by
  refine ⟨fun _ _ => rfl, fun _ _ => continuous_id.continuousOn, fun _ _ _ => rfl, fun i => ?_⟩
  simp only [image_id]
  refine ⟨le_antisymm ?_ (subset_rvHull O _), ?_, (hAi i).doublyBounded⟩
  · rintro x ⟨y, hy, h⟩
    have ht : (polydiscRVMap O y).2 = (polydiscRVMap O x).2 := congrArg Prod.snd h
    exact (Prod.ext (Subsingleton.elim y.1 x.1) ht) ▸ hy
  · exact (isDoublyBoundedVF_iff _).mpr ⟨1, one_ne_zero, fun _ _ j => Fin.elim0 j⟩

end IntegrationTCVF.Section4

module

public import TCVFSection4.PaperCovarianceUniform
public import TCVFSection4.PaperSpecialPrepared
public import TCVFSection4.ChainContinuity

import all TCVFSection4.DiamondPreparation
import all TCVFSection4.DiamondComposition
import all TCVFSection4.PaperCovarianceUniform
import all TCVFSection4.ChainContinuity

/-!
# Proper covariance for Lemma 4.31

A proper descending chain with continuous foci is proper covariant, including with the finite
preparation of Remark 4.9. The input RV labels are recovered from the output labels.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)

attribute [local instance] Preorder.topology

/-- **Lemma 4.31.** A definable injection between proper invariant sets is proper covariant
when it retains the input labels and has continuous field components and locally constant
output labels on each field fiber. -/
theorem lemma431Paper_properCovariant_of_retains {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {k r q : ℕ} {A : Set Pt[k, r]} {f : Pt[k, r] → Pt[k, q]}
    (hf : MixedPred (J := L) S (GraphOn A f))
    (hAi : IsProperInvariant O A) (hBi : IsProperInvariant O (f '' A))
    (hinj : InjOn f A) (π : (Fin q → RV0 O) → Fin r → RV0 O)
    (hkeep : ∀ x ∈ A, π (f x).2 = x.2)
    (hcont : ∀ s, ContinuousOn (fun a => (f (a, s)).1) (vfFiber A s) ∧
      ∀ a ∈ vfFiber A s, ∀ᶠ a' in 𝓝[vfFiber A s] a, (f (a', s)).2 = (f (a, s)).2) :
    IsProperCovariantOver S A f := by
  obtain ⟨g, he, hg⟩ := Section4.totalize_covariance_graph I.section2.terms hf
  have hcontg s :
      ContinuousOn (fun a => (g (a, s)).1) (vfFiber A s) ∧
      ∀ a ∈ vfFiber A s, ∀ᶠ a' in 𝓝[vfFiber A s] a, (g (a', s)).2 = (g (a, s)).2 := by
    refine ⟨(hcont s).1.congr (fun _ ha => congrArg Prod.fst (he ha)), fun a ha => ?_⟩
    filter_upwards [self_mem_nhdsWithin, (hcont s).2 a ha] with a' ha' hh
    rw [he ha, he ha', hh]
  have hscalar : IsProperCovariant (L := L) O P A f :=
    Section4.diamond_covariant_of_eqOn he (Section4.prepCovariant_of_retains I
      (Section4.mixedPred_graph_domain hf) (Section4.MixedPred.toTop hg) hAi
      (he.image_eq.symm ▸ hBi) (hinj.congr he.symm) π (fun x hx => by rw [he hx, hkeep x hx])
      hcontg)
  exact (Section4.isProperCovariantOver_iff_isProperCovariant I pts hf
    (fun s _ => (hcont s).1.mono fun _ ha => ha.1)).mpr hscalar

private theorem descending_continuous {S : SortedSubstructure M₀}
    {n ℓ r r' : ℕ} {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    {J : Pt[n + 1, r] → Finset (Fin (n + 1))} {J' : Pt[n + 1, r'] → Finset (Fin (n + 1))}
    (h : IsDescendingSpecialOfLength S .proper
      (fun {_} T B => Section4.Centripetal.FocusContinuousOn T B) ℓ A J f J') :
    IsContSpecialCovariant S .proper A f := by
  induction h with
  | id A hA _ => exact Section4.IsContSpecialCovariant.id A hA
  | regularize A hA _ => exact Section4.IsContSpecialCovariant.regularize A hA
  | centripetal A T hT hd hA hcont _ _ =>
    exact Section4.IsContSpecialCovariant.centripetal A T hT hd hcont hA
  | comp _ _ ihf ihg => exact Section4.IsContSpecialCovariant.comp ihf ihg
  | congr _ he _ ih => exact Section4.IsContSpecialCovariant.congr ih he

private theorem special_retains {S : SortedSubstructure M₀} {n r r' : ℕ}
    {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    (h : IsSpecialCovariant S .proper A f) :
    ∃ π : (Fin r' → RV0 O) → Fin r → RV0 O, ∀ x ∈ A, π (f x).2 = x.2 := by
  induction h using Section4.IsSpecialCovariant.inductionOn with
  | id _ _ => exact ⟨id, fun _ _ => rfl⟩
  | regularize _ _ =>
    exact ⟨fun t => t ∘ Fin.natAdd (n + 1), fun _ _ => by
      funext i
      simp [Section4.regularize]⟩
  | centripetal _ _ _ _ _ =>
    exact ⟨fun t => t ∘ Fin.castSucc, fun _ _ => by
      funext i
      simp [Section4.Centripetal.lift]⟩
  | comp _ _ ihf ihg =>
    obtain ⟨πf, hπf⟩ := ihf
    obtain ⟨πg, hπg⟩ := ihg
    exact ⟨πf ∘ πg, fun x hx => by simp only [Function.comp_apply,
      hπg _ (mem_image_of_mem _ hx), hπf x hx]⟩
  | congr _ he ih =>
    obtain ⟨π, hπ⟩ := ih
    exact ⟨π, fun x hx => he hx ▸ hπ x hx⟩

private theorem partition_continuous {S : SortedSubstructure M₀}
    {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    {k r N : ℕ} {A : Set Pt[k, r]} (D : ProperPreparationPartition (S := S) A N)
    (s : Fin r → RV0 O) :
    ContinuousOn (fun a => (partitionPreparation D (a, s)).1) (vfFiber A s) ∧
      ∀ a ∈ vfFiber A s, ∀ᶠ a' in 𝓝[vfFiber A s] a,
        (partitionPreparation D (a', s)).2 = (partitionPreparation D (a, s)).2 := by
  have : OrderTopology K := ⟨rfl⟩
  suffices ∀ a ∈ vfFiber A s, ContinuousWithinAt
      (fun a => (partitionPreparation D (a, s)).1) (vfFiber A s) a ∧
      ∀ᶠ a' in 𝓝[vfFiber A s] a,
        (partitionPreparation D (a', s)).2 = (partitionPreparation D (a, s)).2 from
    ⟨fun a ha => (this a ha).1, fun a ha => (this a ha).2⟩
  intro a ha
  obtain ⟨i, hi⟩ := mem_iUnion.mp (D.cover.symm ▸
    (show (a, s) ∈ A from ha))
  have hop : IsOpen (vfFiber (D.piece i) s) :=
    (D.invariant i s).isOpen hO.out hc0 hc ((map_ne_zero _).mpr (D.point_ne_zero i))
  obtain ⟨hcont, hlocal⟩ := Section4.continuousOn_boundedPreparation_fiber hc0 hc
    (D.point_ne_zero i) (D.piece i) s
  have hci := (hcont a hi).continuousAt (hop.mem_nhds hi)
  have hli := hlocal a hi
  rw [hop.nhdsWithin_eq hi] at hli
  have hmem : ∀ᶠ a' in 𝓝[vfFiber A s] a, (a', s) ∈ D.piece i :=
    nhdsWithin_le_nhds (hop.mem_nhds hi)
  refine ⟨hci.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ ha, ?_⟩
  · filter_upwards [hmem] with a' hi'
    rw [Section4.partitionPreparation_piece_eq D hi']
  · filter_upwards [hmem, hli.filter_mono (nhdsWithin_le_nhds (s := vfFiber A s))]
      with a' hi' hh
    rw [Section4.partitionPreparation_piece_eq D hi',
      Section4.partitionPreparation_piece_eq D hi, hh]

/-- **Lemma 4.31.** A proper special covariant bijection with continuous foci is proper
covariant over the base, including when its domain is prepared on a finite partition. -/
theorem lemma431Paper_properCovariant {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {n r r' : ℕ} {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A))
    (h : IsPaperProperSpecialCovariant S
      (fun {_} T B => Section4.Centripetal.FocusContinuousOn T B) A f) :
    IsProperCovariantOver S A f := by
  have hgraph := Section4.IsPaperProperSpecialCovariant.mixedPred_graph I.section2.terms h hA
  have hinj := Section4.IsPaperProperSpecialCovariant.injOn h
  cases h with
  | special hf =>
    have hc := descending_continuous hf
    have hs := Section4.IsContSpecialCovariant.toSpecial hc
    obtain ⟨hai, hadb, _⟩ := Section4.IsSpecialCovariantOfLength.domain
      (Section4.IsDescendingSpecialOfLength.toOfLength hf)
    obtain ⟨hbi, _⟩ := Section4.IsSpecialCovariant.isProperInvariant_image I hs hai hadb
    obtain ⟨π, hπ⟩ := special_retains hs
    exact lemma431Paper_properCovariant_of_retains I pts hgraph hai hbi hinj π hπ
      (Section4.IsContSpecialCovariant.continuousOn_fiber I hc hai hadb)
  | @prepared _ _ D g _ hg he =>
    have hc := descending_continuous hg
    have hs := Section4.IsContSpecialCovariant.toSpecial hc
    have hai : IsProperInvariant O A := D.cover ▸ Section4.properInvariant_iUnion D.proper
    obtain ⟨hpi, hpdb⟩ := Section4.partitionPreparation_image_bounds D
    obtain ⟨hbi, _⟩ := Section4.IsSpecialCovariant.isProperInvariant_image I hs hpi hpdb
    obtain ⟨π, hπ⟩ := special_retains hs
    have hkeep x (hx : x ∈ A) :
        (π (f x).2 ∘ Fin.castSucc ∘ Fin.castAdd (n + 1)) = x.2 := by
      rw [← he hx]
      change (π (g (partitionPreparation D x)).2 ∘ Fin.castSucc ∘ Fin.castAdd (n + 1)) = x.2
      rw [hπ _ (mem_image_of_mem _ hx)]
      obtain ⟨i, hi⟩ := mem_iUnion.mp (D.cover.symm ▸ hx)
      rw [Section4.partitionPreparation_piece_eq D hi]
      funext j
      simp [Section4.boundedPreparation]
    refine lemma431Paper_properCovariant_of_retains I pts hgraph hai
      (he.image_eq ▸ (image_comp _ _ _).symm ▸ hbi) hinj
      (fun t => π t ∘ Fin.castSucc ∘ Fin.castAdd (n + 1)) hkeep fun s => ?_
    obtain ⟨c, hc0, hc1⟩ := I.section2.nontrivial
    obtain ⟨hcont, hlocal⟩ := Section4.fiber_components_comp
      (partition_continuous hc0 hc1 D s)
      (Section4.IsContSpecialCovariant.continuousOn_fiber I hc hpi hpdb)
    refine ⟨hcont.congr (fun a ha => (congrArg Prod.fst (he ha)).symm), fun a ha => ?_⟩
    filter_upwards [self_mem_nhdsWithin, hlocal a ha] with a' ha' hh
    rw [← he ha, ← he ha', hh]

end IntegrationTCVF.Section4

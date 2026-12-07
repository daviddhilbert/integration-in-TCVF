module

public import TCVFSection4.LiftFactorizationPaperLabels
import all TCVFSection4.DiamondIsoLift

/-! Lemma 4.24 by reducing measured RV morphisms to identity labels. -/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

local notation "VolGraph(" U ", " ω ")" =>
  Set.ofPred (fun (t : _ ⊕ Fin 1 → _) => t ∘ Sum.inl ∈ U ∧ t (Sum.inr 0) = ω (t ∘ Sum.inl))

private theorem pointwiseLiftPartition_restrict_target_congr
    {S : SortedSubstructure M₀} {k : ℕ} {U : MuRVObject M₀ S k} (V : MuRVObject M₀ S k)
    {D E : Set (Fin V.arity → RV0 O)} (hDE : D = E)
    {hD : isRVSet M₀ S D} {hsD : D ⊆ V.carrier}
    {hE : isRVSet M₀ S E} {hsE : E ⊆ V.carrier}
    {Φ : (Fin U.arity → RV0 O) → Fin V.arity → RV0 O}
    (p : PointwiseLiftPartition U (V.restrict D hD hsD) Φ) :
    PointwiseLiftPartition U (V.restrict E hE hsE) Φ := by
  subst E
  exact p

/-- Lemma 4.24 for measured RV morphisms, reducing to identity labels on a finite partition
where both label maps are injective. -/
theorem pointwise_lift_paths_of_identity
    {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {J : Type} [Finite J] (D : Set (J → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (J → O.ValueGroupˣ) × (J → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    {k : ℕ}
    (hid : ∀ (U V : Set (Fin k → RV0 O)) (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
      (hUnz : ∀ x ∈ U, ∀ i, x i ≠ 0) (hVnz : ∀ x ∈ V, ∀ i, x i ≠ 0)
      (ω σ : (Fin k → RV0 O) → RV0 O) (hωnz : ∀ x ∈ U, ω x ≠ 0) (hσnz : ∀ x ∈ V, σ x ≠ 0)
      (hω : isRVSet M₀ S VolGraph(U, ω))
      (hσ : isRVSet M₀ S VolGraph(V, σ))
      (Φ : (Section4.MuRVObject.ofSet U hU hUnz ω hωnz hω).Hom
        (Section4.MuRVObject.ofSet V hV hVnz σ hσnz hσ)),
      PointwiseLiftPartition (Section4.MuRVObject.ofSet U hU hUnz ω hωnz hω)
        (Section4.MuRVObject.ofSet V hV hVnz σ hσnz hσ) (Section4.rvHomMap Φ))
    (U V : MuRVObject M₀ S k) (Φ : U.Hom V) :
    PointwiseLiftPartition U V (Section4.rvHomMap Φ) := by
  let G := Section4.gammaHomOfRV Φ
  obtain ⟨n, m, A, hA, hAd, hAc, _, _, hiA, hiB⟩ := Section4.exists_paired_label_partition sat G
  have hAU (i) : A i ⊆ U.carrier := hAc ▸ subset_iUnion A i
  have he (i) : Section4.rvHomMap Φ '' A i = homImage G (A i) :=
    Section4.rvHomMap_image_eq Φ (hAU i)
  have hR (i) : isRVSet M₀ S (Section4.rvHomMap Φ '' A i) :=
    (he i).symm ▸ isRVSet_homImage G (hA i)
  have hRV (i) : Section4.rvHomMap Φ '' A i ⊆ V.carrier := (he i).symm ▸ homImage_subset G (A i)
  refine PointwiseLiftPartition.glue A hA hAU hR hRV hAd hAc fun i => ?_
  let UA := U.restrict (A i) (hA i) (hAU i)
  let VB := V.restrict (homImage G (A i)) (isRVSet_homImage G (hA i)) (homImage_subset G (A i))
  have hUA : Function.Injective UA.label :=
    Section4.restrict_label_injective U.toRVObject (hA := hA i) (hsub := hAU i) (hiA i)
  have hVB : Function.Injective VB.label :=
    Section4.restrict_label_injective V.toRVObject (hA := isRVSet_homImage G (hA i))
      (hsub := homImage_subset G (A i)) (hiB i)
  obtain ⟨Φ', hΦ'⟩ := IntegrationTCVF.Section4.MuRVObject.exists_hom_restrict_of_injective
    laws sat tsmooth T separate Φ (A i) (hA i) (hAU i) hUA
  obtain ⟨Ψ, hΨ⟩ := IntegrationTCVF.Section4.exists_rvImageObject_hom laws sat UA VB hUA hVB Φ'
  have p : PointwiseLiftPartition (Section4.rvImageObject UA hUA) (Section4.rvImageObject VB hVB)
      (Section4.rvHomMap Ψ) :=
    hid _ _ _ _ _ _ _ _ _ _ _ _ Ψ
  have q := Section4.pointwise_partition_injective hUA hVB Φ' Ψ hΨ p
  apply pointwiseLiftPartition_restrict_target_congr V (he i).symm
  exact Section4.PointwiseLiftPartition.congr q fun u hu => (Section4.rvHomMap_of_mem Φ' hu).trans
    ((hΦ' u hu).trans (Section4.rvHomMap_of_mem Φ (hAU i hu)).symm)

end IntegrationTCVF.Section4

module

public import TCVFSection4.Lemma431PaperCaps
public import TCVFSection4.Lemma431PaperCovariance
public import TCVFSection4.Lemma431PaperPseudo
public import TCVFSection4.DiamondComposition
public import TCVFSection4.DiamondMorphisms
import all TCVFSection4.Lemma431PaperCaps
import all TCVFSection4.Lemma431PaperMatched
import all TCVFSection4.Lemma431PaperJoint
import all TCVFSection4.SimultaneousSpecial
import all TCVFSection4.GammaDiamond
import all TCVFSection4.DiamondCategories

/-!
# Lemma 4.31 · Simultaneous special covariant bijections

The unmeasured clause uses descending pseudo certificates. On doubly bounded unary
RV-pullbacks, the proper chains use matched caps around the points sent to zero by the
simultaneous pseudo chains. The given bijection matches the terminal RV labels.
For general proper invariant carriers, a finite partition prepares the matched discs
and their complements, with matching labels after proper replay on the complements.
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
local notation:max "Pt" r:arg => (Fin 1 → K) × (Fin r → RV0 O)

attribute [local instance] Preorder.topology

open Classical in
private theorem matchedLabelEquiv {_S : SortedSubstructure M₀} {r q ra rb : ℕ}
    {A : Set (Pt r)} {B : Set (Pt q)}
    {f : Pt r → Pt q} {TA : Pt r → Pt ra} {TB : Pt q → Pt rb} (himg : f '' A = B)
    (hlabels : ∀ x ∈ A, ∀ y ∈ A, polydiscRVMap O (TA x) = polydiscRVMap O (TA y) ↔
      polydiscRVMap O (TB (f x)) = polydiscRVMap O (TB (f y))) :
    ∃ φ : polydiscRVMap O '' (TA '' A) ≃ polydiscRVMap O '' (TB '' B),
      ∀ x (hx : x ∈ A),
        (φ ⟨polydiscRVMap O (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val =
          polydiscRVMap O (TB (f x)) := by
  let a (x : A) : polydiscRVMap O '' (TA '' A) :=
    ⟨polydiscRVMap O (TA x), TA x, mem_image_of_mem TA x.property, rfl⟩
  let b (x : A) : polydiscRVMap O '' (TB '' B) :=
    ⟨polydiscRVMap O (TB (f x)), TB (f x),
      mem_image_of_mem TB (himg ▸ mem_image_of_mem f x.property), rfl⟩
  have ha : Function.Surjective a := by
    rintro ⟨_, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hb : Function.Surjective b := by
    rintro ⟨_, _, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := himg.symm ▸ hy
    exact ⟨⟨x, hx⟩, rfl⟩
  let g (l : polydiscRVMap O '' (TA '' A)) := b (Classical.choose (ha l))
  have hg (x : A) : g (a x) = b x :=
    Subtype.ext ((hlabels _ (Classical.choose (ha (a x))).property _ x.property).mp
      (congrArg Subtype.val (Classical.choose_spec (ha (a x)))))
  refine ⟨Equiv.ofBijective g ⟨?_, ?_⟩, fun x hx => congrArg Subtype.val (hg ⟨x, hx⟩)⟩
  · intro l l' h
    obtain ⟨x, rfl⟩ := ha l
    obtain ⟨y, rfl⟩ := ha l'
    rw [hg, hg] at h
    exact Subtype.ext ((hlabels _ x.property _ y.property).mpr (congrArg Subtype.val h))
  · intro l
    obtain ⟨x, rfl⟩ := hb l
    exact ⟨a x, hg x⟩

open Classical in
private theorem preparePaperMatchedPullbacks
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S)
    (charts : PositioningChartHypotheses S) (pts : BaseVFPoints S)
    {r q : ℕ} {A : Set (Pt r)} {B : Set (Pt q)} {f : Pt r → Pt q}
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun a t => (a, t) ∈ A))
    (hB : MixedPred (O := O) (J := L) (P := P) S (fun a t => (a, t) ∈ B))
    (hAi : IsProperInvariant O A) (hBi : IsProperInvariant O B)
    (hAp : rvHull O A = A) (hBp : rvHull O B = B)
    (hAv : IsDoublyBoundedVF O (Prod.fst '' A))
    (hBv : IsDoublyBoundedVF O (Prod.fst '' B))
    (hfinA : ∀ a : Fin 1 → K, {t | (a, t) ∈ A}.Finite)
    (hfinB : ∀ a : Fin 1 → K, {t | (a, t) ∈ B}.Finite)
    (hinj : InjOn f A) (himg : f '' A = B)
    (hgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    (hdiscs : SmallMatchedUnaryDiscs A f) :
    ∃ (ra rb : ℕ) (TA : Pt r → Pt ra) (TB : Pt q → Pt rb),
      IsPaperProperSpecialCovariant S
        (fun {_} T D => Section4.Centripetal.FocusContinuousOn T D) A TA ∧
      IsPaperProperSpecialCovariant S
        (fun {_} T D => Section4.Centripetal.FocusContinuousOn T D) B TB ∧
      rvHull O (TA '' A) = TA '' A ∧ rvHull O (TB '' B) = TB '' B ∧
      IsDoublyBoundedVF O (Prod.fst '' (TA '' A)) ∧
      IsDoublyBoundedVF O (Prod.fst '' (TB '' B)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TA '' A)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TB '' B)) ∧
      IsProperCovariantOver S A TA ∧ IsProperCovariantOver S B TB ∧
      ∃ φ : polydiscRVMap O '' (TA '' A) ≃ polydiscRVMap O '' (TB '' B),
        ∀ x (hx : x ∈ A),
          (φ ⟨polydiscRVMap O (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val =
            polydiscRVMap O (TB (f x)) := by
  have hF := I.section2.terms
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨_, _, Pₐ, _, hP, hQ, pP, pQ, hpq⟩ :=
    Section4.lemma_4_31 Pin charts hinj himg hgraph
  obtain ⟨P', ⟨sP⟩, ep⟩ := existsUnaryPseudoSequence hP
  obtain ⟨Q', ⟨sQ⟩, eq⟩ := existsUnaryPseudoSequence hQ
  have fm : MapsTo f A B := himg ▸ mapsTo_image _ _
  rcases A.eq_empty_or_nonempty with hEmpty | hne
  · have hTA : IsPaperProperSpecialCovariant S
        (fun {_} T D => Section4.Centripetal.FocusContinuousOn T D) A id :=
      .special (.id A ⟨hAi, hAv, hAi.doublyBounded⟩ (fun _ _ => rfl))
    have hTB : IsPaperProperSpecialCovariant S
        (fun {_} T D => Section4.Centripetal.FocusContinuousOn T D) B id :=
      .special (.id B ⟨hBi, hBv, hBi.doublyBounded⟩ (fun _ _ => rfl))
    refine ⟨r, q, id, id, hTA, hTB, ?_, ?_, ?_, ?_, ?_, ?_,
      Section4.lemma431Paper_properCovariant I pts hA hTA,
      Section4.lemma431Paper_properCovariant I pts hB hTB, ?_⟩
    · simpa only [image_id] using hAp
    · simpa only [image_id] using hBp
    · simpa only [image_id] using hAv
    · simpa only [image_id] using hBv
    · simpa only [image_id] using hAi.doublyBounded
    · simpa only [image_id] using hBi.doublyBounded
    · exact matchedLabelEquiv (_S := S) himg (fun _ hx => (hEmpty ▸ hx).elim)
  let : Nonempty A := hne.to_subtype
  let : Nonempty B := (show B.Nonempty from himg ▸ hne.image f).to_subtype
  have fBij : BijOn f A B := ⟨fm, hinj, himg ▸ surjOn_image f A⟩
  have hzero := unaryMatchedZero hc0 hc fBij (IsSpecialCovariant.injOn hP)
    (IsSpecialCovariant.injOn hQ) pP pQ hpq
  have hfinP := unarySpecial_finiteTags hF Pin hc0 hc hP hA hfinA
  obtain ⟨hSeedFin, hSeedBase⟩ := unaryPseudoSeeds_properties hF pts
    (IsSpecialCovariant.mixedPred_graph hF hP hA) (IsSpecialCovariant.injOn hP) (hfinP (fun _ => 0))
  let seeds := UnaryPseudoSeeds A Pₐ
  let : Finite seeds := hSeedFin.to_subtype
  let seed (i : seeds) : A := ⟨i.val, i.property.1⟩
  let gs (x : A) : B := ⟨f x.val, fm x.property⟩
  have hbase (i : seeds) := hSeedBase i.val i.property
  have hbase' (i : seeds) := unaryBasePoint_image_mem pts hgraph (seed i).property
    (hbase i).1 (hbase i).2
  have hn (i : seeds) := unary_nonzero_of_doublyBounded hAv (seed i).property
  have hn' (i : seeds) := unary_nonzero_of_doublyBounded hBv (gs (seed i)).property
  choose b hb hb0 hbg using fun i : seeds => sP.existsBaseGuardRadius hF pts hA
    (seed i).property (hbase i).1 (hbase i).2 (hbase i).1 (hn i)
  choose b' hb' hb0' hbg' using fun i : seeds => sQ.existsBaseGuardRadius hF pts hB
    (gs (seed i)).property (hbase' i).1 (hbase' i).2 (hbase' i).1 (hn' i)
  obtain ⟨C, C', hC, hC', hρ, hCaps, hCaps', hKeys⟩ :=
    Section4.lemma431Paper_exists_matched_caps I pts hgraph hinj himg hdiscs seed
      (fun i j e => Subtype.ext (congrArg (fun x : A => x.val) e)) hbase hbase'
      b b' (fun i => ⟨hb i, hb0 i⟩) (fun i => ⟨hb' i, hb0' i⟩)
  have hCsub (i : seeds) : C'.seed i = gs (seed i) := Subtype.ext (hC' i)
  have H := PaperUnaryCapStage.initial C hAi hAv hAp (fun i => hC ▸ hbase i) hCaps
  have H' := PaperUnaryCapStage.initial C' hBi hBv hBp (fun i => (hCsub i).symm ▸ hbase' i) hCaps'
  have hseedP (x : A) (hx : (P' x.val).1 0 = 0) : ∃ i, C.seed i = x :=
    ⟨⟨x.val, x.property, ep x.property ▸ hx⟩, by rw [hC]⟩
  have hseedQ (y : B) (hy : (Q' y.val).1 0 = 0) : ∃ i, C'.seed i = y := by
    obtain ⟨x, hx, he⟩ := fBij.surjOn y.property
    have hx' : x ∈ seeds := ⟨hx, (hzero x hx).2 (he ▸ eq y.property ▸ hy)⟩
    exact ⟨⟨x, hx'⟩, Subtype.ext ((hC' ⟨x, hx'⟩).trans he)⟩
  obtain ⟨ra, _, TA, _, HA⟩ := PaperUnaryCapStage.run I Pin sP H hA hAp hfinA hseedP
    (fun i a ha hn => (hρ i).1.trans (hbg i a (hC ▸ ha) hn))
  obtain ⟨rb, _, TB, _, HB⟩ := PaperUnaryCapStage.run I Pin sQ H' hB hBp hfinB hseedQ
    (fun i a ha hn => (hρ i).2.trans (hbg' i a ((hCsub i) ▸ ha) hn))
  have hz (i : seeds) : (P' (C.seed i).val).1 0 = 0 ↔ (Q' (C'.seed i).val).1 0 = 0 := by
    rw [hC, hC' i, ep (seed i).property, eq (gs (seed i)).property]
    exact hzero _ (seed i).property
  refine ⟨ra, rb, TA, TB, .special HA.descends, .special HB.descends,
    HA.proper_pullback, HB.proper_pullback, HA.proper_bound, HB.proper_bound,
    HA.proper_inv.doublyBounded, HB.proper_inv.doublyBounded,
    Section4.lemma431Paper_properCovariant I pts hA (.special HA.descends),
    Section4.lemma431Paper_properCovariant I pts hB (.special HB.descends), ?_⟩
  apply matchedLabelEquiv (_S := S) himg
  intro x hx y hy
  exact PaperUnaryCapStage.match_terminal HA HB (f := gs) hz hKeys (fun a b => by
    simpa only [Function.comp_apply, gs, ep a.property, ep b.property,
      eq (fm a.property), eq (fm b.property)] using hpq a.val a.property b.val b.property)
    ⟨x, hx⟩ ⟨y, hy⟩

private def gammaPaperRefl {S : SortedSubstructure M₀} {k : ℕ}
    (𝒜 : MuGammaVFObject M₀ S k)
    (h : MuGammaVFObject.IsProperInvariantObject 𝒜) : GammaDiamondStep 𝒜 𝒜 := by
  let A := fromSorted 𝒜.carrier
  have hA : IsProperInvariant O A := h.1
  have hdef := mixedPred_of_sorted mem_fromSorted_iff 𝒜.definable
  have heq : MixedPred (O := O) (J := L) (P := P) S
      (I := Fin k ⊕ Fin k) (R := Fin 𝒜.rvArity ⊕ Fin 𝒜.rvArity)
      (fun v t => (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)) :=
    ((MixedPred.iInter fun i => MixedPred.eq_vf (Sum.inl i) (Sum.inr i)).and
      (MixedPred.iInter fun j => MixedPred.eq_rv (Sum.inl j) (Sum.inr j))).congr fun _ _ => by
        simp only [Prod.ext_iff, funext_iff, Function.comp_apply]
  refine
    { map := id
      unary := Or.inr fun _ _ => rfl
      injOn := injOn_id _
      image := image_id _
      graph := (hdef.comap Sum.inl Sum.inl).and heq
      cont := fun _ _ => continuous_id.continuousOn
      covariant := ?_
      jacobian := ?_ }
  · have hf : MapDefinable (L := L) (P := P) (id : _ → _) := MixedPred.toTop heq
    obtain ⟨γ, hγ, hinv⟩ := hA.radius
    have hγdef := valueGraphDefinable_const (MixedPred.toTop hdef) hf γ
    refine ⟨hA.bounded, ?_, hA.doublyBounded, ?_, fun _ => γ, fun _ => γ, hγdef, hγdef, ?_⟩
    · simpa only [image_id] using hA.bounded
    · simpa only [image_id] using hA.doublyBounded
    · rintro u ⟨a, _, hs⟩
      change leftPart u = rightPart u at hs
      have hdom : fiberDom A id (leftPart u) (rightPart u) = vfFiber A (leftPart u) := by
        ext b
        simp [fiberDom, vfFiber, hs]
      have hran : fiberRan A id (leftPart u) (rightPart u) = vfFiber A (leftPart u) := by
        change id '' fiberDom A id (leftPart u) (rightPart u) = _
        rw [image_id, hdom]
      rw [hdom, hran]
      exact ⟨hγ, hγ, fun _ _ _ _ hab => hab, hinv _, hinv _⟩
  · refine ⟨∅, sortedDefinableOver_empty, vfDimLT_empty k, fun x _ _ J hJ => ?_⟩
    have hJ₁ : J = 1 :=
      jacobian_eq_one_of_eqOn_id isOpen_univ (mem_univ _) (fun _ _ => rfl) hJ
    rw [hJ₁, map_one]
    exact (mul_one _).symm


private theorem diamondOneStep (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    {𝒜 ℬ : MuVFObject M₀ S 1} {f} (h : DiamondChain 𝒜 ℬ f)
    (hℬ : MuVFObject.IsProperInvariantObject ℬ) :
    ∃ s : DiamondStep 𝒜 ℬ, s.map = f := by
  induction h with
  | refl A hA => exact ⟨Section4.DiamondStep.refl A hA, rfl⟩
  | cons hA s _ ih =>
    obtain ⟨t, ht⟩ := ih hℬ
    exact ⟨Section4.DiamondStep.compOne I Idim hA hℬ s t, by
      rw [Section4.DiamondStep.compOne_map, ht]⟩

/-- **Lemma 4.31** for morphisms of `μVF^◇[1]` whose carriers are doubly bounded
RV-pullbacks. The two proper special bijections have continuous foci, are proper
covariant over the base, and induce the indicated bijection of labels. -/
theorem lemma_4_31_paper_diamond_of_pullback
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) (Pin : PreparationInputs (L := L) (P := P) S)
    (charts : PositioningChartHypotheses S) (pts : BaseVFPoints S)
    {𝒜 ℬ : MuVFObject M₀ S 1}
    (h𝒜 : MuVFObject.IsProperInvariantObject 𝒜)
    (hℬ : MuVFObject.IsProperInvariantObject ℬ) (f : DiamondHom 𝒜 ℬ)
    (hAp : rvHull O (fromSorted 𝒜.carrier) = fromSorted 𝒜.carrier)
    (hBp : rvHull O (fromSorted ℬ.carrier) = fromSorted ℬ.carrier)
    (hAv : IsDoublyBoundedVF O (Prod.fst '' fromSorted 𝒜.carrier))
    (hBv : IsDoublyBoundedVF O (Prod.fst '' fromSorted ℬ.carrier)) :
    let A := fromSorted 𝒜.carrier
    let B := fromSorted ℬ.carrier
    ∃ (ra rb : ℕ) (TA : Pt 𝒜.rvArity → Pt ra) (TB : Pt ℬ.rvArity → Pt rb),
      IsPaperProperSpecialCovariant S
        (fun {_} T D => Section4.Centripetal.FocusContinuousOn T D) A TA ∧
      IsPaperProperSpecialCovariant S
        (fun {_} T D => Section4.Centripetal.FocusContinuousOn T D) B TB ∧
      rvHull O (TA '' A) = TA '' A ∧ rvHull O (TB '' B) = TB '' B ∧
      IsDoublyBoundedVF O (Prod.fst '' (TA '' A)) ∧
      IsDoublyBoundedVF O (Prod.fst '' (TB '' B)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TA '' A)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TB '' B)) ∧
      IsProperCovariantOver S A TA ∧ IsProperCovariantOver S B TB ∧
      ∃ φ : polydiscRVMap O '' (TA '' A) ≃ polydiscRVMap O '' (TB '' B),
        ∀ x (hx : x ∈ A),
          (φ ⟨polydiscRVMap O (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val =
            polydiscRVMap O (TB (f.map x)) := by
  obtain ⟨s, hs⟩ := diamondOneStep I Idim f.chain hℬ
  have h := preparePaperMatchedPullbacks I Pin charts pts
    (Section4.mixedPred_of_sorted Section4.mem_fromSorted_iff 𝒜.definable)
    (Section4.mixedPred_of_sorted Section4.mem_fromSorted_iff ℬ.definable)
    h𝒜.1 hℬ.1 hAp hBp hAv hBv
    (Section4.finiteTagFibers_fromSorted 𝒜.finiteFibers)
    (Section4.finiteTagFibers_fromSorted ℬ.finiteFibers) s.injOn s.image s.graph
    (smallMatchedUnaryDiscs I s.cont (diamondUnaryDiscToDisc I h𝒜 hℬ s))
  simpa only [hs] using h

private theorem gammaDiamondOneStep (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    {𝒜 ℬ : MuGammaVFObject M₀ S 1} {f} (h : GammaDiamondChain 𝒜 ℬ f)
    (hℬ : MuGammaVFObject.IsProperInvariantObject ℬ) :
    ∃ s : GammaDiamondStep 𝒜 ℬ, s.map = f := by
  induction h with
  | refl A hA => exact ⟨gammaPaperRefl A hA, rfl⟩
  | cons hA s _ ih =>
    obtain ⟨t, ht⟩ := ih hℬ
    exact ⟨Section4.GammaDiamondStep.compOne I Idim hA hℬ s t, by
      rw [Section4.GammaDiamondStep.compOne_map, ht]⟩

/-- **Lemma 4.31** for morphisms of `μΓVF^◇[1]` whose carriers are doubly bounded
RV-pullbacks. The two proper special bijections have continuous foci, are proper
covariant over the base, and induce the indicated bijection of labels. -/
theorem lemma_4_31_paper_gammaDiamond_of_pullback
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) (Pin : PreparationInputs (L := L) (P := P) S)
    (charts : PositioningChartHypotheses S) (pts : BaseVFPoints S)
    {𝒜 ℬ : MuGammaVFObject M₀ S 1}
    (h𝒜 : MuGammaVFObject.IsProperInvariantObject 𝒜)
    (hℬ : MuGammaVFObject.IsProperInvariantObject ℬ) (f : GammaDiamondHom 𝒜 ℬ)
    (hAp : rvHull O (fromSorted 𝒜.carrier) = fromSorted 𝒜.carrier)
    (hBp : rvHull O (fromSorted ℬ.carrier) = fromSorted ℬ.carrier)
    (hAv : IsDoublyBoundedVF O (Prod.fst '' fromSorted 𝒜.carrier))
    (hBv : IsDoublyBoundedVF O (Prod.fst '' fromSorted ℬ.carrier)) :
    let A := fromSorted 𝒜.carrier
    let B := fromSorted ℬ.carrier
    ∃ (ra rb : ℕ) (TA : Pt 𝒜.rvArity → Pt ra) (TB : Pt ℬ.rvArity → Pt rb),
      IsPaperProperSpecialCovariant S
        (fun {_} T D => Section4.Centripetal.FocusContinuousOn T D) A TA ∧
      IsPaperProperSpecialCovariant S
        (fun {_} T D => Section4.Centripetal.FocusContinuousOn T D) B TB ∧
      rvHull O (TA '' A) = TA '' A ∧ rvHull O (TB '' B) = TB '' B ∧
      IsDoublyBoundedVF O (Prod.fst '' (TA '' A)) ∧
      IsDoublyBoundedVF O (Prod.fst '' (TB '' B)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TA '' A)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TB '' B)) ∧
      IsProperCovariantOver S A TA ∧ IsProperCovariantOver S B TB ∧
      ∃ φ : polydiscRVMap O '' (TA '' A) ≃ polydiscRVMap O '' (TB '' B),
        ∀ x (hx : x ∈ A),
          (φ ⟨polydiscRVMap O (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val =
            polydiscRVMap O (TB (f.map x)) := by
  obtain ⟨s, hs⟩ := gammaDiamondOneStep I Idim f.chain hℬ
  have h := preparePaperMatchedPullbacks I Pin charts pts
    (Section4.mixedPred_of_sorted Section4.mem_fromSorted_iff 𝒜.definable)
    (Section4.mixedPred_of_sorted Section4.mem_fromSorted_iff ℬ.definable)
    h𝒜.1 hℬ.1 hAp hBp hAv hBv
    (Section4.finiteTagFibers_fromSorted 𝒜.finiteFibers)
    (Section4.finiteTagFibers_fromSorted ℬ.finiteFibers) s.injOn s.image s.graph
    (smallMatchedUnaryDiscs I s.cont (gammaDiamondUnaryDiscToDisc I h𝒜 hℬ s))
  simpa only [hs] using h

private theorem preparePaperMatched
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S)
    (charts : PositioningChartHypotheses S) (pts : BaseVFPoints S)
    {r q : ℕ} {A : Set (Pt r)} {B : Set (Pt q)} {f : Pt r → Pt q}
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun a t => (a, t) ∈ A))
    (hB : MixedPred (O := O) (J := L) (P := P) S (fun a t => (a, t) ∈ B))
    (hAi : IsProperInvariant O A) (hBi : IsProperInvariant O B)
    (hfinA : ∀ a : Fin 1 → K, {t | (a, t) ∈ A}.Finite)
    (hinj : InjOn f A) (himg : f '' A = B)
    (hgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    (hdiscs : SmallMatchedUnaryDiscs A f) :
    ∃ (ra rb : ℕ) (TA : Pt r → Pt ra) (TB : Pt q → Pt rb),
      IsPaperProperSpecialCovariant S
        (fun {_} T D => Section4.Centripetal.FocusContinuousOn T D) A TA ∧
      IsPaperProperSpecialCovariant S
        (fun {_} T D => Section4.Centripetal.FocusContinuousOn T D) B TB ∧
      rvHull O (TA '' A) = TA '' A ∧ rvHull O (TB '' B) = TB '' B ∧
      IsDoublyBoundedVF O (Prod.fst '' (TA '' A)) ∧
      IsDoublyBoundedVF O (Prod.fst '' (TB '' B)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TA '' A)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TB '' B)) ∧
      IsProperCovariantOver S A TA ∧ IsProperCovariantOver S B TB ∧
      ∃ φ : polydiscRVMap O '' (TA '' A) ≃ polydiscRVMap O '' (TB '' B),
        ∀ x (hx : x ∈ A),
          (φ ⟨polydiscRVMap O (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val =
            polydiscRVMap O (TB (f x)) := by
  have hF := I.section2.terms
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨_, _, Pₐ, _, hP, hQ, pP, pQ, hpq⟩ :=
    Section4.lemma_4_31 Pin charts hinj himg hgraph
  obtain ⟨P', ⟨sP⟩, ep⟩ := Section4.existsUnaryPseudoSequence hP
  obtain ⟨Q', ⟨sQ⟩, eq⟩ := Section4.existsUnaryPseudoSequence hQ
  have fm : MapsTo f A B := himg ▸ mapsTo_image _ _
  have fBij : BijOn f A B := ⟨fm, hinj, himg ▸ surjOn_image f A⟩
  have hzero := Section4.unaryMatchedZero hc0 hc fBij
    (Section4.IsSpecialCovariant.injOn hP) (Section4.IsSpecialCovariant.injOn hQ) pP pQ hpq
  have hfinP := Section4.unarySpecial_finiteTags hF Pin hc0 hc hP hA hfinA
  obtain ⟨hSeedFin, hSeedBase⟩ := Section4.unaryPseudoSeeds_properties hF pts
    (Section4.IsSpecialCovariant.mixedPred_graph hF hP hA)
    (Section4.IsSpecialCovariant.injOn hP) (hfinP (fun _ => 0))
  let seeds := Section4.UnaryPseudoSeeds A Pₐ
  let : Finite seeds := hSeedFin.to_subtype
  let seed (i : seeds) : A := ⟨i.val, i.property.1⟩
  let gs (x : A) : B := ⟨f x.val, fm x.property⟩
  have hbase (i : seeds) := hSeedBase i.val i.property
  have hbase' (i : seeds) := Section4.unaryBasePoint_image_mem pts hgraph (seed i).property
    (hbase i).1 (hbase i).2
  have h1 : (1 : K) ∈ S.carrier .vf :=
    (mem_subfieldOfFieldSubstructure F hF (vfReductOfSortedSubstructure O hO.out P S) 1).mp
      (Subfield.one_mem _)
  choose b hb hb0 hbg using fun i : seeds =>
    Section4.UnaryPseudoSequence.existsBaseGuardRadius hF pts sP hA
      (seed i).property (hbase i).1 (hbase i).2 h1 one_ne_zero
  choose b' hb' hb0' hbg' using fun i : seeds =>
    Section4.UnaryPseudoSequence.existsBaseGuardRadius hF pts sQ hB
      (gs (seed i)).property (hbase' i).1 (hbase' i).2 h1 one_ne_zero
  obtain ⟨C, C', hC, hC', hρ, hCaps, hCaps', hKeys⟩ :=
    Section4.lemma431Paper_exists_matched_caps I pts hgraph hinj himg hdiscs seed
      (fun i j e => Subtype.ext (congrArg (fun x : A => x.val) e)) hbase hbase'
      b b' (fun i => ⟨hb i, hb0 i⟩) (fun i => ⟨hb' i, hb0' i⟩)
  have hCsub (i : seeds) : C'.seed i = gs (seed i) := Subtype.ext (hC' i)
  have hzA (i : seeds) : (P' (C.seed i).val).1 0 = 0 := by
    rw [hC, ep (seed i).property]
    exact i.property.2
  have hzB (i : seeds) : (Q' (C'.seed i).val).1 0 = 0 := by
    rw [hCsub, eq (gs (seed i)).property]
    exact (hzero _ (seed i).property).mp i.property.2
  have hseedP (x : A) (hx : (P' x.val).1 0 = 0) : ∃ i, C.seed i = x :=
    ⟨⟨x.val, x.property, ep x.property ▸ hx⟩, by rw [hC]⟩
  have hseedQ (y : B) (hy : (Q' y.val).1 0 = 0) : ∃ i, C'.seed i = y := by
    obtain ⟨x, hx, he⟩ := fBij.surjOn y.property
    have hx' : x ∈ seeds := ⟨hx, (hzero x hx).2 (he ▸ eq y.property ▸ hy)⟩
    exact ⟨⟨x, hx'⟩, Subtype.ext ((hC' ⟨x, hx'⟩).trans he)⟩
  obtain ⟨ra, TA, hTA, hTAb, hTApb, hTAkey⟩ := Section4.preparePaperCapPartition I pts sP
    hA hAi C (fun i => hC ▸ hbase i) hCaps (ep.image_eq.symm ▸ pP) hzA hseedP
    (fun i a ha hn => (hρ i).1.trans (hbg i a (hC ▸ ha) hn))
  obtain ⟨rb, TB, hTB, hTBb, hTBpb, hTBkey⟩ := Section4.preparePaperCapPartition I pts sQ
    hB hBi C' (fun i => (hCsub i).symm ▸ hbase' i) hCaps' (eq.image_eq.symm ▸ pQ) hzB hseedQ
    (fun i a ha hn => (hρ i).2.trans (hbg' i a ((hCsub i) ▸ ha) hn))
  refine ⟨ra, rb, TA, TB, hTA, hTB, hTApb, hTBpb, hTAb.2.1, hTBb.2.1, hTAb.2.2, hTBb.2.2,
    Section4.lemma431Paper_properCovariant I pts hA hTA,
    Section4.lemma431Paper_properCovariant I pts hB hTB, ?_⟩
  apply matchedLabelEquiv (_S := S) himg
  intro x hx y hy
  exact Section4.freezesCaps_pair hTAkey hTBkey (f := gs) hKeys (fun a b => by
    simpa only [Function.comp_apply, gs, ep a.property, ep b.property,
      eq (fm a.property), eq (fm b.property)] using hpq a.val a.property b.val b.property)
    ⟨x, hx⟩ ⟨y, hy⟩

/-- **Lemma 4.31** for morphisms of `μVF^◇[1]`. Proper special bijections with continuous
foci prepare both carriers as doubly bounded RV-pullbacks. They are proper covariant over
the base and induce the displayed bijection of labels. -/
theorem lemma_4_31_paper_diamond
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) (Pin : PreparationInputs (L := L) (P := P) S)
    (charts : PositioningChartHypotheses S) (pts : BaseVFPoints S)
    {𝒜 ℬ : MuVFObject M₀ S 1}
    (h𝒜 : MuVFObject.IsProperInvariantObject 𝒜)
    (hℬ : MuVFObject.IsProperInvariantObject ℬ) (f : DiamondHom 𝒜 ℬ) :
    let A := fromSorted 𝒜.carrier
    let B := fromSorted ℬ.carrier
    ∃ (ra rb : ℕ) (TA : Pt 𝒜.rvArity → Pt ra) (TB : Pt ℬ.rvArity → Pt rb),
      IsPaperProperSpecialCovariant S
        (fun {_} T D => Section4.Centripetal.FocusContinuousOn T D) A TA ∧
      IsPaperProperSpecialCovariant S
        (fun {_} T D => Section4.Centripetal.FocusContinuousOn T D) B TB ∧
      rvHull O (TA '' A) = TA '' A ∧ rvHull O (TB '' B) = TB '' B ∧
      IsDoublyBoundedVF O (Prod.fst '' (TA '' A)) ∧
      IsDoublyBoundedVF O (Prod.fst '' (TB '' B)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TA '' A)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TB '' B)) ∧
      IsProperCovariantOver S A TA ∧ IsProperCovariantOver S B TB ∧
      ∃ φ : polydiscRVMap O '' (TA '' A) ≃ polydiscRVMap O '' (TB '' B),
        ∀ x (hx : x ∈ A),
          (φ ⟨polydiscRVMap O (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val =
            polydiscRVMap O (TB (f.map x)) := by
  obtain ⟨s, hs⟩ := diamondOneStep I Idim f.chain hℬ
  have h := preparePaperMatched I Pin charts pts
    (Section4.mixedPred_of_sorted Section4.mem_fromSorted_iff 𝒜.definable)
    (Section4.mixedPred_of_sorted Section4.mem_fromSorted_iff ℬ.definable) h𝒜.1 hℬ.1
    (Section4.finiteTagFibers_fromSorted 𝒜.finiteFibers) s.injOn s.image s.graph
    (Section4.smallMatchedUnaryDiscs I s.cont (Section4.diamondUnaryDiscToDisc I h𝒜 hℬ s))
  simpa only [hs] using h

/-- **Lemma 4.31** for morphisms of `μΓVF^◇[1]`. Proper special bijections with continuous
foci prepare both carriers as doubly bounded RV-pullbacks. They are proper covariant over
the base and induce the displayed bijection of labels. -/
theorem lemma_4_31_paper_gammaDiamond
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) (Pin : PreparationInputs (L := L) (P := P) S)
    (charts : PositioningChartHypotheses S) (pts : BaseVFPoints S)
    {𝒜 ℬ : MuGammaVFObject M₀ S 1}
    (h𝒜 : MuGammaVFObject.IsProperInvariantObject 𝒜)
    (hℬ : MuGammaVFObject.IsProperInvariantObject ℬ) (f : GammaDiamondHom 𝒜 ℬ) :
    let A := fromSorted 𝒜.carrier
    let B := fromSorted ℬ.carrier
    ∃ (ra rb : ℕ) (TA : Pt 𝒜.rvArity → Pt ra) (TB : Pt ℬ.rvArity → Pt rb),
      IsPaperProperSpecialCovariant S
        (fun {_} T D => Section4.Centripetal.FocusContinuousOn T D) A TA ∧
      IsPaperProperSpecialCovariant S
        (fun {_} T D => Section4.Centripetal.FocusContinuousOn T D) B TB ∧
      rvHull O (TA '' A) = TA '' A ∧ rvHull O (TB '' B) = TB '' B ∧
      IsDoublyBoundedVF O (Prod.fst '' (TA '' A)) ∧
      IsDoublyBoundedVF O (Prod.fst '' (TB '' B)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TA '' A)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TB '' B)) ∧
      IsProperCovariantOver S A TA ∧ IsProperCovariantOver S B TB ∧
      ∃ φ : polydiscRVMap O '' (TA '' A) ≃ polydiscRVMap O '' (TB '' B),
        ∀ x (hx : x ∈ A),
          (φ ⟨polydiscRVMap O (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val =
            polydiscRVMap O (TB (f.map x)) := by
  obtain ⟨s, hs⟩ := gammaDiamondOneStep I Idim f.chain hℬ
  have h := preparePaperMatched I Pin charts pts
    (Section4.mixedPred_of_sorted Section4.mem_fromSorted_iff 𝒜.definable)
    (Section4.mixedPred_of_sorted Section4.mem_fromSorted_iff ℬ.definable) h𝒜.1 hℬ.1
    (Section4.finiteTagFibers_fromSorted 𝒜.finiteFibers) s.injOn s.image s.graph
    (Section4.smallMatchedUnaryDiscs I s.cont (Section4.gammaDiamondUnaryDiscToDisc I h𝒜 hℬ s))
  simpa only [hs] using h

end IntegrationTCVF.Section4

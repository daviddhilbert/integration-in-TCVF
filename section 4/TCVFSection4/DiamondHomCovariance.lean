module

public import TCVFSection4.DiamondMorphisms
import all TCVFSection4.DiamondComposition
import all TCVFSection4.FormGraph
import TCVFSection4.LiftRegularLocus

/-!
# Proper covariance and form graphs

`IsProperCovariant.exists_uniform_definable` gives a uniform radius definable over `S`
and retains the specified target radii when both radius graphs are definable over `S`
(Terminology 4.2). Remark 4.17 gives proper invariance of a pair on its form graph.
Remarks 4.25 and 4.27 give continuity and proper covariance of composites and diamond morphisms.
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
local notation "Pairs[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)

local notation "Pts[" k ", " r "]" =>
  SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))

attribute [local instance] Preorder.topology

/-- **Remark 4.25.** The composite of definable continuous proper covariant bijections is a
definable continuous proper covariant bijection when the outer carriers are proper invariant. -/
theorem continuous_properCovariant_comp (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k r r' r'' : ℕ}
    {A : Set Pairs[k, r]} {B : Set Pairs[k, r']} {C : Set Pairs[k, r'']}
    {f : Pairs[k, r] → Pairs[k, r']} {g : Pairs[k, r'] → Pairs[k, r'']}
    (hAi : IsProperInvariant O A) (hCi : IsProperInvariant O C)
    (hfB : BijOn f A B) (hgC : BijOn g B C)
    (hf : MixedPred (J := L) S (GraphOn A f)) (hg : MixedPred (J := L) S (GraphOn B g))
    (hfcont : ∀ s t, ContinuousOn (fiberMap f s) (fiberDom A f s t))
    (hgcont : ∀ t u, ContinuousOn (fiberMap g t) (fiberDom B g t u))
    (hfcov : IsProperCovariant (L := L) O P A f)
    (hgcov : IsProperCovariant (L := L) O P B g) :
    BijOn (g ∘ f) A C ∧ MixedPred (J := L) S (GraphOn A (g ∘ f)) ∧
      (∀ s u, ContinuousOn (fiberMap (g ∘ f) s) (fiberDom A (g ∘ f) s u)) ∧
      IsProperCovariant (L := L) O P A (g ∘ f) := by
  have hbij := hgC.comp hfB
  have hgraph := IntegrationTCVF.Section4.mixedPred_graph_comp hf (hfB.image_eq.symm ▸ hg)
  exact ⟨hbij, hgraph, IntegrationTCVF.Section4.diamond_fibers_comp I
    (IntegrationTCVF.Section4.mixedPred_graph_domain hf) hAi hCi hfB.image_eq hbij.image_eq
    hg hgraph hgC.injOn hbij.injOn hfcont hgcont hfcov hgcov⟩

private theorem diamond_identity_properties (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k r : ℕ} {A : Set Pairs[k, r]}
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) (hAi : IsProperInvariant O A) :
    MixedPred (J := L) S (GraphOn A id) ∧
      (∀ s t, ContinuousOn (fiberMap id s) (fiberDom A id s t)) ∧
      IsProperCovariant (L := L) O P A id := by
  have heq : MixedPred (J := L) S (I := Fin k ⊕ Fin k) (R := Fin r ⊕ Fin r)
      (fun v t => (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)) :=
    ((MixedPred.iInter fun i => MixedPred.eq_vf (Sum.inl i) (Sum.inr i)).and
      (MixedPred.iInter fun j => MixedPred.eq_rv (Sum.inl j) (Sum.inr j))).congr fun _ _ => by
      simp only [Prod.ext_iff, funext_iff, Function.comp_apply]
  have hc s t : ContinuousOn (fiberMap id s) (fiberDom A id s t) := continuous_id.continuousOn
  have hd s t : IsOpen (fiberDom A id s t) := by
    by_cases h : s = t
    · have hopen := ((IntegrationTCVF.Section4.isProperInvariant_iff_isClopen I
        (IntegrationTCVF.Section4.MixedPred.toTop hA) hAi.bounded hAi.doublyBounded).mp hAi s).2
      simpa [fiberDom, vfFiber, h] using hopen
    · simp [fiberDom, h]
  refine ⟨(hA.comap Sum.inl Sum.inl).and heq, hc,
    IntegrationTCVF.Section4.isProperCovariant_of_bijective I
      (IntegrationTCVF.Section4.MixedPred.toTop hA) (IntegrationTCVF.Section4.MixedPred.toTop heq)
      hAi hAi (image_id A) (injOn_id _) hc hd ?_⟩
  intro s t
  change IsOpen (id '' fiberDom A id s t)
  rw [image_id]
  exact hd s t

/-- **Remark 4.27.** The composite map of every `μVF^◇[k]` morphism is continuous on its
field fibers and proper covariant on the source carrier. -/
theorem DiamondHom.continuous_properCovariant (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ : MuVFObject M₀ S k}
    (f : DiamondHom 𝒜 ℬ) :
    (∀ s t, ContinuousOn (fiberMap f.map s) (fiberDom (fromSorted 𝒜.carrier) f.map s t)) ∧
      IsProperCovariant (L := L) O P (fromSorted 𝒜.carrier) f.map := by
  rcases f with ⟨g, p⟩
  suffices IsProperInvariant O (fromSorted ℬ.carrier) ∧
      BijOn g (fromSorted 𝒜.carrier) (fromSorted ℬ.carrier) ∧
      MixedPred (J := L) S (GraphOn (fromSorted 𝒜.carrier) g) ∧
      (∀ s t, ContinuousOn (fiberMap g s) (fiberDom (fromSorted 𝒜.carrier) g s t)) ∧
      IsProperCovariant (L := L) O P (fromSorted 𝒜.carrier) g from this.2.2.2
  induction p with
  | refl A hA =>
    exact ⟨hA.1, bijOn_id _, IntegrationTCVF.Section4.diamond_identity_properties I
      (IntegrationTCVF.Section4.mixedPred_of_sorted
        IntegrationTCVF.Section4.mem_fromSorted_iff A.definable) hA.1⟩
  | cons hA s _ ih =>
    obtain ⟨hC, hbij, hgraph, hcont, hcov⟩ := ih
    exact ⟨hC, IntegrationTCVF.Section4.continuous_properCovariant_comp I hA.1 hC
      (s.image ▸ s.injOn.bijOn_image) hbij s.graph hgraph s.cont hcont s.covariant hcov⟩

/-- **Remark 4.27.** The composite map of every `μΓVF^◇[k]` morphism is continuous on its
field fibers and proper covariant on the source carrier. -/
theorem GammaDiamondHom.continuous_properCovariant (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ : MuGammaVFObject M₀ S k}
    (f : GammaDiamondHom 𝒜 ℬ) :
    (∀ s t, ContinuousOn (fiberMap f.map s) (fiberDom (fromSorted 𝒜.carrier) f.map s t)) ∧
      IsProperCovariant (L := L) O P (fromSorted 𝒜.carrier) f.map := by
  rcases f with ⟨g, p⟩
  suffices IsProperInvariant O (fromSorted ℬ.carrier) ∧
      BijOn g (fromSorted 𝒜.carrier) (fromSorted ℬ.carrier) ∧
      MixedPred (J := L) S (GraphOn (fromSorted 𝒜.carrier) g) ∧
      (∀ s t, ContinuousOn (fiberMap g s) (fiberDom (fromSorted 𝒜.carrier) g s t)) ∧
      IsProperCovariant (L := L) O P (fromSorted 𝒜.carrier) g from this.2.2.2
  induction p with
  | refl A hA =>
    exact ⟨hA.1, bijOn_id _, IntegrationTCVF.Section4.diamond_identity_properties I
      (IntegrationTCVF.Section4.mixedPred_of_sorted
        IntegrationTCVF.Section4.mem_fromSorted_iff A.definable) hA.1⟩
  | cons hA s _ ih =>
    obtain ⟨hC, hbij, hgraph, hcont, hcov⟩ := ih
    exact ⟨hC, IntegrationTCVF.Section4.continuous_properCovariant_comp I hA.1 hC
      (s.image ▸ s.injOn.bijOn_image) hbij s.graph hgraph s.cont hcont s.covariant hcov⟩

/-! ### Remark 4.25 for essential bijections -/

section MeasuredComposition

variable {k r r' r'' : ℕ}

/-- For Remark 4.25, the map of an essential bijection, extended by zero off its domain. -/
@[expose]
def EssentialBijection.mapExt {S : SortedSubstructure M₀} {A : Set Pts[k, r]}
    {B : Set Pts[k, r']} (e : IntegrationTCVF.Section3.EssentialBijection
      (M := M₀) (S := S) k A B) (x : Pairs[k, r]) : Pairs[k, r'] :=
  open Classical in
  if h : mixedPoint x.1 x.2 ∈ e.domain then
    let y := (e.equiv ⟨_, h⟩).val
    (y .vf, y .rv)
  else (0, 0)

private theorem measured_mapExt_apply {S : SortedSubstructure M₀}
    {A : Set Pts[k, r]} {B : Set Pts[k, r']}
    (e : IntegrationTCVF.Section3.EssentialBijection (M := M₀) (S := S) k A B)
    (x : e.domain) :
    IntegrationTCVF.Section4.EssentialBijection.mapExt e (x.val .vf, x.val .rv) =
      ((e.equiv x).val .vf, (e.equiv x).val .rv) := by
  have hx : mixedPoint (x.val .vf) (x.val .rv) ∈ e.domain :=
    (mixedPoint_eta x.val).symm ▸ x.property
  rw [IntegrationTCVF.Section4.EssentialBijection.mapExt, dite_eq_left hx]
  rw [show (⟨_, hx⟩ : e.domain) = x from Subtype.ext (mixedPoint_eta x.val)]

private theorem measured_mapExt_bijOn {S : SortedSubstructure M₀}
    {A : Set Pts[k, r]} {B : Set Pts[k, r']}
    (e : IntegrationTCVF.Section3.EssentialBijection (M := M₀) (S := S) k A B) :
    BijOn (IntegrationTCVF.Section4.EssentialBijection.mapExt e)
      (fromSorted e.domain) (fromSorted e.range) := by
  let e' := (IntegrationTCVF.Section4.sortedEquiv
    (IntegrationTCVF.Section4.mem_fromSorted_iff (D := e.domain))).symm.trans
    (e.equiv.trans (IntegrationTCVF.Section4.sortedEquiv
      (IntegrationTCVF.Section4.mem_fromSorted_iff (D := e.range))))
  have he : ∀ x : fromSorted e.domain,
      IntegrationTCVF.Section4.EssentialBijection.mapExt e x = (e' x).val := by
    intro ⟨x, hx⟩
    exact measured_mapExt_apply e ⟨mixedPoint x.1 x.2, hx⟩
  refine ⟨fun x hx => (he ⟨x, hx⟩).symm ▸ (e' ⟨x, hx⟩).property, ?_, ?_⟩
  · intro x hx y hy heq
    exact congrArg Subtype.val (e'.injective (Subtype.ext
      ((he ⟨x, hx⟩).symm.trans (heq.trans (he ⟨y, hy⟩)))))
  · intro y hy
    obtain ⟨x, hx⟩ := e'.surjective ⟨y, hy⟩
    exact ⟨x.val, x.property, (he x).trans (congrArg Subtype.val hx)⟩

private theorem measured_mapExt_graph {S : SortedSubstructure M₀}
    {A : Set Pts[k, r]} {B : Set Pts[k, r']}
    (e : IntegrationTCVF.Section3.EssentialBijection (M := M₀) (S := S) k A B) :
    MixedPred S (GraphOn (fromSorted e.domain)
      (IntegrationTCVF.Section4.EssentialBijection.mapExt e)) := by
  refine (IntegrationTCVF.Section3.EssentialBijection.mixedPred_graph e).congr fun v t => ?_
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨hx, (measured_mapExt_apply e ⟨_, hx⟩).trans (congrArg
      (fun x : Pts[k, r'] => (x .vf, x .rv)) he)⟩
  · rintro ⟨hx, he⟩
    refine ⟨hx, ?_⟩
    rw [← mixedPoint_eta (e.equiv ⟨_, hx⟩).val]
    exact congrArg (fun x : Pairs[k, r'] => mixedPoint x.1 x.2)
      ((measured_mapExt_apply e ⟨_, hx⟩).symm.trans he)

private theorem measured_properInvariant_endpoints {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) {A₀ : Set Pts[k, r]} {B : Set Pts[k, r']}
    (e : IntegrationTCVF.Section3.EssentialBijection (M := M₀) (S := S) k A₀ B)
    (h : IsProperCovariant (L := L) O P (fromSorted e.domain)
      (IntegrationTCVF.Section4.EssentialBijection.mapExt e)) :
    IsProperInvariant O (fromSorted e.domain) ∧ IsProperInvariant O (fromSorted e.range) := by
  let A := fromSorted e.domain
  let f := IntegrationTCVF.Section4.EssentialBijection.mapExt e
  rw [← (measured_mapExt_bijOn e).image_eq]
  obtain ⟨γ, hγ, hrad⟩ := IntegrationTCVF.Section4.IsProperCovariant.exists_uniform I h
  refine ⟨⟨h.bounded_dom, h.doublyBounded_dom, γ, hγ, fun s => ?_⟩,
    ⟨h.bounded_ran, h.doublyBounded_ran, γ, hγ, fun t => ?_⟩⟩
  · refine (IntegrationTCVF.Section4.isInvariant_const_iff hγ).mpr fun a ha b hb => ?_
    have ha' : a ∈ fiberDom A f s (f (a, s)).2 := ⟨ha, rfl⟩
    obtain ⟨_, _, _, hd, _⟩ := hrad _ _ ⟨a, ha'⟩
    exact ((IntegrationTCVF.Section4.isInvariant_const_iff hγ).mp hd a ha' hb).1
  · refine (IntegrationTCVF.Section4.isInvariant_const_iff hγ).mpr ?_
    rintro b ⟨⟨a, s⟩, ha, hab⟩ c hc
    have ha' : a ∈ fiberDom A f s t := ⟨ha, congrArg Prod.snd hab⟩
    have hb' : b ∈ fiberRan A f s t := ⟨a, ha', congrArg Prod.fst hab⟩
    obtain ⟨_, _, _, _, hr⟩ := hrad _ _ ⟨a, ha'⟩
    obtain ⟨a', ha', h⟩ :=
      (IntegrationTCVF.Section4.isInvariant_const_iff hγ).mp hr b hb' hc
    exact ⟨(a', s), ha'.1, Prod.ext h ha'.2⟩

private theorem measured_eq_interior {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) {A : Set Pts[k, r]} {B : Set Pts[k, r']}
    (e : IntegrationTCVF.Section3.EssentialBijection (M := M₀) (S := S) k A B)
    (hD : IsProperInvariant O (fromSorted e.domain)) (s : Fin r → RV0 O) :
    vfFiber (fromSorted e.domain) s = interior (vfFiber (fromSorted A) s) := by
  let : OrderTopology K := ⟨rfl⟩
  let D := e.domain
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨γ, hγ, hrad⟩ := hD.radius
  have hopen := IntegrationTCVF.Section4.IsInvariant.isOpen hO.out hc0 hc hγ (hrad s)
  have hclosed := IntegrationTCVF.Section4.IsInvariant.isClosed hO.out hc0 hc hγ (hrad s)
  refine le_antisymm (interior_maximal (fun a ha => e.domain_subset ha) hopen) ?_
  intro a ha
  by_contra han
  have hd : interior (vfFiber (fromSorted A) s) \ vfFiber (fromSorted D) s ⊆
      sortedFiber (mixedTuple '' (A \ D)) s :=
    fun b hb =>
      ⟨mixedPoint b s, ⟨interior_subset (s := vfFiber (fromSorted A) s) hb.1, hb.2⟩, rfl⟩
  have hab := interior_maximal hd (isOpen_interior.sdiff hclosed) ⟨ha, han⟩
  rw [IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT e.domain_small s] at hab
  exact hab

/-- Remark 4.25. For a proper covariant essential bijection, the essential domain and range
are proper invariant and their fibers are the interiors of the corresponding carrier fibers. -/
theorem EssentialBijection.properInvariant_fiberInteriors {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) {A : Set Pts[k, r]} {B : Set Pts[k, r']}
    (e : IntegrationTCVF.Section3.EssentialBijection (M := M₀) (S := S) k A B)
    (he : IsProperCovariant (L := L) O P (fromSorted e.domain)
      (IntegrationTCVF.Section4.EssentialBijection.mapExt e)) :
    IsProperInvariant O (fromSorted e.domain) ∧ IsProperInvariant O (fromSorted e.range) ∧
      (∀ s, vfFiber (fromSorted e.domain) s = interior (vfFiber (fromSorted A) s)) ∧
      (∀ t, vfFiber (fromSorted e.range) t = interior (vfFiber (fromSorted B) t)) := by
  obtain ⟨hD, hR⟩ := measured_properInvariant_endpoints I e he
  exact ⟨hD, hR, measured_eq_interior I e hD, measured_eq_interior I e.symm hR⟩

private theorem measured_comp_domain_range {S : SortedSubstructure M₀}
    (Idim : VFDimensionInputs S) {A : Set Pts[k, r]} {B : Set Pts[k, r']}
    {C : Set Pts[k, r'']}
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (hC : SortedDefinableOver M₀ S.carrier C)
    (f : IntegrationTCVF.Section3.EssentialBijection (M := M₀) (S := S) k A B)
    (g : IntegrationTCVF.Section3.EssentialBijection (M := M₀) (S := S) k B C)
    (hrd : f.range = g.domain) :
    (f.comp Idim hA hB hC g).domain = f.domain ∧ (f.comp Idim hA hB hC g).range = g.range := by
  constructor
  · ext x
    change (∃ h : x ∈ f.domain, (f.equiv ⟨x, h⟩).val ∈ g.domain) ↔ x ∈ f.domain
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, hrd ▸ (f.equiv ⟨x, h⟩).property⟩⟩
  · ext z
    change (∃ h : z ∈ g.range, (g.equiv.symm ⟨z, h⟩).val ∈ f.range) ↔ z ∈ g.range
    exact ⟨fun ⟨h, _⟩ => h,
      fun h => ⟨h, hrd.symm ▸ (g.equiv.symm ⟨z, h⟩).property⟩⟩

private theorem measured_comp_mapExt {S : SortedSubstructure M₀}
    (Idim : VFDimensionInputs S) {A : Set Pts[k, r]} {B : Set Pts[k, r']}
    {C : Set Pts[k, r'']}
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (hC : SortedDefinableOver M₀ S.carrier C)
    (f : IntegrationTCVF.Section3.EssentialBijection (M := M₀) (S := S) k A B)
    (g : IntegrationTCVF.Section3.EssentialBijection (M := M₀) (S := S) k B C) :
    EqOn (IntegrationTCVF.Section4.EssentialBijection.mapExt g ∘
      IntegrationTCVF.Section4.EssentialBijection.mapExt f)
      (IntegrationTCVF.Section4.EssentialBijection.mapExt (f.comp Idim hA hB hC g))
      (fromSorted (f.comp Idim hA hB hC g).domain) := by
  rintro ⟨a, s⟩ (hx : mixedPoint a s ∈ (f.comp Idim hA hB hC g).domain)
  let x : (f.comp Idim hA hB hC g).domain := ⟨mixedPoint a s, hx⟩
  let y : g.domain := ⟨(f.equiv ⟨x.val, hx.1⟩).val, hx.2⟩
  calc
    _ = IntegrationTCVF.Section4.EssentialBijection.mapExt g (y.val .vf, y.val .rv) :=
      congrArg _ (measured_mapExt_apply f ⟨x.val, hx.1⟩)
    _ = ((g.equiv y).val .vf, (g.equiv y).val .rv) := measured_mapExt_apply g y
    _ = _ := (measured_mapExt_apply (f.comp Idim hA hB hC g) x).symm

/-- Remark 4.25. The middle essential sets of a composable pair of continuous proper covariant
essential bijections agree. The composite has the outer essential sets as domain and range
and is continuous and proper covariant. This applies to both kinds of measured morphism. -/
theorem EssentialBijection.comp_continuous_properCovariant {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (Idim : VFDimensionInputs S)
    {A : Set Pts[k, r]} {B : Set Pts[k, r']} {C : Set Pts[k, r'']}
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (hC : SortedDefinableOver M₀ S.carrier C)
    (f : IntegrationTCVF.Section3.EssentialBijection (M := M₀) (S := S) k A B)
    (g : IntegrationTCVF.Section3.EssentialBijection (M := M₀) (S := S) k B C)
    (hf : IsProperCovariant (L := L) O P (fromSorted f.domain)
      (IntegrationTCVF.Section4.EssentialBijection.mapExt f))
    (hg : IsProperCovariant (L := L) O P (fromSorted g.domain)
      (IntegrationTCVF.Section4.EssentialBijection.mapExt g))
    (hfc : ∀ s t, ContinuousOn
      (fiberMap (IntegrationTCVF.Section4.EssentialBijection.mapExt f) s)
      (fiberDom (fromSorted f.domain) (IntegrationTCVF.Section4.EssentialBijection.mapExt f) s t))
    (hgc : ∀ t u, ContinuousOn
      (fiberMap (IntegrationTCVF.Section4.EssentialBijection.mapExt g) t)
      (fiberDom (fromSorted g.domain) (IntegrationTCVF.Section4.EssentialBijection.mapExt g) t u)) :
    let e := f.comp Idim hA hB hC g
    let m := IntegrationTCVF.Section4.EssentialBijection.mapExt e
    f.range = g.domain ∧ e.domain = f.domain ∧ e.range = g.range ∧
      (∀ s u, ContinuousOn (fiberMap m s) (fiberDom (fromSorted e.domain) m s u)) ∧
      IsProperCovariant (L := L) O P (fromSorted e.domain) m := by
  obtain ⟨hDi, _, _, hfR⟩ :=
    IntegrationTCVF.Section4.EssentialBijection.properInvariant_fiberInteriors I f hf
  obtain ⟨_, hRi, hgD, _⟩ :=
    IntegrationTCVF.Section4.EssentialBijection.properInvariant_fiberInteriors I g hg
  have hmid : f.range = g.domain := by
    ext x
    rw [IntegrationTCVF.Section4.mem_fromSorted_iff (D := f.range),
      IntegrationTCVF.Section4.mem_fromSorted_iff (D := g.domain)]
    change x .vf ∈ vfFiber (fromSorted f.range) (x .rv) ↔
      x .vf ∈ vfFiber (fromSorted g.domain) (x .rv)
    rw [hfR, hgD]
  obtain ⟨hd, hr⟩ := measured_comp_domain_range Idim hA hB hC f g hmid
  let f' := IntegrationTCVF.Section4.EssentialBijection.mapExt f
  let g' := IntegrationTCVF.Section4.EssentialBijection.mapExt g
  have hfb : BijOn f' (fromSorted f.domain) (fromSorted g.domain) :=
    hmid ▸ measured_mapExt_bijOn f
  have hgb := measured_mapExt_bijOn g
  obtain ⟨_, _, hc, hcov⟩ := IntegrationTCVF.Section4.continuous_properCovariant_comp I
    hDi hRi hfb hgb (measured_mapExt_graph f) (measured_mapExt_graph g) hfc hgc hf hg
  dsimp only
  refine ⟨hmid, hd, hr, ?_, ?_⟩
  · intro s u
    have he := measured_comp_mapExt Idim hA hB hC f g
    obtain ⟨hdom, hmap, _⟩ := IntegrationTCVF.Section4.diamond_fiber_eqOn he s u
    have hc' : ContinuousOn (fiberMap (g' ∘ f') s)
        (fiberDom (fromSorted (f.comp Idim hA hB hC g).domain) (g' ∘ f') s u) :=
      hd.symm ▸ hc s u
    rw [hdom] at hc'
    exact hc'.congr hmap.symm
  · exact IntegrationTCVF.Section4.diamond_covariant_of_eqOn
      (measured_comp_mapExt Idim hA hB hC f g) (hd.symm ▸ hcov)

private theorem measured_vfPart {S : SortedSubstructure M₀} {A : Set Pts[k, r]}
    {B : Set Pts[k, r']}
    (e : IntegrationTCVF.Section3.EssentialBijection (M := M₀) (S := S) k A B)
    (s : Fin r → RV0 O) :
    fiberMap (IntegrationTCVF.Section4.EssentialBijection.mapExt e) s = e.vfPart s := by
  classical
  funext a
  by_cases h : mixedPoint a s ∈ e.domain <;>
    simp [fiberMap, IntegrationTCVF.Section4.EssentialBijection.mapExt,
      IntegrationTCVF.Section3.EssentialBijection.vfPart, h]

/-- Remark 4.25. For differentiable proper covariant essential bijections, the middle
essential sets agree and the composite is differentiable and proper covariant.
Differentiability is regularity at every point in the sense of the measured categories. -/
theorem EssentialBijection.comp_differentiable_properCovariant {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (Idim : VFDimensionInputs S)
    {A : Set Pts[k, r]} {B : Set Pts[k, r']} {C : Set Pts[k, r'']}
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (hC : SortedDefinableOver M₀ S.carrier C)
    (f : IntegrationTCVF.Section3.EssentialBijection (M := M₀) (S := S) k A B)
    (g : IntegrationTCVF.Section3.EssentialBijection (M := M₀) (S := S) k B C)
    (hf : IsProperCovariant (L := L) O P (fromSorted f.domain)
      (IntegrationTCVF.Section4.EssentialBijection.mapExt f))
    (hg : IsProperCovariant (L := L) O P (fromSorted g.domain)
      (IntegrationTCVF.Section4.EssentialBijection.mapExt g))
    (hfd : ∀ x, f.IsRegularAt x) (hgd : ∀ x, g.IsRegularAt x) :
    let e := f.comp Idim hA hB hC g
    let m := IntegrationTCVF.Section4.EssentialBijection.mapExt e
    f.range = g.domain ∧ e.domain = f.domain ∧ e.range = g.range ∧
      (∀ x, e.IsRegularAt x) ∧ IsProperCovariant (L := L) O P (fromSorted e.domain) m := by
  let : OrderTopology K := ⟨rfl⟩
  obtain ⟨hmid, hd, hr, _, hcov⟩ :=
    IntegrationTCVF.Section4.EssentialBijection.comp_continuous_properCovariant
      I Idim hA hB hC f g hf hg
      (fun s _ a ha => by
        rw [measured_vfPart]
        exact (hfd ⟨mixedPoint a s, ha.1⟩).2.choose_spec.continuousAt.continuousWithinAt)
      (fun t _ b hb => by
        rw [measured_vfPart]
        exact (hgd ⟨mixedPoint b t, hb.1⟩).2.choose_spec.continuousAt.continuousWithinAt)
  dsimp only
  refine ⟨hmid, hd, hr, ?_, hcov⟩
  let f' := IntegrationTCVF.Section4.EssentialBijection.mapExt f
  let g' := IntegrationTCVF.Section4.EssentialBijection.mapExt g
  let e := f.comp Idim hA hB hC g
  let m := IntegrationTCVF.Section4.EssentialBijection.mapExt e
  have he := measured_comp_mapExt Idim hA hB hC f g
  intro (x : e.domain)
  let a := x.val .vf
  let s := x.val .rv
  let t := (f' (a, s)).2
  let u := (m (a, s)).2
  have hax : (a, s) ∈ fromSorted e.domain :=
    (IntegrationTCVF.Section4.mem_fromSorted_iff x.val).mp x.property
  have ha : a ∈ fiberDom (fromSorted e.domain) m s u := ⟨hax, rfl⟩
  refine ⟨⟨_, (IntegrationTCVF.Section4.diamond_fibers_clopen I hcov s u).1.isOpen, ha,
    fun b hb => ⟨hb.1, ?_⟩⟩, ?_⟩
  · exact (congrArg Prod.snd (measured_mapExt_apply e ⟨mixedPoint b s, hb.1⟩)).symm.trans
      (hb.2.trans (congrArg Prod.snd (measured_mapExt_apply e x)))
  have haf : a ∈ fiberDom (fromSorted f.domain) f' s t := ⟨hd ▸ hax, rfl⟩
  have hbg : (fiberMap f' s a, t) ∈ fromSorted g.domain := by
    rw [← hmid]
    exact (measured_mapExt_bijOn f).mapsTo haf.1
  obtain ⟨D, hD⟩ := (hfd ⟨mixedPoint a s, haf.1⟩).2
  obtain ⟨J, hJ⟩ := (hgd ⟨mixedPoint (fiberMap f' s a) t, hbg⟩).2
  change HasStrictPartialsAt (f.vfPart s) a D at hD
  change HasStrictPartialsAt (g.vfPart t) (fiberMap f' s a) J at hJ
  change ∃ D, HasStrictPartialsAt (e.vfPart s) a D
  rw [← measured_vfPart f s] at hD
  rw [← measured_vfPart g t] at hJ
  rw [← measured_vfPart e s]
  refine ⟨J * D, IntegrationTCVF.Section4.hasStrictPartialsAt_congr_eventually
    (IntegrationTCVF.Section4.hasStrictPartialsAt_comp hD hJ) ?_⟩
  have hloc := (IntegrationTCVF.Section4.diamond_fibers_clopen I hf s t).1.isOpen
  filter_upwards [hloc.mem_nhds haf] with b hb
  change (g' ((f' (b, s)).1, t)).1 = (m (b, s)).1
  rw [← hb.2]
  exact congrArg Prod.fst (he (hd.symm ▸ hb.1))

end MeasuredComposition

/-! ### Terminology 4.2 -/

private theorem uniform_mixedPred_value_le {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {R : Type} (i j : R) :
    MixedPred (J := L) S (I := Empty) (fun _ t =>
      unsignedValue O (t i) ≤ unsignedValue O (t j)) := by
  have hle : MixedPred (J := L) S (I := Empty ⊕ Fin 2) (R := R) (fun v _ =>
      O.valuation (v (.inr 0)) ≤ O.valuation (v (.inr 1))) :=
    (IntegrationTCVF.Section4.mixedPredS_val_le hF (empty_subset _)
      (.var (.inr 0)) (.var (.inr 1)) ![Sum.inr 0, Sum.inr 1]).congr fun _ _ => Iff.rfl
  refine (((IntegrationTCVF.Section4.mixedPred_rv_eq (.inr 0) i).and
    ((IntegrationTCVF.Section4.mixedPred_rv_eq (.inr 1) j).and hle)).exists_vf).congr
      fun _ t => ?_
  simp only [Sum.elim_inr]
  constructor
  · rintro ⟨y, hi, hj, h⟩
    simpa [hi, hj] using h
  · intro h
    obtain ⟨a, ha⟩ := rv_surjective O (t i)
    obtain ⟨b, hb⟩ := rv_surjective O (t j)
    exact ⟨![a, b], ha.symm, hb.symm, by simpa [← unsignedValue_rv, ha, hb] using h⟩

private theorem uniform_mixedPred_lowerBounds {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {k : ℕ}
    {U : Set (Fin k → RV0 O)} {a : (Fin k → RV0 O) → O.ValueGroup}
    (ha : isRVSet M₀ S {t : Fin (k + 1) → RV0 O |
      Fin.init t ∈ U ∧ unsignedValue O (t (Fin.last k)) = a (Fin.init t)}) :
    MixedPred (J := L) S (I := Empty) (R := Unit)
      (fun _ t => ∀ u ∈ U, unsignedValue O (t ()) ≤ a u) := by
  have h := ((IntegrationTCVF.Section4.mixedPred_of_isRVSet (I := Empty ⊕ Empty) ha Sum.inr).and
    (uniform_mixedPred_value_le (S := S) hF (Sum.inl ()) (Sum.inr (Fin.last k))
      |>.comap (I' := Empty ⊕ Empty) Empty.elim id |>.not)).exists_mixed
      (I := Empty) (Y := Empty) (Z := Fin (k + 1))
  refine h.not.congr fun _ t => ?_
  simp only [Function.comp_def, id_eq, Sum.elim_inr, Sum.elim_inl, not_exists, not_and, not_not]
  constructor
  · intro h u hu
    obtain ⟨c, hc⟩ := unsignedValue_surjective O (a u)
    let w : Fin (k + 1) → RV0 O := Fin.snoc u c
    have hw : w ∈ {t : Fin (k + 1) → RV0 O |
        Fin.init t ∈ U ∧ unsignedValue O (t (Fin.last k)) = a (Fin.init t)} := by
      simpa [w] using And.intro hu hc
    simpa [w, hc] using h Empty.elim w hw
  · intro h _ w hw
    rw [hw.2]
    exact h _ hw.1

/-- Terminology 4.2. If the given source and target radius graphs are definable over the base,
one radius definable over the base gives invariance of every fiber domain and range and covariance
into the given target radius of each fiber. -/
theorem IsProperCovariant.exists_uniform_definable {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) {n m n' m' : ℕ}
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (h : IsProperCovariant (L := L) O P A f)
    {α β : (Fin (m + m') → RV0 O) → O.ValueGroup}
    (hα : isRVSet M₀ S {t : Fin (m + m' + 1) → RV0 O |
      Fin.init t ∈ fiberIndex A f ∧
        unsignedValue O (t (Fin.last (m + m'))) = α (Fin.init t)})
    (hβ : isRVSet M₀ S {t : Fin (m + m' + 1) → RV0 O |
      Fin.init t ∈ fiberIndex A f ∧
        unsignedValue O (t (Fin.last (m + m'))) = β (Fin.init t)})
    (hr : ∀ u ∈ fiberIndex A f, α u ≠ 0 ∧ β u ≠ 0 ∧
      IsCovariant O (fun _ => α u) (fun _ => β u) (fiberDom A f (leftPart u) (rightPart u))
        (fiberMap f (leftPart u)) ∧
      IsInvariant O (fun _ => α u) (fiberDom A f (leftPart u) (rightPart u)) ∧
      IsInvariant O (fun _ => β u) (fiberRan A f (leftPart u) (rightPart u))) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧
      isRVSet M₀ S {t : Unit → RV0 O | unsignedValue O (t ()) = γ} ∧
      ∀ u ∈ fiberIndex A f,
        IsCovariant O (fun _ => γ) (fun _ => β u) (fiberDom A f (leftPart u) (rightPart u))
          (fiberMap f (leftPart u)) ∧
        IsInvariant O (fun _ => γ) (fiberDom A f (leftPart u) (rightPart u)) ∧
        IsInvariant O (fun _ => γ) (fiberRan A f (leftPart u) (rightPart u)) := by
  classical
  let U := fiberIndex A f
  let B : Set O.ValueGroup := {δ | δ ≤ 1 ∧ ∀ u ∈ U, δ ≤ α u ∧ δ ≤ β u}
  have hF := I.section2.terms
  obtain ⟨c, hc₀, hc⟩ := I.section2.nontrivial
  have : DenselyOrdered O.ValueGroup := denselyOrdered_valueGroup
    (fun x hx => exists_mul_self_eq_of_isOMinimal F hF I.section2.omin hx) hc₀ hc
  have hU := IntegrationTCVF.Section4.isDoublyBoundedRV_fiberIndex
    h.doublyBounded_dom h.doublyBounded_ran
  obtain ⟨da, hda, ha⟩ := I.value_bound U α hU (fun u hu => (hr u hu).1)
    (SortedDefinableOver.mono hα fun _ => subset_univ _)
  obtain ⟨db, hdb, hb⟩ := I.value_bound U β hU (fun u hu => (hr u hu).2.1)
    (SortedDefinableOver.mono hβ fun _ => subset_univ _)
  have hd : min (min da db) 1 ∈ B :=
    ⟨min_le_right _ _, fun u hu => ⟨(min_le_left _ _).trans <|
      (min_le_left _ _).trans (ha _ ⟨u, hu, rfl⟩ ()).1, (min_le_left _ _).trans <|
      (min_le_right _ _).trans (hb _ ⟨u, hu, rfl⟩ ()).1⟩⟩
  have hcap : MixedPred (J := L) S (I := Empty) (R := Unit)
      (fun _ t => unsignedValue O (t ()) ≤ 1) := by
    have h1 : (1 : RV0 O) ∈ S.carrier .rv :=
      S.closed .rvOne (fun i => i.elim0) (fun i => i.elim0)
    refine (((IntegrationTCVF.Section4.mixedPred_rv_eq_param (S := S) (I := Empty ⊕ Empty)
      (Sum.inr ()) 1 h1).and ((uniform_mixedPred_value_le (S := S) hF
        (Sum.inl ()) (Sum.inr ())).comap (I' := Empty ⊕ Empty) Empty.elim id)).exists_mixed
        (I := Empty) (Y := Empty) (Z := Unit)).congr fun _ t => ?_
    simp only [Sum.elim_inr]
    constructor
    · rintro ⟨_, r, hr, h⟩
      simpa [hr] using h
    · intro h
      exact ⟨Empty.elim, fun _ => 1, rfl, by simpa using h⟩
  have hB : MixedPred (J := L) S (I := Empty) (R := Unit)
      (fun _ t => unsignedValue O (t ()) ∈ B) :=
    (hcap.and ((uniform_mixedPred_lowerBounds hF hα).and
      (uniform_mixedPred_lowerBounds hF hβ))).congr fun _ _ =>
        and_congr_right fun _ => ⟨fun ⟨ha, hb⟩ u hu => ⟨ha u hu, hb u hu⟩,
          fun h => ⟨fun u hu => (h u hu).1, fun u hu => (h u hu).2⟩⟩
  have hval : MixedPred (J := L) S (I := Fin 1) (R := Empty)
      (fun v _ => O.valuation (v 0) ∈ B) := by
    refine (((IntegrationTCVF.Section4.mixedPred_rv_eq (S := S)
      (Sum.inl (0 : Fin 1)) (Sum.inr ())).and
      (hB.comap (I' := Fin 1 ⊕ Empty) Empty.elim Sum.inr)).exists_mixed
      (I := Fin 1) (Y := Empty) (R := Empty) (Z := Unit)).congr fun v _ => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_def]
    constructor
    · rintro ⟨_, r, hr, h⟩
      simpa [hr] using h
    · intro h
      exact ⟨Empty.elim, fun _ => rv O (v 0), rfl, by simpa using h⟩
  let ρ : ∀ s, VRVars (Fin 1) Empty s → MixedVariables 1 Empty s
    | .vf => id
    | .rv => id
  have hCells := value_cells_of_holly O hO.out B (I.holly _
    (SortedDefinableOver.pullback_relabel (IntegrationTCVF.Section4.MixedPred.toTop hval) ρ))
  obtain ⟨γ, hγ⟩ := IntegrationTCVF.Section4.exists_isLUB_of_cells hCells
    ⟨_, hd⟩ ⟨1, fun _ h => h.1⟩
  have hγB : γ ∈ B :=
    ⟨hγ.2 fun δ hδ => hδ.1, fun u hu => ⟨hγ.2 fun δ hδ => (hδ.2 u hu).1,
      hγ.2 fun δ hδ => (hδ.2 u hu).2⟩⟩
  have hmax : MixedPred (J := L) S (I := Empty) (R := Unit)
      (fun _ t => unsignedValue O (t ()) = γ) := by
    have hn := ((hB.comap (I' := Empty ⊕ Empty) Empty.elim (Sum.inr : Unit → Unit ⊕ Unit)).and
      ((uniform_mixedPred_value_le (S := S) hF (Sum.inr ()) (Sum.inl ())).comap
        (I' := Empty ⊕ Empty) Empty.elim id).not).exists_mixed
        (I := Empty) (Y := Empty) (Z := Unit)
    refine (hB.and hn.not).congr fun _ t => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_def, id_eq, not_exists, not_and, not_not]
    constructor
    · rintro ⟨ht, hle⟩
      obtain ⟨r, hr⟩ := unsignedValue_surjective O γ
      have hγr : unsignedValue O r ∈ B := by rwa [hr]
      exact le_antisymm (hγ.1 ht) (by simpa [hr] using hle Empty.elim (fun _ => r) hγr)
    · intro he
      exact ⟨he.symm ▸ hγB, fun _ r hr => he.symm ▸ hγ.1 hr⟩
  have hdef : isRVSet M₀ S {t : Unit → RV0 O | unsignedValue O (t ()) = γ} := by
    let e : ∀ s, VRVars Empty Unit s → RVVariables Unit s
      | .vf => Empty.elim
      | .rv => id
    exact SortedDefinableOver.pullback_relabel hmax e
  have hγ0 : γ ≠ 0 :=
    (lt_of_lt_of_le (lt_min (lt_min (zero_lt_iff.mpr hda) (zero_lt_iff.mpr hdb)) zero_lt_one)
      (hγ.1 hd)).ne'
  refine ⟨γ, hγ0, hdef, fun u hu => ?_⟩
  obtain ⟨-, -, hcov, hdom, hran⟩ := hr u hu
  exact ⟨hcov.mono (fun _ => (hγB.2 u hu).1) (fun _ => le_rfl),
    hdom.mono (fun _ => (hγB.2 u hu).1), hran.mono (fun _ => (hγB.2 u hu).2)⟩

/-! ### Remark 4.17 -/

/-- **Remark 4.17.** Adjoining a proper covariant volume form preserves proper invariance of the
pair, with the new form read from the last coordinate of its graph. -/
theorem IsProperInvariantPair.isProperInvariantPair_formGraph {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) {n m : ℕ}
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {ω : (Fin n → K) × (Fin m → RV0 O) → RV0 O}
    (h : IsProperInvariantPair (L := L) (P := P) A ω)
    (hω : MixedPred (J := L) S (I := Fin n) (R := Fin m ⊕ Fin 1)
      (fun v t => (v, t ∘ Sum.inl) ∈ A ∧ t (Sum.inr 0) = ω (v, t ∘ Sum.inl))) :
    IsProperInvariantPair (L := L) (P := P) (formGraph ω '' A)
      (fun y => y.2 (Fin.last m)) := by
  let B := formGraph ω '' A
  let f := formValue (fun (y : (Fin n → K) × (Fin (m + 1) → RV0 O)) => y.2 (Fin.last m))
  have hB : IsProperInvariant O B :=
    IntegrationTCVF.Section4.IsProperInvariantPair.isProperInvariant_formGraph I h
  have hBdef : MixedPred (J := L) S (fun v t => (v, t) ∈ B) := by
    refine (hω.comap id (Sum.elim Fin.castSucc fun _ => Fin.last m)).congr fun v t => ?_
    change ((v, Fin.init t) ∈ A ∧ t (Fin.last m) = ω (v, Fin.init t)) ↔ v ∈ vfFiber B t
    rw [show B = formGraph ω '' A from rfl, IntegrationTCVF.Section4.vfFiber_formGraph_image]
    exact and_congr_right fun _ =>
      ⟨fun e => funext fun _ => e.symm, fun e => (congrFun e 0).symm⟩
  have hf : MapDefinable (L := L) (P := P) f := by
    refine IntegrationTCVF.Section4.MixedPred.toTop
      ((MixedPred.eq_rv (S := S) (I := Fin n ⊕ Fin 0)
      (Sum.inl (Fin.last m)) (Sum.inr (0 : Fin 1))).congr fun v t => ?_)
    exact ⟨fun e => Prod.ext (Subsingleton.elim _ _) (funext fun j => by
      rw [Fin.fin_one_eq_zero j]
      exact e), fun e => congrFun (congrArg Prod.snd e) 0⟩
  have hImage : f '' B = formValue ω '' A := by
    rw [show B = formGraph ω '' A from rfl, image_image]
    exact image_congr fun x _ => by simp [f, formGraph, formValue]
  obtain ⟨γ, hγ, hinv⟩ := hB.radius
  have hBtop := IntegrationTCVF.Section4.MixedPred.toTop hBdef
  have hγdef := IntegrationTCVF.Section4.valueGraphDefinable_const hBtop hf γ
  have hone := IntegrationTCVF.Section4.valueGraphDefinable_const hBtop hf 1
  refine ⟨hB, hB.bounded, ?_, hB.doublyBounded, ?_, fun _ => γ, fun _ => 1, hγdef, hone, ?_⟩
  · rw [hImage]
    exact h.2.bounded_ran
  · rw [hImage]
    exact h.2.doublyBounded_ran
  intro u hu
  obtain ⟨_, ha⟩ := hu
  have hlabel : (fun _ : Fin 1 => leftPart u (Fin.last m)) = rightPart u := ha.2
  have hdom : fiberDom B f (leftPart u) (rightPart u) = vfFiber B (leftPart u) := by
    ext b
    change ((b, leftPart u) ∈ B ∧
      (fun _ : Fin 1 => leftPart u (Fin.last m)) = rightPart u) ↔ (b, leftPart u) ∈ B
    simp [hlabel]
  refine ⟨hγ, one_ne_zero, (fun _ _ _ _ _ j => j.elim0), ?_, ?_⟩
  · rw [hdom]
    exact hinv _
  · exact IntegrationTCVF.Section4.isInvariant_iff.mpr fun a b _ => by rw [Subsingleton.elim a b]

/-- **Remark 4.17 for objects of `μVF[k]`.** The form graph object of a proper invariant
object is proper invariant, including its volume form in the last coordinate. -/
theorem MuVFObject.isProperInvariantObject_formGraphObject {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) {k : ℕ} (𝒜 : MuVFObject M₀ S k)
    (h : MuVFObject.IsProperInvariantObject 𝒜) :
    MuVFObject.IsProperInvariantObject (MuVFObject.formGraphObject 𝒜) := by
  have hB : IsProperInvariant O (fromSorted (MuVFObject.formGraphObject 𝒜).carrier) :=
    IntegrationTCVF.Section4.IsProperInvariantPair.isProperInvariant_formGraph I h
  obtain ⟨γ, hγ, _⟩ := hB.radius
  refine IntegrationTCVF.Section4.isProperInvariantObject_of_const I _ hB ⟨γ, hγ, ?_⟩
  rintro ⟨a, t⟩ ha b - hb
  rw [IntegrationTCVF.Section4.MuVFObject.formExt_of_mem _ hb,
    IntegrationTCVF.Section4.MuVFObject.formExt_of_mem _ ha]
  unfold IntegrationTCVF.Section4.MuVFObject.formGraphObject
  rfl

end IntegrationTCVF.Section4

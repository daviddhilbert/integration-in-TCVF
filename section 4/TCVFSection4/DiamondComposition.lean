module

public import TCVFSection4.GammaDiamond
import all TCVFSection4.GammaDiamond
import TCVFSection4.ChainContinuity

/-!
# Remark 4.25 · Composites of diamond steps

The composite of two diamond steps is a continuous proper covariant morphism defined on all points;
it is a diamond step whenever it is relatively unary (`DiamondStep.compOfUnary`,
`GammaDiamondStep.compOfUnary`). In dimension `1` every map is relatively unary
(`isUnaryStepOn_one`), so the composite of two diamond steps of `μVF[1]` or `μΓVF[1]` is a diamond
step (`DiamondStep.compOne`, `GammaDiamondStep.compOne`): the morphisms of `μVF^◇[1]` and
`μΓVF^◇[1]` are the diamond steps.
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
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- In dimension `1` every map is a relatively unary step. -/
theorem isUnaryStepOn_one {r r' : ℕ} (A : Set ((Fin 1 → K) × (Fin r → RV0 O)))
    (f : (Fin 1 → K) × (Fin r → RV0 O) → (Fin 1 → K) × (Fin r' → RV0 O)) :
    IsUnaryStepOn (O := O) A f :=
  Or.inl ⟨0, fun _ _ j hj => absurd (Subsingleton.elim j 0) hj⟩

local notation "Pairs[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)
local notation "Pts[" k ", " r "]" =>
  SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))

variable {F : OrderedFieldTerms L} {k r r' r'' : ℕ}

/-- Agreement on the source preserves proper covariance. -/
private theorem diamond_covariant_of_eqOn {A : Set Pairs[k, r]}
    {f g : Pairs[k, r] → Pairs[k, r']} (he : EqOn f g A)
    (hf : IsProperCovariant (L := L) O P A f) : IsProperCovariant (L := L) O P A g := by
  have hd s t := (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).1
  have hm s t := (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).2.1
  have hr s t := (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).2.2
  have hi : fiberIndex A f = fiberIndex A g := by ext u; simp only [fiberIndex, hd]
  obtain ⟨α, β, hα, hβ, h⟩ := hf.radii
  refine ⟨hf.bounded_dom, he.image_eq ▸ hf.bounded_ran, hf.doublyBounded_dom,
    he.image_eq ▸ hf.doublyBounded_ran, α, β, hi ▸ hα, hi ▸ hβ, fun u hu => ?_⟩
  obtain ⟨hα₀, hβ₀, hcov, hD, hR⟩ := h u (hi.symm ▸ hu)
  rw [hd] at hcov hD
  rw [hr] at hR
  refine ⟨hα₀, hβ₀, ?_, hD, hR⟩
  intro a ha b hb hab
  rw [← hm _ _ ha, ← hm _ _ hb]
  exact hcov a ha b hb hab

/-- Composing two injective maps with definable graphs gives the composite's injectivity,
image, and definable graph. -/
private theorem diamond_graph_comp {S : SortedSubstructure M₀}
    {A : Set Pairs[k, r]} {B : Set Pairs[k, r']} {C : Set Pairs[k, r'']}
    {f : Pairs[k, r] → Pairs[k, r']} {g : Pairs[k, r'] → Pairs[k, r'']}
    (hfi : InjOn f A) (hgi : InjOn g B) (hfB : f '' A = B) (hgC : g '' B = C)
    (hf : MixedPred (J := L) S (GraphOn A f)) (hg : MixedPred (J := L) S (GraphOn B g)) :
    InjOn (g ∘ f) A ∧ (g ∘ f) '' A = C ∧ MixedPred (J := L) S (GraphOn A (g ∘ f)) :=
  ⟨hgi.comp hfi (fun x hx => hfB.subset (mem_image_of_mem f hx)),
    (image_comp g f A).trans (by rw [hfB, hgC]),
    IntegrationTCVF.Section4.mixedPred_graph_comp hf (hfB.symm ▸ hg)⟩

/-- Composing continuous proper covariant bijections between proper invariant endpoints
gives a continuous proper covariant bijection. -/
private theorem diamond_fibers_comp (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    {A : Set Pairs[k, r]} {B : Set Pairs[k, r']} {C : Set Pairs[k, r'']}
    {f : Pairs[k, r] → Pairs[k, r']} {g : Pairs[k, r'] → Pairs[k, r'']}
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A))
    (hAi : IsProperInvariant O A) (hCi : IsProperInvariant O C)
    (hfB : f '' A = B) (hgfC : (g ∘ f) '' A = C)
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn B g))
    (hgf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A (g ∘ f)))
    (hgi : InjOn g B) (hgfi : InjOn (g ∘ f) A)
    (hfcont : ∀ s t, ContinuousOn (fiberMap f s) (fiberDom A f s t))
    (hgcont : ∀ t u, ContinuousOn (fiberMap g t) (fiberDom B g t u))
    (hfcov : IsProperCovariant (L := L) O P A f)
    (hgcov : IsProperCovariant (L := L) O P B g) :
    (∀ s u, ContinuousOn (fiberMap (g ∘ f) s) (fiberDom A (g ∘ f) s u)) ∧
      IsProperCovariant (L := L) O P A (g ∘ f) := by
  have hF := I.section2.terms
  have hmaps : MapsTo f A B := fun x hx => hfB.subset (mem_image_of_mem f hx)
  let D s t u := fiberDom A f s t ∩ fiberMap f s ⁻¹' fiberDom B g t u
  have hDopen s t u : IsOpen (D s t u) :=
    (hfcont s t).isOpen_inter_preimage
      (IntegrationTCVF.Section4.diamond_fibers_clopen I hfcov s t).1.isOpen
      (IntegrationTCVF.Section4.diamond_fibers_clopen I hgcov t u).1.isOpen
  have hmem {s u a} (ha : a ∈ fiberDom A (g ∘ f) s u) : a ∈ D s (f (a, s)).2 u :=
    ⟨⟨ha.1, rfl⟩, ⟨hmaps ha.1, ha.2⟩⟩
  have hsub s t u : D s t u ⊆ fiberDom A (g ∘ f) s u := by
    rintro a ⟨⟨ha, ht⟩, hb⟩
    exact ⟨ha, by simpa only [Function.comp_apply, fiberMap, ← ht] using hb.2⟩
  have hd s u : IsOpen (fiberDom A (g ∘ f) s u) := by
    rw [show fiberDom A (g ∘ f) s u = ⋃ t, D s t u from
      le_antisymm (fun a ha => mem_iUnion.mpr ⟨(f (a, s)).2, hmem ha⟩)
        (iUnion_subset (hsub s · u))]
    exact isOpen_iUnion fun t => hDopen s t u
  have hcont s u : ContinuousOn (fiberMap (g ∘ f) s) (fiberDom A (g ∘ f) s u) := by
    intro a ha
    let t := (f (a, s)).2
    have h : ContinuousOn (fiberMap (g ∘ f) s) (D s t u) :=
      ((hgcont t u).comp ((hfcont s t).mono inter_subset_left)
        (fun _ hb => hb.2)).congr (fun b hb => by
          change (g (f (b, s))).1 = (g ((f (b, s)).1, t)).1
          rw [← hb.1.2])
    exact (h a (hmem ha)).mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds ((hDopen s t u).mem_nhds (hmem ha)))
  -- The composite range is a union of open images under the field fibers of g.
  have hr (s u) : IsOpen (fiberRan A (g ∘ f) s u) := by
    have heq : fiberRan A (g ∘ f) s u =
        ⋃ t, fiberMap g t '' (fiberDom B g t u ∩ fiberRan A f s t) := by
      ext b
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact mem_iUnion.mpr
          ⟨(f (a, s)).2, _, ⟨(hmem ha).2, ⟨a, (hmem ha).1, rfl⟩⟩, rfl⟩
      · rintro hb
        obtain ⟨t, y, ⟨hy, a, ha, rfl⟩, rfl⟩ := mem_iUnion.mp hb
        refine ⟨a, hsub s t u ⟨ha, hy⟩, ?_⟩
        change (g (f (a, s))).1 = (g ((f (a, s)).1, t)).1
        rw [← ha.2]
    rw [heq]
    refine isOpen_iUnion fun t => ?_
    have hi : InjOn (fiberMap g t) (fiberDom B g t u) := fun a ha b hb hab =>
      congrArg Prod.fst (hgi ha.1 hb.1 (Prod.ext hab (ha.2.trans hb.2.symm)))
    have hbd : IsBoundedVF O (fiberDom B g t u) := by
      obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hgcov.bounded_dom
      exact (isBoundedVF_iff _).mpr ⟨β, hβ, fun a ha i => hb a ⟨(a, t), ha.1, rfl⟩ i⟩
    obtain ⟨e, he⟩ := exists_homeomorph_fiber_of_graphOn I (MixedPred.toTop hg) t u (hgcont t u)
      hi (IntegrationTCVF.Section4.diamond_fibers_clopen I hgcov t u).1.isClosed hbd
    exact isOpen_image_inter_of_homeomorph e he
      (IntegrationTCVF.Section4.diamond_fibers_clopen I hgcov t u).2.isOpen
      (IntegrationTCVF.Section4.diamond_fibers_clopen I hfcov s t).2.isOpen
  -- Lemma 4.5 uses a definable total map, so extend the composite off A.
  obtain ⟨m, hm, -, hmap⟩ := gammaDiamond_total_map hF hgf
  have he s u := (IntegrationTCVF.Section4.diamond_fiber_eqOn hm s u).1
  have hw s u := (IntegrationTCVF.Section4.diamond_fiber_eqOn hm s u).2.1
  refine ⟨hcont, diamond_covariant_of_eqOn hm
    (IntegrationTCVF.Section4.isProperCovariant_of_bijective I (MixedPred.toTop hA) hmap hAi hCi
      (hm.image_eq.trans hgfC) (fun a ha b hb hab => hgfi ha hb (by rwa [hm ha, hm hb] at hab))
      (fun s u => he s u ▸ (hcont s u).congr (hw s u)) (fun s u => he s u ▸ hd s u) ?_)⟩
  intro s u
  rw [(IntegrationTCVF.Section4.diamond_fiber_eqOn hm s u).2.2]
  exact hr s u

/-- Form identities for two bijections compose by Section 3's preservation theorem. -/
private theorem diamond_jacobian_comp {S : SortedSubstructure M₀} (I : MuVFInputs S)
    {W : Type*} [CommGroupWithZero W] (χ : K → W) (hχ : ∀ a b, χ (a * b) = χ a * χ b)
    {A : Set Pts[k, r]} {B : Set Pts[k, r']} {C : Set Pts[k, r'']}
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (hC : SortedDefinableOver M₀ S.carrier C)
    {f : Pairs[k, r] → Pairs[k, r']} {g : Pairs[k, r'] → Pairs[k, r'']}
    (hfi : InjOn f (fromSorted A)) (hgi : InjOn g (fromSorted B))
    (hgfi : InjOn (g ∘ f) (fromSorted A))
    (hfB : f '' fromSorted A = fromSorted B) (hgC : g '' fromSorted B = fromSorted C)
    (hgfC : (g ∘ f) '' fromSorted A = fromSorted C)
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A) f))
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted B) g))
    (hgf : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A) (g ∘ f)))
    {ω : Pairs[k, r] → W} {σ : Pairs[k, r'] → W} {τ : Pairs[k, r''] → W}
    (hfJ : IntegrationTCVF.Section4.DiamondJacobianOn (S := S) (A := A) (f := f) χ ω σ)
    (hgJ : IntegrationTCVF.Section4.DiamondJacobianOn (S := S) (A := B) (f := g) χ σ τ) :
    IntegrationTCVF.Section4.DiamondJacobianOn (S := S) (A := A) (f := g ∘ f) χ ω τ := by
  apply (IntegrationTCVF.Section4.diamond_jacobian_iff_preserves I χ hA hC hgfi hgfC hgf ω τ).mpr
  rw [IntegrationTCVF.Section4.EssentialBijection.ofInjOn_comp I.toVFDimensionInputs
    mem_fromSorted_iff mem_fromSorted_iff mem_fromSorted_iff hA hB hC hfi hgi hfB hgC hf hg]
  exact EssentialBijection.Preserves.comp χ hχ I.toVFDimensionInputs I.reg hA hB hC
    ((IntegrationTCVF.Section4.diamond_jacobian_iff_preserves I χ hA hB hfi hfB hf ω σ).mp hfJ)
    ((IntegrationTCVF.Section4.diamond_jacobian_iff_preserves I χ hB hC hgi hgC hg σ τ).mp hgJ)

/-- **Remark 4.25** for `μVF[k]`: the composite of two diamond steps between proper invariant
objects is a diamond step whenever it is relatively unary. -/
def DiamondStep.compOfUnary {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) {k : ℕ} {𝒜 ℬ 𝒞 : MuVFObject M₀ S k}
    (h𝒜 : MuVFObject.IsProperInvariantObject 𝒜) (h𝒞 : MuVFObject.IsProperInvariantObject 𝒞)
    (f : DiamondStep 𝒜 ℬ) (g : DiamondStep ℬ 𝒞)
    (hu : IsUnaryStepOn (O := O) (fromSorted 𝒜.carrier) (g.map ∘ f.map)) : DiamondStep 𝒜 𝒞 := by
  obtain ⟨hi, himg, hg⟩ := IntegrationTCVF.Section4.diamond_graph_comp
    f.injOn g.injOn f.image g.image f.graph g.graph
  obtain ⟨hc, hcov⟩ := diamond_fibers_comp I (mixedPred_of_sorted mem_fromSorted_iff 𝒜.definable)
    h𝒜.1 h𝒞.1 f.image himg g.graph hg g.injOn hi f.cont g.cont f.covariant g.covariant
  exact ⟨g.map ∘ f.map, hu, hi, himg, hg, hc, hcov,
    diamond_jacobian_comp Idim (rv O) (rv O).map_mul 𝒜.definable ℬ.definable 𝒞.definable
      f.injOn g.injOn hi f.image g.image himg f.graph g.graph hg f.jacobian g.jacobian⟩

/-- **Remark 4.25** for `μΓVF[k]`: the composite of two diamond steps between proper invariant
objects is a diamond step whenever it is relatively unary. -/
def GammaDiamondStep.compOfUnary {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ} {𝒜 ℬ 𝒞 : MuGammaVFObject M₀ S k}
    (h𝒜 : MuGammaVFObject.IsProperInvariantObject 𝒜)
    (h𝒞 : MuGammaVFObject.IsProperInvariantObject 𝒞) (f : GammaDiamondStep 𝒜 ℬ)
    (g : GammaDiamondStep ℬ 𝒞)
    (hu : IsUnaryStepOn (O := O) (fromSorted 𝒜.carrier) (g.map ∘ f.map)) :
    GammaDiamondStep 𝒜 𝒞 := by
  obtain ⟨hi, himg, hg⟩ := IntegrationTCVF.Section4.diamond_graph_comp
    f.injOn g.injOn f.image g.image f.graph g.graph
  obtain ⟨hc, hcov⟩ := diamond_fibers_comp I (mixedPred_of_sorted mem_fromSorted_iff 𝒜.definable)
    h𝒜.1 h𝒞.1 f.image himg g.graph hg g.injOn hi f.cont g.cont f.covariant g.covariant
  exact ⟨g.map ∘ f.map, hu, hi, himg, hg, hc, hcov,
    diamond_jacobian_comp Idim (signedValuation O hO.out) (signedValuation O hO.out).map_mul
      𝒜.definable ℬ.definable 𝒞.definable f.injOn g.injOn hi f.image g.image himg f.graph g.graph
      hg f.jacobian g.jacobian⟩

/-- In dimension `1` the composite of two diamond steps of `μVF[1]` is a diamond step. -/
def DiamondStep.compOne {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) {𝒜 ℬ 𝒞 : MuVFObject M₀ S 1}
    (h𝒜 : MuVFObject.IsProperInvariantObject 𝒜) (h𝒞 : MuVFObject.IsProperInvariantObject 𝒞)
    (f : DiamondStep 𝒜 ℬ) (g : DiamondStep ℬ 𝒞) :
    DiamondStep 𝒜 𝒞 :=
  IntegrationTCVF.Section4.DiamondStep.compOfUnary I Idim h𝒜 h𝒞 f g (isUnaryStepOn_one _ _)

/-- In dimension `1` the composite of two diamond steps of `μΓVF[1]` is a diamond step. -/
def GammaDiamondStep.compOne {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) {𝒜 ℬ 𝒞 : MuGammaVFObject M₀ S 1}
    (h𝒜 : MuGammaVFObject.IsProperInvariantObject 𝒜)
    (h𝒞 : MuGammaVFObject.IsProperInvariantObject 𝒞) (f : GammaDiamondStep 𝒜 ℬ)
    (g : GammaDiamondStep ℬ 𝒞) : GammaDiamondStep 𝒜 𝒞 :=
  IntegrationTCVF.Section4.GammaDiamondStep.compOfUnary I Idim h𝒜 h𝒞 f g (isUnaryStepOn_one _ _)

/-- The map of the composite step is the composite of the maps. -/
@[simp] theorem DiamondStep.compOfUnary_map {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    {k : ℕ} {𝒜 ℬ 𝒞 : MuVFObject M₀ S k} (h𝒜 : MuVFObject.IsProperInvariantObject 𝒜)
    (h𝒞 : MuVFObject.IsProperInvariantObject 𝒞) (f : DiamondStep 𝒜 ℬ) (g : DiamondStep ℬ 𝒞)
    (hu : IsUnaryStepOn (O := O) (fromSorted 𝒜.carrier) (g.map ∘ f.map)) :
    (DiamondStep.compOfUnary I Idim h𝒜 h𝒞 f g hu).map = g.map ∘ f.map := by
  unfold DiamondStep.compOfUnary; rfl

/-- The map of the composite step is the composite of the maps. -/
@[simp] theorem GammaDiamondStep.compOfUnary_map {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    {k : ℕ} {𝒜 ℬ 𝒞 : MuGammaVFObject M₀ S k} (h𝒜 : MuGammaVFObject.IsProperInvariantObject 𝒜)
    (h𝒞 : MuGammaVFObject.IsProperInvariantObject 𝒞) (f : GammaDiamondStep 𝒜 ℬ)
    (g : GammaDiamondStep ℬ 𝒞)
    (hu : IsUnaryStepOn (O := O) (fromSorted 𝒜.carrier) (g.map ∘ f.map)) :
    (GammaDiamondStep.compOfUnary I Idim h𝒜 h𝒞 f g hu).map = g.map ∘ f.map := by
  unfold GammaDiamondStep.compOfUnary; rfl

/-- The map of the composite step in dimension `1` is the composite of the maps. -/
@[simp] theorem DiamondStep.compOne_map {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    {𝒜 ℬ 𝒞 : MuVFObject M₀ S 1} (h𝒜 : MuVFObject.IsProperInvariantObject 𝒜)
    (h𝒞 : MuVFObject.IsProperInvariantObject 𝒞) (f : DiamondStep 𝒜 ℬ) (g : DiamondStep ℬ 𝒞) :
    (DiamondStep.compOne I Idim h𝒜 h𝒞 f g).map = g.map ∘ f.map := by
  unfold DiamondStep.compOne; exact DiamondStep.compOfUnary_map ..

/-- The map of the composite step in dimension `1` is the composite of the maps. -/
@[simp] theorem GammaDiamondStep.compOne_map {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    {𝒜 ℬ 𝒞 : MuGammaVFObject M₀ S 1} (h𝒜 : MuGammaVFObject.IsProperInvariantObject 𝒜)
    (h𝒞 : MuGammaVFObject.IsProperInvariantObject 𝒞) (f : GammaDiamondStep 𝒜 ℬ)
    (g : GammaDiamondStep ℬ 𝒞) :
    (GammaDiamondStep.compOne I Idim h𝒜 h𝒞 f g).map = g.map ∘ f.map := by
  unfold GammaDiamondStep.compOne; exact GammaDiamondStep.compOfUnary_map ..

end IntegrationTCVF.Section4

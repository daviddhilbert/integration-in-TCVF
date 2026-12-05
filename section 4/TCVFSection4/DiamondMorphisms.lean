module

public import TCVFSection4.DiamondComposition
import all TCVFSection4.GammaDiamond
import all TCVFSection4.FormGraph
import TCVFSection4.CovariantRestriction

/-!
# Definition 4.26 · The morphisms of `μVF^◇[k]` and `μΓVF^◇[k]`

`DiamondHom` records a finite composite of diamond steps between proper invariant objects
together with its map. Identities (`DiamondHom.id`), composition (`DiamondHom.comp`) and
inverses (`DiamondHom.symm`) satisfy the groupoid laws on the carriers. For each step,
`DiamondStep.exists_symm` gives an inverse step. `DiamondHom.exists_hom` gives a morphism of
`μVF[k]` agreeing with the composite map on its essential domain, and `DiamondHom.lpcls_eq`
identifies the classes of the endpoints in `K₊ μVF^◇[k]`. `GammaDiamondHom` is the version for
`Γ`-valued forms.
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
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

/-! ### `μVF^◇[k]` -/

local notation "DiamondPoints[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)

/-- A total inverse has the inverse form identity by Section 3's preservation theorem. -/
private theorem diamond_jacobian_symm {S : SortedSubstructure M₀} (I : MuVFInputs S)
    {W : Type*} [CommGroupWithZero W] (χ : K → W) (hχinv : ∀ a, χ a⁻¹ = (χ a)⁻¹)
    (hχne : ∀ a, a ≠ 0 → χ a ≠ 0) {k r r' : ℕ}
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    {f : DiamondPoints[k, r] → DiamondPoints[k, r']}
    {g : DiamondPoints[k, r'] → DiamondPoints[k, r]}
    (hfi : InjOn f (IntegrationTCVF.Section4.fromSorted A))
    (hgi : InjOn g (IntegrationTCVF.Section4.fromSorted B))
    (hfB : f '' IntegrationTCVF.Section4.fromSorted A = IntegrationTCVF.Section4.fromSorted B)
    (hgA : g '' IntegrationTCVF.Section4.fromSorted B = IntegrationTCVF.Section4.fromSorted A)
    (hf : MixedPred (J := L) S
      (IntegrationTCVF.Section4.GraphOn (IntegrationTCVF.Section4.fromSorted A) f))
    (hg : MixedPred (J := L) S
      (IntegrationTCVF.Section4.GraphOn (IntegrationTCVF.Section4.fromSorted B) g))
    (hfg : ∀ y ∈ IntegrationTCVF.Section4.fromSorted B, f (g y) = y)
    {ω : DiamondPoints[k, r] → W} {σ : DiamondPoints[k, r'] → W}
    (hfJ : IntegrationTCVF.Section4.DiamondJacobianOn (S := S) (A := A) (f := f) χ ω σ) :
    IntegrationTCVF.Section4.DiamondJacobianOn (S := S) (A := B) (f := g) χ σ ω := by
  let ef := IntegrationTCVF.Section4.EssentialBijection.ofInjOn
    IntegrationTCVF.Section4.mem_fromSorted_iff IntegrationTCVF.Section4.mem_fromSorted_iff
    hA hB hfi hfB hf
  let eg := IntegrationTCVF.Section4.EssentialBijection.ofInjOn
    IntegrationTCVF.Section4.mem_fromSorted_iff IntegrationTCVF.Section4.mem_fromSorted_iff
    hB hA hgi hgA hg
  have he : eg = ef.symm := by
    refine EssentialBijection.ext' rfl rfl fun y hy _ => ?_
    have hv : eg.equiv ⟨y, hy⟩ = ef.equiv.symm ⟨y, hy⟩ := by
      apply ef.equiv.injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      change mixedPoint (f (g (y .vf, y .rv))).1 (f (g (y .vf, y .rv))).2 = y
      rw [hfg _ ((IntegrationTCVF.Section4.mem_fromSorted_iff y).mp hy), mixedPoint_eta]
    exact congrArg Subtype.val hv
  apply (IntegrationTCVF.Section4.diamond_jacobian_iff_preserves I χ hB hA hgi hgA hg σ ω).mpr
  change eg.Preserves χ _ _
  rw [he]
  exact EssentialBijection.Preserves.symm χ hχinv hχne I.toVFDimensionInputs I.reg
    ((IntegrationTCVF.Section4.diamond_jacobian_iff_preserves I χ hA hB hfi hfB hf ω σ).mp hfJ)

/-- The totalized inverse of a diamond step has the forward step's fibers in reverse order. -/
private theorem diamond_inverse {F : OrderedFieldTerms L}
    (I : IntegrationTCVF.Section4.CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k r r' : ℕ}
    {A : Set DiamondPoints[k, r]} {B : Set DiamondPoints[k, r']}
    {f : DiamondPoints[k, r] → DiamondPoints[k, r']}
    (hA : IntegrationTCVF.Section4.IsProperInvariant O A)
    (hB : IntegrationTCVF.Section4.IsProperInvariant O B)
    (hfu : IntegrationTCVF.Section4.IsUnaryStepOn (O := O) A f)
    (hfi : InjOn f A) (hfB : f '' A = B)
    (hf : MixedPred (O := O) (J := L) (P := P) S (IntegrationTCVF.Section4.GraphOn A f))
    (hfc : ∀ s t, ContinuousOn (IntegrationTCVF.Section4.fiberMap f s)
      (IntegrationTCVF.Section4.fiberDom A f s t))
    (hfcov : IntegrationTCVF.Section4.IsProperCovariant (L := L) O P A f) :
    ∃ g : DiamondPoints[k, r'] → DiamondPoints[k, r],
      InvOn g f A B ∧ IntegrationTCVF.Section4.IsUnaryStepOn (O := O) B g ∧
      InjOn g B ∧ g '' B = A ∧
      MixedPred (O := O) (J := L) (P := P) S (IntegrationTCVF.Section4.GraphOn B g) ∧
      (∀ t s, ContinuousOn (IntegrationTCVF.Section4.fiberMap g t)
        (IntegrationTCVF.Section4.fiberDom B g t s)) ∧
      IntegrationTCVF.Section4.IsProperCovariant (L := L) O P B g := by
  classical
  let g₀ := Function.invFunOn f A
  have hbij : BijOn f A B := hfB ▸ hfi.bijOn_image
  have hInv₀ : InvOn g₀ f A B := hbij.invOn_invFunOn
  have hg₀ : MixedPred (O := O) (J := L) (P := P) S (IntegrationTCVF.Section4.GraphOn B g₀) := by
    refine (hf.comap Sum.swap Sum.swap).congr fun v t => ?_
    let x : DiamondPoints[k, r'] := (v ∘ Sum.inl, t ∘ Sum.inl)
    let y : DiamondPoints[k, r] := (v ∘ Sum.inr, t ∘ Sum.inr)
    change (y ∈ A ∧ f y = x) ↔ (x ∈ B ∧ g₀ x = y)
    exact ⟨fun ⟨hy, he⟩ => he ▸ ⟨hbij.mapsTo hy, hInv₀.1 hy⟩,
      fun ⟨hx, he⟩ => he ▸ ⟨hbij.surjOn.mapsTo_invFunOn hx, hInv₀.2 hx⟩⟩
  obtain ⟨g, he, hg, hmap⟩ :=
    IntegrationTCVF.Section4.gammaDiamond_total_map I.section2.terms hg₀
  have hInv : InvOn g f A B :=
    ⟨fun _ hx => (he (hbij.mapsTo hx)).trans (hInv₀.1 hx),
      fun _ hy => (congrArg f (he hy)).trans (hInv₀.2 hy)⟩
  have hgMaps : MapsTo g B A := fun _ hy => (he hy).symm ▸ hbij.surjOn.mapsTo_invFunOn hy
  have hgA : g '' B = A := by
    rw [he.image_eq, ← hfB]
    exact hfi.invFunOn_image Subset.rfl
  have hgi : InjOn g B := hInv.2.injOn
  have hgu : IntegrationTCVF.Section4.IsUnaryStepOn (O := O) B g := by
    rcases hfu with ⟨i, hi⟩ | hfix
    · refine Or.inl ⟨i, fun y hy j hj => ?_⟩
      have h := hi (g y) (hgMaps hy) j hj
      rw [hInv.2 hy] at h
      exact h.symm
    · refine Or.inr fun y hy => ?_
      have h := hfix (g y) (hgMaps hy)
      rw [hInv.2 hy] at h
      exact h.symm
  have hd s t :
      IntegrationTCVF.Section4.fiberDom B g t s = IntegrationTCVF.Section4.fiberRan A f s t := by
    ext b
    constructor
    · rintro ⟨hb, hbs⟩
      have h : ((g (b, t)).1, s) = g (b, t) := Prod.ext rfl hbs.symm
      refine ⟨(g (b, t)).1, ⟨h.symm ▸ hgMaps hb, ?_⟩, ?_⟩
      · rw [h, hInv.2 hb]
      · change (f ((g (b, t)).1, s)).1 = b
        rw [h, hInv.2 hb]
    · rintro ⟨a, ⟨ha, ht⟩, hb⟩
      have h : f (a, s) = (b, t) := Prod.ext hb ht
      exact ⟨h ▸ hbij.mapsTo ha, by rw [← h, hInv.1 ha]⟩
  have hr s t :
      IntegrationTCVF.Section4.fiberRan B g t s = IntegrationTCVF.Section4.fiberDom A f s t := by
    ext a
    constructor
    · rintro ⟨b, ⟨hb, hs⟩, ha⟩
      have h : g (b, t) = (a, s) := Prod.ext ha hs
      exact ⟨h ▸ hgMaps hb, by rw [← h, hInv.2 hb]⟩
    · rintro ⟨ha, hat⟩
      have h : ((f (a, s)).1, t) = f (a, s) := Prod.ext rfl hat.symm
      have hm : g ((f (a, s)).1, t) = (a, s) := by rw [h, hInv.1 ha]
      exact ⟨(f (a, s)).1, ⟨h.symm ▸ hbij.mapsTo ha, congrArg Prod.snd hm⟩,
        congrArg Prod.fst hm⟩
  have hclopen := IntegrationTCVF.Section4.diamond_fibers_clopen I hfcov
  have hgc t s : ContinuousOn (IntegrationTCVF.Section4.fiberMap g t)
      (IntegrationTCVF.Section4.fiberDom B g t s) := by
    have hinj : InjOn (IntegrationTCVF.Section4.fiberMap f s)
        (IntegrationTCVF.Section4.fiberDom A f s t) := fun _ ha _ hb hab =>
      congrArg Prod.fst (hfi ha.1 hb.1 (Prod.ext hab (ha.2.trans hb.2.symm)))
    have hbd : IsBoundedVF O (IntegrationTCVF.Section4.fiberDom A f s t) := by
      obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hfcov.bounded_dom
      exact (isBoundedVF_iff _).mpr ⟨β, hβ, fun a ha i => hb a ⟨(a, s), ha.1, rfl⟩ i⟩
    obtain ⟨e, he⟩ := IntegrationTCVF.Section4.exists_fiberMap_homeomorph I
      (MixedPred.toTop hf) s t (hfc s t) hinj (hclopen s t).1.isClosed hbd
    rw [hd s t]
    apply continuousOn_iff_continuous_domRestrict.mpr
    refine (continuous_subtype_val.comp e.symm.continuous).congr fun b => ?_
    have ha := (e.symm b).property
    have hab : f ((e.symm b).val, s) = (b.val, t) :=
      Prod.ext ((he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply b))) ha.2
    change (e.symm b).val = (g (b.val, t)).1
    rw [← hab, hInv.1 ha.1]
  have hgcov := IntegrationTCVF.Section4.isProperCovariant_of_bijective I
    (MixedPred.toTop (IntegrationTCVF.Section4.mixedPred_graph_domain hg)) hmap hB hA
    hgA hgi hgc (fun t s => hd s t ▸ (hclopen s t).2.isOpen)
    (fun t s => hr s t ▸ (hclopen s t).1.isOpen)
  exact ⟨g, hInv, hgu, hgi, hgA, hg, hgc, hgcov⟩

/-- The inverse of a diamond step between proper invariant objects is a diamond step whose map is
inverse to it on the carriers. -/
theorem DiamondStep.exists_symm {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ} {𝒜 ℬ : MuVFObject M₀ S k}
    (h𝒜 : MuVFObject.IsProperInvariantObject 𝒜) (hℬ : MuVFObject.IsProperInvariantObject ℬ)
    (f : DiamondStep 𝒜 ℬ) :
    ∃ g : DiamondStep ℬ 𝒜, (∀ x ∈ fromSorted 𝒜.carrier, g.map (f.map x) = x) ∧
      ∀ y ∈ fromSorted ℬ.carrier, f.map (g.map y) = y := by
  obtain ⟨g, hInv, hu, hi, himg, hg, hc, hcov⟩ := IntegrationTCVF.Section4.diamond_inverse I
    h𝒜.1 hℬ.1 f.unary f.injOn f.image f.graph f.cont f.covariant
  have hj := IntegrationTCVF.Section4.diamond_jacobian_symm Idim (rv O)
    (map_inv₀ _) (fun _ h => (map_ne_zero _).mpr h) 𝒜.definable ℬ.definable
    f.injOn hi f.image himg f.graph hg hInv.2 f.jacobian
  exact ⟨⟨g, hu, hi, himg, hg, hc, hcov, hj⟩, hInv.1, hInv.2⟩

/-- Composites of diamond steps between proper invariant objects, with the composite map. -/
inductive DiamondChain {S : SortedSubstructure M₀} {k : ℕ} :
    (𝒜 ℬ : MuVFObject M₀ S k) →
      ((Fin k → K) × (Fin 𝒜.rvArity → RV0 O) → (Fin k → K) × (Fin ℬ.rvArity → RV0 O)) → Prop
  | refl (𝒜 : MuVFObject M₀ S k) (h : MuVFObject.IsProperInvariantObject 𝒜) :
      DiamondChain 𝒜 𝒜 id
  | cons {𝒜 ℬ 𝒞 : MuVFObject M₀ S k}
      {g : (Fin k → K) × (Fin ℬ.rvArity → RV0 O) → (Fin k → K) × (Fin 𝒞.rvArity → RV0 O)}
      (h : MuVFObject.IsProperInvariantObject 𝒜) (s : DiamondStep 𝒜 ℬ) (p : DiamondChain ℬ 𝒞 g) :
      DiamondChain 𝒜 𝒞 (g ∘ s.map)

private theorem DiamondChain.bijOn {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 ℬ : MuVFObject M₀ S k} {g} (p : IntegrationTCVF.Section4.DiamondChain 𝒜 ℬ g) :
    BijOn g (IntegrationTCVF.Section4.fromSorted 𝒜.carrier)
      (IntegrationTCVF.Section4.fromSorted ℬ.carrier) := by
  induction p with
  | refl => exact bijOn_id _
  | cons _ s _ ih => exact ih.comp (s.image ▸ s.injOn.bijOn_image)

/-- **Definition 4.26**: a morphism of `μVF^◇[k]`, a composite of diamond steps between proper
invariant objects. -/
structure DiamondHom {S : SortedSubstructure M₀} {k : ℕ} (𝒜 ℬ : MuVFObject M₀ S k) where
  /-- The composite map. -/
  map : (Fin k → K) × (Fin 𝒜.rvArity → RV0 O) → (Fin k → K) × (Fin ℬ.rvArity → RV0 O)
  chain : DiamondChain 𝒜 ℬ map

/-- The identity morphism of a proper invariant object. -/
@[expose] def DiamondHom.id {S : SortedSubstructure M₀} {k : ℕ} (𝒜 : MuVFObject M₀ S k)
    (h : MuVFObject.IsProperInvariantObject 𝒜) : DiamondHom 𝒜 𝒜 :=
  ⟨_root_.id, .refl 𝒜 h⟩

/-- The composite of two morphisms of `μVF^◇[k]`. -/
@[expose] def DiamondHom.comp {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ 𝒞 : MuVFObject M₀ S k}
    (f : DiamondHom 𝒜 ℬ) (g : DiamondHom ℬ 𝒞) : DiamondHom 𝒜 𝒞 where
  map := g.map ∘ f.map
  chain := by
    obtain ⟨_, p⟩ := f
    induction p with
    | refl => exact g.chain
    | cons h s _ ih => exact IntegrationTCVF.Section4.DiamondChain.cons h s (ih g)

private theorem DiamondChain.exists_inverse {F : OrderedFieldTerms L}
    (I : IntegrationTCVF.Section4.CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ} {𝒜 ℬ : MuVFObject M₀ S k} {f}
    (p : IntegrationTCVF.Section4.DiamondChain 𝒜 ℬ f) :
    IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject ℬ →
      ∃ g : IntegrationTCVF.Section4.DiamondHom ℬ 𝒜,
        (∀ x ∈ IntegrationTCVF.Section4.fromSorted 𝒜.carrier, g.map (f x) = x) ∧
        ∀ y ∈ IntegrationTCVF.Section4.fromSorted ℬ.carrier, f (g.map y) = y := by
  induction p with
  | refl A hA =>
    exact fun _ => ⟨IntegrationTCVF.Section4.DiamondHom.id A hA, fun _ _ => rfl,
      fun _ _ => rfl⟩
  | @cons A B C g hA s p ih =>
    intro hC
    have hB : IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject B := by
      cases p <;> assumption
    obtain ⟨s', hsLeft, hsRight⟩ :=
      IntegrationTCVF.Section4.DiamondStep.exists_symm I Idim hA hB s
    obtain ⟨t, htLeft, htRight⟩ := ih hC
    let u : IntegrationTCVF.Section4.DiamondHom B A :=
      ⟨s'.map, IntegrationTCVF.Section4.DiamondChain.cons hB s'
        (IntegrationTCVF.Section4.DiamondChain.refl A hA)⟩
    refine ⟨IntegrationTCVF.Section4.DiamondHom.comp t u, ?_, ?_⟩
    · intro x hx
      have hmem := s.image.subset (mem_image_of_mem s.map hx)
      change s'.map (t.map (g (s.map x))) = x
      rw [htLeft _ hmem, hsLeft _ hx]
    · intro y hy
      have hmem := (IntegrationTCVF.Section4.DiamondChain.bijOn t.chain).mapsTo hy
      change g (s.map (s'.map (t.map y))) = y
      rw [hsRight _ hmem, htRight _ hy]

/-- The inverse of a morphism of `μVF^◇[k]`. -/
def DiamondHom.symm {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ} {𝒜 ℬ : MuVFObject M₀ S k}
    (hℬ : MuVFObject.IsProperInvariantObject ℬ) (f : DiamondHom 𝒜 ℬ) : DiamondHom ℬ 𝒜 :=
  Classical.choose (IntegrationTCVF.Section4.DiamondChain.exists_inverse I Idim f.chain hℬ)

theorem DiamondHom.comp_map {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ 𝒞 : MuVFObject M₀ S k}
    (f : DiamondHom 𝒜 ℬ) (g : DiamondHom ℬ 𝒞) : (f.comp g).map = g.map ∘ f.map :=
  rfl

theorem DiamondHom.id_map {S : SortedSubstructure M₀} {k : ℕ} (𝒜 : MuVFObject M₀ S k)
    (h : MuVFObject.IsProperInvariantObject 𝒜) : (DiamondHom.id 𝒜 h).map = _root_.id :=
  rfl

/-- The inverse is inverse on the carriers. -/
theorem DiamondHom.symm_map {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ} {𝒜 ℬ : MuVFObject M₀ S k}
    (hℬ : MuVFObject.IsProperInvariantObject ℬ) (f : DiamondHom 𝒜 ℬ) :
    (∀ x ∈ fromSorted 𝒜.carrier, (f.symm I Idim hℬ).map (f.map x) = x) ∧
      ∀ y ∈ fromSorted ℬ.carrier, f.map ((f.symm I Idim hℬ).map y) = y := by
  exact Classical.choose_spec
    (IntegrationTCVF.Section4.DiamondChain.exists_inverse I Idim f.chain hℬ)

/-- The source of a morphism of `μVF^◇[k]` is proper invariant. -/
theorem DiamondHom.source_isProperInvariantObject {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 ℬ : MuVFObject M₀ S k} (f : DiamondHom 𝒜 ℬ) : MuVFObject.IsProperInvariantObject 𝒜 := by
  obtain ⟨_, p⟩ := f
  cases p <;> assumption

/-- A morphism of `μVF^◇[k]` maps the carrier bijectively onto the carrier. -/
theorem DiamondHom.bijOn {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ : MuVFObject M₀ S k}
    (f : DiamondHom 𝒜 ℬ) : BijOn f.map (fromSorted 𝒜.carrier) (fromSorted ℬ.carrier) := by
  exact IntegrationTCVF.Section4.DiamondChain.bijOn f.chain

private theorem diamond_step_preserves {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    {W : Type*} [CommGroupWithZero W] (χ : K → W) {k r r' : ℕ}
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    {f : ((Fin k → K) × (Fin r → RV0 O)) → (Fin k → K) × (Fin r' → RV0 O)}
    (hi : InjOn f (IntegrationTCVF.Section4.fromSorted A))
    (himg : f '' IntegrationTCVF.Section4.fromSorted A = IntegrationTCVF.Section4.fromSorted B)
    (hf : MixedPred (O := O) (J := L) (P := P) S
      (IntegrationTCVF.Section4.GraphOn (IntegrationTCVF.Section4.fromSorted A) f))
    (ω : A → W) (σ : B → W)
    (hjac : IntegrationTCVF.Section4.DiamondJacobianOn (S := S) (A := A) (f := f) χ
      (IntegrationTCVF.Section4.extendFormByZero ω)
      (IntegrationTCVF.Section4.extendFormByZero σ)) :
    (IntegrationTCVF.Section4.EssentialBijection.ofInjOn
      IntegrationTCVF.Section4.mem_fromSorted_iff IntegrationTCVF.Section4.mem_fromSorted_iff
      hA hB hi himg hf).Preserves χ ω σ := by
  let e := IntegrationTCVF.Section4.EssentialBijection.ofInjOn
    IntegrationTCVF.Section4.mem_fromSorted_iff IntegrationTCVF.Section4.mem_fromSorted_iff
    hA hB hi himg hf
  obtain ⟨N, hN, hNk, hjac⟩ :=
    (IntegrationTCVF.Section4.diamond_jacobian_iff_preserves Idim χ hA hB hi himg hf _ _).mp hjac
  refine ⟨N, hN, hNk, fun x hx => ?_⟩
  obtain ⟨J, hJ, he⟩ := hjac x hx
  change IntegrationTCVF.Section4.extendFormByZero ω (x.val .vf, x.val .rv) =
    IntegrationTCVF.Section4.extendFormByZero σ
      ((e.equiv x).val .vf, (e.equiv x).val .rv) * χ J at he
  rw [IntegrationTCVF.Section4.extendFormByZero_eq ω _ (e.domain_subset x.property),
    IntegrationTCVF.Section4.extendFormByZero_eq σ _
      (e.range_subset (e.equiv x).property)] at he
  exact ⟨J, hJ, he⟩

/-- A morphism of `μVF^◇[k]` is a morphism of `μVF[k]` with the same map on its domain. -/
theorem DiamondHom.exists_hom {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ}
    {𝒜 ℬ : MuVFObject M₀ S k} (f : DiamondHom 𝒜 ℬ) :
    ∃ Φ : 𝒜.Hom ℬ, ∀ x (hx : x ∈ Φ.toEssential.domain),
      ((Φ.toEssential.equiv ⟨x, hx⟩).val .vf, (Φ.toEssential.equiv ⟨x, hx⟩).val .rv) =
        f.map (x .vf, x .rv) := by
  rcases f with ⟨g, p⟩
  change ∃ Φ : 𝒜.Hom ℬ, ∀ x (hx : x ∈ Φ.toEssential.domain),
    ((Φ.toEssential.equiv ⟨x, hx⟩).val .vf, (Φ.toEssential.equiv ⟨x, hx⟩).val .rv) =
      g (x .vf, x .rv)
  induction p with
  | refl A _ => exact ⟨MuVFObject.Hom.refl Idim A, fun _ _ => rfl⟩
  | @cons A B C g _ s _ ih =>
    obtain ⟨G, hG⟩ := ih
    let e := IntegrationTCVF.Section4.EssentialBijection.ofInjOn
      IntegrationTCVF.Section4.mem_fromSorted_iff IntegrationTCVF.Section4.mem_fromSorted_iff
      A.definable B.definable s.injOn s.image s.graph
    let F : A.Hom B := ⟨e, IntegrationTCVF.Section4.diamond_step_preserves Idim (rv O)
      A.definable B.definable s.injOn s.image s.graph A.form B.form s.jacobian⟩
    refine ⟨F.comp Idim G, fun x hx => ?_⟩
    let y := (F.toEssential.equiv ⟨x, hx.1⟩).val
    have hy : y ∈ G.toEssential.domain := hx.2
    change ((G.toEssential.equiv ⟨y, hy⟩).val .vf, (G.toEssential.equiv ⟨y, hy⟩).val .rv) = _
    rw [hG]
    rfl

/-- Isomorphic objects of `μVF^◇[k]` have the same class in `K₊ μVF^◇[k]`. -/
theorem DiamondHom.lpcls_eq {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ : MuVFObject M₀ S k}
    (f : DiamondHom 𝒜 ℬ) (h𝒜 : MuVFObject.IsProperInvariantObject 𝒜)
    (hℬ : MuVFObject.IsProperInvariantObject ℬ) :
    (muVFDiamondLevels O L P S).lpcls ⟨𝒜, h𝒜⟩ = (muVFDiamondLevels O L P S).lpcls ⟨ℬ, hℬ⟩ := by
  rcases f with ⟨g, p⟩
  induction p with
  | refl => rfl
  | cons hA s p ih =>
    have hB := by cases p <;> assumption
    exact (GradedScissors.lpcls_eq_of_iso
      (C := IntegrationTCVF.Section4.muVFDiamondLevels O L P S)
      (U := ⟨_, hA⟩) (V := ⟨_, hB⟩) ⟨s⟩).trans (ih hB hℬ)

/-! ### `μΓVF^◇[k]` -/

/-- The inverse of a diamond step of `μΓVF[k]` between proper invariant objects. -/
theorem GammaDiamondStep.exists_symm {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    {k : ℕ} {𝒜 ℬ : MuGammaVFObject M₀ S k} (h𝒜 : MuGammaVFObject.IsProperInvariantObject 𝒜)
    (hℬ : MuGammaVFObject.IsProperInvariantObject ℬ) (f : GammaDiamondStep 𝒜 ℬ) :
    ∃ g : GammaDiamondStep ℬ 𝒜, (∀ x ∈ fromSorted 𝒜.carrier, g.map (f.map x) = x) ∧
      ∀ y ∈ fromSorted ℬ.carrier, f.map (g.map y) = y := by
  obtain ⟨g, hInv, hu, hi, himg, hg, hc, hcov⟩ := IntegrationTCVF.Section4.diamond_inverse I
    h𝒜.1 hℬ.1 f.unary f.injOn f.image f.graph f.cont f.covariant
  have hj := IntegrationTCVF.Section4.diamond_jacobian_symm Idim (signedValuation O hO.out)
    (map_inv₀ _) (fun _ h => (map_ne_zero _).mpr h) 𝒜.definable ℬ.definable
    f.injOn hi f.image himg f.graph hg hInv.2 f.jacobian
  exact ⟨⟨g, hu, hi, himg, hg, hc, hcov, hj⟩, hInv.1, hInv.2⟩

/-- Composites of diamond steps of `μΓVF[k]` between proper invariant objects. -/
inductive GammaDiamondChain {S : SortedSubstructure M₀} {k : ℕ} :
    (𝒜 ℬ : MuGammaVFObject M₀ S k) →
      ((Fin k → K) × (Fin 𝒜.rvArity → RV0 O) → (Fin k → K) × (Fin ℬ.rvArity → RV0 O)) → Prop
  | refl (𝒜 : MuGammaVFObject M₀ S k) (h : MuGammaVFObject.IsProperInvariantObject 𝒜) :
      GammaDiamondChain 𝒜 𝒜 id
  | cons {𝒜 ℬ 𝒞 : MuGammaVFObject M₀ S k}
      {g : (Fin k → K) × (Fin ℬ.rvArity → RV0 O) → (Fin k → K) × (Fin 𝒞.rvArity → RV0 O)}
      (h : MuGammaVFObject.IsProperInvariantObject 𝒜) (s : GammaDiamondStep 𝒜 ℬ)
      (p : GammaDiamondChain ℬ 𝒞 g) : GammaDiamondChain 𝒜 𝒞 (g ∘ s.map)

private theorem GammaDiamondChain.bijOn {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 ℬ : MuGammaVFObject M₀ S k} {g}
    (p : IntegrationTCVF.Section4.GammaDiamondChain 𝒜 ℬ g) :
    BijOn g (IntegrationTCVF.Section4.fromSorted 𝒜.carrier)
      (IntegrationTCVF.Section4.fromSorted ℬ.carrier) := by
  induction p with
  | refl => exact bijOn_id _
  | cons _ s _ ih => exact ih.comp (s.image ▸ s.injOn.bijOn_image)

/-- **Definition 4.26** for `Γ`-valued forms: a morphism of `μΓVF^◇[k]`. -/
structure GammaDiamondHom {S : SortedSubstructure M₀} {k : ℕ} (𝒜 ℬ : MuGammaVFObject M₀ S k) where
  /-- The composite map. -/
  map : (Fin k → K) × (Fin 𝒜.rvArity → RV0 O) → (Fin k → K) × (Fin ℬ.rvArity → RV0 O)
  chain : GammaDiamondChain 𝒜 ℬ map

/-- The identity morphism of a proper invariant object of `μΓVF[k]`. -/
@[expose] def GammaDiamondHom.id {S : SortedSubstructure M₀} {k : ℕ} (𝒜 : MuGammaVFObject M₀ S k)
    (h : MuGammaVFObject.IsProperInvariantObject 𝒜) : GammaDiamondHom 𝒜 𝒜 :=
  ⟨_root_.id, .refl 𝒜 h⟩

/-- The composite of two morphisms of `μΓVF^◇[k]`. -/
@[expose] def GammaDiamondHom.comp {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 ℬ 𝒞 : MuGammaVFObject M₀ S k}
    (f : GammaDiamondHom 𝒜 ℬ) (g : GammaDiamondHom ℬ 𝒞) : GammaDiamondHom 𝒜 𝒞 where
  map := g.map ∘ f.map
  chain := by
    obtain ⟨_, p⟩ := f
    induction p with
    | refl => exact g.chain
    | cons h s _ ih => exact IntegrationTCVF.Section4.GammaDiamondChain.cons h s (ih g)

private theorem GammaDiamondChain.exists_inverse {F : OrderedFieldTerms L}
    (I : IntegrationTCVF.Section4.CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ} {𝒜 ℬ : MuGammaVFObject M₀ S k} {f}
    (p : IntegrationTCVF.Section4.GammaDiamondChain 𝒜 ℬ f) :
    IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject ℬ →
      ∃ g : IntegrationTCVF.Section4.GammaDiamondHom ℬ 𝒜,
        (∀ x ∈ IntegrationTCVF.Section4.fromSorted 𝒜.carrier, g.map (f x) = x) ∧
        ∀ y ∈ IntegrationTCVF.Section4.fromSorted ℬ.carrier, f (g.map y) = y := by
  induction p with
  | refl A hA =>
    exact fun _ => ⟨IntegrationTCVF.Section4.GammaDiamondHom.id A hA, fun _ _ => rfl,
      fun _ _ => rfl⟩
  | @cons A B C g hA s p ih =>
    intro hC
    have hB : IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject B := by
      cases p <;> assumption
    obtain ⟨s', hsLeft, hsRight⟩ :=
      IntegrationTCVF.Section4.GammaDiamondStep.exists_symm I Idim hA hB s
    obtain ⟨t, htLeft, htRight⟩ := ih hC
    let u : IntegrationTCVF.Section4.GammaDiamondHom B A :=
      ⟨s'.map, IntegrationTCVF.Section4.GammaDiamondChain.cons hB s'
        (IntegrationTCVF.Section4.GammaDiamondChain.refl A hA)⟩
    refine ⟨IntegrationTCVF.Section4.GammaDiamondHom.comp t u, ?_, ?_⟩
    · intro x hx
      have hmem := s.image.subset (mem_image_of_mem s.map hx)
      change s'.map (t.map (g (s.map x))) = x
      rw [htLeft _ hmem, hsLeft _ hx]
    · intro y hy
      have hmem := (IntegrationTCVF.Section4.GammaDiamondChain.bijOn t.chain).mapsTo hy
      change g (s.map (s'.map (t.map y))) = y
      rw [hsRight _ hmem, htRight _ hy]

/-- The inverse of a morphism of `μΓVF^◇[k]`. -/
def GammaDiamondHom.symm {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ} {𝒜 ℬ : MuGammaVFObject M₀ S k}
    (hℬ : MuGammaVFObject.IsProperInvariantObject ℬ) (f : GammaDiamondHom 𝒜 ℬ) :
    GammaDiamondHom ℬ 𝒜 :=
  Classical.choose (IntegrationTCVF.Section4.GammaDiamondChain.exists_inverse I Idim f.chain hℬ)

theorem GammaDiamondHom.comp_map {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 ℬ 𝒞 : MuGammaVFObject M₀ S k} (f : GammaDiamondHom 𝒜 ℬ) (g : GammaDiamondHom ℬ 𝒞) :
    (f.comp g).map = g.map ∘ f.map :=
  rfl

/-- The inverse is inverse on the carriers. -/
theorem GammaDiamondHom.symm_map {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ} {𝒜 ℬ : MuGammaVFObject M₀ S k}
    (hℬ : MuGammaVFObject.IsProperInvariantObject ℬ) (f : GammaDiamondHom 𝒜 ℬ) :
    (∀ x ∈ fromSorted 𝒜.carrier, (f.symm I Idim hℬ).map (f.map x) = x) ∧
      ∀ y ∈ fromSorted ℬ.carrier, f.map ((f.symm I Idim hℬ).map y) = y := by
  exact Classical.choose_spec
    (IntegrationTCVF.Section4.GammaDiamondChain.exists_inverse I Idim f.chain hℬ)

/-- A morphism of `μΓVF^◇[k]` maps the carrier bijectively onto the carrier. -/
theorem GammaDiamondHom.bijOn {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 ℬ : MuGammaVFObject M₀ S k} (f : GammaDiamondHom 𝒜 ℬ) :
    BijOn f.map (fromSorted 𝒜.carrier) (fromSorted ℬ.carrier) := by
  exact IntegrationTCVF.Section4.GammaDiamondChain.bijOn f.chain

/-- A morphism of `μΓVF^◇[k]` is a morphism of `μΓVF[k]` with the same map on its domain. -/
theorem GammaDiamondHom.exists_hom {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ}
    {𝒜 ℬ : MuGammaVFObject M₀ S k} (f : GammaDiamondHom 𝒜 ℬ) :
    ∃ Φ : 𝒜.Hom ℬ, ∀ x (hx : x ∈ Φ.toEssential.domain),
      ((Φ.toEssential.equiv ⟨x, hx⟩).val .vf, (Φ.toEssential.equiv ⟨x, hx⟩).val .rv) =
        f.map (x .vf, x .rv) := by
  rcases f with ⟨g, p⟩
  change ∃ Φ : 𝒜.Hom ℬ, ∀ x (hx : x ∈ Φ.toEssential.domain),
    ((Φ.toEssential.equiv ⟨x, hx⟩).val .vf, (Φ.toEssential.equiv ⟨x, hx⟩).val .rv) =
      g (x .vf, x .rv)
  induction p with
  | refl A _ => exact ⟨MuGammaVFObject.Hom.refl Idim A, fun _ _ => rfl⟩
  | @cons A B C g _ s _ ih =>
    obtain ⟨G, hG⟩ := ih
    let e := IntegrationTCVF.Section4.EssentialBijection.ofInjOn
      IntegrationTCVF.Section4.mem_fromSorted_iff IntegrationTCVF.Section4.mem_fromSorted_iff
      A.definable B.definable s.injOn s.image s.graph
    let F : A.Hom B := ⟨e, IntegrationTCVF.Section4.diamond_step_preserves Idim
      (signedValuation O hO.out) A.definable B.definable s.injOn s.image s.graph
      (fun x => (A.form x : WithZero (SignedValueGroup O)))
      (fun y => (B.form y : WithZero (SignedValueGroup O))) s.jacobian⟩
    refine ⟨F.comp Idim G, fun x hx => ?_⟩
    let y := (F.toEssential.equiv ⟨x, hx.1⟩).val
    have hy : y ∈ G.toEssential.domain := hx.2
    change ((G.toEssential.equiv ⟨y, hy⟩).val .vf, (G.toEssential.equiv ⟨y, hy⟩).val .rv) = _
    rw [hG]
    rfl

/-! ### Morphisms compared on the carriers -/

/-- Two composites of diamond steps are identified when their maps agree on the carrier. -/
def DiamondHom.setoid {S : SortedSubstructure M₀} {k : ℕ} (𝒜 ℬ : MuVFObject M₀ S k) :
    Setoid (IntegrationTCVF.Section4.DiamondHom 𝒜 ℬ) where
  r f g := EqOn f.map g.map (IntegrationTCVF.Section4.fromSorted 𝒜.carrier)
  iseqv := ⟨fun _ => eqOn_refl _ _, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- **Definition 4.26**: the morphisms of `μVF^◇[k]`, composites of diamond steps between proper
invariant objects, compared by their values on the carrier. -/
def DiamondMor {S : SortedSubstructure M₀} {k : ℕ} (𝒜 ℬ : MuVFObject M₀ S k) : Type u :=
  Quotient (IntegrationTCVF.Section4.DiamondHom.setoid 𝒜 ℬ)

/-- The morphism of `μVF^◇[k]` of a composite of diamond steps. -/
def DiamondMor.mk {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ : MuVFObject M₀ S k}
    (f : IntegrationTCVF.Section4.DiamondHom 𝒜 ℬ) : IntegrationTCVF.Section4.DiamondMor 𝒜 ℬ :=
  Quotient.mk _ f

/-- Morphisms of `μVF^◇[k]` are equal when their maps agree on the carrier. -/
theorem DiamondMor.ext {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ : MuVFObject M₀ S k}
    {f g : IntegrationTCVF.Section4.DiamondHom 𝒜 ℬ}
    (h : EqOn f.map g.map (IntegrationTCVF.Section4.fromSorted 𝒜.carrier)) :
    IntegrationTCVF.Section4.DiamondMor.mk f = IntegrationTCVF.Section4.DiamondMor.mk g :=
  Quotient.sound h

/-- The identity of a proper invariant object. -/
def DiamondMor.id {S : SortedSubstructure M₀} {k : ℕ} (𝒜 : MuVFObject M₀ S k)
    (h : IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject 𝒜) :
    IntegrationTCVF.Section4.DiamondMor 𝒜 𝒜 :=
  IntegrationTCVF.Section4.DiamondMor.mk (IntegrationTCVF.Section4.DiamondHom.id 𝒜 h)

/-- Composition of morphisms of `μVF^◇[k]`. -/
def DiamondMor.comp {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ 𝒞 : MuVFObject M₀ S k}
    (f : IntegrationTCVF.Section4.DiamondMor 𝒜 ℬ) (g : IntegrationTCVF.Section4.DiamondMor ℬ 𝒞) :
    IntegrationTCVF.Section4.DiamondMor 𝒜 𝒞 :=
  Quotient.map₂ IntegrationTCVF.Section4.DiamondHom.comp (by
    intro f₁ f₂ hf g₁ g₂ hg x hx
    change EqOn f₁.map f₂.map (IntegrationTCVF.Section4.fromSorted 𝒜.carrier) at hf
    change EqOn g₁.map g₂.map (IntegrationTCVF.Section4.fromSorted ℬ.carrier) at hg
    change g₁.map (f₁.map x) = g₂.map (f₂.map x)
    exact (hg ((IntegrationTCVF.Section4.DiamondHom.bijOn f₁).mapsTo hx)).trans
      (congrArg g₂.map (hf hx))) f g

/-- The inverse of a morphism of `μVF^◇[k]`. -/
def DiamondMor.symm {F : OrderedFieldTerms L}
    (I : IntegrationTCVF.Section4.CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ} {𝒜 ℬ : MuVFObject M₀ S k}
    (hℬ : IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject ℬ)
    (f : IntegrationTCVF.Section4.DiamondMor 𝒜 ℬ) : IntegrationTCVF.Section4.DiamondMor ℬ 𝒜 :=
  Quotient.map (IntegrationTCVF.Section4.DiamondHom.symm I Idim hℬ) (by
    intro f g h y hy
    change EqOn f.map g.map (IntegrationTCVF.Section4.fromSorted 𝒜.carrier) at h
    obtain ⟨x, hx, rfl⟩ := (IntegrationTCVF.Section4.DiamondHom.bijOn f).surjOn hy
    change (IntegrationTCVF.Section4.DiamondHom.symm I Idim hℬ f).map (f.map x) =
      (IntegrationTCVF.Section4.DiamondHom.symm I Idim hℬ g).map (f.map x)
    rw [(IntegrationTCVF.Section4.DiamondHom.symm_map I Idim hℬ f).1 x hx, h hx,
      (IntegrationTCVF.Section4.DiamondHom.symm_map I Idim hℬ g).1 x hx]) f

theorem DiamondMor.comp_mk {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ 𝒞 : MuVFObject M₀ S k}
    (f : IntegrationTCVF.Section4.DiamondHom 𝒜 ℬ) (g : IntegrationTCVF.Section4.DiamondHom ℬ 𝒞) :
    IntegrationTCVF.Section4.DiamondMor.comp (IntegrationTCVF.Section4.DiamondMor.mk f)
        (IntegrationTCVF.Section4.DiamondMor.mk g) =
      IntegrationTCVF.Section4.DiamondMor.mk (IntegrationTCVF.Section4.DiamondHom.comp f g) :=
  Quotient.map₂_mk IntegrationTCVF.Section4.DiamondHom.comp _ f g

theorem DiamondMor.comp_assoc {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 ℬ 𝒞 𝒟 : MuVFObject M₀ S k} (f : IntegrationTCVF.Section4.DiamondMor 𝒜 ℬ)
    (g : IntegrationTCVF.Section4.DiamondMor ℬ 𝒞) (h : IntegrationTCVF.Section4.DiamondMor 𝒞 𝒟) :
    IntegrationTCVF.Section4.DiamondMor.comp (IntegrationTCVF.Section4.DiamondMor.comp f g) h =
      IntegrationTCVF.Section4.DiamondMor.comp f
        (IntegrationTCVF.Section4.DiamondMor.comp g h) := by
  refine Quotient.inductionOn₃ f g h fun f g h => ?_
  exact IntegrationTCVF.Section4.DiamondMor.ext fun _ _ => rfl

theorem DiamondMor.id_comp {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ : MuVFObject M₀ S k}
    (h𝒜 : IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject 𝒜)
    (f : IntegrationTCVF.Section4.DiamondMor 𝒜 ℬ) :
    IntegrationTCVF.Section4.DiamondMor.comp
      (IntegrationTCVF.Section4.DiamondMor.id 𝒜 h𝒜) f = f := by
  refine Quotient.inductionOn f fun f => ?_
  exact IntegrationTCVF.Section4.DiamondMor.ext fun _ _ => rfl

theorem DiamondMor.comp_id {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ : MuVFObject M₀ S k}
    (hℬ : IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject ℬ)
    (f : IntegrationTCVF.Section4.DiamondMor 𝒜 ℬ) :
    IntegrationTCVF.Section4.DiamondMor.comp f
      (IntegrationTCVF.Section4.DiamondMor.id ℬ hℬ) = f := by
  refine Quotient.inductionOn f fun f => ?_
  exact IntegrationTCVF.Section4.DiamondMor.ext fun _ _ => rfl

theorem DiamondMor.comp_symm {F : OrderedFieldTerms L}
    (I : IntegrationTCVF.Section4.CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ} {𝒜 ℬ : MuVFObject M₀ S k}
    (h𝒜 : IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject 𝒜)
    (hℬ : IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject ℬ)
    (f : IntegrationTCVF.Section4.DiamondMor 𝒜 ℬ) :
    IntegrationTCVF.Section4.DiamondMor.comp f
        (IntegrationTCVF.Section4.DiamondMor.symm I Idim hℬ f) =
      IntegrationTCVF.Section4.DiamondMor.id 𝒜 h𝒜 := by
  refine Quotient.inductionOn f fun f => ?_
  exact IntegrationTCVF.Section4.DiamondMor.ext
    (IntegrationTCVF.Section4.DiamondHom.symm_map I Idim hℬ f).1

theorem DiamondMor.symm_comp {F : OrderedFieldTerms L}
    (I : IntegrationTCVF.Section4.CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ} {𝒜 ℬ : MuVFObject M₀ S k}
    (hℬ : IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject ℬ)
    (f : IntegrationTCVF.Section4.DiamondMor 𝒜 ℬ) :
    IntegrationTCVF.Section4.DiamondMor.comp (IntegrationTCVF.Section4.DiamondMor.symm I Idim hℬ f)
        f = IntegrationTCVF.Section4.DiamondMor.id ℬ hℬ := by
  refine Quotient.inductionOn f fun f => ?_
  exact IntegrationTCVF.Section4.DiamondMor.ext
    (IntegrationTCVF.Section4.DiamondHom.symm_map I Idim hℬ f).2

/-! ### Morphisms of `μΓVF^◇[k]` compared on the carriers -/

/-- Two composites of diamond steps are identified when their maps agree on the carrier. -/
def GammaDiamondHom.setoid {S : SortedSubstructure M₀} {k : ℕ} (𝒜 ℬ : MuGammaVFObject M₀ S k) :
    Setoid (IntegrationTCVF.Section4.GammaDiamondHom 𝒜 ℬ) where
  r f g := EqOn f.map g.map (IntegrationTCVF.Section4.fromSorted 𝒜.carrier)
  iseqv := ⟨fun _ => eqOn_refl _ _, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- **Definition 4.26**: the morphisms of `μΓVF^◇[k]`, composites of diamond steps between proper
invariant objects, compared by their values on the carrier. -/
def GammaDiamondMor {S : SortedSubstructure M₀} {k : ℕ} (𝒜 ℬ : MuGammaVFObject M₀ S k) : Type u :=
  Quotient (IntegrationTCVF.Section4.GammaDiamondHom.setoid 𝒜 ℬ)

/-- The morphism of `μΓVF^◇[k]` of a composite of diamond steps. -/
def GammaDiamondMor.mk {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ : MuGammaVFObject M₀ S k}
    (f : IntegrationTCVF.Section4.GammaDiamondHom 𝒜 ℬ) :
    IntegrationTCVF.Section4.GammaDiamondMor 𝒜 ℬ :=
  Quotient.mk _ f

/-- Morphisms of `μΓVF^◇[k]` are equal when their maps agree on the carrier. -/
theorem GammaDiamondMor.ext {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ : MuGammaVFObject M₀ S k}
    {f g : IntegrationTCVF.Section4.GammaDiamondHom 𝒜 ℬ}
    (h : EqOn f.map g.map (IntegrationTCVF.Section4.fromSorted 𝒜.carrier)) :
    IntegrationTCVF.Section4.GammaDiamondMor.mk f = IntegrationTCVF.Section4.GammaDiamondMor.mk g :=
  Quotient.sound h

/-- The identity of a proper invariant object. -/
def GammaDiamondMor.id {S : SortedSubstructure M₀} {k : ℕ} (𝒜 : MuGammaVFObject M₀ S k)
    (h : IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject 𝒜) :
    IntegrationTCVF.Section4.GammaDiamondMor 𝒜 𝒜 :=
  IntegrationTCVF.Section4.GammaDiamondMor.mk (IntegrationTCVF.Section4.GammaDiamondHom.id 𝒜 h)

/-- Composition of morphisms of `μΓVF^◇[k]`. -/
def GammaDiamondMor.comp {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ 𝒞 : MuGammaVFObject M₀ S k}
    (f : IntegrationTCVF.Section4.GammaDiamondMor 𝒜 ℬ)
    (g : IntegrationTCVF.Section4.GammaDiamondMor ℬ 𝒞) :
    IntegrationTCVF.Section4.GammaDiamondMor 𝒜 𝒞 :=
  Quotient.map₂ IntegrationTCVF.Section4.GammaDiamondHom.comp (by
    intro f₁ f₂ hf g₁ g₂ hg x hx
    change EqOn f₁.map f₂.map (IntegrationTCVF.Section4.fromSorted 𝒜.carrier) at hf
    change EqOn g₁.map g₂.map (IntegrationTCVF.Section4.fromSorted ℬ.carrier) at hg
    change g₁.map (f₁.map x) = g₂.map (f₂.map x)
    exact (hg ((IntegrationTCVF.Section4.GammaDiamondHom.bijOn f₁).mapsTo hx)).trans
      (congrArg g₂.map (hf hx))) f g

/-- The inverse of a morphism of `μΓVF^◇[k]`. -/
def GammaDiamondMor.symm {F : OrderedFieldTerms L}
    (I : IntegrationTCVF.Section4.CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ} {𝒜 ℬ : MuGammaVFObject M₀ S k}
    (hℬ : IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject ℬ)
    (f : IntegrationTCVF.Section4.GammaDiamondMor 𝒜 ℬ) :
    IntegrationTCVF.Section4.GammaDiamondMor ℬ 𝒜 :=
  Quotient.map (IntegrationTCVF.Section4.GammaDiamondHom.symm I Idim hℬ) (by
    intro f g h y hy
    change EqOn f.map g.map (IntegrationTCVF.Section4.fromSorted 𝒜.carrier) at h
    obtain ⟨x, hx, rfl⟩ := (IntegrationTCVF.Section4.GammaDiamondHom.bijOn f).surjOn hy
    change (IntegrationTCVF.Section4.GammaDiamondHom.symm I Idim hℬ f).map (f.map x) =
      (IntegrationTCVF.Section4.GammaDiamondHom.symm I Idim hℬ g).map (f.map x)
    rw [(IntegrationTCVF.Section4.GammaDiamondHom.symm_map I Idim hℬ f).1 x hx, h hx,
      (IntegrationTCVF.Section4.GammaDiamondHom.symm_map I Idim hℬ g).1 x hx]) f

theorem GammaDiamondMor.comp_mk {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ 𝒞 : MuGammaVFObject M₀ S k}
    (f : IntegrationTCVF.Section4.GammaDiamondHom 𝒜 ℬ)
    (g : IntegrationTCVF.Section4.GammaDiamondHom ℬ 𝒞) :
    IntegrationTCVF.Section4.GammaDiamondMor.comp (IntegrationTCVF.Section4.GammaDiamondMor.mk f)
        (IntegrationTCVF.Section4.GammaDiamondMor.mk g) =
      IntegrationTCVF.Section4.GammaDiamondMor.mk
        (IntegrationTCVF.Section4.GammaDiamondHom.comp f g) :=
  Quotient.map₂_mk IntegrationTCVF.Section4.GammaDiamondHom.comp _ f g

theorem GammaDiamondMor.comp_assoc {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 ℬ 𝒞 𝒟 : MuGammaVFObject M₀ S k} (f : IntegrationTCVF.Section4.GammaDiamondMor 𝒜 ℬ)
    (g : IntegrationTCVF.Section4.GammaDiamondMor ℬ 𝒞)
    (h : IntegrationTCVF.Section4.GammaDiamondMor 𝒞 𝒟) :
    IntegrationTCVF.Section4.GammaDiamondMor.comp
        (IntegrationTCVF.Section4.GammaDiamondMor.comp f g) h =
      IntegrationTCVF.Section4.GammaDiamondMor.comp f
        (IntegrationTCVF.Section4.GammaDiamondMor.comp g h) := by
  refine Quotient.inductionOn₃ f g h fun f g h => ?_
  exact IntegrationTCVF.Section4.GammaDiamondMor.ext fun _ _ => rfl

theorem GammaDiamondMor.id_comp {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ : MuGammaVFObject M₀ S k}
    (h𝒜 : IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject 𝒜)
    (f : IntegrationTCVF.Section4.GammaDiamondMor 𝒜 ℬ) :
    IntegrationTCVF.Section4.GammaDiamondMor.comp
      (IntegrationTCVF.Section4.GammaDiamondMor.id 𝒜 h𝒜) f = f := by
  refine Quotient.inductionOn f fun f => ?_
  exact IntegrationTCVF.Section4.GammaDiamondMor.ext fun _ _ => rfl

theorem GammaDiamondMor.comp_id {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ : MuGammaVFObject M₀ S k}
    (hℬ : IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject ℬ)
    (f : IntegrationTCVF.Section4.GammaDiamondMor 𝒜 ℬ) :
    IntegrationTCVF.Section4.GammaDiamondMor.comp f
      (IntegrationTCVF.Section4.GammaDiamondMor.id ℬ hℬ) = f := by
  refine Quotient.inductionOn f fun f => ?_
  exact IntegrationTCVF.Section4.GammaDiamondMor.ext fun _ _ => rfl

theorem GammaDiamondMor.comp_symm {F : OrderedFieldTerms L}
    (I : IntegrationTCVF.Section4.CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ} {𝒜 ℬ : MuGammaVFObject M₀ S k}
    (h𝒜 : IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject 𝒜)
    (hℬ : IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject ℬ)
    (f : IntegrationTCVF.Section4.GammaDiamondMor 𝒜 ℬ) :
    IntegrationTCVF.Section4.GammaDiamondMor.comp f
        (IntegrationTCVF.Section4.GammaDiamondMor.symm I Idim hℬ f) =
      IntegrationTCVF.Section4.GammaDiamondMor.id 𝒜 h𝒜 := by
  refine Quotient.inductionOn f fun f => ?_
  exact IntegrationTCVF.Section4.GammaDiamondMor.ext
    (IntegrationTCVF.Section4.GammaDiamondHom.symm_map I Idim hℬ f).1

theorem GammaDiamondMor.symm_comp {F : OrderedFieldTerms L}
    (I : IntegrationTCVF.Section4.CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ} {𝒜 ℬ : MuGammaVFObject M₀ S k}
    (hℬ : IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject ℬ)
    (f : IntegrationTCVF.Section4.GammaDiamondMor 𝒜 ℬ) :
    IntegrationTCVF.Section4.GammaDiamondMor.comp
      (IntegrationTCVF.Section4.GammaDiamondMor.symm I Idim hℬ f) f =
      IntegrationTCVF.Section4.GammaDiamondMor.id ℬ hℬ := by
  refine Quotient.inductionOn f fun f => ?_
  exact IntegrationTCVF.Section4.GammaDiamondMor.ext
    (IntegrationTCVF.Section4.GammaDiamondHom.symm_map I Idim hℬ f).2

end IntegrationTCVF.Section4

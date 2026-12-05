module

public import TCVFSection4.DiamondIsoLift
public import TCVFSection4.RelativelyUnaryChains
import TCVFSection4.LiftRegularLocus
import TCVFSection4.LiftSemigroup

/-!
# Lemma 4.24 · Lifts of morphisms of `μRV[k]`

For a morphism `F : U → V` of `μRV[k]`, `MuRVObject.lemma_4_24` gives an essential
`μVF[k]` morphism `Fs : μL U → μL V` and a total bijection `G` of the lifted carriers.
The `RV`-part of `G` is `F`, and `G` agrees with `Fs` on its domain. The chain
`MuVFObject.DiffUnaryChain` expresses `Fs` as a composite of differentiable relatively
unary morphisms up to the congruence of Remark 3.5. For a total lift with graph definable
over `S` on the whole source, see `MuRVObject.lemma_4_24_definable` in `LiftCompletion`.

If `U` and `V` have doubly bounded labels and coordinates, `MuRVObject.lemma_4_24_db` gives
a bijection with `RV`-part `F` that is a composite of differentiable diamond steps between
proper invariant objects on each of finitely many definable pieces. The class versions are
`MuRVObject.lpcls_lift_eq` and `MuRVObject.diamond_lpcls_lift_eq`.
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

/-- A morphism of `μVF[k]` is differentiable when it is regular (Section 3's `IsRegularAt`: locally
constant `RV`-part and strict partial derivatives of the field part) at every point of its
domain. -/
def MuVFObject.Hom.IsDifferentiable {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 ℬ : MuVFObject M₀ S k} (f : 𝒜.Hom ℬ) : Prop :=
  ∀ x, f.toEssential.IsRegularAt x

/-- Composites of differentiable relatively unary morphisms of `μVF[k]` (Definition 4.21), up to
the congruence of Remark 3.5. -/
inductive MuVFObject.DiffUnaryChain {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ} :
    (𝒜 ℬ : MuVFObject M₀ S k) → 𝒜.Hom ℬ → Prop
  | step {𝒜 ℬ : MuVFObject M₀ S k} (F : 𝒜.Hom ℬ)
      (hu : EssentialBijection.IsRelativelyUnary F.toEssential)
      (hd : IntegrationTCVF.Section4.MuVFObject.Hom.IsDifferentiable F) :
      MuVFObject.DiffUnaryChain I 𝒜 ℬ F
  | comp {𝒜 ℬ 𝒞 : MuVFObject M₀ S k} {F : 𝒜.Hom ℬ} {G : ℬ.Hom 𝒞} :
      MuVFObject.DiffUnaryChain I 𝒜 ℬ F → MuVFObject.DiffUnaryChain I ℬ 𝒞 G →
        MuVFObject.DiffUnaryChain I 𝒜 𝒞 (MuVFObject.Hom.comp I F G)
  | congr {𝒜 ℬ : MuVFObject M₀ S k} {F G : 𝒜.Hom ℬ} :
      MuVFObject.DiffUnaryChain I 𝒜 ℬ F → F.toEssential.Congruent G.toEssential →
        MuVFObject.DiffUnaryChain I 𝒜 ℬ G

/-- A diamond step is differentiable when its `VF`-fibers have strict partial derivatives at every
point. -/
def DiamondStep.IsDifferentiable {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 ℬ : MuVFObject M₀ S k}
    (f : DiamondStep 𝒜 ℬ) : Prop :=
  ∀ x ∈ fromSorted 𝒜.carrier, ∃ D : Matrix (Fin k) (Fin k) K,
    HasStrictPartialsAt (fiberMap f.map x.2) x.1 D

/-- Composites of differentiable diamond steps between proper invariant objects, recording the
composite map. -/
inductive DiamondPath {S : SortedSubstructure M₀} {k : ℕ} :
    (𝒜 ℬ : MuVFObject M₀ S k) →
      ((Fin k → K) × (Fin 𝒜.rvArity → RV0 O) →
        (Fin k → K) × (Fin ℬ.rvArity → RV0 O)) → Prop
  | refl (𝒜 : MuVFObject M₀ S k) (h : MuVFObject.IsProperInvariantObject 𝒜) :
      DiamondPath 𝒜 𝒜 id
  | cons {𝒜 ℬ 𝒞 : MuVFObject M₀ S k}
      {g : (Fin k → K) × (Fin ℬ.rvArity → RV0 O) →
        (Fin k → K) × (Fin 𝒞.rvArity → RV0 O)}
      (h : MuVFObject.IsProperInvariantObject 𝒜) (s : DiamondStep 𝒜 ℬ)
      (hd : s.IsDifferentiable)
      (p : DiamondPath ℬ 𝒞 g) : DiamondPath 𝒜 𝒞 (g ∘ s.map)

local notation "μL" => IntegrationTCVF.Section4.MuRVObject.lift

/-- Composing morphisms defined everywhere gives a morphism defined everywhere. -/
private theorem comp_full_carriers {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ}
    {A B C : MuVFObject M₀ S k} (f : A.Hom B) (g : B.Hom C)
    (hfd : f.toEssential.domain = A.carrier) (hfr : f.toEssential.range = B.carrier)
    (hgd : g.toEssential.domain = B.carrier) (hgr : g.toEssential.range = C.carrier) :
    let h := IntegrationTCVF.Section3.MuVFObject.Hom.comp Idim f g
    h.toEssential.domain = A.carrier ∧ h.toEssential.range = C.carrier := by
  intro h
  constructor
  · refine Set.Subset.antisymm h.toEssential.domain_subset ?_
    intro x hx
    have hxf : x ∈ f.toEssential.domain := hfd.symm ▸ hx
    have hy := f.toEssential.range_subset (f.toEssential.equiv ⟨x, hxf⟩).property
    exact ⟨hxf, hgd.symm ▸ hy⟩
  · refine Set.Subset.antisymm h.toEssential.range_subset ?_
    intro z hz
    have hzg : z ∈ g.toEssential.range := hgr.symm ▸ hz
    have hy := g.toEssential.domain_subset (g.toEssential.equiv.symm ⟨z, hzg⟩).property
    exact ⟨hzg, hfr.symm ▸ hy⟩

/-- A morphism on full carriers gives a bijection in field and tag coordinates. -/
private theorem full_carriers_bijOn {S : SortedSubstructure M₀} {k : ℕ}
    {A B : MuVFObject M₀ S k} (f : A.Hom B)
    (hd : f.toEssential.domain = A.carrier) (hr : f.toEssential.range = B.carrier) :
    ∃ g : (Fin k → K) × (Fin A.rvArity → RV0 O) → (Fin k → K) × (Fin B.rvArity → RV0 O),
      BijOn g (IntegrationTCVF.Section4.fromSorted A.carrier)
        (IntegrationTCVF.Section4.fromSorted B.carrier) ∧
      ∀ x (hx : x ∈ f.toEssential.domain),
        g (x .vf, x .rv) =
          ((f.toEssential.equiv ⟨x, hx⟩).val .vf, (f.toEssential.equiv ⟨x, hx⟩).val .rv) := by
  classical
  let eA := IntegrationTCVF.Section4.sortedEquiv
    (IntegrationTCVF.Section4.mem_fromSorted_iff (D := A.carrier))
  let eB := IntegrationTCVF.Section4.sortedEquiv
    (IntegrationTCVF.Section4.mem_fromSorted_iff (D := B.carrier))
  let e := eA.symm.trans ((Set.equivOfEq hd.symm).trans
    (f.toEssential.equiv.trans ((Set.equivOfEq hr).trans eB)))
  let g (x : (Fin k → K) × (Fin A.rvArity → RV0 O)) :=
    if hx : x ∈ IntegrationTCVF.Section4.fromSorted A.carrier then (e ⟨x, hx⟩).val
    else (0, 0)
  have hg x (hx : x ∈ IntegrationTCVF.Section4.fromSorted A.carrier) :
      g x = (e ⟨x, hx⟩).val := dite_eq_left hx
  refine ⟨g, ⟨fun x hx => hg x hx ▸ (e ⟨x, hx⟩).property, ?_, ?_⟩, ?_⟩
  · intro x hx y hy he
    rw [hg x hx, hg y hy] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  · intro y hy
    obtain ⟨x, he⟩ := e.surjective ⟨y, hy⟩
    exact ⟨x.val, x.property, (hg x.val x.property).trans (congrArg Subtype.val he)⟩
  · intro x hx
    have hx' := (IntegrationTCVF.Section4.mem_fromSorted_iff x).mp (hd ▸ hx)
    rw [hg _ hx']
    have he : (Set.equivOfEq hd.symm) (eA.symm ⟨(x .vf, x .rv), hx'⟩) =
        (⟨x, hx⟩ : f.toEssential.domain) := Subtype.ext (mixedPoint_eta x)
    change ((f.toEssential.equiv _).val .vf, (f.toEssential.equiv _).val .rv) = _
    rw [he]

/-- Replace injective tags by their labels, apply the lift, and recover the target tags. -/
private theorem exists_lift_of_injective_labels {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) {k : ℕ} {U V : MuRVObject M₀ S k}
    (hU : Function.Injective U.label) (hV : Function.Injective V.label) (Φ : U.Hom V)
    (g : (μL (IntegrationTCVF.Section4.rvImageObject U hU)).Hom
      (μL (IntegrationTCVF.Section4.rvImageObject V hV)))
    (hg : ∀ (x : g.toEssential.domain) (u : U.carrier), x.val .rv = U.label u →
      (g.toEssential.equiv x).val .rv = V.label (Φ.toEquiv u))
    (hgd : g.toEssential.domain = (μL (IntegrationTCVF.Section4.rvImageObject U hU)).carrier)
    (hgr : g.toEssential.range = (μL (IntegrationTCVF.Section4.rvImageObject V hV)).carrier) :
    ∃ f : (μL U).Hom (μL V), (∀ x (hx : x ∈ f.toEssential.domain),
      ∃ hu : x .rv ∈ U.carrier,
        (f.toEssential.equiv ⟨x, hx⟩).val .rv = (Φ.toEquiv ⟨x .rv, hu⟩).val) ∧
      f.toEssential.domain = (μL U).carrier ∧ f.toEssential.range = (μL V).carrier := by
  obtain ⟨a, ha, had, har⟩ :=
    IntegrationTCVF.Section4.exists_total_lift_rvImageObject_hom Idim U hU
  obtain ⟨b, hb, hbd, hbr⟩ :=
    IntegrationTCVF.Section4.exists_total_lift_rvImageObject_hom Idim V hV
  let ab := IntegrationTCVF.Section3.MuVFObject.Hom.comp Idim a g
  let b' := IntegrationTCVF.Section3.MuVFObject.Hom.symm Idim b
  let f := IntegrationTCVF.Section3.MuVFObject.Hom.comp Idim ab b'
  obtain ⟨habd, habr⟩ :=
    IntegrationTCVF.Section4.comp_full_carriers Idim a g had har hgd hgr
  obtain ⟨hfd, hfr⟩ :=
    IntegrationTCVF.Section4.comp_full_carriers Idim ab b' habd habr hbr hbd
  refine ⟨f, fun x hx => ?_, hfd, hfr⟩
  let x₀ : a.toEssential.domain := ⟨x, hx.1.1⟩
  let x₁ : g.toEssential.domain := ⟨(a.toEssential.equiv x₀).val, hx.1.2⟩
  let x₂ : b.toEssential.range := ⟨(g.toEssential.equiv x₁).val, hx.2⟩
  let y := b.toEssential.equiv.symm x₂
  obtain ⟨hu, hlu⟩ := (IntegrationTCVF.Section4.MuRVObject.mem_lift_iff U x).mp
    (a.toEssential.domain_subset x₀.property)
  obtain ⟨hv, hlv⟩ := (IntegrationTCVF.Section4.MuRVObject.mem_lift_iff V y.val).mp
    (b.toEssential.domain_subset y.property)
  have h₁ : x₁.val .rv = U.label ⟨x .rv, hu⟩ :=
    (congrFun (ha x₀) .rv).trans hlu.symm
  have h₂ : (g.toEssential.equiv x₁).val = (b.toEssential.equiv y).val :=
    congrArg Subtype.val (b.toEssential.equiv.apply_symm_apply x₂).symm
  have hy : V.label ⟨y.val .rv, hv⟩ = V.label (Φ.toEquiv ⟨x .rv, hu⟩) :=
    hlv.trans (((congrFun (hb y) .rv).symm.trans (congrFun h₂ .rv).symm).trans (hg x₁ _ h₁))
  exact ⟨hu, congrArg Subtype.val (hV hy)⟩

/-- Relatively unary steps can be restricted to regular domains within their congruence class. -/
private theorem diffUnaryChain_of_unaryChain {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (Idim : MuVFInputs S) {k : ℕ} {A B : MuVFObject M₀ S k} {f : A.Hom B}
    (h : IntegrationTCVF.Section4.MuVFObject.UnaryChain Idim A B f) :
    IntegrationTCVF.Section4.MuVFObject.DiffUnaryChain Idim A B f := by
  induction h with
  | step g hg =>
    obtain ⟨g', hcongr, hreg, hrestrict⟩ :=
      IntegrationTCVF.Section4.MuVFObject.Hom.exists_regular_restriction hF Idim g
    refine .congr (.step g' ?_ hreg) hcongr
    rcases hg with ⟨i, hi⟩ | hfixed
    · refine Or.inl ⟨i, fun x j hj => ?_⟩
      obtain ⟨y, hxy, hgy⟩ := hrestrict x
      rw [hxy, hgy]
      exact hi y j hj
    · refine Or.inr fun x => ?_
      obtain ⟨y, hxy, hgy⟩ := hrestrict x
      rw [hxy, hgy]
      exact hfixed y
  | comp _ _ hf hg => exact .comp hf hg
  | congr _ hfg hf => exact .congr hf hfg

/-- **Lemma 4.24.** For a morphism `F : U → V` of `μRV[k]` there is an essential morphism
`Fs : μL U → μL V` whose `RV`-part agrees with `F` on its domain and which admits a
differentiable relatively unary chain up to the congruence of Remark 3.5. There is also a
total bijection `G` of the lifted carriers with `RV`-part `F` agreeing with `Fs` on its
domain. The definable total lift is given by `MuRVObject.lemma_4_24_definable`. -/
theorem MuRVObject.lemma_4_24 {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) {k : ℕ}
    {U V : MuRVObject M₀ S k} (Φ : U.Hom V) :
    ∃ Fs : (MuRVObject.lift U).Hom (MuRVObject.lift V),
      (∀ x (hx : x ∈ Fs.toEssential.domain), ∃ hu : x .rv ∈ U.carrier,
        (Fs.toEssential.equiv ⟨x, hx⟩).val .rv = (Φ.toEquiv ⟨x .rv, hu⟩).val) ∧
      IntegrationTCVF.Section4.MuVFObject.DiffUnaryChain Idim (MuRVObject.lift U)
        (MuRVObject.lift V) Fs ∧
      ∃ G : (Fin k → K) × (Fin U.arity → RV0 O) → (Fin k → K) × (Fin V.arity → RV0 O),
        BijOn G (fromSorted (MuRVObject.lift U).carrier) (fromSorted (MuRVObject.lift V).carrier) ∧
        (∀ x ∈ (MuRVObject.lift U).carrier, ∃ hu : x .rv ∈ U.carrier,
          (G (x .vf, x .rv)).2 = (Φ.toEquiv ⟨x .rv, hu⟩).val) ∧
        ∀ x (hx : x ∈ Fs.toEssential.domain),
          ((Fs.toEssential.equiv ⟨x, hx⟩).val .vf, (Fs.toEssential.equiv ⟨x, hx⟩).val .rv) =
            G (x .vf, x .rv) := by
  classical
  have sat : RVCountableSaturation S :=
    IntegrationTCVF.Section4.MuVFInputs.rvCountableSaturation Idim
  let Γ := IntegrationTCVF.Section4.gammaHomOfRV Φ
  let φ := IntegrationTCVF.Section4.rvHomMap Φ
  obtain ⟨n, m, A, hA, hAd, hAc, hBd, hBc, hAl, hBl⟩ :=
    IntegrationTCVF.Section4.exists_paired_label_partition sat Γ
  let B (i : Fin n × Fin m) := homImage Γ (A i)
  have hAU (i) : A i ⊆ U.carrier := hAc ▸ subset_iUnion A i
  have hB (i) : isRVSet M₀ S (B i) := isRVSet_homImage Γ (hA i)
  have hBV (i) : B i ⊆ V.carrier := homImage_subset Γ (A i)
  have pieces (i) : ∃ f : (μL (U.restrict (A i) (hA i) (hAU i))).Hom
        (μL (V.restrict (B i) (hB i) (hBV i))),
      (∀ x : f.toEssential.domain, (f.toEssential.equiv x).val .rv = φ (x.val .rv)) ∧
      f.toEssential.domain = (μL (U.restrict (A i) (hA i) (hAU i))).carrier ∧
      f.toEssential.range = (μL (V.restrict (B i) (hB i) (hBV i))).carrier := by
    let UA := U.restrict (A i) (hA i) (hAU i)
    let VB := V.restrict (B i) (hB i) (hBV i)
    have hUA : Function.Injective UA.label :=
      IntegrationTCVF.Section4.restrict_label_injective U.toRVObject
        (hA := hA i) (hsub := hAU i) (hAl i)
    have hVB : Function.Injective VB.label :=
      IntegrationTCVF.Section4.restrict_label_injective V.toRVObject
        (hA := hB i) (hsub := hBV i) (hBl i)
    obtain ⟨G, hG⟩ := IntegrationTCVF.Section4.MuRVObject.exists_hom_restrict_of_injective
      laws sat tsmooth T separate Φ (A i) (hA i) (hAU i) hUA
    obtain ⟨Ψ, hΨ⟩ :=
      IntegrationTCVF.Section4.exists_rvImageObject_hom laws sat UA VB hUA hVB G
    obtain ⟨g, hg, hgd, hgr⟩ := IntegrationTCVF.Section4.MuRVObject.Hom.existsTotalLiftOfSet
      Idim Pin Lin laws tsmooth T separate rdi hF Ψ
    have hlift (x : g.toEssential.domain) (u : UA.carrier) (hx : x.val .rv = UA.label u) :
        (g.toEssential.equiv x).val .rv = VB.label (G.toEquiv u) := by
      have ht : x.val .rv ∈ (IntegrationTCVF.Section4.rvImageObject UA hUA).carrier :=
        hx.symm ▸ mem_range_self u
      have hu : (⟨x.val .rv, ht⟩ : (IntegrationTCVF.Section4.rvImageObject UA hUA).carrier) =
          ⟨UA.label u, mem_range_self u⟩ := Subtype.ext hx
      refine (hg x).trans ((IntegrationTCVF.Section4.rvHomMap_of_mem Ψ ht).trans ?_)
      exact (congrArg (fun t => (Ψ.toEquiv t).val) hu).trans (hΨ u)
    obtain ⟨f, hf, hfd, hfr⟩ :=
      IntegrationTCVF.Section4.exists_lift_of_injective_labels Idim hUA hVB G g hlift hgd hgr
    refine ⟨f, fun x => ?_, hfd, hfr⟩
    obtain ⟨hu, he⟩ := hf x.val x.property
    exact he.trans ((hG (x.val .rv) hu).trans
      (IntegrationTCVF.Section4.rvHomMap_of_mem Φ (hAU i hu)).symm)
  choose f hf hfd hfr using pieces
  obtain ⟨Fs, hFs, hFsd, hFsr⟩ := IntegrationTCVF.Section4.MuRVObject.exists_gluedTotalLiftHom Idim
    hA hB hAU hBV hAd hBd hAc hBc φ f hf hfd hfr
  have htag x (hx : x ∈ Fs.toEssential.domain) : ∃ hu : x .rv ∈ U.carrier,
      (Fs.toEssential.equiv ⟨x, hx⟩).val .rv = (Φ.toEquiv ⟨x .rv, hu⟩).val := by
    obtain ⟨hu, _⟩ := (IntegrationTCVF.Section4.MuRVObject.mem_lift_iff U x).mp
      (Fs.toEssential.domain_subset hx)
    exact ⟨hu, (hFs ⟨x, hx⟩).trans (IntegrationTCVF.Section4.rvHomMap_of_mem Φ hu)⟩
  obtain ⟨G, hG, hEq⟩ := IntegrationTCVF.Section4.full_carriers_bijOn Fs hFsd hFsr
  refine ⟨Fs, htag, IntegrationTCVF.Section4.diffUnaryChain_of_unaryChain hF Idim
    (IntegrationTCVF.Section4.lemma_4_22_muVF hF Idim Pin Fs), G, hG, ?_,
    fun x hx => (hEq x hx).symm⟩
  intro x hx
  have hx' : x ∈ Fs.toEssential.domain := hFsd.symm ▸ hx
  obtain ⟨hu, he⟩ := htag x hx'
  exact ⟨hu, (congrArg Prod.snd (hEq x hx')).trans he⟩

local notation "Point[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)

private theorem diamondPath_of_regular {S : SortedSubstructure M₀} {k : ℕ}
    {A B : MuVFObject M₀ S k}
    {g : Point[k, A.rvArity] → Point[k, B.rvArity]}
    (h : IntegrationTCVF.Section4.RegularDiamondPath A B g) : DiamondPath A B g := by
  induction h with
  | refl A hA => exact .refl A hA
  | cons hA s hs _ ih => exact .cons hA s hs ih

private theorem diamondPath_of_source_eq {S : SortedSubstructure M₀} {k : ℕ}
    {A A' B : MuVFObject M₀ S k} (h : A = A')
    {g : Point[k, A'.rvArity] → Point[k, B.rvArity]} (p : DiamondPath A' B g) :
    DiamondPath A B (fun x => g (x.1, fun i =>
      x.2 (Fin.cast (congrArg MuVFObject.rvArity h).symm i))) := by
  subst A'
  exact p

/-- **Lemma 4.24, doubly bounded case.** If `U` and `V` have doubly bounded labels and coordinates,
every morphism `F : U → V` of `μRV[k]` has a lift `F♯ : L U → L V` (a bijection whose
`RV`-part is `F`) that is given on finitely many disjoint definable pieces covering `L U` by
composites of differentiable diamond steps (continuous, proper covariant, relatively unary)
between proper invariant objects, ending at the restriction of `μL V` to the image of the piece. -/
theorem MuRVObject.lemma_4_24_db {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {k : ℕ} {U V : MuRVObject M₀ S k} (hU : MuRVObject.IsDoublyBounded U)
    (hV : MuRVObject.IsDoublyBounded V) (hUc : IsDoublyBoundedRV O U.carrier)
    (hVc : IsDoublyBoundedRV O V.carrier) (Φ : U.Hom V) :
    ∃ Fs : (Fin k → K) × (Fin U.arity → RV0 O) → (Fin k → K) × (Fin V.arity → RV0 O),
      BijOn Fs (fromSorted (MuRVObject.lift U).carrier) (fromSorted (MuRVObject.lift V).carrier) ∧
      (∀ x ∈ (MuRVObject.lift U).carrier, ∃ hu : x .rv ∈ U.carrier,
        (Fs (x .vf, x .rv)).2 = (Φ.toEquiv ⟨x .rv, hu⟩).val) ∧
      ∃ (ι : Type) (_ : Finite ι)
        (D : ι → Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin U.arity))))
        (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i))
        (hDU : ∀ i, D i ⊆ (MuRVObject.lift U).carrier),
        Pairwise (Function.onFun Disjoint D) ∧ (⋃ i, D i) = (MuRVObject.lift U).carrier ∧
        ∀ i, ∃ (ℬ : MuVFObject M₀ S k) (hB : ℬ.rvArity = V.arity)
          (g : (Fin k → K) × (Fin U.arity → RV0 O) →
            (Fin k → K) × (Fin ℬ.rvArity → RV0 O)),
          DiamondPath (MuVFObject.restrict (MuRVObject.lift U) (D i) (hD i) (hDU i)) ℬ g ∧
          (∀ x ∈ fromSorted (D i), Fs x = ((g x).1, fun j => (g x).2 (Fin.cast hB.symm j))) ∧
          (fun y : (Fin k → K) × (Fin ℬ.rvArity → RV0 O) =>
              (y.1, fun j => y.2 (Fin.cast hB.symm j))) '' fromSorted ℬ.carrier =
            Fs '' fromSorted (D i) ∧
          ∀ y ∈ fromSorted ℬ.carrier, MuVFObject.formExt ℬ y =
            MuVFObject.formExt (MuRVObject.lift V) (y.1, fun j => y.2 (Fin.cast hB.symm j)) := by
  classical
  let φ := IntegrationTCVF.Section4.rvHomMap Φ
  have hφ := IntegrationTCVF.Section4.rvHomMap_bijOn Φ
  have paths := IntegrationTCVF.Section4.MuRVObject.exists_regularDiamond_lift_partition
    I Idim Pin Lin laws tsmooth T separate rdi U V hU hV hUc hVc Φ
  obtain ⟨ι, hι, Q, hQ, hQU, hR, hRV, hQd, hQc, hpaths⟩ := paths
  choose g hp htag using hpaths
  let D := IntegrationTCVF.Section4.liftAbove U ∘ Q
  let B (i : ι) := μL (V.restrict (φ '' Q i) (hR i) (hRV i))
  have hD (i) := IntegrationTCVF.Section4.sortedDefinableOver_liftAbove U (hQ i)
  have hDU (i : ι) : D i ⊆ (μL U).carrier := fun _ hx => hx.1
  have hDd : Pairwise (Function.onFun Disjoint D) :=
    fun _ _ hij => disjoint_left.mpr fun _ hx hy => disjoint_left.mp (hQd hij) hx.2 hy.2
  have hDc : ⋃ i, D i = (μL U).carrier := by
    refine Subset.antisymm (iUnion_subset hDU) fun x hx => ?_
    obtain ⟨hu, _⟩ := (IntegrationTCVF.Section4.MuRVObject.mem_lift_iff U x).mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hQc ▸ hu)
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  have hpiece (i) : D i = (μL (U.restrict (Q i) (hQ i) (hQU i))).carrier :=
    IntegrationTCVF.Section4.liftAbove_eq_restrictTags_carrier U.toRVObject (hQ i) (hQU i)
  have hb (i) : BijOn (g i) (fromSorted (D i)) (fromSorted (B i).carrier) := by
    rw [hpiece i]
    exact IntegrationTCVF.Section4.RegularDiamondPath.bijOn (hp i)
  have htag' (i) (x) (hx : x ∈ fromSorted (D i)) : (g i x).2 = φ x.2 :=
    htag i x (hpiece i ▸ hx)
  have existsPiece x (hx : x ∈ fromSorted (μL U).carrier) :
      ∃ i, x ∈ fromSorted (D i) := by
    have hx' : mixedPoint x.1 x.2 ∈ ⋃ i, D i := hDc.symm ▸ hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    exact ⟨i, hi⟩
  let Fs (x : Point[k, U.arity]) : Point[k, V.arity] :=
    if hx : x ∈ fromSorted (μL U).carrier then
    g (existsPiece x hx).choose x else (0, 0)
  have hFs (i) (x) (hx : x ∈ fromSorted (D i)) : Fs x = g i x := by
    have hxU : x ∈ fromSorted (μL U).carrier := hDU i hx
    rw [show Fs x = g (existsPiece x hxU).choose x from dite_eq_left hxU]
    have hi : (existsPiece x hxU).choose = i := by
      by_contra hne
      exact disjoint_left.mp (hDd hne) (existsPiece x hxU).choose_spec hx
    rw [hi]
  have hbr (i) : fromSorted (B i).carrier ⊆ fromSorted (μL V).carrier :=
    fun y hy => by
      change mixedPoint y.1 y.2 ∈ (μL V).carrier
      obtain ⟨ht, he⟩ := (IntegrationTCVF.Section4.MuRVObject.mem_lift_iff _ _).mp hy
      exact (IntegrationTCVF.Section4.MuRVObject.mem_lift_iff _ _).mpr ⟨hRV i ht, he⟩
  refine ⟨Fs, ⟨?_, ?_, ?_⟩, ?_, ι, hι, D, hD, hDU, hDd, hDc, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := existsPiece x hx
    rw [hFs i x hi]
    exact hbr i ((hb i).mapsTo hi)
  · intro x hx y hy hxy
    obtain ⟨i, hi⟩ := existsPiece x hx
    obtain ⟨j, hj⟩ := existsPiece y hy
    rw [hFs i x hi, hFs j y hj] at hxy
    have he := (htag' i x hi).symm.trans ((congrArg Prod.snd hxy).trans (htag' j y hj))
    have hTags := hφ.injOn (hQU i hi.2) (hQU j hj.2) he
    have hij : i = j := by
      by_contra hne
      exact disjoint_left.mp (hQd hne) hi.2 (hTags.symm ▸ hj.2)
    subst j
    exact (hb i).injOn hi hj hxy
  · intro y hy
    obtain ⟨hv, he⟩ := (IntegrationTCVF.Section4.MuRVObject.mem_lift_iff V _).mp hy
    obtain ⟨u, hu, huv⟩ := hφ.surjOn hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hQc ▸ hu)
    have ht : y.2 ∈ φ '' Q i := ⟨u, hi, huv⟩
    have hyB : y ∈ fromSorted (B i).carrier :=
      (IntegrationTCVF.Section4.MuRVObject.mem_lift_iff _ _).mpr ⟨ht, he⟩
    obtain ⟨x, hx, hxy⟩ := (hb i).surjOn hyB
    exact ⟨x, hDU i hx, (hFs i x hx).trans hxy⟩
  · intro x hx
    obtain ⟨hu, _⟩ := (IntegrationTCVF.Section4.MuRVObject.mem_lift_iff U x).mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hQc ▸ hu)
    have hxi : (x .vf, x .rv) ∈ fromSorted (D i) :=
      (IntegrationTCVF.Section4.mem_fromSorted_iff x).mp ⟨hx, hi⟩
    refine ⟨hu, (congrArg Prod.snd (hFs i _ hxi)).trans ?_⟩
    exact (htag' i _ hxi).trans (IntegrationTCVF.Section4.rvHomMap_of_mem Φ hu)
  · intro i
    refine ⟨B i, rfl, g i, ?_, hFs i, ?_, ?_⟩
    · exact diamondPath_of_source_eq
        (IntegrationTCVF.Section4.MuRVObject.restrict_lift_eq U (hQ i) (hQU i))
        (diamondPath_of_regular (hp i))
    · change id '' fromSorted (B i).carrier = Fs '' fromSorted (D i)
      rw [image_id]
      exact ((hb i).image_eq).symm.trans (image_congr (hFs i)).symm
    · rintro ⟨a, t⟩ hy
      change IntegrationTCVF.Section4.MuVFObject.formExt (B i) (a, t) =
        IntegrationTCVF.Section4.MuVFObject.formExt (μL V) (a, t)
      have ht := hbr i hy
      calc
        _ = (B i).form ⟨mixedPoint a t, hy⟩ :=
          IntegrationTCVF.Section4.MuVFObject.formExt_of_mem _ hy
        _ = (μL V).form ⟨mixedPoint a t, ht⟩ := by
          change V.form _ = V.form _
          apply congrArg V.form
          exact Subtype.ext ((ObjectLift.tag_val _ _).trans
            (ObjectLift.tag_val V.toRVObject ⟨mixedPoint a t, ht⟩).symm)
        _ = _ := (IntegrationTCVF.Section4.MuVFObject.formExt_of_mem _ ht).symm

end IntegrationTCVF.Section4

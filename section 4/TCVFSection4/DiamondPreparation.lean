module

public import TCVFSection4.DiamondCategories
public import TCVFSection4.Proposition413
public import TCVFSection4.LiftSurjective

/-!
# Lemma 4.18, the proper part

For a finite disjoint family of definable subsets `A_i` of a `μVF[k]` object `(A, ω)`, suppose
each restriction `(A_i, ω)` is proper invariant. Then `MuVFObject.exists_proper_lift_pieces`
gives objects `U_i` of `μRV^db[k]` with doubly bounded coordinates, isomorphisms
`(A_i, ω) ≅ μL U_i`, and equal classes in `K₊ μVF^◇[k]`. The proof applies Proposition 4.13 to
the form graphs `A_{iω}` and the complement of their union in its `RV`-hull.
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

variable {F : OrderedFieldTerms L}

local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)
local notation "Pairs[" k ", " r "]" => Set ((Fin k → K) × (Fin r → RV0 O))

/-- A unary proper covariant bijection with Jacobian one and preserved forms is a diamond step. -/
private def diamondStepOfJacobianOne {S : SortedSubstructure M₀} {k : ℕ}
    {A B : MuVFObject M₀ S k}
    {f : (Fin k → K) × (Fin A.rvArity → RV0 O) → (Fin k → K) × (Fin B.rvArity → RV0 O)}
    (hunary : IsUnaryStepOn (fromSorted A.carrier) f)
    (hinj : InjOn f (fromSorted A.carrier))
    (himage : f '' fromSorted A.carrier = fromSorted B.carrier)
    (hgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A.carrier) f))
    (hcont : ∀ s s', ContinuousOn (fiberMap f s) (fiberDom (fromSorted A.carrier) f s s'))
    (hcov : IsProperCovariant (L := L) O P (fromSorted A.carrier) f)
    (hjac : ∀ x ∈ fromSorted A.carrier, ∀ J : K,
      HasVFJacobianAt (fun a => (f (a, x.2)).1) x.1 J → J = 1)
    (hform : ∀ x ∈ fromSorted A.carrier, MuVFObject.formExt A x = MuVFObject.formExt B (f x)) :
    DiamondStep A B where
  map := f
  unary := hunary
  injOn := hinj
  image := himage
  graph := hgraph
  cont := hcont
  covariant := hcov
  jacobian := by
    refine ⟨∅, sortedDefinableOver_empty, vfDimLT_empty k, fun x hx _ J hJ => ?_⟩
    have hx' := (mem_fromSorted_iff x).mp hx
    rw [hjac _ hx' J hJ, map_one, mul_one (MuVFObject.formExt B (f (x .vf, x .rv)))]
    exact hform _ hx'

/-- A proper covariant bijection fixing the field coordinates and preserving forms is a step. -/
private def diamondStepOfFieldFixed {S : SortedSubstructure M₀} {k : ℕ}
    {A B : MuVFObject M₀ S k}
    {f : (Fin k → K) × (Fin A.rvArity → RV0 O) → (Fin k → K) × (Fin B.rvArity → RV0 O)}
    (hfixed : ∀ x, (f x).1 = x.1)
    (hinj : InjOn f (fromSorted A.carrier))
    (himage : f '' fromSorted A.carrier = fromSorted B.carrier)
    (hgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A.carrier) f))
    (hcov : IsProperCovariant (L := L) O P (fromSorted A.carrier) f)
    (hform : ∀ x ∈ fromSorted A.carrier, MuVFObject.formExt A x = MuVFObject.formExt B (f x)) :
    DiamondStep A B :=
  diamondStepOfJacobianOne (Or.inr fun x _ => hfixed x) hinj himage hgraph
    (fun _ _ => continuousOn_id.congr fun a _ => hfixed (a, _)) hcov
    (fun x _ _ hJ => jacobian_eq_one_of_eqOn_id isOpen_univ (mem_univ x.1)
      (fun a _ => hfixed (a, x.2)) hJ) hform

/-- The extension by zero of a volume form has a definable graph with parameters. -/
private theorem mixedPred_formExt_total {S : SortedSubstructure M₀} {k : ℕ}
    (A : MuVFObject M₀ S k) : MixedPred ⊤ₛ (I := Fin k) (R := Fin A.rvArity ⊕ Fin 1)
      (fun v t => t (Sum.inr 0) = MuVFObject.formExt A (v, t ∘ Sum.inl)) := by
  have hA := mixedPred_of_sorted mem_fromSorted_iff A.definable
  have hzero := mixedPred_rv_eq_param (S := ⊤ₛ) (I := Fin k) (R := Fin A.rvArity ⊕ Fin 1)
    (Sum.inr 0) 0 (mem_univ _)
  refine ((MixedPred.toTop (MuVFObject.mixedPred_formExt A)).or
    (((MixedPred.toTop hA).comap id Sum.inl).not.and hzero)).congr fun v t => ?_
  by_cases h : mixedPoint v (t ∘ Sum.inl) ∈ A.carrier <;> simp [MuVFObject.formExt, h]

/-- The map adjoining the volume form is a diamond step on a proper invariant object. -/
private def formGraphDiamond (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ}
    (A : MuVFObject M₀ S k) (hA : MuVFObject.IsProperInvariantObject A) :
    DiamondStep A (MuVFObject.formGraphObject A) := by
  have hcov := (IntegrationTCVF.Section4.IsProperInvariantPair.isProperCovariant_formGraph I hA
    (MixedPred.toTop (mixedPred_of_sorted mem_fromSorted_iff A.definable))
    (mixedPred_formExt_total A)).1
  refine diamondStepOfFieldFixed (f := formGraph (MuVFObject.formExt A)) (fun _ => rfl)
    (formGraph_injective _).injOn rfl (MuVFObject.mixedPred_graph_formGraph A) hcov ?_
  rintro ⟨a, t⟩ hx
  have hf : mixedPoint (formGraph (MuVFObject.formExt A) (a, t)).1
      (formGraph (MuVFObject.formExt A) (a, t)).2 ∈ (MuVFObject.formGraphObject A).carrier :=
    ⟨(a, t), hx, rfl⟩
  exact (Fin.snoc_last (α := fun _ => RV0 O) _ _).symm.trans
    (MuVFObject.formExt_of_mem _ hf).symm

/-- A definable set with finite field fibers carries a volume form read from an RV coordinate. -/
private def prepFormedObject {S : SortedSubstructure M₀} {k r : ℕ}
    {B : Pairs[k, r]}
    (hB : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ B))
    (hfinite : ∀ a, {t | (a, t) ∈ B}.Finite) (j : Fin r)
    (hnz : ∀ x ∈ B, x.2 j ≠ 0) : MuVFObject M₀ S k where
  rvArity := r
  carrier := toSorted B
  definable := hB.to_set
  dimension := ambient_vf_dimension_bound _
  finiteFibers a := (hfinite a).subset fun t ht => (mem_mixedTuple_image_iff a t).mp ht
  form x := x.val .rv j
  form_ne_zero x := hnz (x.val .vf, x.val .rv) x.property
  form_graph := (definableRelation_of_mixedPred_rv
    (Q := fun v t s => (v, t) ∈ B ∧ s = t j)
    ((hB.comap id Sum.inl).and (MixedPred.eq_rv (Sum.inr 0) (Sum.inl j)))).congr
    fun _ _ => ⟨fun ⟨h, e⟩ => ⟨h, e⟩, fun ⟨h, e⟩ => ⟨h, e⟩⟩

/-- On the points, the extended volume form is the distinguished RV coordinate. -/
private theorem prepFormedObject_formExt {S : SortedSubstructure M₀} {k r : ℕ}
    {B : Pairs[k, r]}
    (hB : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ B))
    (hfinite : ∀ a, {t | (a, t) ∈ B}.Finite) (j : Fin r) (hnz : ∀ x ∈ B, x.2 j ≠ 0)
    {x : (Fin k → K) × (Fin r → RV0 O)} (hx : x ∈ B) :
    MuVFObject.formExt (prepFormedObject hB hfinite j hnz) x = x.2 j :=
  MuVFObject.formExt_of_mem _ hx

/-- A coordinate volume form makes a proper invariant set a proper invariant object. -/
private theorem prepFormedObject_proper (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k r : ℕ}
    {B : Pairs[k, r]}
    (hB : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ B))
    (hfinite : ∀ a, {t | (a, t) ∈ B}.Finite) (j : Fin r) (hnz : ∀ x ∈ B, x.2 j ≠ 0)
    (hInv : IsProperInvariant O B) :
    MuVFObject.IsProperInvariantObject (prepFormedObject hB hfinite j hnz) := by
  obtain ⟨γ, hγ, _⟩ := hInv.radius
  refine IntegrationTCVF.Section4.isProperInvariantObject_of_const I _ hInv ⟨γ, hγ, ?_⟩
  intro x hx a _ ha
  rw [prepFormedObject_formExt hB hfinite j hnz ha,
    prepFormedObject_formExt hB hfinite j hnz hx]

/-- Under the preparation hypotheses, a definable bijection preserves finite field fibers. -/
private theorem prepFiniteFibers_image (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Pin : PreparationInputs (L := L) (P := P) S)
    {k r r' : ℕ} {A : Pairs[k, r]}
    {f : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)}
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f)) (hinj : InjOn f A)
    (hfin : ∀ a, {t | (a, t) ∈ A}.Finite) :
    ∀ a, {t | (a, t) ∈ f '' A}.Finite := by
  obtain ⟨minusOne, hm⟩ := Pin.minusOne
  obtain ⟨Fs, hFs⟩ := Pin.fieldTerms
  obtain ⟨eps, he, hsmall⟩ := I.section2.nontrivial
  let head : HeadPreparationHypotheses (L := L) O hO.out P S :=
    ⟨minusOne, hm, Fs, hFs, Pin.sat, Pin.immediate⟩
  let m (x : toSorted A) : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')) :=
    mixedPoint (f (x.val .vf, x.val .rv)).1 (f (x.val .vf, x.val .rv)).2
  have hmInj : Function.Injective m := by
    intro x y eq
    have hp := hinj x.property y.property
      (Prod.ext (congrFun eq .vf) (congrFun eq .rv))
    exact Subtype.ext ((mixedPoint_eta x.val).symm.trans
      ((congrArg (fun z => mixedPoint z.1 z.2) hp).trans (mixedPoint_eta y.val)))
  have hmDef : DefinableRelation M₀ S.carrier (fun x y => ∃ h : x ∈ toSorted A, m ⟨x, h⟩ = y) :=
    MixedPred.to_relation (hg.congr fun v t => by
      constructor
      · rintro ⟨hx, hy⟩
        exact ⟨hx, congrArg (fun z => mixedPoint z.1 z.2) hy⟩
      · rintro ⟨hx, hy⟩
        exact ⟨hx, Prod.ext (congrFun hy .vf) (congrFun hy .rv)⟩)
  let e := MixedGraphIso.toRange m hmInj hmDef
  have hA (a : Fin k → K) : {x : toSorted A | x.val .vf = a}.Finite := by
    refine Set.Finite.of_finite_image (f := fun x : toSorted A => x.val .rv)
      ((hfin a).subset ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      change x.val .vf = a at hx
      change (a, x.val .rv) ∈ A
      rw [← hx]
      exact x.property
    · intro x hx y hy eq
      have hf : x.val .vf = y.val .vf := (show x.val .vf = a from hx).trans hy.symm
      exact Subtype.ext ((mixedPoint_eta x.val).symm.trans
        ((congrArg₂ mixedPoint hf eq).trans (mixedPoint_eta y.val)))
  intro a
  have hbase : minusOne.realize (Empty.elim : Empty → K) ∈
      vfReductOfSortedSubstructure O hO.out P S := by
    exact Term.realize_mem minusOne (Empty.elim : Empty → K) (fun i => i.elim)
  have htarget := e.target_finiteFieldFibers O hO.out P S head he hsmall ⟨_, hbase⟩ hA a
  refine (htarget.image (fun x => x.val .rv)).subset ?_
  rintro _ ⟨x, hx, hxe⟩
  let y : toSorted A := ⟨mixedPoint x.1 x.2, hx⟩
  exact ⟨⟨m y, y, rfl⟩, congrArg Prod.fst hxe, congrArg Prod.snd hxe⟩

omit [IsStrictOrderedRing K] hO in
/-- A locally constant output label cuts out an open domain in an open field fiber. -/
private theorem prepFiberDom_isOpen {k r q : ℕ}
    {A : Set ((Fin k → K) × (Fin r → RV0 O))}
    {f : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin q → RV0 O)}
    {s : Fin r → RV0 O} (hopen : IsOpen (vfFiber A s))
    (hloc : ∀ a ∈ vfFiber A s, ∀ᶠ a' in 𝓝[vfFiber A s] a, (f (a', s)).2 = (f (a, s)).2)
    (s' : Fin q → RV0 O) : IsOpen (fiberDom A f s s') := by
  refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
  have h := hloc a ha.1
  rw [hopen.nhdsWithin_eq ha.1] at h
  filter_upwards [hopen.mem_nhds ha.1, h] with a' ha' ht
  exact ⟨ha', ht.trans ha.2⟩

omit [IsStrictOrderedRing K] hO in
/-- A map retaining the input label has open fiber ranges when its target has open fibers. -/
private theorem prepFiberRan_isOpen_of_retains {k r q : ℕ}
    {A : Set ((Fin k → K) × (Fin r → RV0 O))}
    {f : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin q → RV0 O)}
    (π : (Fin q → RV0 O) → Fin r → RV0 O)
    (hkeep : ∀ x ∈ A, π (f x).2 = x.2)
    (hopen : ∀ s', IsOpen (vfFiber (f '' A) s')) (s : Fin r → RV0 O) (s' : Fin q → RV0 O) :
    IsOpen (fiberRan A f s s') := by
  by_cases hs : π s' = s
  · convert hopen s' using 1
    ext a
    constructor
    · rintro ⟨b, ⟨hb, hlabel⟩, hfield⟩
      exact ⟨(b, s), hb, Prod.ext hfield hlabel⟩
    · rintro ⟨⟨b, t⟩, hb, he⟩
      have hlabel := congrArg Prod.snd he
      have ht : t = s := (hkeep (b, t) hb).symm.trans ((congrArg π hlabel).trans hs)
      subst t
      exact ⟨b, ⟨hb, hlabel⟩, congrArg Prod.fst he⟩
  · have he : fiberRan A f s s' = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => by
      obtain ⟨b, ⟨hb, hlabel⟩, -⟩ := h
      exact hs ((congrArg π hlabel).symm.trans (hkeep (b, s) hb))
    rw [he]
    exact isOpen_empty

/-- Proper invariant source and target, continuity, and retention of input labels give proper
covariance. -/
private theorem prepCovariant_of_retains (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k r q : ℕ}
    {A : Set ((Fin k → K) × (Fin r → RV0 O))}
    {f : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin q → RV0 O)}
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A))
    (hg : MapDefinable (L := L) (P := P) f)
    (hAi : IsProperInvariant O A) (hBi : IsProperInvariant O (f '' A))
    (hinj : InjOn f A) (π : (Fin q → RV0 O) → Fin r → RV0 O)
    (hkeep : ∀ x ∈ A, π (f x).2 = x.2)
    (hcont : ∀ s, ContinuousOn (fun a => (f (a, s)).1) (vfFiber A s) ∧
      ∀ a ∈ vfFiber A s, ∀ᶠ a' in 𝓝[vfFiber A s] a, (f (a', s)).2 = (f (a, s)).2) :
    IsProperCovariant (L := L) O P A f := by
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨γ, hγ, hAr⟩ := hAi.radius
  obtain ⟨δ, hδ, hBr⟩ := hBi.radius
  exact IntegrationTCVF.Section4.isProperCovariant_of_bijective I
    (IntegrationTCVF.Section4.MixedPred.toTop hA) hg hAi hBi rfl hinj
    (fun s _ => (hcont s).1.mono fun _ ha => ha.1)
    (fun s => prepFiberDom_isOpen ((hAr s).isOpen hO.out hc0 hc hγ) (hcont s).2)
    (prepFiberRan_isOpen_of_retains π hkeep (fun s' => (hBr s').isOpen hO.out hc0 hc hδ))

/-- Regularizing a doubly bounded proper invariant set is a proper covariant map. -/
private theorem prepRegularize_covariant (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k r : ℕ}
    {B : Pairs[k, r]}
    (hB : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ B))
    (hBi : IsProperInvariant O B) (hBdb : IsDoublyBoundedVF O (Prod.fst '' B)) :
    IsProperCovariant (L := L) O P B (regularize O) := by
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  have hBi' := IsProperInvariant.regularize hBi hBdb
  obtain ⟨γ, hγ, hinv⟩ := hBi'.radius
  have hrange := prepFiberRan_isOpen_of_retains (f := regularize O)
    (fun t => t ∘ Fin.natAdd k) (fun _ _ => funext fun j => Fin.append_right _ _ j)
    (fun u => (hinv u).isOpen hO.out hc0 hc hγ)
  refine IntegrationTCVF.Section4.isProperCovariant_of_bijective I (MixedPred.toTop hB)
    (MixedPred.toTop (mixedPred_regularize_graph (S := S))) hBi hBi' rfl
    regularize_injective.injOn (fun _ _ => continuousOn_id) (fun t u => ?_) hrange
  simpa only [fiberRan, show fiberMap (regularize O) t = id from rfl, image_id] using hrange t u

/-- An RV-pullback whose form is a coordinate and whose projections are doubly bounded gives
a doubly bounded RV object. Its lift is related to the pullback by regularization. -/
private theorem prepFormedObject_lift (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) {k r : ℕ} {B : Pairs[k, r]}
    (hB : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ B))
    (hfin : ∀ a, {t | (a, t) ∈ B}.Finite) (j : Fin r) (hnz : ∀ x ∈ B, x.2 j ≠ 0)
    (hBi : IsProperInvariant O B) (hpb : rvHull O B = B)
    (hBvf : IsDoublyBoundedVF O (Prod.fst '' B)) :
    ∃ (U : MuRVObject M₀ S k) (hU : MuRVObject.IsDoublyBounded U)
      (hc : IsDoublyBoundedRV O U.carrier)
      (iso : (prepFormedObject hB hfin j hnz).Hom (MuRVObject.lift U))
      (g : (Fin k → RV0 O) × (Fin r → RV0 O) → (Fin U.arity → RV0 O)),
      (∀ x (hx : x ∈ iso.toEssential.domain),
        (iso.toEssential.equiv ⟨x, hx⟩).val =
          mixedPoint (x .vf) (g (preparationLabel (x .vf, x .rv)))) ∧
      (muVFDiamondLevels O L P S).lpcls
        ⟨_, prepFormedObject_proper I hB hfin j hnz hBi⟩ =
      (muVFDiamondLevels O L P S).lpcls
        ⟨MuRVObject.lift U,
          IntegrationTCVF.Section4.MuRVObject.isProperInvariantObject_lift I U hU hc⟩ := by
  obtain ⟨δ, hδ, hv⟩ := (isDoublyBoundedVF_iff _).mp hBvf
  have hFpb : IsFormedPullback (L := L) (P := P) S B (fun y => y.2 j) := by
    refine ⟨hB, ?_, ?_, hfin, (hB.comap id Sum.inl).and (MixedPred.eq_rv _ _), hnz,
      fun _ _ _ _ _ ht => congrFun ht j⟩
    · intro y hy y' hv' ht
      rw [← hpb]
      exact ⟨y, hy, Prod.ext hv'.symm ht.symm⟩
    · intro y hy i h0
      have h := (hv y.1 ⟨y, hy, rfl⟩ i).1
      rw [h0, map_zero] at h
      exact hδ (le_antisymm h zero_le)
  let U := hFpb.object
  let 𝒞 := prepFormedObject hB hfin j hnz
  have hU : MuRVObject.IsDoublyBounded U := by
    refine ⟨Additive.ofMul (Units.mk0 δ hδ)⁻¹, fun x i => abs_le.mpr ?_⟩
    obtain ⟨y, hy, hxy⟩ := x.property
    have hlabel : U.label x i = rv O (y.1 i) := by
      change x.val (Fin.castAdd r i) = rv O (y.1 i)
      rw [← hxy, polydiscTuple_castAdd]
    have h := hv y.1 ⟨y, hy, rfl⟩ i
    constructor
    · rw [← ofMul_inv, inv_inv, Additive.ofMul_le]
      apply Units.val_le_val.mp
      rw [signedLabel_snd (U.nonzero x i), hlabel, unsignedValue_rv, Units.val_mk0]
      exact h.1
    · rw [Additive.ofMul_le]
      apply Units.val_le_val.mp
      rw [signedLabel_snd (U.nonzero x i), hlabel, unsignedValue_rv,
        Units.val_inv_eq_inv_val, Units.val_mk0]
      exact h.2
  have hc : IsDoublyBoundedRV O U.carrier :=
    (isDoublyBoundedRV_iff _).mpr (by
      obtain ⟨ε, hε, hmem⟩ := (isDoublyBoundedRV_iff _).mp
        (IsProperInvariant.regularize hBi hBvf).doublyBounded
      exact ⟨ε, hε, fun _ ⟨y, hy, he⟩ i => hmem _ ⟨regularize O y, ⟨y, hy, rfl⟩, he⟩ i⟩)
  have hgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn B (regularize O)) :=
    (hB.comap Sum.inl Sum.inl).and mixedPred_regularize_graph
  have himg : regularize O '' B = fromSorted (MuRVObject.lift U).carrier :=
    hFpb.fromSorted_lift.symm
  have hform : ∀ x ∈ B, MuVFObject.formExt 𝒞 x =
      MuVFObject.formExt (MuRVObject.lift U) (regularize O x) := by
    intro x hx
    have hx' : mixedPoint (regularize O x).1 (regularize O x).2 ∈
        (MuRVObject.lift U).carrier := by
      change regularize O x ∈ fromSorted (MuRVObject.lift U).carrier
      rw [← himg]
      exact ⟨x, hx, rfl⟩
    exact (prepFormedObject_formExt hB hfin j hnz hx).trans
      (((MuVFObject.formExt_of_mem _ hx').trans (hFpb.lift_form hx hx')).symm)
  let hHom : 𝒞.Hom (MuRVObject.lift U) :=
    (IntegrationTCVF.Section4.isUnimodularOn_of_fst Idim.toVFDimensionInputs Idim.reg
      regularize_injective.injOn hgraph (fun _ _ => rfl)).toHom (𝒜 := 𝒞)
      (ℬ := MuRVObject.lift U) (f := regularize O) himg
      fun x hx y hy he => by
        subst he
        exact (MuVFObject.formExt_eq 𝒞 x hx).symm.trans
          ((hform _ hx).trans (MuVFObject.formExt_of_mem _ hy))
  refine ⟨U, hU, hc, hHom, (fun label => Fin.append label.1 label.2), fun _ _ => rfl,
    GradedScissors.lpcls_eq_of_iso
    (C := muVFDiamondLevels O L P S) ?_⟩
  exact ⟨diamondStepOfFieldFixed (f := regularize O) (fun _ => rfl)
    regularize_injective.injOn himg hgraph (prepRegularize_covariant I hB hBi hBvf) hform⟩

/-- A continuous centripetal lift on a proper invariant set is proper covariant. -/
private theorem prepCentripetal_covariant (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {n r : ℕ}
    {T : Centripetal O n r} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A))
    (hT : T.Valid .proper A) (hdef : CentripetalDefinable S T)
    (hcont : T.FocusContinuousOn A) : IsProperCovariant (L := L) O P A T.lift := by
  have hF := I.section2.terms
  have : CharZero K := inferInstance
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  exact prepCovariant_of_retains I hA
    (IntegrationTCVF.Section4.MixedPred.toTop (T.mixedPred_lift_graph hF hT hdef))
    hT.kind_spec.2.2.1 (Centripetal.isProperInvariant_lift_image I hT hdef).1
    (T.lift_injOn hT) (fun t => t ∘ Fin.castSucc)
    (fun _ _ => funext fun _ => by simp [Centripetal.lift])
    (Centripetal.continuousOn_lift_fiber hc0 hc hT hcont)

/-- Continuous foci and the two output tags keep the centripetal clause fixed near each point. -/
private theorem prepCentripetal_jacobian (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {n r : ℕ} {T : Centripetal O n r}
    {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (hT : T.Valid .proper A) (hcont : T.FocusContinuousOn A)
    (x : (Fin (n + 1) → K) × (Fin r → RV0 O)) (hx : x ∈ A) (J : K)
    (hJ : HasVFJacobianAt (fun a => (T.lift (a, x.2)).1) x.1 J) : J = 1 := by
  classical
  have : OrderTopology K := ⟨rfl⟩
  have : CharZero K := inferInstance
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨_, _, hAi, hAdb⟩ := hT.kind_spec
  obtain ⟨γ, hγ, hAr⟩ := hAi.radius
  have hfx : x.1 ∈ vfFiber A x.2 := hx
  have hopen := (hAr x.2).isOpen hO.out hc0 hc hγ
  have hd := (Centripetal.continuousOn_lift_fiber hc0 hc hT hcont x.2).2 x.1 hfx
  have hr := (IsContSpecialCovariant.continuousOn_fiber I
    (IsContSpecialCovariant.regularize (S := S) (kind := .proper) A
      ⟨hAi, hAdb, hAi.doublyBounded⟩)
    hAi hAdb x.2).2 x.1 hfx
  rw [hopen.nhdsWithin_eq hfx] at hd hr
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp (hd.and hr)
  refine Centripetal.lift_jacobian_eq_one hT x.2 hU hxU (fun a ha => ?_) hJ
  obtain ⟨hlabel, hreg⟩ := hUsub ha
  have hrv : rv O ∘ a = rv O ∘ x.1 := funext fun j => by
    simpa only [regularize, Fin.append_left] using congrFun hreg (Fin.castAdd r j)
  refine ⟨?_, by simp only [Centripetal.InLocus, polydiscRVMap, hrv]⟩
  have ht := congrFun hlabel (Fin.last r)
  simp only [Centripetal.lift, Fin.snoc_last] at ht
  by_cases h₁ : T.Collapsed (a, x.2) <;> by_cases h₂ : T.Collapsed (x.1, x.2)
  · exact iff_of_true h₁ h₂
  · exact (rv_two_ne_rv_one O (by simpa [h₁, h₂] using ht)).elim
  · exact (rv_two_ne_rv_one O (by simpa [h₁, h₂] using ht.symm)).elim
  · exact iff_of_false h₁ h₂

/-- A proper covariant step retaining the chosen coordinate preserves the diamond class. -/
private theorem prepFormed_class_step (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) {k r q : ℕ}
    {A : Pairs[k, r]}
    {f : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin q → RV0 O)}
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A))
    (hAi : IsProperInvariant O A) (hfin : ∀ a, {t | (a, t) ∈ A}.Finite)
    (j : Fin r) (hnz : ∀ x ∈ A, x.2 j ≠ 0)
    (j' : Fin q) (hkeep : ∀ x ∈ A, (f x).2 j' = x.2 j)
    (hBi : IsProperInvariant O (f '' A)) (hunary : IsUnaryStepOn A f) (hinj : InjOn f A)
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    (hcont : ∀ s s', ContinuousOn (fiberMap f s) (fiberDom A f s s'))
    (hcov : IsProperCovariant (L := L) O P A f)
    (hjac : ∀ x ∈ A, ∀ J : K, HasVFJacobianAt (fun a => (f (a, x.2)).1) x.1 J → J = 1) :
    ∃ (hB : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ f '' A))
      (hBfin : ∀ a, {t | (a, t) ∈ f '' A}.Finite) (hBnz : ∀ x ∈ f '' A, x.2 j' ≠ 0),
      (muVFDiamondLevels O L P S).lpcls
        ⟨prepFormedObject hA hfin j hnz, prepFormedObject_proper I hA hfin j hnz hAi⟩ =
      (muVFDiamondLevels O L P S).lpcls
        ⟨prepFormedObject hB hBfin j' hBnz,
          prepFormedObject_proper I hB hBfin j' hBnz hBi⟩ := by
  have hB := mixedPred_image hg
  have hBfin := prepFiniteFibers_image I Pin hg hinj hfin
  have hBnz : ∀ x ∈ f '' A, x.2 j' ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hkeep x hx]
    exact hnz x hx
  refine ⟨hB, hBfin, hBnz, GradedScissors.lpcls_eq_of_iso ⟨?_⟩⟩
  refine diamondStepOfJacobianOne (f := f) hunary hinj rfl hg hcont hcov hjac ?_
  intro x hx
  exact (prepFormedObject_formExt hA hfin j hnz hx).trans ((hkeep x hx).symm.trans
    (prepFormedObject_formExt hB hBfin j' hBnz ⟨x, hx, rfl⟩).symm)

/-- The continuous steps of a proper special covariant chain preserve the diamond class. -/
private theorem prepSpecial_diamond (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) {n r q : ℕ}
    {A : Pairs[n + 1, r]}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin q → RV0 O)}
    (hf : IsContSpecialCovariant S .proper A f)
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A))
    (hAi : IsProperInvariant O A) (hAdb : IsDoublyBoundedVF O (Prod.fst '' A))
    (hfin : ∀ a, {t | (a, t) ∈ A}.Finite) (j : Fin r) (hnz : ∀ x ∈ A, x.2 j ≠ 0) :
    ∃ (j' : Fin q) (hB : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ f '' A))
      (hBi : IsProperInvariant O (f '' A)) (hBfin : ∀ a, {t | (a, t) ∈ f '' A}.Finite)
      (hBnz : ∀ x ∈ f '' A, x.2 j' ≠ 0),
      (∀ x ∈ A, (f x).2 j' = x.2 j) ∧
      (muVFDiamondLevels O L P S).lpcls
        ⟨prepFormedObject hA hfin j hnz, prepFormedObject_proper I hA hfin j hnz hAi⟩ =
      (muVFDiamondLevels O L P S).lpcls
        ⟨prepFormedObject hB hBfin j' hBnz,
          prepFormedObject_proper I hB hBfin j' hBnz hBi⟩ := by
  have hF := I.section2.terms
  induction hf using IsContSpecialCovariant.inductionOn with
  | id A _ =>
    simpa only [image_id] using ⟨j, hA, hAi, hfin, hnz, fun _ _ => rfl, rfl⟩
  | regularize A _ =>
    let j' := Fin.natAdd (n + 1) j
    have hkeep : ∀ x ∈ A, (regularize O x).2 j' = x.2 j :=
      fun _ _ => Fin.append_right _ _ _
    have hBi := IsProperInvariant.regularize hAi hAdb
    have hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn A (regularize O)) :=
      (hA.comap Sum.inl Sum.inl).and mixedPred_regularize_graph
    obtain ⟨hB, hBfin, hBnz, hcls⟩ := prepFormed_class_step I Pin hA hAi hfin j hnz j'
      hkeep hBi (Or.inr fun _ _ => rfl) regularize_injective.injOn hg
      (fun _ _ => continuous_id.continuousOn) (prepRegularize_covariant I hA hAi hAdb)
      (fun x _ _ hJ => jacobian_eq_one_of_eqOn_id isOpen_univ (mem_univ x.1) (fun _ _ => rfl) hJ)
    exact ⟨j', hB, hBi, hBfin, hBnz, hkeep, hcls⟩
  | centripetal A T hT hdef hcont _ =>
    have : CharZero K := inferInstance
    obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
    have hBi := (Centripetal.isProperInvariant_lift_image I hT hdef).1
    have hkeep : ∀ x ∈ A, (T.lift x).2 j.castSucc = x.2 j :=
      fun _ _ => by simp [Centripetal.lift]
    have hunary : IsUnaryStepOn A T.lift :=
      Or.inl ⟨T.coord, fun _ _ _ hi => by simp [Centripetal.lift, Function.update_of_ne hi]⟩
    obtain ⟨hB, hBfin, hBnz, hcls⟩ := prepFormed_class_step I Pin hA hAi hfin j hnz _
      hkeep hBi hunary (T.lift_injOn hT) ((hA.comap Sum.inl Sum.inl).and
        (Centripetal.mixedPred_lift_graph hF hT hdef))
      (fun s _ => (Centripetal.continuousOn_lift_fiber hc0 hc hT hcont s).1.mono fun _ ha => ha.1)
      (prepCentripetal_covariant I hA hT hdef hcont)
      (prepCentripetal_jacobian I (S := S) hT hcont)
    exact ⟨j.castSucc, hB, hBi, hBfin, hBnz, hkeep, hcls⟩
  | comp hf hg ihf ihg =>
    obtain ⟨_, hfdb⟩ := IsSpecialCovariant.isProperInvariant_image I hf.toSpecial hAi hAdb
    obtain ⟨jf, hB, hBi, hBfin, hBnz, hfkeep, hfcls⟩ := ihf hA hAi hAdb hfin j hnz
    obtain ⟨jg, hC, hCi, hCfin, hCnz, hgkeep, hgcls⟩ := ihg hB hBi hfdb hBfin jf hBnz
    rw [image_comp]
    exact ⟨jg, hC, hCi, hCfin, hCnz, fun x hx => (hgkeep _ ⟨x, hx, rfl⟩).trans (hfkeep x hx),
      hfcls.trans hgcls⟩
  | congr hf he ih =>
    obtain ⟨j', hB, hBi, hBfin, hBnz, hfkeep, hfcls⟩ := ih hA hAi hAdb hfin j hnz
    rw [← he.image_eq]
    exact ⟨j', hB, hBi, hBfin, hBnz, fun x hx => he hx ▸ hfkeep x hx, hfcls⟩

section BoundedPreparationDiamond

/-- The bounded preparation tags, attached while leaving the field coordinates fixed. -/
private def prepTags {k r : ℕ} (b : K) (x : (Fin k → K) × (Fin r → RV0 O)) :
    (Fin k → K) × (Fin (r + k) → RV0 O) :=
  (x.1, (boundedPreparation O b x).2)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The original tuple is recovered by dropping the added tags. -/
private theorem prepTags_injective {k r : ℕ} (b : K) :
    Function.Injective (prepTags (O := O) (k := k) (r := r) b) := by
  intro x y h
  have hv := congrArg Prod.fst h
  refine Prod.ext hv ?_
  funext j
  simpa [prepTags, boundedPreparation] using
    congrFun (congrArg Prod.snd h) (Fin.castAdd k j)

/-- The tag graph is definable by projecting away the translated field coordinates. -/
private theorem prepTags_graph (hF : InterpretsOrderedFieldTerms (A := K) F)
    {S : SortedSubstructure M₀} {k r : ℕ} {b : K} (hb : b ∈ S.carrier .vf) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Fin r ⊕ Fin (r + k))
      (fun v t => prepTags b (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)) := by
  have h := (mixedPred_boundedPreparation_graph (n := k) (r := r) hF hb).comap
    (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr :
      Fin k ⊕ Fin k → (Fin k ⊕ Fin k) ⊕ Fin k) id
  refine ((h.exists_vf).and (MixedPred.iInter fun i : Fin k =>
    MixedPred.eq_vf (.inl i) (.inr i))).congr fun v t => ?_
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, id]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨w, hw⟩, he⟩
    have ht : (boundedPreparation O b (v ∘ Sum.inl, t ∘ Sum.inl)).2 = t ∘ Sum.inr :=
      congrArg Prod.snd hw
    exact Prod.ext (funext he) ht
  · intro he
    have ht : (prepTags b (v ∘ Sum.inl, t ∘ Sum.inl)).2 = t ∘ Sum.inr := congrArg Prod.snd he
    exact ⟨⟨_, Prod.ext rfl ht⟩, congrFun (congrArg Prod.fst he)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A field fiber at fixed preparation tags is invariant at the preparation radius. -/
private theorem prepTags_invariant {k r : ℕ} {A : Pairs[k, r]} {b : K}
    (hb0 : b ≠ 0)
    (hinv : ∀ s, IsInvariant O (fun _ : Fin k => O.valuation b) (vfFiber A s))
    (s : Fin r → RV0 O) (t : Fin (r + k) → RV0 O) :
    IsInvariant O (fun _ : Fin k => O.valuation b) (fiberDom A (prepTags b) s t) := by
  have hγ := (map_ne_zero O.valuation).mpr hb0
  refine (isInvariant_const_iff hγ).mpr fun a ha w hw => ?_
  have he := boundedPreparation_of_moved_iff (y := (a, s)) fun i => moved_iff_of_close (hw i)
  exact ⟨(isInvariant_const_iff hγ).mp (hinv s) a ha.1 hw,
    (congrArg Prod.snd he).trans ha.2⟩

omit hO in
/-- Appending the preparation tags preserves proper invariance. -/
private theorem prepTags_proper {k r : ℕ} {A : Pairs[k, r]} {b : K}
    (hb0 : b ≠ 0) (hA : IsProperInvariant O A)
    (hinv : ∀ s, IsInvariant O (fun _ : Fin k => O.valuation b) (vfFiber A s)) :
    IsProperInvariant O (prepTags b '' A) := by
  refine ⟨?_, ?_, O.valuation b, (map_ne_zero _).mpr hb0, fun t => ?_⟩
  · rw [image_image]
    exact hA.bounded
  · rw [image_image]
    have hr := isDoublyBoundedRV_boundedPreparation_image (b := b) hA.doublyBounded
    rw [image_image] at hr
    exact hr
  · refine (isInvariant_const_iff ((map_ne_zero O.valuation).mpr hb0)).mpr ?_
    rintro a ⟨⟨a', s⟩, hs, he⟩ w hw
    have ha : a' = a := congrArg Prod.fst he
    subst a'
    have h := (isInvariant_const_iff ((map_ne_zero O.valuation).mpr hb0)).mp
      (prepTags_invariant hb0 hinv s t) a ⟨hs, congrArg Prod.snd he⟩ hw
    exact ⟨(w, s), h.1, Prod.ext rfl h.2⟩

/-- Appending the tags is proper covariant with both radii equal to the preparation radius. -/
private theorem prepTags_covariant (hF : InterpretsOrderedFieldTerms (A := K) F)
    {S : SortedSubstructure M₀} {k r : ℕ} {A : Pairs[k, r]} {b : K}
    (hb : b ∈ S.carrier .vf) (hb0 : b ≠ 0) (hA : IsProperInvariant O A)
    (hinv : ∀ s, IsInvariant O (fun _ : Fin k => O.valuation b) (vfFiber A s))
    (hdef : MixedPred (O := O) (J := L) (P := P) S (fun a t => (a, t) ∈ A)) :
    IsProperCovariant (L := L) O P A (prepTags b) := by
  have hT := prepTags_proper hb0 hA hinv
  have hγ := (map_ne_zero O.valuation).mpr hb0
  have hdefc := valueGraphDefinable_const (MixedPred.toTop hdef)
    (MixedPred.toTop (prepTags_graph (k := k) (r := r) hF hb)) (O.valuation b)
  refine ⟨hA.bounded, hT.bounded, hA.doublyBounded, hT.doublyBounded, fun _ => O.valuation b,
    fun _ => O.valuation b, hdefc, hdefc, fun u _ => ⟨hγ, hγ, ?_, ?_, ?_⟩⟩
  · exact fun _ _ _ _ h => h
  · exact prepTags_invariant hb0 hinv _ _
  · change IsInvariant O _ (id '' fiberDom A (prepTags b) (leftPart u) (rightPart u))
    rw [Set.image_id]
    exact prepTags_invariant hb0 hinv _ _



/-- A translation of the field tuple by a vector depending only on the RV tuple. -/
private def prepTranslate {k r : ℕ} (c : (Fin r → RV0 O) → Fin k → K)
    (x : (Fin k → K) × (Fin r → RV0 O)) : (Fin k → K) × (Fin r → RV0 O) :=
  (x.1 + c x.2, x.2)

omit hO in
/-- A translation determined by the RV label is injective. -/
private theorem prepTranslate_injective {k r : ℕ} (c : (Fin r → RV0 O) → Fin k → K) :
    Function.Injective (prepTranslate c) := by
  rintro ⟨a, s⟩ ⟨a', s'⟩ h
  have hs : s = s' := congrArg Prod.snd h
  subst s'
  exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Membership in the image is tested by subtracting the translation. -/
private theorem prepTranslate_mem {k r : ℕ} {c : (Fin r → RV0 O) → Fin k → K}
    {A : Pairs[k, r]} {a : Fin k → K} {s : Fin r → RV0 O} :
    (a, s) ∈ prepTranslate c '' A ↔ (a - c s, s) ∈ A := by
  constructor
  · rintro ⟨⟨w, t⟩, hw, h⟩
    have hs : t = s := congrArg Prod.snd h
    subst t
    have ha : w + c s = a := congrArg Prod.fst h
    simpa [← ha] using hw
  · intro h
    exact ⟨(a - c s, s), h, Prod.ext (sub_add_cancel a (c s)) rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Each translated fiber is invariant at the original radius. -/
private theorem prepTranslate_invariant {k r : ℕ} {A : Pairs[k, r]}
    (c : (Fin r → RV0 O) → Fin k → K) {γ : O.ValueGroup} {s : Fin r → RV0 O}
    (hinv : IsInvariant O (fun _ : Fin k => γ) (vfFiber A s)) :
    IsInvariant O (fun _ : Fin k => γ) (vfFiber (prepTranslate c '' A) s) := by
  refine isInvariant_iff.mpr fun a a' haa' => ?_
  change (a, s) ∈ prepTranslate c '' A ↔ (a', s) ∈ prepTranslate c '' A
  rw [prepTranslate_mem, prepTranslate_mem]
  refine isInvariant_iff.mp hinv _ _ fun i => ?_
  rcases haa' i with h | h
  · exact Or.inl (by simpa [Pi.sub_apply, sub_sub_sub_cancel_right] using h)
  · exact Or.inr (by simp [Pi.sub_apply, h])

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A translation whose entries are zero or a fixed field element preserves proper invariance. -/
private theorem prepTranslate_proper {k r : ℕ} {A : Pairs[k, r]} {b : K}
    {c : (Fin r → RV0 O) → Fin k → K} (hc : ∀ t i, c t i = b ∨ c t i = 0)
    (hA : IsProperInvariant O A) :
    IsProperInvariant O (prepTranslate c '' A) := by
  obtain ⟨γ, hγ, hinv⟩ := hA.radius
  refine ⟨?_, ?_, γ, hγ, fun t => prepTranslate_invariant c (hinv t)⟩
  · obtain ⟨δ, hδ, hb⟩ := (isBoundedVF_iff _).mp hA.bounded
    refine (isBoundedVF_iff _).mpr ⟨max δ (O.valuation b),
      ((zero_lt_iff.mpr hδ).trans_le (le_max_left _ _)).ne', ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ i
    have h := (hb _ ⟨x, hx, rfl⟩ i).trans (le_max_left _ (O.valuation b))
    change O.valuation (x.1 i + c x.2 i) ≤ _
    exact (Valuation.map_add _ _ _).trans (max_le h (by rcases hc x.2 i with h' | h' <;> simp [h']))
  · rw [image_image]
    exact hA.doublyBounded

omit hO in
/-- On each field fiber the translation adds a constant tuple, so it is continuous. -/
private theorem prepTranslate_continuous {k r : ℕ}
    (c : (Fin r → RV0 O) → Fin k → K) (s : Fin r → RV0 O) :
    Continuous (fiberMap (prepTranslate c) s) := by
  have : OrderTopology K := ⟨rfl⟩
  change Continuous (fun a : Fin k → K => a + c s)
  exact continuous_pi fun l => (continuous_apply l).add continuous_const

/-- An RV-dependent translation between proper invariant sets is proper covariant. -/
private theorem prepTranslate_covariant (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    {k r : ℕ} {A : Pairs[k, r]} {c : (Fin r → RV0 O) → Fin k → K}
    (hA : IsProperInvariant O A) (hB : IsProperInvariant O (prepTranslate c '' A))
    (hdef : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A))
    (hg : MapDefinable (L := L) (P := P) (prepTranslate c)) :
    IsProperCovariant (L := L) O P A (prepTranslate c) :=
  prepCovariant_of_retains I hdef hg hA hB (prepTranslate_injective c).injOn id
    (fun _ _ => rfl)
    (fun s => ⟨(prepTranslate_continuous c s).continuousOn, fun _ _ => .of_forall fun _ => rfl⟩)

/-- The shift in a coordinate when its recorded preparation tag is `rv(2)`. -/
private def prepShift {k r : ℕ} (b : K) (p : Finset (Fin k))
    (t : Fin (r + k) → RV0 O) (i : Fin k) : K := by
  classical
  exact if i ∈ p ∧ t (Fin.natAdd r i) = rv O 2 then b else 0

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Adding a coordinate to the shift set composes the map with its unary translation. -/
private theorem prepTranslate_insert {k r : ℕ} (b : K) {p : Finset (Fin k)} {i : Fin k}
    (hi : i ∉ p) :
    prepTranslate (prepShift (O := O) (r := r) b (insert i p)) =
      prepTranslate (prepShift b {i}) ∘ prepTranslate (prepShift b p) := by
  classical
  funext x
  refine Prod.ext (funext fun l => ?_) rfl
  change x.1 l + prepShift b (insert i p) x.2 l =
    x.1 l + prepShift b p x.2 l + prepShift b {i} x.2 l
  by_cases hl : l = i
  · subst l
    simp [prepShift, hi, Finset.mem_insert, Finset.mem_singleton]
  · simp [prepShift, hl, Finset.mem_insert, Finset.mem_singleton]

omit hO in
/-- Tagging and then translating all the selected coordinates gives the bounded preparation. -/
private theorem prepTranslate_univ {k r : ℕ} (b : K) :
    prepTranslate (prepShift (O := O) (r := r) b Finset.univ) ∘ prepTags b =
      boundedPreparation (n := k) O b := by
  classical
  funext x
  refine Prod.ext (funext fun i => ?_) rfl
  change x.1 i + prepShift b Finset.univ (boundedPreparation O b x).2 i =
    (boundedPreparation O b x).1 i
  by_cases h : O.valuation (x.1 i) < O.valuation b
  · simp [prepShift, boundedPreparation, Fin.append_right, Finset.mem_univ, h]
  · have htwo : (1 : RV0 O) ≠ rv O 2 := by
      simpa only [map_one] using (rv_two_ne_rv_one O).symm
    simp [prepShift, boundedPreparation, Fin.append_right, Finset.mem_univ, h, htwo]

open Term in
/-- Translation of a single field coordinate according to its preparation tag is definable. -/
private theorem prepShift_graph (hF : InterpretsOrderedFieldTerms (A := K) F)
    {S : SortedSubstructure M₀} {k r : ℕ} {b : K} (hb : b ∈ S.carrier .vf) (i : Fin k) :
    MixedPred (O := O) (J := L) (P := P) S
      (I := Fin k ⊕ Fin k) (R := Fin (r + k) ⊕ Fin (r + k))
      (fun v t => prepTranslate (prepShift b {i}) (v ∘ Sum.inl, t ∘ Sum.inl) =
        (v ∘ Sum.inr, t ∘ Sum.inr)) := by
  let j : Fin (r + k) ⊕ Fin (r + k) := Sum.inl (Fin.natAdd r i)
  have htag : MixedPred (O := O) (J := L) (P := P) S
      (I := Fin k ⊕ Fin k) (R := Fin (r + k) ⊕ Fin (r + k))
      (fun _ t => t j = rv O 2) := by
    let W := fun s => (S.carrier s : Type u) ⊕ VRVars (Fin k ⊕ Fin k) (Fin (r + k) ⊕ Fin (r + k)) s
    let one : SortedTerm L E W .vf := vfOneTerm F
    have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
      (Var := VRVars (Fin k ⊕ Fin k) (Fin (r + k) ⊕ Fin (r + k))) .rv j
      (rvOfVF (vfAddTerm F one one))
    unfold MixedPred
    convert h using 1
    ext x
    change x .rv j = rv O 2 ↔ x .rv j = rv O
      ((vfAddTerm F one one).realize M₀ (fun s => Sum.elim Subtype.val (x s)))
    rw [realize_vfAddTerm O hO.out P hF, show one.realize M₀
      (fun s => Sum.elim Subtype.val (x s)) = 1 from realize_vfOneTerm O hO.out P hF _]
    norm_num
  have hQ : ({b} : Set K) ⊆ S.carrier .vf := singleton_subset_iff.mpr hb
  let q : ({b} : Set K) := ⟨b, rfl⟩
  have hsub : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k)
      (R := Fin (r + k) ⊕ Fin (r + k))
      (fun v _ => v (.inr i) - v (.inl i) = b) :=
    (mixedPredS_eq_term hF hQ (cSub F.toFieldTerms (var (.inr 0)) (var (.inr 1)))
      (var (.inl q)) ![.inr i, .inl i]).congr
      fun v _ => by simp [realize_cSub (O := O) hF.toInterpretsFieldTerms, q]
  have hv := MixedPred.iInter (S := S) (O := O) (J := L) (P := P)
    (I := Fin k ⊕ Fin k) (R := Fin (r + k) ⊕ Fin (r + k)) fun l : {l : Fin k // l ≠ i} =>
      MixedPred.eq_vf (.inl l.val) (.inr l.val)
  have hr := MixedPred.iInter (S := S) (O := O) (J := L) (P := P)
    (I := Fin k ⊕ Fin k) (R := Fin (r + k) ⊕ Fin (r + k)) fun l : Fin (r + k) =>
      MixedPred.eq_rv (.inl l) (.inr l)
  refine ((hr.and hv).and ((htag.and hsub).or
    (htag.not.and (MixedPred.eq_vf (.inl i) (.inr i))))).congr fun v t => ?_
  have eq : (t ∘ Sum.inl) (Fin.natAdd r i) = t j := rfl
  constructor
  · rintro ⟨⟨hs, hw⟩, hi⟩
    refine Prod.ext (funext fun l => ?_) (funext hs)
    change v (Sum.inl l) + prepShift b {i} (t ∘ Sum.inl) l = v (Sum.inr l)
    by_cases hl : l = i
    · subst l
      rcases hi with ⟨h, h'⟩ | ⟨h, h'⟩
      · simp only [prepShift, Finset.mem_singleton, true_and, eq, h, ite_true]
        linear_combination -h'
      · simpa only [prepShift, Finset.mem_singleton, true_and, eq, h, ite_false, add_zero]
          using h'
    · simpa [prepShift, Finset.mem_singleton, hl] using hw ⟨l, hl⟩
  · intro h
    have hf (l : Fin k) :
        v (Sum.inl l) + prepShift b {i} (t ∘ Sum.inl) l = v (Sum.inr l) :=
      congrFun (congrArg Prod.fst h) l
    refine ⟨⟨congrFun (congrArg Prod.snd h), fun l => ?_⟩, ?_⟩
    · simpa [prepShift, Finset.mem_singleton, l.property] using hf l
    · have hfi := hf i
      by_cases ht : t j = rv O 2
      · refine Or.inl ⟨ht, ?_⟩
        simp only [prepShift, Finset.mem_singleton, true_and, eq, ht, ite_true] at hfi
        linear_combination -hfi
      · exact Or.inr ⟨ht, by
          simpa only [prepShift, Finset.mem_singleton, true_and, eq, ht, ite_false, add_zero]
            using hfi⟩

/-- Bounded preparation preserves the diamond class of an object whose form is a tag. -/
private theorem prepBounded_diamond (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) {k r : ℕ} {A : Pairs[k, r]}
    {b : K} (hb : b ∈ S.carrier .vf) (hb0 : b ≠ 0)
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A))
    (hAi : IsProperInvariant O A)
    (hinv : ∀ s, IsInvariant O (fun _ : Fin k => O.valuation b) (vfFiber A s))
    (hfin : ∀ a, {t | (a, t) ∈ A}.Finite) (j : Fin r) (hnz : ∀ x ∈ A, x.2 j ≠ 0) :
    ∃ (hB : MixedPred (O := O) (J := L) (P := P) S
        (fun v t => (v, t) ∈ boundedPreparation O b '' A))
      (hBi : IsProperInvariant O (boundedPreparation O b '' A))
      (hBfin : ∀ a, {t | (a, t) ∈ boundedPreparation O b '' A}.Finite)
      (hBnz : ∀ x ∈ boundedPreparation O b '' A, x.2 (Fin.castAdd k j) ≠ 0),
      (muVFDiamondLevels O L P S).lpcls
        ⟨prepFormedObject hA hfin j hnz, prepFormedObject_proper I hA hfin j hnz hAi⟩ =
      (muVFDiamondLevels O L P S).lpcls
        ⟨prepFormedObject hB hBfin (Fin.castAdd k j) hBnz,
          prepFormedObject_proper I hB hBfin (Fin.castAdd k j) hBnz hBi⟩ := by
  have hF := I.section2.terms
  classical
  let j' := Fin.castAdd k j
  let B (p : Finset (Fin k)) := prepTranslate (prepShift b p) '' (prepTags b '' A)
  obtain ⟨hT, hTfin, hTnz, hcls⟩ := prepFormed_class_step I Pin hA hAi hfin j hnz j'
    (f := prepTags b) (fun _ _ => by simp [j', prepTags, boundedPreparation])
    (prepTags_proper hb0 hAi hinv) (Or.inr fun _ _ => rfl)
    (prepTags_injective b).injOn ((hA.comap Sum.inl Sum.inl).and (prepTags_graph hF hb))
    (fun _ _ => continuous_id.continuousOn) (prepTags_covariant hF hb hb0 hAi hinv hA)
    (fun x _ _ hJ => jacobian_eq_one_of_eqOn_id isOpen_univ (mem_univ x.1) (fun _ _ => rfl) hJ)
  have hP (p : Finset (Fin k)) :
      ∃ (hC : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ B p))
        (hCi : IsProperInvariant O (B p)) (hCfin : ∀ a, {t | (a, t) ∈ B p}.Finite)
        (hCnz : ∀ x ∈ B p, x.2 j' ≠ 0),
        (muVFDiamondLevels O L P S).lpcls
          ⟨prepFormedObject hA hfin j hnz, prepFormedObject_proper I hA hfin j hnz hAi⟩ =
        (muVFDiamondLevels O L P S).lpcls
          ⟨prepFormedObject hC hCfin j' hCnz,
            prepFormedObject_proper I hC hCfin j' hCnz hCi⟩ := by
    induction p using Finset.induction_on with
    | empty =>
      have h : prepTranslate (prepShift (O := O) (r := r) b (∅ : Finset (Fin k))) = id := by
        funext x
        exact Prod.ext (funext fun l => by
          simp [prepTranslate, prepShift, Finset.notMem_empty]) rfl
      simp only [B, h, image_id]
      exact ⟨hT, prepTags_proper hb0 hAi hinv, hTfin, hTnz, hcls⟩
    | @insert i p hip ih =>
      let c := prepShift (O := O) (r := r) b {i}
      have he : B (insert i p) = prepTranslate c '' B p := by
        simp only [B, c, prepTranslate_insert b hip, image_image, Function.comp_apply]
      rw [he]
      obtain ⟨hC, hCi, hCfin, hCnz, hCcls⟩ := ih
      have hC'i := prepTranslate_proper (c := c) (b := b) (fun t l => by
        simp only [c, prepShift]
        split_ifs <;> simp) hCi
      have hunary : IsUnaryStepOn (B p) (prepTranslate c) :=
        Or.inl ⟨i, fun x _ l hl => by simp [c, prepTranslate, prepShift, Finset.mem_singleton, hl]⟩
      have hg := prepShift_graph (r := r) hF hb i
      obtain ⟨hC', hC'fin, hC'nz, hC'cls⟩ := prepFormed_class_step I Pin hC hCi hCfin
        j' hCnz j' (f := prepTranslate c) (fun _ _ => rfl) hC'i hunary
        (prepTranslate_injective c).injOn
        ((hC.comap Sum.inl Sum.inl).and hg) (fun s _ => (prepTranslate_continuous c s).continuousOn)
        (prepTranslate_covariant I hCi hC'i hC (MixedPred.toTop hg))
        (fun x _ _ hJ => jacobian_eq_one_of_translation isOpen_univ (mem_univ x.1)
          (c x.2) (fun _ _ => rfl) hJ)
      exact ⟨hC', hC'i, hC'fin, hC'nz, hCcls.trans hC'cls⟩
  have he : B Finset.univ = boundedPreparation O b '' A := by
    change prepTranslate (prepShift b Finset.univ) '' (prepTags b '' A) = _
    rw [← image_comp, prepTranslate_univ]
  rw [← he]
  exact hP Finset.univ

end BoundedPreparationDiamond

/-- Remark 4.9's preparation followed by the continuous chain preserves the diamond class. -/
private theorem prepProper_diamond (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) {n r q : ℕ} {A : Pairs[n + 1, r]}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin q → RV0 O)}
    (hf : IsContProperSpecialCovariant S A f)
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A))
    (hAi : IsProperInvariant O A)
    (hfin : ∀ a, {t | (a, t) ∈ A}.Finite) (j : Fin r) (hnz : ∀ x ∈ A, x.2 j ≠ 0) :
    ∃ (j' : Fin q) (hB : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ f '' A))
      (hBi : IsProperInvariant O (f '' A)) (hBfin : ∀ a, {t | (a, t) ∈ f '' A}.Finite)
      (hBnz : ∀ x ∈ f '' A, x.2 j' ≠ 0),
      (∀ x ∈ A, (f x).2 j' = x.2 j) ∧
      (muVFDiamondLevels O L P S).lpcls
        ⟨prepFormedObject hA hfin j hnz, prepFormedObject_proper I hA hfin j hnz hAi⟩ =
      (muVFDiamondLevels O L P S).lpcls
        ⟨prepFormedObject hB hBfin j' hBnz,
          prepFormedObject_proper I hB hBfin j' hBnz hBi⟩ := by
  cases hf with
  | special hg =>
    exact prepSpecial_diamond I Pin hg hA hAi hg.toSpecial.domain.2.1 hfin j hnz
  | prepared b hb hb0 _ hinv hg =>
    obtain ⟨hC, hCi, hCfin, hCnz, hcls⟩ :=
      prepBounded_diamond I Pin hb hb0 hA hAi hinv hfin j hnz
    have hCdb := isDoublyBoundedVF_boundedPreparation_image hb0 hAi.bounded
    obtain ⟨j', hB, hBi, hBfin, hBnz, hkeep, hcls'⟩ :=
      prepSpecial_diamond I Pin hg hC hCi hCdb hCfin (Fin.castAdd (n + 1) j) hCnz
    rw [image_comp]
    refine ⟨j', hB, hBi, hBfin, hBnz, fun x hx => ?_, hcls.trans hcls'⟩
    exact (hkeep _ ⟨x, hx, rfl⟩).trans (by simp [boundedPreparation, Fin.append_left])

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Finite fibers of a sorted set give finite tag fibers in pair coordinates. -/
theorem finiteTagFibers_fromSorted {k r : ℕ}
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    (hfin : ∀ a : Fin k → K, {t | (a, t) ∈ mixedTuple '' A}.Finite) :
    ∀ a : Fin k → K, {t | (a, t) ∈ fromSorted A}.Finite :=
  fun a => (hfin a).subset fun t ht => ⟨mixedPoint a t, ht, rfl⟩

/-- The volume form of the form-graph object is recorded in its last coordinate. -/
private theorem formGraphObject_read {S : SortedSubstructure M₀} {k : ℕ} (A : MuVFObject M₀ S k)
    {x : (Fin k → K) × (Fin (A.rvArity + 1) → RV0 O)}
    (hx : x ∈ fromSorted (MuVFObject.formGraphObject A).carrier) :
    MuVFObject.formExt (MuVFObject.formGraphObject A) x = x.2 (Fin.last A.rvArity) := by
  obtain ⟨a, t⟩ := x
  exact MuVFObject.formExt_of_mem _ hx

/-- Adjoining the forms to disjoint subsets preserves their disjointness. -/
private theorem disjoint_formGraphObjects {S : SortedSubstructure M₀} {k : ℕ}
    (A : MuVFObject M₀ S k) {ι : Type}
    (D : ι → Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin A.rvArity))))
    (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i)) (hDA : ∀ i, D i ⊆ A.carrier)
    (hdisj : Pairwise (Function.onFun Disjoint D)) :
    Pairwise (Function.onFun Disjoint fun i =>
      (fromSorted (MuVFObject.formGraphObject
        (MuVFObject.restrict A (D i) (hD i) (hDA i))).carrier : Pairs[k, A.rvArity + 1])) := by
  intro i j hij
  refine disjoint_left.mpr fun y hy hz => ?_
  obtain ⟨x, hx, he⟩ := hy
  obtain ⟨z, hz, he'⟩ := hz
  have h₁ : dropLast (formGraph (MuVFObject.formExt (MuVFObject.restrict A (D i) (hD i) (hDA i)))
      x) = dropLast y := congrArg dropLast he
  have h₂ : dropLast (formGraph (MuVFObject.formExt (MuVFObject.restrict A (D j) (hD j) (hDA j)))
      z) = dropLast y := congrArg dropLast he'
  have eq : x = z := by
    rw [dropLast_formGraph] at h₁ h₂
    exact h₁.trans h₂.symm
  subst z
  exact disjoint_left.mp (hdisj hij) hx hz

/-- **Lemma 4.18, proper part, with the common map.** For proper invariant pieces `(A_i, ω)` of
an object of `μVF[n + 1]`, one continuous proper special covariant bijection `T` on the `RV`-hull of
`⋃ᵢ A_{iω}` (which is `RVH(A_ω)` when the pieces cover `A`; Proposition 4.13 for the pieces `A_{iω}`
and the rest of the hull) restricts on every `A_{iω}`
to a continuous proper special covariant bijection onto an `RV`-pullback with doubly bounded
coordinates, and induces isomorphisms `(A_i, ω) ≅ μL U_i` with `U_i` in `μRV^db[n + 1]`: each
isomorphism is `x ↦ T(x, ω(x))` on the field coordinates and a function of the `RV`-polydisc label
of `T(x, ω(x))` on the `RV`-coordinates; moreover `[(A_i, ω)] = [μL U_i]` in `K₊ μVF^◇[n + 1]`. -/
theorem MuVFObject.exists_proper_lift_pieces_map (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S) (Pin : PreparationInputs (L := L) (P := P) S)
    (pts : BaseVFPoints S) {n : ℕ} (𝒜 : MuVFObject M₀ S (n + 1)) {ι : Type} [Finite ι]
    (D : ι → Set (SortedAssignment (CanonicalSort O) (MixedVariables (n + 1) (Fin 𝒜.rvArity))))
    (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i)) (hDA : ∀ i, D i ⊆ 𝒜.carrier)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    (hprop : ∀ i, MuVFObject.IsProperInvariantObject (MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i))) :
    ∃ (r : ℕ) (T : (Fin (n + 1) → K) × (Fin (𝒜.rvArity + 1) → RV0 O) →
        (Fin (n + 1) → K) × (Fin r → RV0 O)),
      IsContProperSpecialCovariant S
        (rvHull O (⋃ i, formGraph (MuVFObject.formExt 𝒜) '' fromSorted (D i))) T ∧
      ∀ i, let Ai := formGraph (MuVFObject.formExt 𝒜) '' fromSorted (D i)
        IsContProperSpecialCovariant S Ai T ∧ rvHull O (T '' Ai) = T '' Ai ∧
        IsDoublyBoundedVF O (Prod.fst '' (T '' Ai)) ∧ IsDoublyBoundedRV O (Prod.snd '' (T '' Ai)) ∧
        ∃ (U : MuRVObject M₀ S (n + 1)) (hU : MuRVObject.IsDoublyBounded U)
          (hc : IsDoublyBoundedRV O U.carrier)
          (Φ : (MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)).Hom (MuRVObject.lift U))
          (g : (Fin (n + 1) → RV0 O) × (Fin r → RV0 O) → (Fin U.arity → RV0 O)),
          (∀ x (hx : x ∈ Φ.toEssential.domain),
            (Φ.toEssential.equiv ⟨x, hx⟩).val .vf =
              (T (formGraph (MuVFObject.formExt 𝒜) (x .vf, x .rv))).1 ∧
            (Φ.toEssential.equiv ⟨x, hx⟩).val .rv =
              g (preparationLabel (T (formGraph (MuVFObject.formExt 𝒜) (x .vf, x .rv))))) ∧
          (muVFDiamondLevels O L P S).lpcls ⟨_, hprop i⟩ =
            (muVFDiamondLevels O L P S).lpcls
              ⟨MuRVObject.lift U, MuRVObject.isProperInvariantObject_lift I U hU hc⟩ := by
  have hF := I.section2.terms
  let A (i : ι) := MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)
  let G (i : ι) := MuVFObject.formGraphObject (A i)
  let B (i : ι) : Pairs[n + 1, 𝒜.rvArity + 1] := fromSorted (G i).carrier
  let j : Fin (𝒜.rvArity + 1) := Fin.last 𝒜.rvArity
  have hBdef (i : ι) : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ B i) :=
    mixedPred_of_sorted mem_fromSorted_iff (G i).definable
  have hBi (i : ι) : IsProperInvariant O (B i) :=
    IsProperInvariantPair.isProperInvariant_formGraph I (hprop i)
  have hBfin (i : ι) : ∀ a, {t | (a, t) ∈ B i}.Finite :=
    IntegrationTCVF.Section4.finiteTagFibers_fromSorted (G i).finiteFibers
  have hBnz (i : ι) : ∀ x ∈ B i, x.2 j ≠ 0 := fun x hx =>
    (G i).form_ne_zero ⟨mixedPoint x.1 x.2, hx⟩
  have hclass (i : ι) : (muVFDiamondLevels O L P S).lpcls ⟨A i, hprop i⟩ =
      (muVFDiamondLevels O L P S).lpcls ⟨prepFormedObject (hBdef i) (hBfin i) j (hBnz i),
        prepFormedObject_proper I (hBdef i) (hBfin i) j (hBnz i) (hBi i)⟩ :=
    GradedScissors.lpcls_eq_of_iso (C := muVFDiamondLevels O L P S)
      ⟨formGraphDiamond I (A i) (hprop i)⟩
  have hgraph (i : ι) (x : (Fin (n + 1) → K) × (Fin 𝒜.rvArity → RV0 O))
      (hx : x ∈ fromSorted (D i)) :
      formGraph (MuVFObject.formExt (A i)) x = formGraph (MuVFObject.formExt 𝒜) x := by
    obtain ⟨a, t⟩ := x
    have hform : MuVFObject.formExt (A i) (a, t) = MuVFObject.formExt 𝒜 (a, t) :=
      (MuVFObject.formExt_of_mem (A i) hx).trans (MuVFObject.formExt_of_mem 𝒜 (hDA i hx)).symm
    have he := congrArg (fun w => (a, Fin.snoc (α := fun _ => RV0 O) t w)) hform
    exact he
  have hB (i : ι) : B i = formGraph (MuVFObject.formExt 𝒜) '' fromSorted (D i) := by
    change formGraph (MuVFObject.formExt (A i)) '' fromSorted (D i) = _
    exact image_congr (hgraph i)
  obtain ⟨r, T, hT, hf, htarget⟩ :=
    exists_partition_preparation_map I Pin pts B hBdef hBi
      (disjoint_formGraphObjects 𝒜 D hD hDA hdisj)
  refine ⟨r, T, by simpa only [hB] using hT, fun i => ?_⟩
  dsimp only
  rw [← hB i]
  obtain ⟨hpb, hdb, hrv⟩ := htarget i
  refine ⟨hf i, hpb, hdb, hrv, ?_⟩
  obtain ⟨j', hC, hCi, hCfin, hCnz, hkeep, hcls⟩ :=
    prepProper_diamond I Pin (hf i) (hBdef i) (hBi i) (hBfin i) j (hBnz i)
  obtain ⟨U, hU, hc, iso, g, hiso, hcls'⟩ :=
    prepFormedObject_lift I Idim hC hCfin j' hCnz hCi hpb hdb
  let C := prepFormedObject hC hCfin j' hCnz
  let hm : (G i).Hom C := IsProperSpecialCovariant.toHom hF Idim (hf i).toProper rfl (by
    intro x hx y hy he
    subst y
    have hx' : (x .vf, x .rv) ∈ B i := (mem_fromSorted_iff x).mp hx
    exact (MuVFObject.formExt_eq (G i) x hx).symm.trans
      ((formGraphObject_read (A i) hx').trans (hkeep _ hx').symm))
  let Φ := MuVFObject.Hom.comp Idim (MuVFObject.formGraphHom Idim (A i))
    (MuVFObject.Hom.comp Idim hm iso)
  refine ⟨U, hU, hc, Φ, g, ?_, (hclass i).trans (hcls.trans hcls')⟩
  intro x hx
  let y := T (formGraph (MuVFObject.formExt (A i)) (x .vf, x .rv))
  have hy : mixedPoint y.1 y.2 ∈ iso.toEssential.domain := hx.2.2
  have he : (Φ.toEssential.equiv ⟨x, hx⟩).val =
      mixedPoint y.1 (g (preparationLabel y)) := hiso _ hy
  have hx' : (x .vf, x .rv) ∈ fromSorted (D i) :=
    (mem_fromSorted_iff x).mp (Φ.toEssential.domain_subset hx)
  have hy' : y = T (formGraph (MuVFObject.formExt 𝒜) (x .vf, x .rv)) :=
    congrArg T (hgraph i _ hx')
  rw [he, hy']
  exact ⟨rfl, rfl⟩

/-- **Lemma 4.18, the proper part.** -/
theorem MuVFObject.exists_proper_lift_pieces (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) (Pin : PreparationInputs (L := L) (P := P) S) (pts : BaseVFPoints S)
    {k : ℕ} (𝒜 : MuVFObject M₀ S k) {ι : Type} [Finite ι]
    (D : ι → Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin 𝒜.rvArity))))
    (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i)) (hDA : ∀ i, D i ⊆ 𝒜.carrier)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    (hprop : ∀ i, MuVFObject.IsProperInvariantObject (MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i))) :
    ∃ (U : ι → MuRVObject M₀ S k) (hU : ∀ i, MuRVObject.IsDoublyBounded (U i))
      (hc : ∀ i, IsDoublyBoundedRV O (U i).carrier),
      (∀ i, (MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)).Isomorphic (MuRVObject.lift (U i))) ∧
      ∀ i, (muVFDiamondLevels O L P S).lpcls ⟨_, hprop i⟩ =
        (muVFDiamondLevels O L P S).lpcls
          ⟨MuRVObject.lift (U i),
            MuRVObject.isProperInvariantObject_lift I (U i) (hU i) (hc i)⟩ := by
  classical
  suffices h : ∀ i, ∃ (U : MuRVObject M₀ S k) (hU : MuRVObject.IsDoublyBounded U)
      (hc : IsDoublyBoundedRV O U.carrier),
      (MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)).Isomorphic (MuRVObject.lift U) ∧
      (muVFDiamondLevels O L P S).lpcls ⟨_, hprop i⟩ = (muVFDiamondLevels O L P S).lpcls
        ⟨MuRVObject.lift U,
          IntegrationTCVF.Section4.MuRVObject.isProperInvariantObject_lift I U hU hc⟩ by
    choose U hU hc hi hcls using h
    exact ⟨U, hU, hc, hi, hcls⟩

  cases k with
  | succ n =>
    obtain ⟨_, _, _, h⟩ := MuVFObject.exists_proper_lift_pieces_map
      I Idim Pin pts 𝒜 D hD hDA hdisj hprop
    intro i
    obtain ⟨_, _, _, _, U, hU, hc, Φ, _, _, hcls⟩ := h i
    exact ⟨U, hU, hc, ⟨Φ⟩, hcls⟩
  | zero =>
    intro i
    let A := MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)
    let G := MuVFObject.formGraphObject A
    let B : Pairs[0, 𝒜.rvArity + 1] := fromSorted G.carrier
    let j : Fin (𝒜.rvArity + 1) := Fin.last 𝒜.rvArity
    have hBdef : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ B) :=
      mixedPred_of_sorted mem_fromSorted_iff G.definable
    have hBi : IsProperInvariant O B :=
      IsProperInvariantPair.isProperInvariant_formGraph I (hprop i)
    have hBfin : ∀ a, {t | (a, t) ∈ B}.Finite := finiteTagFibers_fromSorted G.finiteFibers
    have hBnz : ∀ x ∈ B, x.2 j ≠ 0 := fun x hx => G.form_ne_zero ⟨mixedPoint x.1 x.2, hx⟩
    have hclass : (muVFDiamondLevels O L P S).lpcls ⟨A, hprop i⟩ =
        (muVFDiamondLevels O L P S).lpcls ⟨prepFormedObject hBdef hBfin j hBnz,
          prepFormedObject_proper I hBdef hBfin j hBnz hBi⟩ :=
      GradedScissors.lpcls_eq_of_iso (C := muVFDiamondLevels O L P S)
        ⟨formGraphDiamond I A (hprop i)⟩
    have hpb : rvHull O B = B := by
      refine le_antisymm (fun x hx => ?_) (subset_rvHull O _)
      obtain ⟨y, hy, he⟩ := hx
      have ht : (polydiscRVMap O y).2 = (polydiscRVMap O x).2 := congrArg Prod.snd he
      exact (Prod.ext (Subsingleton.elim y.1 x.1) ht) ▸ hy
    have hdb : IsDoublyBoundedVF O (Prod.fst '' B) :=
      (isDoublyBoundedVF_iff _).mpr ⟨1, one_ne_zero, fun _ _ p => Fin.elim0 p⟩
    obtain ⟨U, hU, hc, iso, _, _, hcls⟩ :=
      prepFormedObject_lift I Idim hBdef hBfin j hBnz hBi hpb hdb
    exact ⟨U, hU, hc, ⟨MuVFObject.Hom.comp Idim (MuVFObject.formGraphHom Idim A) iso⟩,
      hclass.trans hcls⟩

/-- **Every proper invariant object of `μVF[k]` has the class of the lift of an object of
`μRV^db[k]`** in `K₊ μVF^◇[k]` (Lemma 4.18, the proper part, with one piece). -/
theorem MuVFObject.exists_diamond_lift (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) (Pin : PreparationInputs (L := L) (P := P) S) (pts : BaseVFPoints S)
    {k : ℕ} (𝒜 : (muVFDiamondLevels O L P S).Obj k) :
    ∃ (U : MuRVObject M₀ S k) (hU : MuRVObject.IsDoublyBounded U)
      (hc : IsDoublyBoundedRV O U.carrier),
      (muVFDiamondLevels O L P S).lpcls 𝒜 = (muVFDiamondLevels O L P S).lpcls
        ⟨MuRVObject.lift U,
          IntegrationTCVF.Section4.MuRVObject.isProperInvariantObject_lift I U hU hc⟩ := by
  change {A : MuVFObject M₀ S k // MuVFObject.IsProperInvariantObject A} at 𝒜
  have hs : 𝒜.1.carrier ⊆ 𝒜.1.carrier := subset_rfl
  have he : MuVFObject.restrict 𝒜.1 𝒜.1.carrier 𝒜.1.definable hs = 𝒜.1 := by
    obtain ⟨A, hA⟩ := 𝒜
    cases A
    rfl
  obtain ⟨U, hU, hc, _, hcls⟩ :=
    IntegrationTCVF.Section4.MuVFObject.exists_proper_lift_pieces I Idim Pin pts 𝒜.1
      (ι := Unit) (fun _ => 𝒜.1.carrier) (fun _ => 𝒜.1.definable) (fun _ => hs)
      (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun _ => he.symm ▸ 𝒜.2)
  refine ⟨U (), hU (), hc (), ?_⟩
  have ho : (⟨_, he.symm ▸ 𝒜.2⟩ : (muVFDiamondLevels O L P S).Obj k) = 𝒜 := Subtype.ext he
  exact ho ▸ hcls ()


/-- **Lemma 4.18 on the `RV`-hull of `A_ω`**: one special bijection `T` on `RVH(A_ω)` (the first
paper's `preparationHull` of the form graph `A_ω = {(x, ω(x))}`), the composite of a chain with
definable steps and with Jacobian `1`, induces for every `i` a morphism of `μVF[k]` from `(A_i, ω)`
onto `μL U_i`: its field part is `x ↦ T(x, ω(x))` and its `RV`-part a function of the
`RV`-polydisc label of `T(x, ω(x))`. -/
theorem MuVFObject.exists_lift_pieces_hull {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) {k : ℕ} (𝒜 : MuVFObject M₀ S k)
    {ι : Type} [Finite ι]
    (D : ι → Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin 𝒜.rvArity))))
    (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i)) (hDA : ∀ i, D i ⊆ 𝒜.carrier) :
    ∃ (τ : Type) (_ : Finite τ)
      (T : (Fin k → K) × (Fin (𝒜.rvArity + 1) → RV0 O) → (Fin k → K) × (τ → RV0 O)),
      SpecialChain O (Fin k)
        (preparationHull O
          (fromSorted (IntegrationTCVF.Section4.MuVFObject.formGraphObject 𝒜).carrier)) T ∧
      (∃ len, DefinableSpecialChainOfLength O hO.out P S k len
        (preparationHull O
          (fromSorted (IntegrationTCVF.Section4.MuVFObject.formGraphObject 𝒜).carrier)) T) ∧
      PrepUnimodularOn (L := L) (P := P) S univ T ∧
      ∀ i, ∃ (U : MuRVObject M₀ S k)
        (Φ : (MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)).Hom (MuRVObject.lift U))
        (g : (Fin k → RV0 O) × (τ → RV0 O) → (Fin U.arity → RV0 O)),
        ∀ x (hx : x ∈ Φ.toEssential.domain),
          (Φ.toEssential.equiv ⟨x, hx⟩).val .vf =
            (T (formGraph (IntegrationTCVF.Section4.MuVFObject.formExt 𝒜) (x .vf, x .rv))).1 ∧
          (Φ.toEssential.equiv ⟨x, hx⟩).val .rv =
            g (preparationLabel
              (T (formGraph (IntegrationTCVF.Section4.MuVFObject.formExt 𝒜) (x .vf, x .rv)))) := by
  let A (i : ι) := IntegrationTCVF.Section4.MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)
  let B := IntegrationTCVF.Section4.MuVFObject.formGraphObject 𝒜
  let Bᵢ (i : ι) := IntegrationTCVF.Section4.MuVFObject.formGraphObject (A i)
  have hgraph (i : ι) (x : (Fin k → K) × (Fin 𝒜.rvArity → RV0 O))
      (hx : x ∈ IntegrationTCVF.Section4.fromSorted (D i)) :
      IntegrationTCVF.Section4.formGraph (IntegrationTCVF.Section4.MuVFObject.formExt (A i)) x =
        IntegrationTCVF.Section4.formGraph
          (IntegrationTCVF.Section4.MuVFObject.formExt 𝒜) x := by
    obtain ⟨a, t⟩ := x
    have hform := (IntegrationTCVF.Section4.MuVFObject.formExt_of_mem (A i) hx).trans
      (IntegrationTCVF.Section4.MuVFObject.formExt_of_mem 𝒜 (hDA i hx)).symm
    exact congrArg (fun w => (a, Fin.snoc (α := fun _ => RV0 O) t w)) hform
  have hBsubset (i : ι) : (Bᵢ i).carrier ⊆ B.carrier := by
    rintro y ⟨p, hp, he⟩
    exact ⟨p, hDA i hp, (hgraph i p hp).symm.trans he⟩
  have hBdef (i : ι) := (Bᵢ i).definable
  -- The ordinary preparation on the graph tests membership in each graph piece.
  obtain ⟨τ, hτ, T, hchain, ⟨len, hsteps⟩, huni, hpieces⟩ :=
    IntegrationTCVF.Section4.MuVFObject.exists_lift_pieces hF Idim Pin B
      (fun i => (Bᵢ i).carrier) hBdef hBsubset
  have hB : SortedDefinableOver M₀ S.carrier
      {x | mixedTuple x ∈ IntegrationTCVF.Section4.fromSorted B.carrier} := by
    convert B.definable using 1
    exact Set.ext fun x => (IntegrationTCVF.Section4.mem_fromSorted_iff x).symm
  have hhull := IntegrationTCVF.Section4.preparationHull_definable hB
  refine ⟨τ, hτ, T, hchain.restrict (subset_univ _), ⟨len, ?_⟩, huni, fun i => ?_⟩
  · exact (IntegrationTCVF.Section4.definableSpecialChain_restrict hsteps
      (subset_univ _) hhull).1
  · obtain ⟨U, f, g, hf⟩ := hpieces i
    change (Bᵢ i).Hom (IntegrationTCVF.Section4.MuRVObject.lift U) at f
    let Φ := IntegrationTCVF.Section3.MuVFObject.Hom.comp Idim
      (IntegrationTCVF.Section4.MuVFObject.formGraphHom Idim (A i)) f
    refine ⟨U, Φ, g, fun x hx => ?_⟩
    let p := IntegrationTCVF.Section4.formGraph
      (IntegrationTCVF.Section4.MuVFObject.formExt (A i)) (x .vf, x .rv)
    have hp : mixedPoint p.1 p.2 ∈ f.toEssential.domain := hx.2
    have hx' := (IntegrationTCVF.Section4.mem_fromSorted_iff x).mp
      (Φ.toEssential.domain_subset hx)
    rw [← hgraph i (x .vf, x .rv) hx']
    exact hf (mixedPoint p.1 p.2) hp

end IntegrationTCVF.Section4

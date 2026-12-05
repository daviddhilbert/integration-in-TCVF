module

public import TCVFSection4.DiamondPreparation
public import TCVFSection4.DiamondIsoLift
import all TCVFSection4.DiamondIsoLift

/-!
# Corollary 4.28, the second half

`corollary_4_28_diamond`: the lifting map induces a surjective homomorphism
`K₊ μRV^db[k] → K₊ μVF^◇[k]` with `[U] ↦ [μL U]` for every object `U` of `μRV^db[k]` whose
coordinates are doubly bounded. Every object of `μRV^db[k]` is isomorphic to such an object (its
points recoded by their labels and their ranks in the finite label fibers), so this determines the
homomorphism; for an object with a coordinate `0` the lift is not proper invariant.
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

variable {F : OrderedFieldTerms L}

local notation "◇" => muVFDiamondLevels O L P

/-- A definable recoding preserving the labels and forms is an isomorphism of `μRV[k]`. -/
theorem isomorphic_of_diamond_recoding {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k : ℕ} {U V : MuRVObject M₀ S k} (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph fun x => (e x).val))
    (hl : ∀ x, V.label (e x) = U.label x) (hf : ∀ x, V.form (e x) = U.form x) :
    U.Isomorphic V := by
  refine rvHom_of_perm laws sat U V e he 1 hl fun x => ?_
  rw [show ((Equiv.Perm.sign (1 : Equiv.Perm (Fin k)) : ℤ) : Residue O) = 1 by simp,
    residueRV_one, mul_one (M := RV0 O), hf]

/-- The label and rank in its fibre give an isomorphic representative with doubly bounded
coordinates and the same labels and forms. -/
theorem exists_diamond_recoding (hF : InterpretsOrderedFieldTerms (A := K) F)
    {S : SortedSubstructure M₀} (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k : ℕ} (U : MuRVObject M₀ S k) (hU : U.IsDoublyBounded) :
    ∃ (V : MuRVObject M₀ S k) (e : U.carrier ≃ V.carrier),
      V.IsDoublyBounded ∧ IsDoublyBoundedRV O V.carrier ∧
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val) ∧
      (∀ x, V.label (e x) = U.label x) ∧ (∀ x, V.form (e x) = U.form x) ∧ U.Isomorphic V := by
  classical
  let _ := rvLinearOrder O hO.out
  let lt (x y : Fin U.arity → RV0 O) := toLex x < toLex y
  let R := U.toRVObject
  have hlt := canonical_lex_definable (J := L) O hO.out P S (n := U.arity)
  obtain ⟨n, hdisj, hcover⟩ := R.tag_partition lt (fun D hD hanti hne => sat D hD hanti hne)
  let A (i : Fin n) := R.tagPiece lt i.val
  have hr (x : U.carrier) : ∃ i : Fin n, x.val ∈ A i :=
    mem_iUnion.mp (hcover.symm ▸ x.property)
  let rank (x : U.carrier) : Fin n := (hr x).choose
  have hrank (x : U.carrier) : x.val ∈ A (rank x) := (hr x).choose_spec
  have heq (x : U.carrier) (i : Fin n) (hi : x.val ∈ A i) : rank x = i := by
    by_contra h
    exact Set.disjoint_left.mp (hdisj h) (hrank x) hi
  let tag (i : Fin n) := natRVEmbedding O hO.out (i.val + 1)
  have htag (i : Fin n) : tag i ∈ S.carrier .rv := by
    let B := subfieldOfFieldSubstructure F hF (vfReductOfSortedSubstructure O hO.out P S)
    refine natRVEmbedding_mem_base O hO.out P S (fun j => ?_) (i.val + 1)
    exact (mem_subfieldOfFieldSubstructure F hF _ _).mp (natCast_mem B j)
  have hunit (i : Fin n) : unsignedValue O (tag i) = 1 := by
    let _ := residueLinearOrder O hO.out
    let _ := residue_isOrderedRing O hO.out
    change unsignedValue O (natRVEmbedding O hO.out (i.val + 1)) = 1
    rw [natRVEmbedding_apply, rv_natCast O hO.out]
    exact unsignedValue_residueRV_of_ne_zero O (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  let code (x : U.carrier) : Fin (k + 1) → RV0 O := Fin.snoc (U.label x) (tag (rank x))
  have hinj : Function.Injective code := by
    intro x y h
    have hl : U.label x = U.label y := funext fun j => by
      simpa [code] using congrFun h j.castSucc
    have ht : tag (rank x) = tag (rank y) := by
      simpa [code] using congrFun h (Fin.last k)
    have he : rank x = rank y :=
      Fin.ext (Nat.add_right_cancel ((natRVEmbedding O hO.out).injective ht))
    have hh := R.tagPiece_injective lt (fun h g => lt_trans h g) (fun _ => lt_irrefl _)
      (fun a b ne => lt_or_gt_of_ne (fun e => ne (toLex.injective e))) (rank x).val
      (a₁ := ⟨x.val, hrank x⟩) (a₂ := ⟨y.val, he.symm ▸ hrank y⟩) hl
    exact Subtype.ext (congrArg (fun z : A (rank x) => z.val) hh)
  have hcode : SortedDefinableOver M₀ S.carrier (rvGraph code) := by
    let J := Fin U.arity ⊕ Fin (k + 1)
    let rename : Fin U.arity ⊕ Fin k → J := Sum.elim Sum.inl (fun j => .inr j.castSucc)
    have hL : isRVSet M₀ S {w : Fin U.arity ⊕ Fin k → RV0 O | ∃ x : U.carrier,
        x.val = w ∘ Sum.inl ∧ U.label x = w ∘ Sum.inr} := U.graph
    let D (i : Fin n) : Set (J → RV0 O) :=
      {w | w ∘ Sum.inl ∈ A i} ∩
        ({w | w ∘ rename ∈ {a | ∃ x : U.carrier,
          x.val = a ∘ Sum.inl ∧ U.label x = a ∘ Sum.inr}} ∩
          {w | w (.inr (Fin.last k)) = tag i})
    have hD (i : Fin n) : isRVSet M₀ S (D i) := isRVSet_inter
      (isRVSet_precomp Sum.inl (R.tagPiece_definable lt hlt i.val))
      (isRVSet_inter (isRVSet_precomp rename hL) (isRVSet_eq_param _ _ (htag i)))
    have h : SortedDefinableOver M₀ S.carrier
        {a : SortedAssignment (CanonicalSort O) (RVVariables J) | a .rv ∈ ⋃ i, D i} :=
      isRVSet_iUnion hD
    convert h using 1
    ext a
    change (∃ x : U.carrier, x.val = a .rv ∘ Sum.inl ∧ code x = a .rv ∘ Sum.inr) ↔
      a .rv ∈ ⋃ i, D i
    rw [mem_iUnion]
    constructor
    · rintro ⟨x, hx, hc⟩
      refine ⟨rank x, ?_, ⟨x, hx, funext fun j => ?_⟩, ?_⟩
      · change a .rv ∘ Sum.inl ∈ A (rank x)
        exact hx ▸ hrank x
      · simpa [code, rename] using congrFun hc j.castSucc
      · simpa [code] using (congrFun hc (Fin.last k)).symm
    · rintro ⟨i, hi, ⟨x, hx, hl⟩, ht⟩
      refine ⟨x, hx, funext fun j => ?_⟩
      change a .rv ∘ Sum.inl ∈ A i at hi
      have hi' := heq x i (hx.symm ▸ hi)
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simpa [code, hi'] using ht.symm
      · simpa [code, rename] using congrFun hl l
  let W := range code
  let e := Equiv.ofInjective code hinj
  have heinv := definable_rvGraph_inverse (M := M₀) (A := S.carrier) e hcode
  let l (x : U.carrier) : (univ : Set (Fin k → RV0 O)) := ⟨U.label x, mem_univ _⟩
  let f (x : U.carrier) : (univ : Set (Fin 1 → RV0 O)) := ⟨fun _ => U.form x, mem_univ _⟩
  let V : MuRVObject M₀ S k :=
    { arity := k + 1
      carrier := W
      definable := definable_range_of_rvGraph code hcode
      label := U.label ∘ e.symm
      graph := definable_rvGraph_comp e.symm l heinv U.graph
      nonzero := fun x => U.nonzero (e.symm x)
      finiteFibers := fun a => (U.finiteFibers a).preimage (f := e.symm) e.symm.injective.injOn
      form := U.form ∘ e.symm
      form_ne_zero := fun x => U.form_ne_zero (e.symm x)
      form_graph := definable_rvGraph_comp e.symm f heinv U.form_graph }
  have hl (x : U.carrier) : V.label (e x) = U.label x :=
    congrArg U.label (e.symm_apply_apply x)
  have hf (x : U.carrier) : V.form (e x) = U.form x :=
    congrArg U.form (e.symm_apply_apply x)
  refine ⟨V, e, ?_, ?_, hcode, hl, hf, isomorphic_of_diamond_recoding laws sat e hcode hl hf⟩
  · obtain ⟨γ, hγ⟩ := hU
    exact ⟨γ, fun x => hγ (e.symm x)⟩
  · obtain ⟨δ, hδ, hb⟩ := RVObject.exists_label_bound (U := R) hU
    have hmin : min δ 1 ≠ 0 := ne_of_gt (lt_min (zero_lt_iff.mpr hδ) zero_lt_one)
    have hinv : δ⁻¹ ≤ (min δ 1)⁻¹ := (inv_le_inv₀ (zero_lt_iff.mpr hδ)
      (zero_lt_iff.mpr hmin)).mpr (min_le_left _ _)
    refine (isDoublyBoundedRV_iff W).mpr ⟨min δ 1, hmin, ?_⟩
    rintro _ ⟨x, rfl⟩ j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simpa only [code, Fin.snoc_last, hunit] using And.intro (min_le_right δ 1)
        ((one_le_inv₀ (zero_lt_iff.mpr hmin)).mpr (min_le_right δ 1))
    · simpa only [code, Fin.snoc_castSucc] using
        And.intro ((min_le_left δ 1).trans (hb x l).1) ((hb x l).2.trans hinv)

/-- Conjugating an RV morphism by recodings of its tags preserves both Jacobian identities. -/
private theorem diamond_recoding_isomorphic {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) {k : ℕ} {U V U' V' : MuRVObject M₀ S k}
    (e : U.carrier ≃ U'.carrier) (d : V.carrier ≃ V'.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph fun x => (e x).val))
    (hd : SortedDefinableOver M₀ S.carrier (rvGraph fun x => (d x).val))
    (hel : ∀ x, U'.label (e x) = U.label x) (hdl : ∀ x, V'.label (d x) = V.label x)
    (hef : ∀ x, U'.form (e x) = U.form x) (hdf : ∀ x, V'.form (d x) = V.form x)
    (h : U.Isomorphic V) : U'.Isomorphic V' := by
  obtain ⟨f⟩ := h
  let f₀ : U.carrier ≃ V.carrier := f.toEquiv
  let g := (e.symm.trans f₀).trans d
  have hg (x : U.carrier) : g (e x) = d (f₀ x) := by
    change d (f₀ (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  have hc : U'.data.correspondence V'.data g = U.data.correspondence V.data f₀ := by
    ext p
    change (∃ x, (U'.label x, V'.label (g x)) = p) ↔
      ∃ x, (U.label x, V.label (f₀ x)) = p
    simp only [e.surjective.exists, hg, hel, hdl]
  obtain ⟨B, hB, hdim, hgen⟩ := f.generic
  let A := U.carrier ∩ B
  have hA : isRVSet M₀ S A := U.definable.inter hB
  have hAU : A ⊆ U.carrier := inter_subset_left
  let C := ObjectLift.tagImage (U := U.toRVObject) (V := U'.toRVObject) e A
  have hC : isRVSet M₀ S C := ObjectLift.tagImage_definable e he hA
  have hCdim : RVDimLT O C k := by
    have hEq := OrdinaryRVProjectionLaws.dim_eq laws (A := A) (B := C)
      ⟨ObjectLift.restrictIso e he hAU hA,
        (ObjectLift.restrictIso_definable e he hAU hA).mono fun _ => subset_univ _⟩
    unfold RVDimLT
    rw [← hEq]
    exact RVDimLT.mono O hdim inter_subset_right
  refine ⟨⟨g, definable_rvGraph_comp (e.symm.trans f₀) d
    (definable_rvGraph_comp e.symm f₀ (definable_rvGraph_inverse e he) f.definable) hd,
    ⟨C, hC, hCdim, ?_⟩, ?_⟩⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨J, hJ, hform⟩ := hgen x fun hx => hy ⟨x, ⟨x.property, hx⟩, rfl⟩
    refine ⟨J, ?_, ?_⟩
    · change HasNormalizedJacobian O (U'.data.correspondence V'.data g)
        (U'.label (e x)) (V'.label (g (e x))) J
      rw [hc, hg, hel, hdl]
      exact hJ
    · change U'.form (e x) = V'.form (g (e x)) *
        rvJacobian O (U'.label (e x)) (V'.label (g (e x))) J
      rw [hg, hel, hdl, hef, hdf]
      exact hform
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    change unsignedValue O (U'.form (e x)) = unsignedValue O (V'.form (g (e x))) *
      absGammaJacobian O (U'.label (e x)) (V'.label (g (e x)))
    rw [hg, hel, hdl, hef, hdf]
    exact f.everywhere x

/-- A definable bijection preserving labels and forms gives a diamond step between the lifts
of objects with doubly bounded labels and coordinates. -/
private def diamondLiftRecodingStep {S : SortedSubstructure M₀} {k : ℕ}
    {U V : MuRVObject M₀ S k}
    (hU : U.IsDoublyBounded) (hV : V.IsDoublyBounded)
    (hUc : IsDoublyBoundedRV O U.carrier) (hVc : IsDoublyBoundedRV O V.carrier)
    (e : U.carrier ≃ V.carrier)
    (hE : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (hlabel : ∀ x, V.label (e x) = U.label x) (hform : ∀ x, V.form (e x) = U.form x) :
    DiamondStep (MuRVObject.lift U) (MuRVObject.lift V) := by
  classical
  let A := MuRVObject.lift U
  let B := MuRVObject.lift V
  let ψ (t : Fin U.arity → RV0 O) : Fin V.arity → RV0 O :=
    if ht : t ∈ U.carrier then (e ⟨t, ht⟩).val else 0
  let f (x : (Fin k → K) × (Fin U.arity → RV0 O)) := (x.1, ψ x.2)
  have hmem (W : MuRVObject M₀ S k) {a : Fin k → K} {t : Fin W.arity → RV0 O} :
      (a, t) ∈ fromSorted (MuRVObject.lift W).carrier ↔
        ∃ ht : t ∈ W.carrier, W.label ⟨t, ht⟩ = rv O ∘ a :=
    MuRVObject.mem_lift_iff W (mixedPoint a t)
  have hmap : MapsTo f (fromSorted A.carrier) (fromSorted B.carrier) := by
    intro x hx
    obtain ⟨ht, hl⟩ := (hmem U).mp hx
    change (x.1, ψ x.2) ∈ fromSorted B.carrier
    rw [show ψ x.2 = (e ⟨_, ht⟩).val from dite_eq_left ht]
    apply (hmem V).mpr
    exact ⟨(e ⟨x.2, ht⟩).property, (hlabel _).trans hl⟩
  refine IntegrationTCVF.Section4.diamondRecodingStep (MuRVObject.isProperInvariant_lift U hU hUc).1
    (MuRVObject.isProperInvariant_lift V hV hVc).1 ψ ?_ ?_ ?_ ?_
  · have heq := MixedPred.iInter fun i : Fin k =>
      MixedPred.eq_vf (S := S) (R := Fin U.arity ⊕ Fin V.arity) (Sum.inl i) (Sum.inr i)
    have hA := mixedPred_of_sorted mem_fromSorted_iff A.definable
    have he := mixedPred_of_isRVSet (I := Fin k ⊕ Fin k)
      (D := {t | ∃ x : U.carrier, x.val = t ∘ Sum.inl ∧ (e x).val = t ∘ Sum.inr}) hE id
    refine ((hA.comap Sum.inl Sum.inl).and (heq.and he)).congr fun v t => ?_
    refine and_congr_right fun hx => ?_
    obtain ⟨ht, _⟩ := (hmem U).mp hx
    change (∀ i : Fin k, v (.inl i) = v (.inr i)) ∧
      (∃ z : U.carrier, z.val = t ∘ Sum.inl ∧ (e z).val = t ∘ Sum.inr) ↔
      (v ∘ Sum.inl, ψ (t ∘ Sum.inl)) = (v ∘ Sum.inr, t ∘ Sum.inr)
    rw [show ψ (t ∘ Sum.inl) = (e ⟨_, ht⟩).val from dite_eq_left ht]
    constructor
    · rintro ⟨hv, z, hz, hez⟩
      have hz' : z = ⟨t ∘ Sum.inl, ht⟩ := Subtype.ext hz
      subst z
      exact Prod.ext (funext hv) hez
    · intro h
      exact ⟨congrFun (congrArg Prod.fst h), ⟨_, ht⟩, rfl, congrArg Prod.snd h⟩
  · intro x hx y hy hxy
    obtain ⟨ht, _⟩ := (hmem U).mp hx
    obtain ⟨hs, _⟩ := (hmem U).mp hy
    have h := congrArg Prod.snd hxy
    change ψ x.2 = ψ y.2 at h
    rw [show ψ x.2 = (e ⟨_, ht⟩).val from dite_eq_left ht,
      show ψ y.2 = (e ⟨_, hs⟩).val from dite_eq_left hs] at h
    have hv := congrArg Prod.fst hxy
    change x.1 = y.1 at hv
    exact Prod.ext hv (congrArg Subtype.val (e.injective (Subtype.ext h)))
  · refine Subset.antisymm hmap.image_subset ?_
    intro y hy
    obtain ⟨ht, hl⟩ := (hmem V).mp hy
    obtain ⟨z, hz⟩ := e.surjective ⟨y.2, ht⟩
    have hψ : ψ z.val = y.2 := (dite_eq_left z.property).trans (congrArg Subtype.val hz)
    refine ⟨(y.1, z.val), (hmem U).mpr ⟨z.property, ?_⟩, Prod.ext rfl hψ⟩
    exact (hlabel z).symm.trans ((congrArg V.label hz).trans hl)
  · rintro ⟨a, t⟩ hx
    obtain ⟨ht, _⟩ := (hmem U).mp hx
    have hy := hmap hx
    rw [MuVFObject.formExt_of_mem A hx, MuVFObject.formExt_of_mem B hy]
    let x := ObjectLift.tag U.toRVObject ⟨mixedPoint a t, hx⟩
    let y := ObjectLift.tag V.toRVObject ⟨mixedPoint a (ψ t), hy⟩
    change U.form x = V.form y
    have hxt : x = ⟨t, ht⟩ := Subtype.ext (ObjectLift.tag_val _ _)
    have hyt : y = e ⟨t, ht⟩ :=
      Subtype.ext ((ObjectLift.tag_val _ _).trans (dite_eq_left ht))
    rw [hxt, hyt, hform]

/-- A label- and form-preserving recoding induces an isomorphism on a definable restriction. -/
private theorem diamond_restrict_tagImage_isomorphic {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k : ℕ} {U V : MuRVObject M₀ S k} (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph fun x => (e x).val))
    (hl : ∀ x, V.label (e x) = U.label x) (hf : ∀ x, V.form (e x) = U.form x)
    {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier) :
    (U.restrict A hA hAU).Isomorphic
      (V.restrict (ObjectLift.tagImage (U := U.toRVObject) (V := V.toRVObject) e A)
        (ObjectLift.tagImage_definable e he hA) (ObjectLift.tagImage_subset e A)) := by
  let g := ObjectLift.restrictIso e he hAU hA
  have hg (x : A) :
      (⟨(g x).val, ObjectLift.tagImage_subset e A (g x).property⟩ : V.carrier) =
        e ⟨x.val, hAU x.property⟩ :=
    Subtype.ext (ObjectLift.restrictIso_apply e he hAU hA x)
  exact isomorphic_of_diamond_recoding laws sat g (ObjectLift.restrictIso_definable e he hAU hA)
    (fun x => (congrArg V.label (hg x)).trans (hl ⟨x.val, hAU x.property⟩))
    (fun x => (congrArg V.form (hg x)).trans (hf ⟨x.val, hAU x.property⟩))

/-- A recoding of the tags carries a partition into two pieces to a partition of its target. -/
private theorem diamond_tagImage_partition {S : SortedSubstructure M₀}
    {k : ℕ} {U V : MuRVObject M₀ S k} (e : U.carrier ≃ V.carrier)
    {A B : Set (Fin U.arity → RV0 O)} (hd : Disjoint A B) (hcov : A ∪ B = U.carrier) :
    Disjoint (ObjectLift.tagImage (U := U.toRVObject) (V := V.toRVObject) e A)
        (ObjectLift.tagImage e B) ∧
      ObjectLift.tagImage e A ∪ ObjectLift.tagImage e B = V.carrier := by
  refine ⟨Set.disjoint_left.mpr ?_, le_antisymm
    (union_subset (ObjectLift.tagImage_subset e A) (ObjectLift.tagImage_subset e B)) ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    exact Set.disjoint_left.mp hd ha (e.injective (Subtype.ext hba) ▸ hb)
  · intro y hy
    let x := e.symm ⟨y, hy⟩
    have hx : x.val ∈ A ∪ B := hcov.symm ▸ x.property
    have hxy : (e x).val = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    exact hx.elim (fun ha => Or.inl ⟨x, ha, hxy⟩) (fun hb => Or.inr ⟨x, hb, hxy⟩)

/-- **Corollary 4.28, the second half.** -/
theorem corollary_4_28_diamond (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    (k : ℕ) :
    ∃ φ : (muRVdb M₀ S).LevelPlus k →+ (muVFDiamondLevels O L P S).LevelPlus k,
      (∀ (U : (muRVdb M₀ S).Obj k) (hc : IsDoublyBoundedRV O U.1.carrier),
        φ ((muRVdb M₀ S).lpcls U) = (muVFDiamondLevels O L P S).lpcls
          ⟨MuRVObject.lift U.1,
            IntegrationTCVF.Section4.MuRVObject.isProperInvariantObject_lift I U.1 U.2 hc⟩) ∧
      Function.Surjective φ := by
  have hF := I.section2.terms
  have sat : RVCountableSaturation S :=
    IntegrationTCVF.Section4.LiftInputs.rvCountableSaturation Lin
  classical
  let C := muRVdb M₀ S
  let D := muVFDiamondLevels O L P S
  choose R e hR hcR he hl hf hRiso using
    fun U : C.Obj k => exists_diamond_recoding hF laws sat U.1 U.2
  let b (U : C.Obj k) : D.LevelPlus k :=
    D.lpcls (IntegrationTCVF.Section4.diamondLift I (R U) (hR U) (hcR U))
  have hgood (U : C.Obj k) (hc : IsDoublyBoundedRV O U.1.carrier) :
      b U = D.lpcls (IntegrationTCVF.Section4.diamondLift I U.1 U.2 hc) :=
    (GradedScissors.lpcls_eq_of_iso (C := D)
      (U := IntegrationTCVF.Section4.diamondLift I U.1 U.2 hc)
      (V := IntegrationTCVF.Section4.diamondLift I (R U) (hR U) (hcR U))
      ⟨diamondLiftRecodingStep U.2 (hR U) hc (hcR U) (e U) (he U) (hl U) (hf U)⟩).symm
  have hiso (U V : C.Obj k) (h : C.Iso U V) : b U = b V :=
    MuRVObject.diamond_lpcls_lift_eq I Idim Pin Lin laws tsmooth T separate rdi
      (R U) (R V) (hR U) (hR V) (hcR U) (hcR V)
      (diamond_recoding_isomorphic laws (e U) (e V) (he U) (he V) (hl U) (hl V) (hf U) (hf V) h)
  have hpiece (U V : C.Obj k) {A : Set (Fin U.1.arity → RV0 O)} (hA : isRVSet M₀ S A)
      (hAU : A ⊆ U.1.carrier) (h : (U.1.restrict A hA hAU).Isomorphic V.1) :
      let A' := ObjectLift.tagImage (U := U.1.toRVObject) (V := (R U).toRVObject) (e U) A
      let hA' := ObjectLift.tagImage_definable (e U) (he U) hA
      let hA'R := ObjectLift.tagImage_subset (e U) A
      D.lpcls (IntegrationTCVF.Section4.diamondLift I ((R U).restrict A' hA' hA'R)
        (MuRVObject.restrict_isDoublyBounded (hR U) A' hA' hA'R)
        (isDoublyBoundedRV_mono (hcR U) hA'R)) = b V := by
    dsimp only
    let W : C.Obj k := ⟨U.1.restrict A hA hAU, MuRVObject.restrict_isDoublyBounded U.2 A hA hAU⟩
    let W' : C.Obj k := ⟨_, MuRVObject.restrict_isDoublyBounded (hR U) _
      (ObjectLift.tagImage_definable (e U) (he U) hA) (ObjectLift.tagImage_subset (e U) A)⟩
    have hW : C.Iso W W' :=
      diamond_restrict_tagImage_isomorphic laws sat (e U) (he U) (hl U) (hf U) hA hAU
    have hcW' : IsDoublyBoundedRV O W'.1.carrier :=
      isDoublyBoundedRV_mono (hcR U) (ObjectLift.tagImage_subset (e U) A)
    exact (hgood W' hcW').symm.trans ((hiso W W' hW).symm.trans (hiso W V h))
  have hcut (U V W : C.Obj k) (h : C.IsCut U V W) : b U = b V + b W := by
    obtain ⟨A, B, hA, hB, hAU, hBU, hd, hcov, hV, hW⟩ := h
    obtain ⟨hd', hcov'⟩ := diamond_tagImage_partition (U := U.1) (V := R U) (e U) hd hcov
    exact (IntegrationTCVF.Section4.diamondLpcls_lift_split I (R U) (hR U) (hcR U)
      (ObjectLift.tagImage_definable (e U) (he U) hA)
      (ObjectLift.tagImage_definable (e U) (he U) hB)
      (ObjectLift.tagImage_subset (e U) A) (ObjectLift.tagImage_subset (e U) B) hd' hcov').trans
      (congrArg₂ (· + ·) (hpiece U V hA hAU hV) (hpiece U W hB hBU hW))
  have hzero (U : C.Obj k) (h : C.IsEmpty U) : b U = 0 := by
    have hU : U.1.carrier = ∅ := h
    obtain ⟨f⟩ := hRiso U
    have hE : (R U).carrier = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      (eq_empty_iff_forall_notMem.mp hU) _ (f.toEquiv.symm ⟨y, hy⟩).property
    exact GradedScissors.lpcls_eq_zero (C := D) (MuRVObject.lift_carrier_eq_empty (R U) hE)
  let φ := GradedScissors.LevelPlus.lift b hiso hcut hzero
  have hφ (U : C.Obj k) (hc : IsDoublyBoundedRV O U.1.carrier) :
      φ (C.lpcls U) = D.lpcls (IntegrationTCVF.Section4.diamondLift I U.1 U.2 hc) :=
    (GradedScissors.LevelPlus.lift_lpcls b hiso hcut hzero U).trans (hgood U hc)
  refine ⟨φ, hφ, levelPlus_surjective φ fun A => ?_⟩
  obtain ⟨U, hU, hc, hcls⟩ := IntegrationTCVF.Section4.MuVFObject.exists_diamond_lift I Idim Pin
    (LiftInputs.baseVFPoints Lin) A
  exact ⟨C.lpcls ⟨U, hU⟩, (hφ ⟨U, hU⟩ hc).trans hcls.symm⟩

end IntegrationTCVF.Section4

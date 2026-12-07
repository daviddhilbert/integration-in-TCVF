module

public import TCVFSection4.LiftFactorizationPaperRecursion
import all TCVFSection4.DiamondIsoLift

/-!
# Lemma 4.24 · Recoding tags of lifts

Relabeling a measured RV lift by its injective label gives a relatively unary path in each
direction. The maps fix the field coordinates and preserve the forms.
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
local notation "Point[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)
local notation "MixedOver(" S ")" => MixedPred (O := O) (J := L) (P := P) S

attribute [local instance] Preorder.topology

/-- Lemma 4.24 permits relabeling a lift by a definable equivalence preserving its field
fibers and volume forms. -/
private theorem pointwisePath_recode_lifts {S : SortedSubstructure M₀} {k : ℕ}
    {U V : MuRVObject M₀ S k} (e : U.carrier ≃ V.carrier)
    (hgraph : SortedDefinableOver M₀ S.carrier (rvGraph (fun u => (e u).val)))
    (hlabel : ∀ u, V.label (e u) = U.label u)
    (hform : ∀ u, V.form (e u) = U.form u) :
    ∃ g, PointwiseUnaryPath (Section4.MuRVObject.lift U) (Section4.MuRVObject.lift V) g ∧
      ∀ x ∈ Section4.fromSorted (Section4.MuRVObject.lift U).carrier,
        ∃ hu : x.2 ∈ U.carrier, (g x).2 = (e ⟨x.2, hu⟩).val := by
  classical
  let A := Section4.MuRVObject.lift U
  let B := Section4.MuRVObject.lift V
  let ψ (u : Fin U.arity → RV0 O) := if hu : u ∈ U.carrier then (e ⟨u, hu⟩).val else 0
  have hψ (u : U.carrier) : ψ u.val = (e u).val := dite_eq_left u.property
  have hΨ := (Section4.definable_tuple_graph (fun u => (e u).val) ψ hψ).mp hgraph
  have hA (x : Point[k, U.arity]) :
      x ∈ Section4.fromSorted A.carrier ↔
        ∃ hx : x.2 ∈ U.carrier, U.label ⟨x.2, hx⟩ = rv O ∘ x.1 :=
    Section4.MuRVObject.mem_lift_iff U (mixedPoint x.1 x.2)
  have hB (x : Point[k, V.arity]) :
      x ∈ Section4.fromSorted B.carrier ↔
        ∃ hx : x.2 ∈ V.carrier, V.label ⟨x.2, hx⟩ = rv O ∘ x.1 :=
    Section4.MuRVObject.mem_lift_iff V (mixedPoint x.1 x.2)
  have hmaps : MapsTo (fun x : Point[k, U.arity] => (x.1, ψ x.2))
      (Section4.fromSorted A.carrier) (Section4.fromSorted B.carrier) := by
    intro x hx
    obtain ⟨hu, hl⟩ := (hA x).mp hx
    have he := hψ ⟨x.2, hu⟩
    change ψ x.2 = _ at he
    exact (hB ((x.1, ψ x.2) : Point[k, V.arity])).mpr
      ⟨he.symm ▸ (e ⟨_, hu⟩).property,
        (congrArg V.label (Subtype.ext he)).trans ((hlabel _).trans hl)⟩
  have hbij : BijOn (fun x : Point[k, U.arity] => (x.1, ψ x.2))
      (Section4.fromSorted A.carrier) (Section4.fromSorted B.carrier) := by
    refine ⟨hmaps, ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨hu, _⟩ := (hA x).mp hx
      obtain ⟨hv, _⟩ := (hA y).mp hy
      have hrv := (hψ ⟨x.2, hu⟩).symm.trans ((congrArg Prod.snd hxy).trans (hψ ⟨y.2, hv⟩))
      exact Prod.ext (congrArg (fun z : Point[k, V.arity] => z.1) hxy)
        (congrArg Subtype.val (e.injective (Subtype.ext hrv)))
    · intro y hy
      obtain ⟨hv, hl⟩ := (hB y).mp hy
      let u := e.symm ⟨y.2, hv⟩
      have he : e u = ⟨y.2, hv⟩ := e.apply_symm_apply _
      have hx : (y.1, u.val) ∈ Section4.fromSorted A.carrier := (hA _).mpr
        ⟨u.property, (hlabel u).symm.trans ((congrArg V.label he).trans hl)⟩
      exact ⟨(y.1, u.val), hx, Prod.ext rfl ((hψ u).trans (congrArg Subtype.val he))⟩
  have hg : MixedOver(S)
      (Section4.GraphOn (Section4.fromSorted A.carrier) fun x => (x.1, ψ x.2)) :=
    (((MixedPred.of_set A.definable).comap Sum.inl Sum.inl).and
      ((MixedPred.iInter fun i : Fin k => MixedPred.eq_vf (Sum.inl i) (Sum.inr i)).and
        (Section4.mixedPred_of_isRVSet (I := Fin k ⊕ Fin k) hΨ id))).congr fun v t =>
      and_congr_right fun ha =>
        ⟨fun ⟨hv, _, ht⟩ => Prod.ext (funext hv) ht.symm, fun he =>
          ⟨fun i => congrFun (congrArg Prod.fst he) i,
            ((hA (v ∘ Sum.inl, t ∘ Sum.inl)).mp ha).1, (congrArg Prod.snd he).symm⟩⟩
  have hf : ∀ x ∈ Section4.fromSorted A.carrier,
      Section4.MuVFObject.formExt A x = Section4.MuVFObject.formExt B (x.1, ψ x.2) := by
    rintro ⟨a, t⟩ hx
    have ht := ((hA (a, t)).mp hx).1
    have hy : (a, ψ t) ∈ Section4.fromSorted B.carrier := hmaps hx
    change Section4.MuVFObject.formExt A (a, t) = Section4.MuVFObject.formExt B (a, ψ t)
    rw [Section4.MuVFObject.formExt_of_mem A hx, Section4.MuVFObject.formExt_of_mem B hy]
    let u := ObjectLift.tag U.toRVObject ⟨mixedPoint a t, hx⟩
    let v := ObjectLift.tag V.toRVObject ⟨mixedPoint a (ψ t), hy⟩
    have hu : u = ⟨t, ht⟩ := Subtype.ext (ObjectLift.tag_val _ _)
    have hv : v = e u := Subtype.ext ((ObjectLift.tag_val _ _).trans ((hψ _).trans
      (congrArg (fun z => (e z).val) hu).symm))
    change U.form u = V.form v
    rw [hv, hform]
  let s : PointwiseUnaryStep A B :=
    Section4.PointwiseUnaryStep.ofTagRecoding ψ hg hbij.injOn hbij.image_eq hf
  exact ⟨s.map, Section4.PointwiseUnaryStep.path s,
    fun x hx => ⟨((hA x).mp hx).1, hψ ⟨x.2, ((hA x).mp hx).1⟩⟩⟩

/-- In Lemma 4.24 a restricted lift with injective labels can be recoded by its labels in
both directions. -/
private theorem pointwisePaths_labelImage_restrictions
    {S : SortedSubstructure M₀} {k : ℕ} (U : MuRVObject M₀ S k)
    (hinj : Function.Injective U.label) {D : Set (Fin U.arity → RV0 O)}
    (hD : isRVSet M₀ S D) (hDU : D ⊆ U.carrier)
    {Q : Set (Fin k → RV0 O)} (hQ : isRVSet M₀ S Q) (hQU : Q ⊆ range U.label)
    (hlabel : range (U.restrict D hD hDU).label = Q) :
    let A := U.restrict D hD hDU
    let B := (Section4.rvImageObject U hinj).restrict Q hQ hQU
    (∃ g, PointwiseUnaryPath (Section4.MuRVObject.lift A) (Section4.MuRVObject.lift B) g ∧
      ∀ x ∈ Section4.fromSorted (Section4.MuRVObject.lift A).carrier,
        ∃ hu : x.2 ∈ D, (g x).2 = A.label ⟨x.2, hu⟩) ∧
    (∃ g, PointwiseUnaryPath (Section4.MuRVObject.lift B) (Section4.MuRVObject.lift A) g ∧
      ∀ x ∈ Section4.fromSorted (Section4.MuRVObject.lift B).carrier,
        ∃ hu : (g x).2 ∈ D, A.label ⟨(g x).2, hu⟩ = x.2) := by
  dsimp only
  let A := U.restrict D hD hDU
  let W := Section4.rvImageObject U hinj
  let B := W.restrict Q hQ hQU
  have hAi : Function.Injective A.label := fun x y he =>
    Subtype.ext (congrArg (fun u : U.carrier => u.val) (hinj
      (show U.label ⟨x.val, hDU x.property⟩ = U.label ⟨y.val, hDU y.property⟩ from he)))
  let e : A.carrier ≃ B.carrier :=
    (Equiv.ofInjective A.label hAi).trans (Set.equivOfEq hlabel)
  have he (a : A.carrier) : (e a).val = A.label a := rfl
  have hg : SortedDefinableOver M₀ S.carrier (rvGraph (fun u => (e u).val)) := A.graph
  have hl (a : A.carrier) : B.label (e a) = A.label a := he a
  have hf (a : A.carrier) : B.form (e a) = A.form a :=
    Section4.rvImageForm_label U hinj ⟨a.val, hDU a.property⟩
  refine ⟨Section4.pointwisePath_recode_lifts e hg hl hf, ?_⟩
  have hl' (b : B.carrier) : A.label (e.symm b) = B.label b := by rw [← hl, e.apply_symm_apply]
  have hf' (b : B.carrier) : A.form (e.symm b) = B.form b := by rw [← hf, e.apply_symm_apply]
  obtain ⟨g, hpath, htag⟩ := Section4.pointwisePath_recode_lifts e.symm
    (definable_rvGraph_inverse e hg) hl' hf'
  refine ⟨g, hpath, fun x hx => ?_⟩
  obtain ⟨hb, heq⟩ := htag x hx
  have ha : (g x).2 ∈ D := heq.symm ▸ (e.symm ⟨x.2, hb⟩).property
  have hs : (⟨(g x).2, ha⟩ : A.carrier) = e.symm ⟨x.2, hb⟩ := Subtype.ext heq
  exact ⟨ha, (congrArg A.label hs).trans (hl' ⟨x.2, hb⟩)⟩

/-- In Lemma 4.24 a path partition for injective label images gives a path partition for
the original tagged lifts. -/
theorem pointwise_partition_injective
    {S : SortedSubstructure M₀} {k : ℕ} {U V : MuRVObject M₀ S k}
    (hUi : Function.Injective U.label) (hVi : Function.Injective V.label)
    (Φ : U.Hom V) (Ψ : (Section4.rvImageObject U hUi).Hom (Section4.rvImageObject V hVi))
    (hΨ : ∀ u : U.carrier, (Ψ.toEquiv ⟨U.label u, mem_range_self u⟩).val =
      V.label (Φ.toEquiv u))
    (p : PointwiseLiftPartition (Section4.rvImageObject U hUi)
      (Section4.rvImageObject V hVi) (Section4.rvHomMap Ψ)) :
    PointwiseLiftPartition U V (Section4.rvHomMap Φ) := by
  obtain ⟨ι, hι, Q, hQ, hQU, hT, hTV, hdisj, hcover, hpath⟩ := p
  let D (i : ι) := {u | ∃ hu : u ∈ U.carrier, U.label ⟨u, hu⟩ ∈ Q i}
  let R (i : ι) := Section4.rvHomMap Φ '' D i
  have hD (i : ι) : isRVSet M₀ S (D i) := isRVSet_label_preimage U.toRVObject (hQ i)
  have hDU (i : ι) : D i ⊆ U.carrier := fun _ h => h.1
  have hR (i : ι) : isRVSet M₀ S (R i) := by
    change isRVSet M₀ S (Section4.rvHomMap Φ '' D i)
    rw [Section4.rvHomMap_image_eq Φ (hDU i)]
    exact isRVSet_homImage (Section4.gammaHomOfRV Φ) (hD i)
  have hRV (i : ι) : R i ⊆ V.carrier :=
    ((Section4.rvHomMap_bijOn Φ).mapsTo.mono_left (hDU i)).image_subset
  refine ⟨ι, hι, D, hD, hDU, hR, hRV, ?_, ?_, fun i => ?_⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun u hu hv => ?_
    exact Set.disjoint_left.mp (hdisj hij) hu.2 hv.2
  · ext u
    constructor
    · intro hu
      obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      exact hDU i hi
    · intro hu
      have hq : U.label ⟨u, hu⟩ ∈ ⋃ i, Q i := hcover ▸ mem_range_self _
      obtain ⟨i, hi⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨i, hu, hi⟩
  let T := Section4.rvHomMap Ψ '' Q i
  let A := U.restrict (D i) (hD i) (hDU i)
  let B := V.restrict (R i) (hR i) (hRV i)
  have hAQ : range A.label = Q i := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property.2
    · intro ha
      obtain ⟨u, rfl⟩ := hQU i ha
      exact ⟨⟨u.val, u.property, ha⟩, rfl⟩
  have hψ (u : U.carrier) : Section4.rvHomMap Ψ (U.label u) = V.label (Φ.toEquiv u) :=
    (Section4.rvHomMap_of_mem Ψ (mem_range_self u)).trans (hΨ u)
  have hBT : range B.label = T := by
    ext b
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨u, ⟨hu, hqu⟩, he⟩ := x.property
      have hv : Φ.toEquiv ⟨u, hu⟩ = ⟨x.val, hRV i x.property⟩ :=
        Subtype.ext ((Section4.rvHomMap_of_mem Φ hu).symm.trans he)
      exact ⟨_, hqu, (hψ ⟨u, hu⟩).trans (congrArg V.label hv)⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨u, rfl⟩ := hQU i ha
      have hu : u.val ∈ D i := ⟨u.property, ha⟩
      have hv : (Φ.toEquiv u).val ∈ R i :=
        ⟨u.val, hu, Section4.rvHomMap_of_mem Φ u.property⟩
      exact ⟨⟨_, hv⟩, (hψ u).symm⟩
  obtain ⟨⟨f, hf, hft⟩, _⟩ :=
    Section4.pointwisePaths_labelImage_restrictions U hUi
      (hD i) (hDU i) (hQ i) (hQU i) hAQ
  obtain ⟨g, hg, hgt⟩ := hpath i
  obtain ⟨_, j, hj, hjt⟩ :=
    Section4.pointwisePaths_labelImage_restrictions V hVi
      (hR i) (hRV i) (hT i) (hTV i) hBT
  have hfg := Section4.PointwiseUnaryPath.comp hf hg
  have hfgj := Section4.PointwiseUnaryPath.comp hfg hj
  refine ⟨_, hfgj, fun x hx => ?_⟩
  have hfx := (Section4.PointwiseUnaryPath.bijOn hf).mapsTo hx
  have hgfx := (Section4.PointwiseUnaryPath.bijOn hg).mapsTo hfx
  obtain ⟨hu, hfx₂⟩ := hft x hx
  obtain ⟨hv, he⟩ := hjt (g (f x)) hgfx
  change V.label ⟨(j (g (f x))).2, hRV i hv⟩ = (g (f x)).2 at he
  have hmap := he.trans ((hgt (f x) hfx).trans
    ((congrArg (Section4.rvHomMap Ψ) hfx₂).trans (hψ ⟨x.2, hDU i hu⟩)))
  exact (congrArg Subtype.val (hVi hmap)).trans
    (Section4.rvHomMap_of_mem Φ (hDU i hu)).symm

end IntegrationTCVF.Section4

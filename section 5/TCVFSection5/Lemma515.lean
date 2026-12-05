module

public import TCVFSection5.ContractionComparison
public import TCVFSection5.Lemma515DiamondStructure
public import TCVFSection5.Lemma515Jacobian
public import TCVFSection5.Lemma515Realization
public import TCVFSection5.SpecialBlowups
import all TCVFSection4.SimultaneousSpecial
import all TCVFSection4.DiamondCategories
import all TCVFSection5.Lemma515Diamond
import all TCVFSection5.Lemma515DiamondStructure
import all TCVFSection5.SpecialBlowups
import TCVFSection4.DiamondComposition
import TCVFSection4.SpecialRestriction

/-!
# Lemma 5.15 on standard contractions in degree one

Simultaneous preparation turns unary diamond steps and essential bijections into
comparisons of prepared RV pullbacks. The comparisons give a common blowup class
for the two contractions, both in the measured VF presentation and in its proper
diamond presentation.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
attribute [local instance] Preorder.topology
local notation "Pair[" r "]" => (Fin 1 → K) × (Fin r → RV0 O)

section DiamondPreparation

private theorem diamondChain_target {A B : MuVFObject M₀ S 1} {f}
    (h : DiamondChain A B f) : MuVFObject.IsProperInvariantObject B := by
  induction h with
  | refl _ hB => exact hB
  | cons _ _ _ ih => exact ih

/-- A composite of unary diamond steps is represented by one unary diamond step. -/
theorem diamondHom_exists_step_one (I : ContractionComparisonInputs S)
    {A B : MuVFObject M₀ S 1} (f : DiamondHom A B) : Nonempty (DiamondStep A B) := by
  obtain ⟨_, hf⟩ := f
  induction hf with
  | refl A hA => exact ⟨DiamondStep.refl A hA⟩
  | @cons A B C g hA step tail ih =>
    obtain ⟨rest⟩ := ih
    exact ⟨DiamondStep.compOne I.covariance I.vf hA (diamondChain_target tail) step rest⟩

/-- On doubly bounded pullbacks the initial bounded preparation in Lemma 4.31 is unnecessary.
The matched caps then give length-indexed special maps as required by Lemma 5.11. -/
theorem prepareDiamondPullbacks (I : ContractionComparisonInputs S)
    {A B : MuVFObject M₀ S 1}
    (hA : MuVFObject.IsProperInvariantObject A) (hB : MuVFObject.IsProperInvariantObject B)
    (pA : rvHull O (fromSorted A.carrier) = fromSorted A.carrier)
    (pB : rvHull O (fromSorted B.carrier) = fromSorted B.carrier)
    (dbA : IsDoublyBoundedVF O (Prod.fst '' fromSorted A.carrier))
    (dbB : IsDoublyBoundedVF O (Prod.fst '' fromSorted B.carrier))
    (f : DiamondStep A B) :
    ∃ (ra rb : ℕ) (TA : Pair[A.rvArity] → Pair[ra]) (TB : Pair[B.rvArity] → Pair[rb]),
      IsSpecialCovariant S .proper (fromSorted A.carrier) TA ∧
      IsSpecialCovariant S .proper (fromSorted B.carrier) TB ∧
      IsDoublyBoundedVF O (Prod.fst '' (TA '' fromSorted A.carrier)) ∧
      IsDoublyBoundedVF O (Prod.fst '' (TB '' fromSorted B.carrier)) ∧
      ∀ x ∈ fromSorted A.carrier, ∀ y ∈ fromSorted A.carrier,
        (polydiscRVMap O (TA x) = polydiscRVMap O (TA y) ↔
          polydiscRVMap O (TB (f.map x)) = polydiscRVMap O (TB (f.map y))) := by
  classical
  let X := fromSorted A.carrier
  let Y := fromSorted B.carrier
  let g := f.map
  have himg : g '' X = Y := f.image
  have gBij : BijOn g X Y := ⟨fun _ hx => himg ▸ mem_image_of_mem g hx,
    f.injOn, himg ▸ surjOn_image g X⟩
  have dX := mixedPred_of_sorted mem_fromSorted_iff A.definable
  have dY := mixedPred_of_sorted mem_fromSorted_iff B.definable
  obtain ⟨c, hc0, hc⟩ := I.covariance.section2.nontrivial
  have hd := smallMatchedUnaryDiscs I.covariance f.cont (diamondUnaryDiscToDisc I.covariance hA hB f)
  have finX := finiteTagFibers_fromSorted A.finiteFibers
  have finY := finiteTagFibers_fromSorted B.finiteFibers
  obtain ⟨r, q, P, Q, hP, hQ, pP, pQ, hpq⟩ :=
    IntegrationTCVF.Section4.lemma_4_31 I.preparation I.charts f.injOn f.image f.graph
  obtain ⟨P', ⟨sP⟩, ep⟩ := existsUnaryPseudoSequence hP
  obtain ⟨Q', ⟨sQ⟩, eq⟩ := existsUnaryPseudoSequence hQ
  rcases X.eq_empty_or_nonempty with hEmpty | hne
  · refine ⟨A.rvArity, B.rvArity, id, id,
      .id X ⟨hA.1, dbA, hA.1.doublyBounded⟩, .id Y ⟨hB.1, dbB, hB.1.doublyBounded⟩,
      ?_, ?_, fun x hx => (hEmpty ▸ (show x ∈ X from hx)).elim⟩
    · simpa only [image_id] using dbA
    · simpa only [image_id] using dbB
  let : Nonempty X := hne.to_subtype
  let : Nonempty Y := (show Y.Nonempty from himg ▸ hne.image g).to_subtype
  have hzero := unaryMatchedZero hc0 hc gBij hP.injOn hQ.injOn pP pQ hpq
  have hF := I.covariance.section2.terms
  have hfinP := unarySpecial_finiteTags hF I.preparation hc0 hc hP dX finX
  obtain ⟨hSeedFin, hSeedBase⟩ := unaryPseudoSeeds_properties hF I.points
    (hP.mixedPred_graph hF dX) hP.injOn (hfinP (fun _ => 0))
  let seeds := UnaryPseudoSeeds X P
  let : Finite seeds := hSeedFin.to_subtype
  let seed (i : seeds) : X := ⟨i.val, i.property.1⟩
  let gs (x : X) : Y := ⟨g x.val, gBij.mapsTo x.property⟩
  have hbase (i : seeds) := hSeedBase i.val i.property
  have hbase' (i : seeds) := unaryBasePoint_image_mem I.points f.graph (seed i).property
    (hbase i).1 (hbase i).2
  have hn (i : seeds) := unary_nonzero_of_doublyBounded dbA (seed i).property
  have hn' (i : seeds) := unary_nonzero_of_doublyBounded dbB (gs (seed i)).property
  choose b hb hb0 hbg using fun i : seeds => sP.existsBaseGuardRadius hF I.points dX
    (seed i).property (hbase i).1 (hbase i).2 (hbase i).1 (hn i)
  choose b' hb' hb0' hbg' using fun i : seeds => sQ.existsBaseGuardRadius hF I.points dY
    (gs (seed i)).property (hbase' i).1 (hbase' i).2 (hbase' i).1 (hn' i)
  obtain ⟨C, C', hC, hC', hρ, hCaps, hCaps', hKeys⟩ :=
    existsMatchedCapFamilies I.covariance I.points f.graph f.injOn f.image pA pB hd seed
      (fun i j e => Subtype.ext (congrArg (fun x : X => x.val) e))
      (fun i => ⟨(hbase i).1, hn i, (hbase i).2⟩)
      (fun i => ⟨(hbase' i).1, hn' i, (hbase' i).2⟩)
      b b' (fun i => ⟨hb i, hb0 i⟩) (fun i => ⟨hb' i, hb0' i⟩)
  have hCsub (i : seeds) : C'.seed i = gs (seed i) := Subtype.ext (hC' i)
  have H := UnaryCapStage.initial C hA.1 dbA pA (fun i => hC ▸ hbase i) hCaps
  have H' := UnaryCapStage.initial C' hB.1 dbB pB (fun i => (hCsub i).symm ▸ hbase' i) hCaps'
  have hseedP (x : X) (hx : (P' x.val).1 0 = 0) : ∃ i, C.seed i = x :=
    ⟨⟨x.val, x.property, ep x.property ▸ hx⟩, by rw [hC]⟩
  have hseedQ (y : Y) (hy : (Q' y.val).1 0 = 0) : ∃ i, C'.seed i = y := by
    obtain ⟨x, hx, he⟩ := gBij.surjOn y.property
    have hx' : x ∈ seeds := ⟨hx, (hzero x hx).2 (he ▸ eq y.property ▸ hy)⟩
    exact ⟨⟨x, hx'⟩, Subtype.ext ((hC' ⟨x, hx'⟩).trans he)⟩
  obtain ⟨ra, TA, HA⟩ := H.run I.covariance I.preparation sP dX pA finX hseedP
    (fun i a ha hn => (hρ i).1.trans (hbg i a (hC ▸ ha) hn))
  obtain ⟨rb, TB, HB⟩ := H'.run I.covariance I.preparation sQ dY pB finY hseedQ
    (fun i a ha hn => (hρ i).2.trans (hbg' i a ((hCsub i) ▸ ha) hn))
  have hz (i : seeds) : (P' (C.seed i).val).1 0 = 0 ↔ (Q' (C'.seed i).val).1 0 = 0 := by
    rw [hC, hC' i, ep (seed i).property, eq (gs (seed i)).property]
    exact hzero _ (seed i).property
  refine ⟨ra, rb, TA, TB, HA.proper_chain.toSpecial, HB.proper_chain.toSpecial,
    HA.proper_bound, HB.proper_bound, fun x hx y hy => ?_⟩
  exact HA.match_terminal HB (f := gs) hz hKeys (fun a b => by
    simpa only [Function.comp_apply, gs, ep a.property, ep b.property, eq (gBij.mapsTo a.property),
      eq (gBij.mapsTo b.property)] using hpq a.val a.property b.val b.property)
    ⟨x, hx⟩ ⟨y, hy⟩


/-- Read an essential bijection as a map of pairs, with a default off the domain. -/
@[expose]
def essentialPointMap {A B : MuVFObject M₀ S 1}
    (F : EssentialBijection (M := M₀) (S := S) 1 A.carrier B.carrier)
    (x : Pair[A.rvArity]) : Pair[B.rvArity] := by
  classical
  exact if h : mixedPoint x.1 x.2 ∈ F.domain then
    ((F.equiv ⟨_, h⟩).val .vf, (F.equiv ⟨_, h⟩).val .rv)
  else (0, 0)

theorem essentialPointMap_eq {A B : MuVFObject M₀ S 1}
    (F : EssentialBijection (M := M₀) (S := S) 1 A.carrier B.carrier)
    {x : Pair[A.rvArity]} (hx : x ∈ fromSorted F.domain) :
    mixedPoint (essentialPointMap F x).1 (essentialPointMap F x).2 = (F.equiv ⟨_, hx⟩).val := by
  simp only [essentialPointMap, dite_eq_left (show mixedPoint x.1 x.2 ∈ F.domain from hx)]
  exact mixedPoint_eta _

theorem essentialPointMap_bijOn {A B : MuVFObject M₀ S 1}
    (F : EssentialBijection (M := M₀) (S := S) 1 A.carrier B.carrier) :
    BijOn (essentialPointMap F) (fromSorted F.domain) (fromSorted F.range) := by
  refine ⟨fun x hx => ?_, fun x hx y hy he => ?_, fun y hy => ?_⟩
  · change mixedPoint (essentialPointMap F x).1 (essentialPointMap F x).2 ∈ F.range
    rw [essentialPointMap_eq F hx]
    exact (F.equiv ⟨_, hx⟩).property
  · have e := F.equiv.injective (Subtype.ext ((essentialPointMap_eq F hx).symm.trans
      ((congrArg (fun p : Pair[B.rvArity] => mixedPoint p.1 p.2) he).trans
        (essentialPointMap_eq F hy))))
    exact Prod.ext (congrArg (fun p : F.domain => p.val .vf) e)
      (congrArg (fun p : F.domain => p.val .rv) e)
  · obtain ⟨x, ex⟩ := F.equiv.surjective ⟨_, hy⟩
    refine ⟨(x.val .vf, x.val .rv), (mem_fromSorted_iff _).mp x.property, ?_⟩
    have he := (essentialPointMap_eq F ((mem_fromSorted_iff _).mp x.property)).trans
      (congrArg Subtype.val (show F.equiv ⟨_, (mem_fromSorted_iff _).mp x.property⟩ =
        ⟨mixedPoint y.1 y.2, hy⟩ from
          (congrArg F.equiv (Subtype.ext (mixedPoint_eta x.val))).trans ex))
    exact Prod.ext (congrFun he .vf) (congrFun he .rv)

theorem essentialPointMap_graph {A B : MuVFObject M₀ S 1}
    (F : EssentialBijection (M := M₀) (S := S) 1 A.carrier B.carrier) :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted F.domain) (essentialPointMap F)) := by
  let R (a : SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin A.rvArity)))
      (b : SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin B.rvArity))) :=
    (a .vf, a .rv) ∈ fromSorted F.domain ∧ essentialPointMap F (a .vf, a .rv) = (b .vf, b .rv)
  exact MixedPred.of_relation (Rel := R) (F.definable.congr fun a b => by
    constructor
    · rintro ⟨ha, hab⟩
      have ha' := (mem_fromSorted_iff a).mp ha
      refine ⟨ha', ?_⟩
      have e := (essentialPointMap_eq F ha').trans
        ((congrArg (fun x : F.domain => (F.equiv x).val)
          (Subtype.ext (mixedPoint_eta a))).trans hab)
      exact Prod.ext (congrFun e .vf) (congrFun e .rv)
    · rintro ⟨ha, he⟩
      refine ⟨(mem_fromSorted_iff a).mpr ha, ?_⟩
      exact (congrArg (fun x : F.domain => (F.equiv x).val) (Subtype.ext (mixedPoint_eta a))).symm.trans
        ((essentialPointMap_eq F ha).symm.trans
          ((congrArg (fun p : Pair[B.rvArity] => mixedPoint p.1 p.2) he).trans (mixedPoint_eta b))))
/-- The total map representing an essential morphism has the same Jacobian on its domain. -/
theorem essentialPointMap_jacobian {A B : MuVFObject M₀ S 1} (F : A.Hom B) :
    DiamondJacobianOn (S := S) (A := F.toEssential.domain)
      (f := essentialPointMap F.toEssential) (rv O) (MuVFObject.formExt A)
      (MuVFObject.formExt B) := by
  obtain ⟨N, hN, hNk, hJac⟩ := F.generic
  refine ⟨N, hN, hNk, fun x hx hxn J hJ => ?_⟩
  let e := F.toEssential
  obtain ⟨J₀, ⟨W, g, hW, hxW, hval, D, hD, hdet⟩, hform⟩ := hJac ⟨x, hx⟩ hxn
  have hEq : EqOn g (fun a => (essentialPointMap e (a, x .rv)).1) W := by
    intro a ha
    obtain ⟨h, _, hf⟩ := hval a ha
    exact hf.symm.trans (congrFun (essentialPointMap_eq e (x := (a, x .rv)) h).symm .vf)
  have hJ₀ : HasVFJacobianAt (fun a => (essentialPointMap e (a, x .rv)).1) (x .vf) J₀ :=
    ⟨D, fun i j => hasOrderDerivativeAt_partial_congr hW hxW hEq (hD i j), hdet⟩
  rw [hasVFJacobianAt_unique hJ hJ₀, MuVFObject.formExt_eq A x (e.domain_subset hx)]
  have hmap : mixedPoint (essentialPointMap e (x .vf, x .rv)).1
      (essentialPointMap e (x .vf, x .rv)).2 = (e.equiv ⟨x, hx⟩).val :=
    (essentialPointMap_eq e ((mem_fromSorted_iff x).mp hx)).trans
      (congrArg (fun a : e.domain => (e.equiv a).val) (Subtype.ext (mixedPoint_eta x)))
  have hout : mixedPoint (essentialPointMap e (x .vf, x .rv)).1
      (essentialPointMap e (x .vf, x .rv)).2 ∈ B.carrier :=
    hmap.symm ▸ e.range_subset (e.equiv ⟨x, hx⟩).property
  rw [MuVFObject.formExt_of_mem B hout]
  exact hform.trans (congrArg (fun y : B.carrier => B.form y * rv O J₀)
    (Subtype.ext hmap.symm))

/-- A total measured bijection admits the VF Jacobian identity off a small set. -/
theorem totalLiftJacobian (I : MuVFInputs S) {A B : MuVFObject M₀ S 1}
    {f : Pair[A.rvArity] → Pair[B.rvArity]}
    (hF : BijOn f (fromSorted A.carrier) (fromSorted B.carrier))
    (dF : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A.carrier) f))
    (F : A.Hom B)
    (hdom : F.toEssential.domain = A.carrier)
    (happly : ∀ x (hx : x ∈ F.toEssential.domain),
      (F.toEssential.equiv ⟨x, hx⟩).val = mixedPoint (f (x .vf, x .rv)).1 (f (x .vf, x .rv)).2) :
    ∃ N, SortedDefinableOver M₀ S.carrier N ∧ VFDimLT N 1 ∧
      ∀ x ∈ fromSorted A.carrier, mixedPoint x.1 x.2 ∉ N →
        ∃ J, HasVFJacobianAt (fun a => (f (a, x.2)).1) x.1 J ∧
          MuVFObject.formExt A x = MuVFObject.formExt B (f x) * rv O J := by
  have hEq : F.toEssential = EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff
      A.definable B.definable hF.injOn hF.image_eq dF := by
    refine EssentialBijection.ext' hdom ?_ (fun x hx _ => happly x hx)
    change F.toEssential.range = B.carrier
    ext y
    constructor
    · exact fun hy => F.toEssential.range_subset hy
    · intro hy
      obtain ⟨z, hz, he⟩ := hF.surjOn ((mem_fromSorted_iff y).mp hy)
      have hz' : z ∈ fromSorted F.toEssential.domain := hdom.symm ▸ hz
      have hm := (F.toEssential.equiv ⟨_, hz'⟩).property
      rw [happly _ hz'] at hm
      change mixedPoint (f z).1 (f z).2 ∈ F.toEssential.range at hm
      rw [he] at hm
      exact (mixedPoint_eta y) ▸ hm
  have hPres := F.preserves
  rw [hEq] at hPres
  have hPres' : (EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff
      A.definable B.definable hF.injOn hF.image_eq dF).Preserves
        (rv O) (fun x => MuVFObject.formExt A (x.val .vf, x.val .rv))
        (fun y => MuVFObject.formExt B (y.val .vf, y.val .rv)) := by
    convert hPres using 1
    · exact funext fun x => MuVFObject.formExt_eq A x.val x.property
    · exact funext fun y => MuVFObject.formExt_eq B y.val y.property
  obtain ⟨N, hN, hNk, h⟩ := diamond_regular_jacobian I (rv O) A.definable B.definable
    hF.injOn hF.image_eq dF ((diamond_jacobian_iff_preserves I (rv O) A.definable B.definable
      hF.injOn hF.image_eq dF _ _).mpr hPres')
  refine ⟨N, hN, hNk, fun x hx hxn => ?_⟩
  obtain ⟨J, -, hJ, hf⟩ := h ⟨mixedPoint x.1 x.2, hx⟩ hxn
  exact ⟨J, hJ, hf⟩


/-- The second coordinates of a lift point are in the base RV object. -/
theorem unaryLift_tag_mem (U : MuRVObject M₀ S 1) {x : Pair[U.arity]}
    (hx : x ∈ fromSorted (MuRVObject.lift U).carrier) : x.2 ∈ U.carrier :=
  ((MuRVObject.mem_lift_iff U (mixedPoint x.1 x.2)).mp hx).1

/-- A VF point of a lift has its labelled leading term, so the lift is a pullback. -/
theorem unaryLift_hull (U : MuRVObject M₀ S 1) :
    rvHull O (fromSorted (MuRVObject.lift U).carrier) = fromSorted (MuRVObject.lift U).carrier := by
  refine subset_antisymm ?_ (subset_rvHull O _)
  rintro y ⟨x, hx, e⟩
  obtain ⟨ht, hl⟩ := (MuRVObject.mem_lift_iff U (mixedPoint x.1 x.2)).mp hx
  have et : y.2 = x.2 := congrArg (fun p : (Fin 1 → RV0 O) × (Fin U.arity → RV0 O) => p.2) e.symm
  have el : rv O ∘ y.1 = rv O ∘ x.1 := congrArg Prod.fst e.symm
  exact (MuRVObject.mem_lift_iff U (mixedPoint y.1 y.2)).mpr
    ⟨et.symm ▸ ht, (show U.label ⟨y.2, et.symm ▸ ht⟩ = U.label ⟨x.2, ht⟩ from
      congrArg U.label (Subtype.ext et)).trans (hl.trans el.symm)⟩

/-- Data for the measure-preserving map onto the lift of the prepared top component. -/
structure PreparedLiftTransport (U : MuRVObject M₀ S 1)
    {r : ℕ} (T : Pair[U.arity] → Pair[r]) (σ : Pair[r] → RV0 O)
    (H : IsFormedPullback (L := L) (P := P) S (topImage U T) σ) where
  cut : Set (SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin U.arity)))
  cut_def : SortedDefinableOver M₀ S.carrier cut
  sub : cut ⊆ (MuRVObject.lift U).carrier
  mem_cut : ∀ x : Pair[U.arity], x ∈ fromSorted cut ↔
    x ∈ fromSorted (MuRVObject.lift U).carrier ∧ T x ∈ topImage U T
  unimo : IsUnimodularOn S (fromSorted cut) (regularize O ∘ T)
  image : (regularize O ∘ T) '' fromSorted cut = fromSorted (MuRVObject.lift H.object).carrier
  form : ∀ x ∈ fromSorted cut,
    MuVFObject.formExt (MuRVObject.lift U) x =
      MuVFObject.formExt (MuRVObject.lift H.object) (regularize O (T x))

/-- Restrict a preparation to the preimage of the nonzero component and regularize it. -/
def PreparedLiftTransport.ofSpecial (I : ContractionComparisonInputs S)
    (U : MuRVObject M₀ S 1) {kind : SpecialKind} {r : ℕ}
    {T : Pair[U.arity] → Pair[r]} (hT : IsSpecialCovariant S kind
      (fromSorted (MuRVObject.lift U).carrier) T)
    {σ : Pair[r] → RV0 O} (H : IsFormedPullback (L := L) (P := P) S (topImage U T) σ)
    (hform : ∀ x ∈ (MuRVObject.lift U).carrier, ∀ hu : x .rv ∈ U.carrier,
      T (x .vf, x .rv) ∈ topImage U T → σ (T (x .vf, x .rv)) = U.form ⟨x .rv, hu⟩) :
    PreparedLiftTransport U T σ H := by
  let A := fromSorted (MuRVObject.lift U).carrier
  let D := {x : Pair[U.arity] | x ∈ A ∧ T x ∈ topImage U T}
  have dA := mixedPred_of_sorted mem_fromSorted_iff (MuRVObject.lift U).definable
  have uni := hT.isUnimodularOn I.algebra.interpret I.vf.toVFDimensionInputs I.vf.reg dA
  have dD : MixedPred (O := O) (J := L) (P := P) S (fun a t => (a,t) ∈ D) := by
    refine ((uni.mixedPred_graph.and
      (H.definable.comap Sum.inr Sum.inr)).exists_mixed (Y := Fin 1) (Z := Fin r)).congr
        fun a t => ?_
    constructor
    · rintro ⟨b, v, ⟨hx, he⟩, hv⟩
      exact ⟨hx, he.symm ▸ hv⟩
    · rintro ⟨hx, he⟩
      exact ⟨(T (a,t)).1, (T (a,t)).2, ⟨hx, rfl⟩, he⟩
  have imageT : T '' D = topImage U T := by
    refine subset_antisymm (fun _ ⟨_, h, e⟩ => e ▸ h.2) ?_
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, mem_image_of_mem T hx, hy⟩, rfl⟩
  have uniT := uni.mono I.vf.toVFDimensionInputs I.vf.reg dD (fun _ h => h.1)
  have dR : MixedPred (O := O) (J := L) (P := P) S (GraphOn (T '' D) (regularize O)) :=
    ((imageT ▸ H.definable : MixedPred (O := O) (J := L) (P := P) S
      (fun a t => (a,t) ∈ T '' D)).comap Sum.inl Sum.inl).and mixedPred_regularize_graph
  have uniR := isUnimodularOn_of_fst I.vf.toVFDimensionInputs I.vf.reg
    regularize_injective.injOn dR (fun _ _ => rfl)
  have hImg : (regularize O ∘ T) '' D = fromSorted (MuRVObject.lift H.object).carrier := by
    rw [image_comp, imageT, H.fromSorted_lift]
  refine ⟨toSorted D, dD.to_set, fun x hx => ?_, fun _ => Iff.rfl,
    uniT.comp I.vf.toVFDimensionInputs I.vf.reg uniR, hImg, ?_⟩
  · exact (mem_fromSorted_iff x).mpr hx.1
  · intro x hx
    have hx' : x ∈ D := hx
    have hy : regularize O (T x) ∈ fromSorted (MuRVObject.lift H.object).carrier :=
      hImg ▸ mem_image_of_mem (regularize O ∘ T) hx'
    have h := hform (mixedPoint x.1 x.2) hx'.1 (unaryLift_tag_mem U hx'.1) hx'.2
    have he := MuVFObject.formExt_of_mem (MuRVObject.lift U)
      (v := x.1) (t := x.2) hx'.1
    have hr := MuVFObject.formExt_of_mem (MuRVObject.lift H.object)
      (v := (regularize O (T x)).1) (t := (regularize O (T x)).2) hy
    have eqTag : (MuRVObject.lift U).form ⟨mixedPoint x.1 x.2, hx'.1⟩ =
        U.form ⟨x.2, unaryLift_tag_mem U hx'.1⟩ :=
      congrArg U.form (Subtype.ext (ObjectLift.tag_val U.toRVObject ⟨_, hx'.1⟩))
    exact he.trans (eqTag.trans (h.symm.trans ((H.lift_form hx'.2 hy).symm.trans hr.symm)))


/-- The source of the prepared lift map carries the restriction of the original form. -/
@[expose]
def PreparedLiftTransport.source {U : MuRVObject M₀ S 1}
    {r : ℕ} {T : Pair[U.arity] → Pair[r]} {σ : Pair[r] → RV0 O}
    {H : IsFormedPullback (L := L) (P := P) S (topImage U T) σ}
    (D : PreparedLiftTransport U T σ H) : MuVFObject M₀ S 1 :=
  (MuRVObject.lift U).restrict D.cut D.cut_def D.sub

/-- The map of the prepared top component realizes the restriction of the volume form. -/
@[expose]
def PreparedLiftTransport.hom {U : MuRVObject M₀ S 1}
    {r : ℕ} {T : Pair[U.arity] → Pair[r]} {σ : Pair[r] → RV0 O}
    {H : IsFormedPullback (L := L) (P := P) S (topImage U T) σ}
    (D : PreparedLiftTransport U T σ H) : D.source.Hom (MuRVObject.lift H.object) :=
  D.unimo.toHom D.image (fun x hx y hy he => by
    have h := D.form (x .vf, x .rv) ((mem_fromSorted_iff x).mp hx)
    have hu := MuVFObject.formExt_eq (MuRVObject.lift U) x (D.sub hx)
    have hv := MuVFObject.formExt_eq (MuRVObject.lift H.object) y hy
    have hxy : (regularize O ∘ T) (x .vf, x .rv) = (y .vf, y .rv) :=
      Prod.ext (congrFun he .vf) (congrFun he .rv)
    change (MuRVObject.lift U).form ⟨x, D.sub hx⟩ = (MuRVObject.lift H.object).form ⟨y, hy⟩
    rw [← hu, ← hv]
    exact h.trans (congrArg (MuVFObject.formExt (MuRVObject.lift H.object)) hxy))

/-- Restriction to corresponding definable parts of an essential morphism's domain and range. -/
@[expose]
def restrictEssentialHom (I : MuVFInputs S) {A B : MuVFObject M₀ S 1}
    (F : A.Hom B)
    (D : Set (SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin A.rvArity))))
    (E : Set (SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin B.rvArity))))
    (hD : SortedDefinableOver M₀ S.carrier D) (hE : SortedDefinableOver M₀ S.carrier E)
    (hDA : D ⊆ A.carrier) (hEB : E ⊆ B.carrier)
    (hDom : D ⊆ F.toEssential.domain)
    (hb : BijOn (essentialPointMap F.toEssential) (fromSorted D) (fromSorted E)) :
    (A.restrict D hD hDA).Hom (B.restrict E hE hEB) := by
  let f := essentialPointMap F.toEssential
  have dg : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted D) f) :=
    (((mixedPred_of_sorted mem_fromSorted_iff hD).comap Sum.inl Sum.inl).and
      (essentialPointMap_graph F.toEssential)).congr fun _ _ =>
        ⟨fun ⟨hx, _, he⟩ => ⟨hx, he⟩, fun ⟨hx, he⟩ => ⟨hx, hDom hx, he⟩⟩
  refine ⟨EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff
    hD hE hb.injOn hb.image_eq dg, ?_⟩
  have h : DiamondJacobianOn (S := S) (A := D) (f := f) (rv O)
      (MuVFObject.formExt A) (MuVFObject.formExt B) := by
    obtain ⟨N, hN, hNk, h⟩ := essentialPointMap_jacobian F
    exact ⟨N, hN, hNk, fun x hx => h x (hDom hx)⟩
  obtain ⟨N, hN, hNk, h⟩ := diamond_regular_jacobian I (rv O) hD hE hb.injOn hb.image_eq dg h
  refine ⟨N, hN, hNk, fun x hx => ?_⟩
  obtain ⟨J, hJ, -, hform⟩ := h x hx
  have he : (f (x.val .vf, x.val .rv)) ∈ fromSorted B.carrier :=
    hEB (hb.mapsTo ((mem_fromSorted_iff x.val).mp x.property))
  rw [MuVFObject.formExt_eq A _ (hDA x.property),
    MuVFObject.formExt_of_mem B (v := (f (x.val .vf, x.val .rv)).1)
      (t := (f (x.val .vf, x.val .rv)).2) he] at hform
  exact ⟨J, hJ, hform⟩

/-- Conjugate a total measured map by the two prepared lift maps. -/
theorem preparedLiftConjugate (I : ContractionComparisonInputs S)
    {U V : MuRVObject M₀ S 1} {r s : ℕ}
    {T : Pair[U.arity] → Pair[r]} {R : Pair[V.arity] → Pair[s]}
    {ω : Pair[r] → RV0 O} {σ : Pair[s] → RV0 O}
    {HU : IsFormedPullback (L := L) (P := P) S (topImage U T) ω}
    {HV : IsFormedPullback (L := L) (P := P) S (topImage V R) σ}
    (DU : PreparedLiftTransport U T ω HU) (DV : PreparedLiftTransport V R σ HV)
    (F : (MuRVObject.lift U).Hom (MuRVObject.lift V))
    (hDom : DU.cut ⊆ F.toEssential.domain)
    (hb : BijOn (essentialPointMap F.toEssential) (fromSorted DU.cut) (fromSorted DV.cut)) :
    ∃ f : Pair[HU.object.arity] → Pair[HV.object.arity],
      BijOn f (fromSorted (MuRVObject.lift HU.object).carrier)
        (fromSorted (MuRVObject.lift HV.object).carrier) ∧
      MixedPred (O := O) (J := L) (P := P) S
        (GraphOn (fromSorted (MuRVObject.lift HU.object).carrier) f) ∧
      (∀ x ∈ fromSorted DU.cut,
        f (regularize O (T x)) = regularize O (R (essentialPointMap F.toEssential x))) ∧
      ∃ N, SortedDefinableOver M₀ S.carrier N ∧ VFDimLT N 1 ∧
        ∀ x ∈ fromSorted (MuRVObject.lift HU.object).carrier, mixedPoint x.1 x.2 ∉ N →
          ∃ J, HasVFJacobianAt (fun a => (f (a, x.2)).1) x.1 J ∧
            MuVFObject.formExt (MuRVObject.lift HU.object) x =
              MuVFObject.formExt (MuRVObject.lift HV.object) (f x) * rv O J := by
  let g : Pair[U.arity] → Pair[V.arity] := essentialPointMap F.toEssential
  let a := regularize O ∘ T
  let b := regularize O ∘ R
  let X := fromSorted DU.cut
  let Y := fromSorted DV.cut
  let X' : Set Pair[1 + r] := fromSorted (MuRVObject.lift HU.object).carrier
  let Y' : Set Pair[1 + s] := fromSorted (MuRVObject.lift HV.object).carrier
  have ha : a '' X = X' := DU.image
  have hb' : b '' Y = Y' := DV.image
  have hg : g '' X = Y := hb.image_eq
  let i := Function.invFunOn a X
  have haInv : i '' X' = X := ha ▸ DU.unimo.injOn.invFunOn_image subset_rfl
  have aBij : BijOn a X X' := ⟨fun _ hx => ha ▸ mem_image_of_mem a hx,
    DU.unimo.injOn, ha ▸ surjOn_image a X⟩
  have iBij : BijOn i X' X := by
    exact ⟨ha ▸ (surjOn_image a X).mapsTo_invFunOn,
      ha ▸ Function.invFunOn_injOn_image a X, haInv ▸ surjOn_image i X'⟩
  have bBij : BijOn b Y Y' := ⟨fun _ hy => hb' ▸ mem_image_of_mem b hy,
    DV.unimo.injOn, hb' ▸ surjOn_image b Y⟩
  let Fcut := restrictEssentialHom I.vf F DU.cut DV.cut DU.cut_def DV.cut_def DU.sub DV.sub hDom hb
  have dg : MixedPred (O := O) (J := L) (P := P) S (GraphOn X g) :=
    (((mixedPred_of_sorted mem_fromSorted_iff DU.cut_def).comap Sum.inl Sum.inl).and
      (essentialPointMap_graph F.toEssential)).congr fun _ _ =>
        ⟨fun ⟨hx, _, he⟩ => ⟨hx, he⟩, fun ⟨hx, he⟩ => ⟨hx, hDom hx, he⟩⟩
  have di : MixedPred (O := O) (J := L) (P := P) S (GraphOn X' i) :=
    ha ▸ mixedPredInverseGraph DU.unimo.mixedPred_graph DU.unimo.injOn
  have dgi := mixedPred_graph_comp di (haInv.symm ▸ dg)
  have hgi : (g ∘ i) '' X' = Y := by rw [image_comp, haInv, hg]
  let f := b ∘ (g ∘ i)
  have db : MixedPred (O := O) (J := L) (P := P) S (GraphOn Y b) := DV.unimo.mixedPred_graph
  have df := mixedPred_graph_comp dgi (hgi.symm ▸ db)
  have fBij : BijOn f X' Y' := bBij.comp (hb.comp iBij)
  refine ⟨f, fBij, df, fun x hx => ?_, ?_⟩
  · exact congrArg (b ∘ g) (DU.unimo.injOn.leftInvOn_invFunOn hx)
  let G := ((DU.hom.symm I.vf).comp I.vf Fcut).comp I.vf DV.hom
  have hdom : G.toEssential.domain = (MuRVObject.lift HU.object).carrier := by
    ext x
    constructor
    · exact fun hx => G.toEssential.domain_subset hx
    · intro hx
      have he : (DU.hom.symm I.vf).toEssential.domain = (MuRVObject.lift HU.object).carrier := rfl
      refine ⟨?_, ?_⟩
      · exact ⟨he.symm ▸ hx, ((DU.hom.symm I.vf).toEssential.equiv ⟨x, he.symm ▸ hx⟩).property⟩
      · exact (Fcut.toEssential.equiv ⟨_, _⟩).property
  refine totalLiftJacobian I.vf fBij df G hdom (fun x hx => ?_)
  have hix : (x .vf, x .rv) ∈ X' := (mem_fromSorted_iff x).mp (hdom ▸ hx)
  obtain ⟨y, hy, he⟩ := aBij.surjOn hix
  have e := DU.unimo.injOn.leftInvOn_invFunOn hy
  have ei : i (x .vf, x .rv) = y := he ▸ e
  have eDU : ((DU.hom.symm I.vf).toEssential.equiv ⟨x, hx.1.1⟩).val =
      mixedPoint y.1 y.2 := by
    change (DU.hom.toEssential.equiv.symm ⟨x, hx.1.1⟩).val = _
    have h' : DU.hom.toEssential.equiv ⟨mixedPoint y.1 y.2, hy⟩ = ⟨x, hx.1.1⟩ :=
      Subtype.ext ((congrArg (fun p : Pair[HU.object.arity] => mixedPoint p.1 p.2) he).trans
        (mixedPoint_eta x))
    exact congrArg Subtype.val ((DU.hom.toEssential.equiv.symm_apply_eq).mpr h'.symm)
  change mixedPoint (b (g (((DU.hom.symm I.vf).toEssential.equiv ⟨x, hx.1.1⟩).val .vf,
    ((DU.hom.symm I.vf).toEssential.equiv ⟨x, hx.1.1⟩).val .rv))).1
      (b (g (((DU.hom.symm I.vf).toEssential.equiv ⟨x, hx.1.1⟩).val .vf,
        ((DU.hom.symm I.vf).toEssential.equiv ⟨x, hx.1.1⟩).val .rv))).2 = _
  rw [eDU]
  change mixedPoint (b (g y)).1 (b (g y)).2 =
    mixedPoint (b (g (i (x .vf, x .rv)))).1 (b (g (i (x .vf, x .rv)))).2
  rw [ei]

end DiamondPreparation

section PseudoPreparation

/-- A definable unary locus of VF dimension below one is finite if it has finite tag fibers. -/
theorem finite_unary_locus (I : ContractionComparisonInputs S) {r : ℕ}
    {X : Set (SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin r)))}
    (hX : SortedDefinableOver M₀ S.carrier X) (hDim : VFDimLT X 1)
    (hfin : ∀ a : Fin 1 → K, {t | (a, t) ∈ fromSorted X}.Finite) : (fromSorted X).Finite := by
  classical
  let D : Set (K × (Fin r → RV0 O)) := {p | ((fun _ => p.1), p.2) ∈ fromSorted X}
  have hD : SortedDefinableOver M₀ S.carrier
      {z : SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin r)) | (z .vf 0, z .rv) ∈ D} := by
    convert hX using 1
    ext z
    change mixedPoint (fun _ => z .vf 0) (z .rv) ∈ X ↔ z ∈ X
    rw [show (fun _ : Fin 1 => z .vf 0) = z .vf from funext fun i => Fin.eq_zero i ▸ rfl]
    rw [mixedPoint_eta]
  obtain ⟨neg, hneg⟩ := I.preparation.minusOne
  obtain ⟨F, hF⟩ := I.preparation.fieldTerms
  obtain ⟨C, hC⟩ := finite_centers_of_definable O hO.out P S neg hneg F hF
    (I.charts.saturatedCenters _ inferInstance) I.charts.immediate D hD
  obtain ⟨c, hc, hsmall⟩ := I.covariance.section2.nontrivial
  have hhit (p : Pair[r]) (hp : p ∈ fromSorted X) : ∃ a ∈ C, p.1 0 = a.val := by
    by_contra hmiss
    push Not at hmiss
    have ne (a : S.carrier .vf) (ha : a ∈ C) : p.1 0 - a.val ≠ 0 :=
      sub_ne_zero.mpr (hmiss a ha)
    obtain ⟨ε, hε, hεC⟩ : ∃ ε : K, ε ≠ 0 ∧
        ∀ a ∈ C, O.valuation ε ≤ O.valuation (p.1 0 - a.val) := by
      by_cases h : C.Nonempty
      · obtain ⟨a, ha, hmin⟩ := C.exists_min_image (fun z => O.valuation (p.1 0 - z.val)) h
        exact ⟨_, ne a ha, hmin⟩
      · exact ⟨1, one_ne_zero, fun a ha => (h ⟨a, ha⟩).elim⟩
    have hball : openDisc O (p.1 0) (O.valuation ε) ⊆
        {a : K | (a, p.2) ∈ D} := by
      intro a ha
      have ht (v : S.carrier .vf) (hv : v ∈ C) :
          rv O (a - v.val) = rv O (p.1 0 - v.val) := by
        apply (rv_eq_rv_iff_valuation O (ne v hv)).mpr
        rw [sub_sub_sub_cancel_right]
        exact ha.trans_le (hεC v hv)
      exact (hC a (p.1 0) p.2 ht).2 (show (p.1 0, p.2) ∈ D from
        (show ((fun _ : Fin 1 => p.1 0), p.2) = p from
          Prod.ext (funext fun i => Fin.eq_zero i ▸ rfl) rfl).symm ▸ hp)
    let V := sortedFiber (mixedTuple '' X) p.2
    have hV : interior V = ∅ := IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT hDim _
    let e := Homeomorph.funUnique (Fin 1) K
    have hsub : openDisc O (p.1 0) (O.valuation ε) ⊆ e '' V := by
      intro a ha
      exact ⟨fun _ => a, (IntegrationTCVF.Section4.mem_mixedTuple_image_iff _ _).mpr (hball ha), rfl⟩
    let : OrderTopology K := ⟨rfl⟩
    have ho := isOpen_openDisc hO.out hc hsmall (p.1 0) (map_ne_zero O.valuation |>.mpr hε)
    have hm := interior_maximal hsub ho (mem_openDisc_center O (map_ne_zero O.valuation |>.mpr hε) (p.1 0))
    rw [← e.image_interior, hV, image_empty] at hm
    exact hm
  let Dtag (z : S.carrier .vf) := (fun t => ((fun _ : Fin 1 => z.val), t)) ''
    {t | ((fun _ : Fin 1 => z.val), t) ∈ fromSorted X}
  apply (C.finite_toSet.biUnion (t := Dtag) fun a _ => (hfin _).image _).subset
  intro p hp
  obtain ⟨a, ha, hpa⟩ := hhit p hp
  have he : ((fun _ : Fin 1 => a.val), p.2) = p :=
    Prod.ext (funext fun i => Fin.eq_zero i ▸ hpa.symm) rfl
  exact mem_iUnion₂.mpr ⟨a, ha, p.2, he.symm ▸ hp, he⟩

private theorem restrict_pseudo {r q : ℕ} {A C : Set (Pair[r])} {T : Pair[r] → Pair[q]}
    (hT : IsSpecialCovariant S .pseudo A T) (hCA : C ⊆ A)
    (hC : MixedPred (O := O) (J := L) (P := P) S (fun a t => (a, t) ∈ C))
    (I : ContractionComparisonInputs S) : IsSpecialCovariant S .pseudo C T := by
  obtain ⟨l, h⟩ := hT
  refine ⟨l, ?_⟩
  induction h with
  | id _ _ => exact .id C trivial
  | regularize _ _ => exact .regularize C trivial
  | centripetal _ T hT hdef _ =>
    have hR := hT.restrictLocus hCA (fun u hu _ => by
      have hrad := hT.kind_spec.2 u hu
      simp only [hrad.1, hrad.2, ite_self]
      exact isInvariant_infty _) (fun h => by cases h)
    exact .congr (.centripetal C _ hR (hdef.restrictLocus hC) trivial) Centripetal.restrictLocus_lift_eqOn
  | comp hf hg ihf ihg =>
    exact .comp (ihf hCA hC) (ihg (image_mono hCA) (mixedPred_image
      (IsSpecialCovariant.mixedPred_graph I.covariance.section2.terms ⟨_, ihf hCA hC⟩ hC)))
  | congr _ he ih => exact .congr (ih hCA hC) (he.mono hCA)

private theorem zero_codes (I : ContractionComparisonInputs S) {X : Type*} [Finite X]
    {r : ℕ} (hr : 0 < r) :
    ∃ c : X → Pair[r], Function.Injective c ∧ ∀ x, (c x).1 0 = 0 ∧
      (c x).1 0 ∈ S.carrier .vf ∧ ∀ j, (c x).2 j ∈ S.carrier .rv := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let e := Fintype.equivFin X
  let tag (x : X) := natRVEmbedding O hO.out (e x).val
  have htag (x : X) : tag x ∈ S.carrier .rv := by
    let B := subfieldOfFieldSubstructure I.algebra.terms I.covariance.section2.terms
      (vfReductOfSortedSubstructure O hO.out P S)
    refine natRVEmbedding_mem_base O hO.out P S (fun j => ?_) (e x).val
    exact (mem_subfieldOfFieldSubstructure _ I.covariance.section2.terms _ _).mp (natCast_mem B j)
  refine ⟨fun x => (0, fun _ => tag x), ?_, fun x => ⟨rfl, ?_, fun _ => htag x⟩⟩
  · intro x y he
    exact e.injective (Fin.ext ((natRVEmbedding O hO.out).injective
      (congrFun (congrArg Prod.snd he) ⟨0, hr⟩)))
  · let B := subfieldOfFieldSubstructure I.algebra.terms I.covariance.section2.terms
      (vfReductOfSortedSubstructure O hO.out P S)
    exact (mem_subfieldOfFieldSubstructure _ I.covariance.section2.terms _ _).mp (zero_mem B)

private theorem unary_zero_special_image {r q : ℕ} {A : Set (Pair[r])} {T : Pair[r] → Pair[q]}
    (hT : IsSpecialCovariant S .pseudo A T) {x : Pair[r]} (hx : x ∈ A)
    (hzero : x.1 0 = 0) : (T x).1 0 = 0 := by
  obtain ⟨_, hT⟩ := hT
  by_contra hne
  exact special_nonzero_preimage hT x hx (fun i => Fin.eq_zero i ▸ hne) 0 hzero

private theorem mixedPred_singleton_graph {r q : ℕ} {a : Pair[r]} {b : Pair[q]}
    (ha : a.1 0 ∈ S.carrier .vf) (hat : ∀ i, a.2 i ∈ S.carrier .rv)
    (hb : b.1 0 ∈ S.carrier .vf) (hbt : ∀ i, b.2 i ∈ S.carrier .rv) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin 1 ⊕ Fin 1) (R := Fin r ⊕ Fin q)
      (fun v t => (v ∘ Sum.inl, t ∘ Sum.inl) = a ∧ (v ∘ Sum.inr, t ∘ Sum.inr) = b) := by
  exact (((unarySingleton_definable ha hat).comap Sum.inl Sum.inl).and
    ((unarySingleton_definable hb hbt).comap Sum.inr Sum.inr)).congr fun _ _ => Iff.rfl

private theorem mixedPred_exists_finite {I R : Type} {X : Type*} [Finite X]
    {C : X → (I → K) → (R → RV0 O) → Prop}
    (hC : ∀ x, MixedPred (O := O) (J := L) (P := P) S (C x)) :
    MixedPred (O := O) (J := L) (P := P) S (fun v t => ∃ x, C x v t) :=
  ((MixedPred.iInter fun x => (hC x).not).not).congr fun _ _ => by simp

/-- Prepare an essential unary bijection so that the top-degree parts are exchanged on its
essential domain, by matching a finite missing part on either side to temporary points at zero. -/
theorem preparePseudoEssential (I : ContractionComparisonInputs S) {r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    {A D : Set (Pair[r])} {B E₁ : Set (Pair[q])}
    (defA : MixedPred (O := O) (J := L) (P := P) S (fun a t => (a, t) ∈ A))
    (defB : MixedPred (O := O) (J := L) (P := P) S (fun a t => (a, t) ∈ B))
    (hDA : D ⊆ A) (hEB : E₁ ⊆ B)
    (hA0 : ∀ x ∈ A, x.1 0 ≠ 0) (hB0 : ∀ x ∈ B, x.1 0 ≠ 0)
    (hfinA : (A \ D).Finite) (hfinB : (B \ E₁).Finite)
    {f : Pair[r] → Pair[q]} (hf : BijOn f D E₁)
    (defF : MixedPred (O := O) (J := L) (P := P) S (GraphOn D f)) :
    ∃ (ra rb : ℕ) (TA : Pair[r] → Pair[ra]) (TB : Pair[q] → Pair[rb]),
      IsSpecialCovariant S .pseudo A TA ∧ IsSpecialCovariant S .pseudo B TB ∧
      {x ∈ A | (TA x).1 0 ≠ 0} ⊆ D ∧ {x ∈ B | (TB x).1 0 ≠ 0} ⊆ E₁ ∧
      BijOn f {x ∈ A | (TA x).1 0 ≠ 0} {x ∈ B | (TB x).1 0 ≠ 0} ∧
      ∀ x ∈ {x ∈ A | (TA x).1 0 ≠ 0}, ∀ y ∈ {y ∈ A | (TA y).1 0 ≠ 0},
        polydiscRVMap O (TA x) = polydiscRVMap O (TA y) ↔
          polydiscRVMap O (TB (f x)) = polydiscRVMap O (TB (f y)) := by
  classical
  let X := A \ D
  let Y := B \ E₁
  let : Finite X := hfinA.to_subtype
  let : Finite Y := hfinB.to_subtype
  obtain ⟨ca, hca, nca⟩ := zero_codes (X := Y) I hr
  obtain ⟨cb, hcb, ncb⟩ := zero_codes (X := X) I hq
  have nA (y : Y) : ca y ∉ A := fun hy => hA0 _ hy (nca y).1
  have nB (x : X) : cb x ∉ B := fun hx => hB0 _ hx (ncb x).1
  let A' := A ∪ range ca
  let B' := B ∪ range cb
  let R (a : Pair[r]) (b : Pair[q]) : Prop :=
    (a ∈ D ∧ f a = b) ∨ (∃ x : X, a = x.val ∧ b = cb x) ∨ (∃ y : Y, a = ca y ∧ b = y.val)
  have src (a b) (h : R a b) : a ∈ A' := by
    rcases h with ⟨h, _⟩ | ⟨x, rfl, _⟩ | ⟨y, rfl, _⟩
    · exact Or.inl (hDA h)
    · exact Or.inl x.property.1
    · exact Or.inr (mem_range_self y)
  have tgt (a b) (h : R a b) : b ∈ B' := by
    rcases h with ⟨h, rfl⟩ | ⟨x, _, rfl⟩ | ⟨y, _, rfl⟩
    · exact Or.inl (hEB (hf.mapsTo h))
    · exact Or.inr (mem_range_self x)
    · exact Or.inl y.property.1
  have right_unique (a b b') (hab : R a b) (hab' : R a b') : b = b' := by
    rcases hab with ⟨ha, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
    · rcases hab' with ⟨_, rfl⟩ | ⟨x, rfl, _⟩ | ⟨y, rfl, _⟩
      · rfl
      · exact (x.property.2 ha).elim
      · exact (nA y (hDA ha)).elim
    · rcases hab' with ⟨ha, _⟩ | ⟨x', he, rfl⟩ | ⟨y, he, _⟩
      · exact (x.property.2 ha).elim
      · exact congrArg cb (Subtype.ext he)
      · exact (nA y (he ▸ x.property.1)).elim
    · rcases hab' with ⟨ha, _⟩ | ⟨x, he, _⟩ | ⟨y', he, rfl⟩
      · exact (nA y (hDA ha)).elim
      · exact (nA y (he.symm ▸ x.property.1)).elim
      · exact congrArg Subtype.val (hca he)
  have left_unique (a a' b) (hab : R a b) (hab' : R a' b) : a = a' := by
    rcases hab with ⟨ha, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
    · rcases hab' with ⟨ha', he⟩ | ⟨x, _, he⟩ | ⟨y, _, he⟩
      · exact hf.injOn ha ha' he.symm
      · exact (nB x (he ▸ hEB (hf.mapsTo ha))).elim
      · exact (y.property.2 (he ▸ hf.mapsTo ha)).elim
    · rcases hab' with ⟨ha', he⟩ | ⟨x', rfl, he⟩ | ⟨y, _, he⟩
      · exact (nB x (he ▸ hEB (hf.mapsTo ha'))).elim
      · exact congrArg Subtype.val (hcb he)
      · exact (nB x (he.symm ▸ y.property.1)).elim
    · rcases hab' with ⟨ha', he⟩ | ⟨x, _, he⟩ | ⟨y', rfl, he⟩
      · exact (y.property.2 (he ▸ hf.mapsTo ha')).elim
      · exact (nB x (he ▸ y.property.1)).elim
      · exact congrArg ca (Subtype.ext he)
  have total (a : A') : ∃ b, R a.val b := by
    rcases a.property with ha | ⟨y, hy⟩
    · by_cases h : a.val ∈ D
      · exact ⟨f a.val, Or.inl ⟨h, rfl⟩⟩
      · exact ⟨cb ⟨a.val, ha, h⟩, Or.inr (Or.inl ⟨⟨a.val, ha, h⟩, rfl, rfl⟩)⟩
    · exact ⟨y.val, Or.inr (Or.inr ⟨y, hy.symm, rfl⟩)⟩
  have onto (b : B') : ∃ a, R a b.val := by
    rcases b.property with hb | ⟨x, hx⟩
    · by_cases h : b.val ∈ E₁
      · obtain ⟨a, ha, he⟩ := hf.surjOn h
        exact ⟨a, Or.inl ⟨ha, he⟩⟩
      · exact ⟨ca ⟨b.val, hb, h⟩, Or.inr (Or.inr ⟨⟨b.val, hb, h⟩, rfl, rfl⟩)⟩
    · exact ⟨x.val, Or.inr (Or.inl ⟨x, rfl, hx.symm⟩)⟩
  let g (a : Pair[r]) : Pair[q] := if h : a ∈ A' then (total ⟨a, h⟩).choose else (0, 0)
  have gR {a : Pair[r]} (ha : a ∈ A') : R a (g a) := by
    rw [show g a = _ from dite_eq_left ha]
    exact (total ⟨a, ha⟩).choose_spec
  have hg (a b) : R a b ↔ a ∈ A' ∧ g a = b :=
    ⟨fun h => ⟨src _ _ h, right_unique _ _ _ (gR (src _ _ h)) h⟩, fun ⟨ha, he⟩ => he ▸ gR ha⟩
  have gBij : BijOn g A' B' := by
    refine ⟨fun a ha => tgt _ _ (gR ha), fun a ha b hb he => left_unique _ _ _ (he ▸ gR ha) (gR hb), ?_⟩
    intro b hb
    obtain ⟨a, hr⟩ := onto ⟨_, hb⟩
    exact ⟨a, (hg _ _).mp hr⟩
  have baseX := finiteUnaryPoints_mem_base I.points hfinA (defA.and (mixedPred_graph_domain defF).not)
  have baseY := finiteUnaryPoints_mem_base I.points hfinB (defB.and (by
    rw [← hf.image_eq]
    exact (mixedPred_image defF).not))
  have dR : MixedPred (O := O) (J := L) (P := P) S (I := Fin 1 ⊕ Fin 1) (R := Fin r ⊕ Fin q)
      (fun v t => R (v ∘ Sum.inl, t ∘ Sum.inl) (v ∘ Sum.inr, t ∘ Sum.inr)) :=
    defF.or ((mixedPred_exists_finite fun x : X =>
      mixedPred_singleton_graph (baseX _ x.property).1 (baseX _ x.property).2 (ncb x).2.1 (ncb x).2.2).or
      (mixedPred_exists_finite fun y : Y =>
        mixedPred_singleton_graph (nca y).2.1 (nca y).2.2 (baseY _ y.property).1 (baseY _ y.property).2))
  have dG : MixedPred (O := O) (J := L) (P := P) S (GraphOn A' g) :=
    dR.congr fun _ _ => hg _ _
  obtain ⟨ra, rb, TA, TB, hTA, hTB, pA, pB, hp⟩ :=
    IntegrationTCVF.Section4.lemma_4_31 I.preparation I.charts gBij.injOn gBij.image_eq dG
  obtain ⟨eps, heps, hsmall⟩ := I.covariance.section2.nontrivial
  have hz := unaryMatchedZero heps hsmall gBij hTA.injOn hTB.injOn pA pB hp
  have hsubA : A ⊆ A' := subset_union_left
  have hsubB : B ⊆ B' := subset_union_left
  have hA' (a : Pair[r]) (ha : a ∈ A) (hn : (TA a).1 0 ≠ 0) : a ∈ D := by
    by_contra h
    let x : X := ⟨a, ha, h⟩
    have hgx : g a = cb x := ((hg a (cb x)).mp (Or.inr (Or.inl ⟨x, rfl, rfl⟩))).2
    have hzero := unary_zero_special_image hTB (Or.inr (mem_range_self x)) (ncb x).1
    exact hn ((hz a (hsubA ha)).mpr (hgx ▸ hzero))
  have hB' (b : Pair[q]) (hb : b ∈ B) (hn : (TB b).1 0 ≠ 0) : b ∈ E₁ := by
    by_contra h
    let y : Y := ⟨b, hb, h⟩
    have hgy : g (ca y) = b := ((hg (ca y) b).mp (Or.inr (Or.inr ⟨y, rfl, rfl⟩))).2
    have hya : ca y ∈ A' := Or.inr (mem_range_self y)
    have hzero := unary_zero_special_image hTA hya (nca y).1
    exact hn (hgy ▸ (hz (ca y) hya).mp hzero)
  have eval (a : Pair[r]) (ha : a ∈ D) : g a = f a :=
    ((hg a (f a)).mp (Or.inl ⟨ha, rfl⟩)).2
  have hz' (a : Pair[r]) (ha : a ∈ D) : (TA a).1 0 = 0 ↔ (TB (f a)).1 0 = 0 :=
    eval a ha ▸ hz a (hsubA (hDA ha))
  have fBij : BijOn f {x ∈ A | (TA x).1 0 ≠ 0} {x ∈ B | (TB x).1 0 ≠ 0} := by
    refine ⟨fun x hx => ⟨hEB (hf.mapsTo (hA' x hx.1 hx.2)), fun h => hx.2
      ((hz' x (hA' x hx.1 hx.2)).mpr h)⟩, hf.injOn.mono (fun _ hx => hA' _ hx.1 hx.2), ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hf.surjOn (hB' y hy.1 hy.2)
    exact ⟨x, ⟨hDA hx, fun h => hy.2 ((hz' x hx).mp h)⟩, rfl⟩
  refine ⟨ra, rb, TA, TB, restrict_pseudo hTA hsubA defA I, restrict_pseudo hTB hsubB defB I,
    fun _ hx => hA' _ hx.1 hx.2, fun _ hy => hB' _ hy.1 hy.2, fBij, ?_⟩
  intro x hx y hy
  simpa only [eval x (hA' x hx.1 hx.2), eval y (hA' y hy.1 hy.2)] using
    hp x (hsubA hx.1) y (hsubA hy.1)

end PseudoPreparation

variable {n m l k : ℕ}

private theorem unaryLift_formExt (U : MuRVObject M₀ S 1) (x : Pair[U.arity])
    (hx : x ∈ fromSorted (MuRVObject.lift U).carrier) :
    MuVFObject.formExt (MuRVObject.lift U) x = U.form ⟨x.2, unaryLift_tag_mem U hx⟩ :=
  (MuVFObject.formExt_of_mem (MuRVObject.lift U) (v := x.1) (t := x.2) hx).trans
    (congrArg U.form (Subtype.ext (ObjectLift.tag_val U.toRVObject ⟨_, hx⟩)))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem regularize_tag_eq_iff {r : ℕ} {x y : Pair[r]} :
    (regularize O x).2 = (regularize O y).2 ↔ polydiscRVMap O x = polydiscRVMap O y := by
  change polydiscTuple x = polydiscTuple y ↔
    ((rv O ∘ x.1, x.2) = (rv O ∘ y.1, y.2))
  constructor
  · intro he
    obtain ⟨hv, ht⟩ := (polydiscTuple_eq_iff y x).mp he
    exact Prod.ext hv ht
  · intro he
    exact (polydiscTuple_eq_iff y x).mpr ⟨congrArg Prod.fst he, congrArg (fun p : (Fin 1 → RV0 O) × (Fin r → RV0 O) => p.2) he⟩

private theorem preparedObjects_isomorphic (I : ContractionComparisonInputs S)
    {U V : MuRVObject M₀ S 1} {r s : ℕ}
    {T : Pair[U.arity] → Pair[r]} {R : Pair[V.arity] → Pair[s]}
    {ω : Pair[r] → RV0 O} {σ : Pair[s] → RV0 O}
    {HU : IsFormedPullback (L := L) (P := P) S (topImage U T) ω}
    {HV : IsFormedPullback (L := L) (P := P) S (topImage V R) σ}
    (DU : PreparedLiftTransport U T ω HU) (DV : PreparedLiftTransport V R σ HV)
    (F : (MuRVObject.lift U).Hom (MuRVObject.lift V))
    (hDom : DU.cut ⊆ F.toEssential.domain)
    (hb : BijOn (essentialPointMap F.toEssential) (fromSorted DU.cut) (fromSorted DV.cut))
    (hMatch : ∀ x ∈ fromSorted DU.cut, ∀ y ∈ fromSorted DU.cut,
      polydiscRVMap O (T x) = polydiscRVMap O (T y) ↔
        polydiscRVMap O (R (essentialPointMap F.toEssential x)) =
          polydiscRVMap O (R (essentialPointMap F.toEssential y))) :
    HU.object.Isomorphic HV.object := by
  obtain ⟨f, hbij, hf, heval, N, hN, hNdim, hJac⟩ := preparedLiftConjugate I DU DV F hDom hb
  obtain ⟨e, he, hEval⟩ := exists_unary_lift_tag_equiv HU.object HV.object hf hbij (by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := DU.image.symm ▸ hx
    obtain ⟨b, hb, rfl⟩ := DU.image.symm ▸ hy
    change (regularize O (T a)).2 = (regularize O (T b)).2 ↔
      (f (regularize O (T a))).2 = (f (regularize O (T b))).2
    have hT := regularize_tag_eq_iff (x := T a) (y := T b)
    have hR := regularize_tag_eq_iff (x := R (essentialPointMap F.toEssential a))
      (y := R (essentialPointMap F.toEssential b))
    have hE := congrArg₂ (fun (x y : Pair[HV.object.arity]) => x.2 = y.2)
      (heval a ha) (heval b hb)
    exact hT.trans ((hMatch a ha b hb).trans (hR.symm.trans hE.symm.to_iff)))
  have hmem (x : HU.object.carrier) (a : Fin 1 → K) (ha : rv O ∘ a = HU.object.label x) :
      (a, x.val) ∈ fromSorted (MuRVObject.lift HU.object).carrier :=
    (MuRVObject.mem_lift_iff HU.object (mixedPoint a x.val)).mpr ⟨x.property, ha.symm⟩
  have hlift (x : HU.object.carrier) (a : Fin 1 → K) (ha : rv O ∘ a = HU.object.label x) :
      rv O ∘ (f (a, x.val)).1 = HV.object.label (e x) := by
    obtain ⟨ht, hEq⟩ := (MuRVObject.mem_lift_iff HV.object
      (mixedPoint (f (a, x.val)).1 (f (a, x.val)).2)).mp (hbij.mapsTo (hmem x a ha))
    exact hEq.symm.trans (congrArg HV.object.label (Subtype.ext (hEval x a ha).symm))
  have hj (x : HU.object.carrier) (a : Fin 1 → K) (ha : rv O ∘ a = HU.object.label x)
      (haN : mixedPoint a x.val ∉ N) :
      ∃ J, HasVFJacobianAt (fun z => (f (z, x.val)).1) a J ∧
        HU.object.form x = HV.object.form (e x) * rv O J := by
    have hx := hmem x a ha
    obtain ⟨J, hJ, hform⟩ := hJac (a, x.val) hx haN
    refine ⟨J, hJ, ?_⟩
    exact (unaryLift_formExt HU.object (a, x.val) hx).symm.trans
      (hform.trans (congrArg (fun y => y * rv O J)
        ((unaryLift_formExt HV.object (f (a, x.val)) (hbij.mapsTo hx)).trans
          (congrArg HV.object.form (Subtype.ext (hEval x a ha).symm)))))
  exact isomorphic_of_unary_lift I.algebra I.vf.reg HU.object HV.object e he f hf hlift N
    hNdim hj (unary_lift_weight I.algebra I.covariance HU.object HV.object e hf hbij hEval hN hNdim hj)

private theorem eqOn_diamondStep_essential {A B : MuVFObject M₀ S 1} (I : MuVFInputs S)
    (f : DiamondStep A B) :
    EqOn (essentialPointMap (f.toHom I).toEssential) f.map (fromSorted A.carrier) := by
  intro x hx
  have he := essentialPointMap_eq (f.toHom I).toEssential (x := x) hx
  exact Prod.ext (congrFun he .vf) (congrFun he .rv)

private theorem compareDiamondLifts (I : ContractionComparisonInputs S)
    (U V : (muRVdb M₀ S).Obj 1)
    (hU : IsDoublyBoundedRV O U.1.carrier) (hV : IsDoublyBoundedRV O V.1.carrier)
    (F : DiamondStep (MuRVObject.lift U.1) (MuRVObject.lift V.1)) :
    IspDb U V := by
  have hUi := MuRVObject.isProperInvariantObject_lift I.covariance U.1 U.2 hU
  have hVi := MuRVObject.isProperInvariantObject_lift I.covariance V.1 V.2 hV
  have dbU := (MuRVObject.isProperInvariant_lift U.1 U.2 hU).2
  have dbV := (MuRVObject.isProperInvariant_lift V.1 V.2 hV).2
  obtain ⟨r, s, T, R, ⟨a, hT⟩, ⟨b, hR⟩, dT, dR, hMatch⟩ :=
    prepareDiamondPullbacks I hUi hVi (unaryLift_hull U.1) (unaryLift_hull V.1) dbU dbV F
  obtain ⟨ω, HU, hω, _, U', hU', hUI⟩ :=
    lemma_5_11_db I.algebra I.vf I.preparation U hT
  obtain ⟨σ, HV, hσ, _, V', hV', hVI⟩ :=
    lemma_5_11_db I.algebra I.vf I.preparation V hR
  let DU := PreparedLiftTransport.ofSpecial I U.1 ⟨a, hT⟩ HU hω
  let DV := PreparedLiftTransport.ofSpecial I V.1 ⟨b, hR⟩ HV hσ
  have fullU : fromSorted DU.cut = fromSorted (MuRVObject.lift U.1).carrier := by
    ext x
    rw [DU.mem_cut]
    refine and_iff_left_of_imp fun hx => ⟨mem_image_of_mem T hx, fun j => ?_⟩
    rw [Fin.eq_zero j]
    exact unary_nonzero_of_doublyBounded dT (mem_image_of_mem T hx)
  have fullV : fromSorted DV.cut = fromSorted (MuRVObject.lift V.1).carrier := by
    ext x
    rw [DV.mem_cut]
    refine and_iff_left_of_imp fun hx => ⟨mem_image_of_mem R hx, fun j => ?_⟩
    rw [Fin.eq_zero j]
    exact unary_nonzero_of_doublyBounded dR (mem_image_of_mem R hx)
  have hF : BijOn F.map (fromSorted (MuRVObject.lift U.1).carrier)
      (fromSorted (MuRVObject.lift V.1).carrier) :=
    ⟨fun _ hx => F.image ▸ mem_image_of_mem F.map hx, F.injOn, F.image ▸ surjOn_image _ _⟩
  have he := eqOn_diamondStep_essential I.vf F
  have hb : BijOn (essentialPointMap (F.toHom I.vf).toEssential)
      (fromSorted DU.cut) (fromSorted DV.cut) :=
    fullU.symm ▸ fullV.symm ▸ hF.congr he.symm
  have hp := preparedObjects_isomorphic I DU DV (F.toHom I.vf) DU.sub hb (by
    intro x hx y hy
    have hx' := fullU ▸ hx
    have hy' := fullU ▸ hy
    have he' := congrArg₂ (fun a b => polydiscRVMap O (R a) = polydiscRVMap O (R b))
      (he hx') (he hy')
    exact (hMatch x hx' y hy').trans he'.symm.to_iff)
  exact ⟨U', V', a, b, hU', hV', MuRVObject.isomorphic_trans' I.algebra
    (MuRVObject.isomorphic_symm' I.algebra hUI)
    (MuRVObject.isomorphic_trans' I.algebra hp hVI)⟩


private theorem unaryLift_ne_zero (U : MuRVObject M₀ S 1) (x : Pair[U.arity])
    (hx : x ∈ fromSorted (MuRVObject.lift U).carrier) : x.1 0 ≠ 0 := by
  obtain ⟨ht, hl⟩ := (MuRVObject.mem_lift_iff U (mixedPoint x.1 x.2)).mp hx
  intro he
  have eq := congrFun hl 0
  change U.label ⟨x.2, ht⟩ 0 = rv O (x.1 0) at eq
  rw [he, map_zero] at eq
  exact U.nonzero ⟨x.2, ht⟩ 0 eq

private theorem comparePseudoLifts (I : ContractionComparisonInputs S)
    (U V : MuRVObject M₀ S 1) (hUpos : 0 < U.arity) (hVpos : 0 < V.arity)
    (F : (MuRVObject.lift U).Hom (MuRVObject.lift V)) :
    Isp U V := by
  let A := MuRVObject.lift U
  let B := MuRVObject.lift V
  let e := F.toEssential
  have hfinA : (fromSorted A.carrier \ fromSorted e.domain).Finite :=
    finite_unary_locus I (A.definable.inter e.domain_definable.compl) e.domain_small
      (fun a => (finiteTagFibers_fromSorted A.finiteFibers a).subset fun _ ht => ht.1)
  have hfinB : (fromSorted B.carrier \ fromSorted e.range).Finite :=
    finite_unary_locus I (B.definable.inter e.range_definable.compl) e.range_small
      (fun a => (finiteTagFibers_fromSorted B.finiteFibers a).subset fun _ ht => ht.1)
  obtain ⟨r, s, T, R, ⟨a, hT⟩, ⟨b, hR⟩, hUT, _, hBij, hMatch⟩ :=
    preparePseudoEssential I hUpos hVpos (mixedPred_of_sorted mem_fromSorted_iff A.definable)
      (mixedPred_of_sorted mem_fromSorted_iff B.definable)
      (fun _ hx => e.domain_subset hx) (fun _ hy => e.range_subset hy)
      (unaryLift_ne_zero U) (unaryLift_ne_zero V) hfinA hfinB
      (essentialPointMap_bijOn e) (essentialPointMap_graph e)
  obtain ⟨ω, HU, hω, U', hU', hUI⟩ := lemma_5_11 I.algebra I.vf I.preparation U hT
  obtain ⟨σ, HV, hσ, V', hV', hVI⟩ := lemma_5_11 I.algebra I.vf I.preparation V hR
  let DU := PreparedLiftTransport.ofSpecial I U ⟨a, hT⟩ HU hω
  let DV := PreparedLiftTransport.ofSpecial I V ⟨b, hR⟩ HV hσ
  have cutU : fromSorted DU.cut = {x ∈ fromSorted A.carrier | (T x).1 0 ≠ 0} := by
    ext x
    exact DU.mem_cut x |>.trans
      ⟨fun ⟨hx, ht⟩ => ⟨hx, ht.2 0⟩, fun ⟨hx, ht⟩ =>
        ⟨hx, mem_image_of_mem T hx, fun j => Fin.eq_zero j ▸ ht⟩⟩
  have cutV : fromSorted DV.cut = {x ∈ fromSorted B.carrier | (R x).1 0 ≠ 0} := by
    ext x
    exact DV.mem_cut x |>.trans
      ⟨fun ⟨hx, ht⟩ => ⟨hx, ht.2 0⟩, fun ⟨hx, ht⟩ =>
        ⟨hx, mem_image_of_mem R hx, fun j => Fin.eq_zero j ▸ ht⟩⟩
  have hDom : DU.cut ⊆ F.toEssential.domain := fun x hx =>
    (mem_fromSorted_iff x).mpr (hUT (cutU ▸ (mem_fromSorted_iff x).mp hx))
  have hp := preparedObjects_isomorphic I DU DV F hDom (cutU.symm ▸ cutV.symm ▸ hBij)
    (fun x hx y hy => hMatch x (cutU ▸ hx) y (cutU ▸ hy))
  exact ⟨U', V', a, b, hU', hV', MuRVObject.isomorphic_trans' I.algebra
    (MuRVObject.isomorphic_symm' I.algebra hUI)
    (MuRVObject.isomorphic_trans' I.algebra hp hVI)⟩

private theorem muVFDiamondLevels_lpcls_eq_iff (I : ContractionComparisonInputs S)
    {A B : (muVFDiamondLevels O L P S).Obj 1} :
    (muVFDiamondLevels O L P S).lpcls A = (muVFDiamondLevels O L P S).lpcls B ↔
      Nonempty (DiamondStep A.1 B.1) := by
  let sum (X Y : (muVFDiamondLevels O L P S).Obj 1) : (muVFDiamondLevels O L P S).Obj 1 :=
    ⟨dbPair I.covariance X.1 Y.1, dbPair_proper I.covariance X.2 Y.2⟩
  let D : SumData (muVFDiamondLevels O L P S) 1 :=
    { sum := sum
      empty := dbEmptyVF I.covariance 1
      iso_refl := fun X => ⟨DiamondStep.refl X.1 X.2⟩
      iso_symm := fun {X Y} ⟨f⟩ => by
        obtain ⟨g, -⟩ := DiamondStep.exists_symm I.covariance I.vf X.2 Y.2 f
        exact ⟨g⟩
      iso_trans := fun {X Y Z} ⟨f⟩ ⟨g⟩ =>
        ⟨DiamondStep.compOne I.covariance I.vf X.2 Z.2 f g⟩
      iso_sum := fun {X X' Y Y'} ⟨f⟩ ⟨g⟩ =>
        dbPair_iso I.covariance I.vf X.2 Y.2 X'.2 Y'.2 f g
      sum_comm := fun X Y => dbPair_comm I.covariance X.2 Y.2
      sum_assoc := fun X Y Z => dbPair_assoc I.covariance X.2 Y.2 Z.2
      sum_empty := fun X => dbPair_empty I.covariance X.2
      iso_empty := fun h => dbIso_empty I.covariance h
      iso_cut := fun h => dbPair_cut I.covariance I.vf h }
  exact lpcls_eq_iff D

namespace ContractionPair

variable (A : ContractionPair S n m k) {σ : Equiv.Perm (Fin n)}

/-- Lemma 5.15 in degree one. -/
theorem lemma_5_15 (I : ContractionComparisonInputs S) (A : ContractionPair S 1 m 0)
    (B : ContractionPair S 1 l 0) {σ τ : Equiv.Perm (Fin 1)}
    (h : (muVFLevels O L P S).lpcls A.sharp = (muVFLevels O L P S).lpcls B.sharp)
    (C : StandardContraction .pseudo A.graphFamily σ)
    (D : StandardContraction .pseudo B.graphFamily τ) :
    Isp (A.measured C) (B.measured D) := by
  have hl := (A.lift_class C I.vf).symm.trans (h.trans (B.lift_class D I.vf))
  obtain ⟨F⟩ := (muVFLevels_lpcls_eq_iff I.vf).mp hl
  exact comparePseudoLifts I (A.measured C) (B.measured D)
    (lt_of_le_of_lt (Nat.zero_le _) (C.exists_oldTags.choose (Fin.last m)).isLt)
    (lt_of_le_of_lt (Nat.zero_le _) (D.exists_oldTags.choose (Fin.last l)).isLt) F

private theorem compareProperContractions_of_step (I : ContractionComparisonInputs S)
    (A : ContractionPair S 1 m 0) (B : ContractionPair S 1 l 0)
    {σ τ : Equiv.Perm (Fin 1)}
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    (hsA : MuVFObject.IsProperInvariantObject A.sharp)
    (hsB : MuVFObject.IsProperInvariantObject B.sharp)
    (C : StandardContraction .proper A.graphFamily σ)
    (D : StandardContraction .proper B.graphFamily τ) (f : DiamondStep A.sharp B.sharp) :
    IspDb (A.measuredDb C) (B.measuredDb D) := by
  obtain ⟨g, -⟩ := A.lift_diamond I.covariance hA C
  obtain ⟨j, -⟩ := B.lift_diamond I.covariance hB D
  let mid : DiamondHom A.sharp B.sharp := ⟨f.map, .cons hsA f (.refl _ hsB)⟩
  let inv := DiamondHom.symm I.covariance I.vf
    (A.measured_lift_isProperInvariantObject I.covariance C) g
  obtain ⟨F⟩ := diamondHom_exists_step_one I ((inv.comp mid).comp j)
  exact compareDiamondLifts I (A.measuredDb C) (B.measuredDb D)
    (isDoublyBoundedRV_mono (A.proper_terminal_doublyBounded C)
      (C.terminalObject.degreeSet_subset 1))
    (isDoublyBoundedRV_mono (B.proper_terminal_doublyBounded D)
      (D.terminalObject.degreeSet_subset 1)) F

/-- Lemma 5.15 for proper invariant pairs and diamond classes. -/
theorem lemma_5_15_db (I : ContractionComparisonInputs S) (A : ContractionPair S 1 m 0)
    (B : ContractionPair S 1 l 0) {σ τ : Equiv.Perm (Fin 1)}
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    (hsA : MuVFObject.IsProperInvariantObject A.sharp) (hsB : MuVFObject.IsProperInvariantObject B.sharp)
    (h : (muVFDiamondLevels O L P S).lpcls ⟨A.sharp, hsA⟩ =
      (muVFDiamondLevels O L P S).lpcls ⟨B.sharp, hsB⟩)
    (C : StandardContraction .proper A.graphFamily σ)
    (D : StandardContraction .proper B.graphFamily τ) :
    IspDb (A.measuredDb C) (B.measuredDb D) := by
  obtain ⟨f⟩ := (muVFDiamondLevels_lpcls_eq_iff I).mp h
  exact compareProperContractions_of_step I A B hA hB hsA hsB C D f

end ContractionPair

end IntegrationTCVF.Section5

module

public import TCVFSection5.Lemma516PathOutputs
public import TCVFSection5.Lemma516PathGluing
public import TCVFSection5.ContractionComparison
public import TCVFSection5.Lemma516FieldwiseComparison
public import TCVFSection5.Blowups
public import TCVFSection4.Definability
public import TCVFSection5.Lemma516FinalBases
import all TCVFSection5.Lemma516Unary
public import TCVFSection5.Lemma516UnaryComparison
import all TCVFSection5.Lemma515
import all TCVFSection5.StandardContractions

/-!
# Ordinary and annular gluing of measured comparisons

Glues ordinary and annular blowup paths and finite covers of measured
isomorphisms over retained RV indices. Proper histories furnish the valuation
bounds and translation charts used for the annular comparisons.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section5 IntegrationTCVF.Section3 FirstOrder

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "RV" => RV0 O

/-! ### Gluing measured blowup paths over a retained RV index -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set
open scoped IntegrationTCVF.Section3

local notation "R" n => RVVariables (Fin n)

variable {h d : ℕ} {J : MuRVIndex S h d} {A B : RelativeMuRVObjectScheme S (R h)}

namespace GluedMuRVObject

@[expose] def regrade {k : ℕ} (G : GluedMuRVObject J A) (e : A.labels.data.degree = k) :
    MuRVObject M₀ S (d + k) :=
  (congrArg (d + ·) e) ▸ G.obj

theorem regrade_restrict {k : ℕ} (G : GluedMuRVObject J A) (e : A.labels.data.degree = k)
    {D : Set (SortedAssignment Z (SumVariables (R h) (R A.labels.data.arity)))}
    (hD : SortedDefinableOver M₀ S.carrier D) :
    ∃ (a : (G.regrade e).arity = G.obj.arity),
      (G.restrict hD).regrade e =
        (G.regrade e).restrict ({x | x ∘ Fin.cast a.symm ∈ G.locus D})
          (isRVSet_precomp (Fin.cast a.symm) (G.locus_definable hD)) (by
            have hcarrier : (G.regrade e).carrier = {x | x ∘ Fin.cast a.symm ∈ G.obj.carrier} := by
              obtain ⟨⟨⟨aDegree, aArity, tags, htags⟩, graph, defGraph, bound⟩, form, defForm⟩ := A
              dsimp only at e
              subst aDegree
              rfl
            rw [hcarrier]
            exact fun _ hx => hx.1) := by
  obtain ⟨⟨⟨aDegree, aArity, tags, htags⟩, graph, defGraph, bound⟩, form, defForm⟩ := A
  dsimp only at e
  subst aDegree
  exact ⟨rfl, rfl⟩

theorem restriction_partition {k : ℕ} (I : RVAlgebraInputs S) (G : GluedMuRVObject J A)
    (e : A.labels.data.degree = k) {n : ℕ}
    (cuts : Fin n → Set (SortedAssignment Z (SumVariables (R h) (R A.labels.data.arity))))
    (defCuts : ∀ i, SortedDefinableOver M₀ S.carrier (cuts i))
    (partition : ∀ p ∈ J.labels, FiberPartitionScheme A.labels.data.tags cuts (rvTupleAssignment p)) :
    (muRV M₀ S).lpcls (G.regrade e) =
      ∑ i, (muRV M₀ S).lpcls ((G.restrict (defCuts i)).regrade e) := by
  obtain ⟨⟨⟨aDegree, aArity, tags, htags⟩, graph, defGraph, bound⟩, form, defForm⟩ := A
  dsimp only at e
  subst aDegree
  have hd : Pairwise (fun i j => Disjoint (G.locus (cuts i)) (G.locus (cuts j))) := by
    intro i j hij
    refine disjoint_left.mpr fun x hx hy => ?_
    let y : G.obj.carrier := ⟨x, hx.1⟩
    exact (partition (G.index y) (G.index_mem y)).2 i j hij
      (rvTupleAssignment (G.tail y)) ⟨hx.2.2, hy.2.2⟩
  have hu : (⋃ i, G.locus (cuts i)) = G.obj.carrier := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro x hx
    let y : G.obj.carrier := ⟨x, hx⟩
    obtain ⟨i, hi⟩ := ((partition (G.index y) (G.index_mem y)).1
      (rvTupleAssignment (G.tail y))).mp (G.tail_mem y)
    exact mem_iUnion.mpr ⟨i, hx, G.index_mem y, hi⟩
  exact lpcls_rv_partition I G.obj (G.locus ∘ cuts)
    (fun i => G.locus_definable (defCuts i)) hd hu

end GluedMuRVObject

namespace RelativeMuRVIsomorphismScheme

theorem glued_isomorphic_of_sat {k : ℕ} (F : RelativeMuRVIsomorphismScheme A B k)
    (I : RVAlgebraInputs S) (G : GluedMuRVObject J A) (H : GluedMuRVObject J B)
    (inj : Set.InjOn (fun t => t ∘ J.select) J.labels)
    (vF : ∀ p ∈ J.labels, F.valid (rvTupleAssignment p))
    (vA : ∀ p ∈ J.labels, A.valid (rvTupleAssignment p))
    (vB : ∀ p ∈ J.labels, B.valid (rvTupleAssignment p))
    (sat : ∀ p ∈ J.labels,
      RVCountableSaturation ((M₀).termGenerated (namedTuple S (rvTupleAssignment p)))) :
    (G.regrade F.left_degree).Isomorphic (H.regrade F.right_degree) := by
  apply F.glued_isomorphic I G H inj vF vA vB
  intro p hp
  let X := RelativeMuRVObjectScheme.realize _ (rvTupleAssignment p) (vA p hp)
  let D : Set (Fin X.arity → RV) := {x | appendRVAssignment (rvTupleAssignment p)
    (x ∘ Fin.cast F.source_arity) ∈ F.weight.exceptional}
  have hD : isRVSet M₀ ((M₀).termGenerated (namedTuple S (rvTupleAssignment p))) D := by
    let ρ : ∀ s, AddRVBlock (R h) F.weight.sourceArity s → SumVariables (R h) (R X.arity) s
      | .vf => Sum.inl
      | .rv => Sum.map id (Fin.cast F.source_arity)
    have ht := definable_scheme_at_fiber (rvTupleAssignment p) _ (F.weight.exceptional_definable.pullback_relabel ρ)
    unfold isRVSet
    convert ht using 1
    ext q
    change _ ↔ (fun s => appendAssignments (rvTupleAssignment p) q s ∘ ρ s) ∈ F.weight.exceptional
    have eq : (fun s => appendAssignments (rvTupleAssignment p) q s ∘ ρ s) =
        appendRVAssignment (rvTupleAssignment p) (q .rv ∘ Fin.cast F.source_arity) := by
      funext s i
      cases s with
      | vf => exact i.elim
      | rv => cases i <;> rfl
    rw [eq]
    rfl
  have hd : RVDimLT O D k := by
    have hh {m n : ℕ} (e : m = n) (Y : Set (Fin m → RV)) (hy : RVDimLT O Y k) :
        RVDimLT O {x : Fin n → RV | x ∘ Fin.cast e ∈ Y} k := by
      subst n
      simpa only [Fin.cast_refl, Function.comp_id, setOf_mem_eq] using hy
    exact hh F.source_arity _ (vF p hp).1.1
  have e := F.left_degree
  obtain ⟨⟨⟨aDegree, aArity, tags, htags⟩, graph, defGraph, bound⟩, form, defForm⟩ := A
  change aDegree = k at e
  subst aDegree
  let Y := X.restrict (X.carrier ∩ D) (X.definable.inter hD) inter_subset_left
  have hdim := rvDimLT_label_range I.laws (sat p hp) Y.toRVObject (RVDimLT.mono O hd inter_subset_right)
  apply interior_eq_empty_of_rvDimLT
  apply RVDimLT.mono O hdim
  rintro z ⟨x, hx, rfl⟩
  exact ⟨⟨x.val, x.property, hx⟩, rfl⟩

end RelativeMuRVIsomorphismScheme

namespace RelativeMuRVPathStepScheme

variable {k : ℕ} (F : RelativeMuRVPathStepScheme A k)

theorem glued_ordinary_step (I : RVAlgebraInputs S) (G : GluedMuRVObject J A)
    (H : GluedMuRVObject J F.result) (inj : Set.InjOn (fun t => t ∘ J.select) J.labels)
    (v : ∀ p ∈ J.labels, F.valid false (rvTupleAssignment p))
    (sat : ∀ p ∈ J.labels,
      RVCountableSaturation ((M₀).termGenerated (namedTuple S (rvTupleAssignment p)))) :
    MuRVClassStep (d + (k + 1))
      ((muRV M₀ S).lpcls (G.regrade F.data.degree))
      ((muRV M₀ S).lpcls (H.regrade (k := k + 1) rfl)) := by
  let gA (i : Fin (F.data.count + 1)) := G.restrict (F.data.cuts_definable i)
  let gC (i : Fin F.data.count) : GluedMuRVObject J (F.data.center i).center :=
    GluedMuRVObject.ofValid (fun p hp => ((v p hp).1.2.2 i).2.1)
  let gO (i : Fin F.data.count) : GluedMuRVObject J ((F.data.center i).output (F.outputBound i)) :=
    GluedMuRVObject.ofValid (fun p hp => (v p hp).2 i)
  let gF (i : Fin (F.data.count + 1)) : GluedMuRVObject J (F.summand i) :=
    Fin.cases (motive := fun i => GluedMuRVObject J (F.summand i)) (gA 0) gO i
  let rest := (gA 0).regrade F.data.degree
  let U (i : Fin F.data.count) := (gC i).regrade (F.data.center i).hom.left_degree
  let V (i : Fin F.data.count) := (gO i).regrade (F.data.center i).hom.left_degree
  have centers (i : Fin F.data.count) :
      (U i).Isomorphic ((gA i.succ).regrade F.data.degree) :=
    (F.data.center i).hom.glued_isomorphic_of_sat I (gC i) (gA i.succ) inj
      (fun p hp => ((v p hp).1.2.2 i).2.2.1)
      (fun p hp => ((v p hp).1.2.2 i).2.1) (fun p hp => ((v p hp).1.2.2 i).1) sat
  have hv (i : Fin (F.data.count + 1)) (p : Fin h → RV) (hp : p ∈ J.labels) :
      (F.summand i).valid (rvTupleAssignment p) :=
    Fin.cases (A.restrict_valid (F.data.cuts_definable 0) (v p hp).1.1) (fun i => (v p hp).2 i) i
  have hsource : (muRV M₀ S).lpcls (G.regrade F.data.degree) =
      (muRV M₀ S).lpcls rest + ∑ i, (muRV M₀ S).lpcls (U i) := by
    rw [G.restriction_partition I F.data.degree F.data.cuts F.data.cuts_definable
      (fun p hp => (v p hp).1.2.1), Fin.sum_univ_succ]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (GradedScissors.lpcls_eq_of_iso (centers i)).symm
  have htarget : (muRV M₀ S).lpcls (H.regrade (k := k + 1) rfl) =
      (muRV M₀ S).lpcls rest + ∑ i, (muRV M₀ S).lpcls (V i) := by
    let Q (i : Fin (F.data.count + 1)) := (gF i).regrade (F.summand_degree i)
    have e : (H.regrade (k := k + 1) rfl).Isomorphic (tagSum Q) :=
      RelativeMuRVTagSum.glued_isomorphic_tagSum F.summand F.summand_degree I H gF hv
    refine (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) e).trans ?_
    rw [lpcls_tagSum I, Fin.sum_univ_succ]
    rfl
  have output (i : Fin F.data.count) := (F.data.center i).glued_output (F.outputBound i)
    I (gC i) (gO i) false (fun p hp => (v p hp).1.2.2 i) (fun p hp => (v p hp).2 i)
  choose t ht hj hiso using output
  rw [hsource, htarget, show (∑ i, (muRV M₀ S).lpcls (V i)) =
    ∑ i, (muRV M₀ S).lpcls (elementaryBlowup (U i) (Fin.natAdd d (F.data.center i).slot) (hj i) (t i))
    from Finset.sum_congr rfl fun i _ => (GradedScissors.lpcls_eq_of_iso (hiso i)).symm]
  exact glued_blowupClassStep I rest U (fun i => Fin.natAdd d (F.data.center i).slot) hj t ht

end RelativeMuRVPathStepScheme

namespace RelativeMuRVPathScheme

theorem glued_ordinary_path {k : ℕ} (F : RelativeMuRVPathScheme k A B)
    (I : RVAlgebraInputs S) (inj : Set.InjOn (fun t => t ∘ J.select) J.labels)
    (sat : ∀ p ∈ J.labels,
      RVCountableSaturation ((M₀).termGenerated (namedTuple S (rvTupleAssignment p))))
    (G : GluedMuRVObject J A) (H : GluedMuRVObject J B)
    (a : A.labels.data.degree = k + 1) (b : B.labels.data.degree = k + 1)
    (v : ∀ p ∈ J.labels, F.valid false (rvTupleAssignment p)) :
    ∃ n, BlowupSteps (MuRVClassStep (d + (k + 1))) n
      ((muRV M₀ S).lpcls (G.regrade a)) ((muRV M₀ S).lpcls (H.regrade b)) := by
  induction F with
  | iso f =>
    exact ⟨0, GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S)
      (f.glued_isomorphic_of_sat I G H inj (fun p hp => (v p hp).2.2)
        (fun p hp => (v p hp).1) (fun p hp => (v p hp).2.1) sat)⟩
  | cons step tail ih =>
    let Q : GluedMuRVObject J step.result :=
      GluedMuRVObject.ofValid (fun p hp => step.result_valid (v p hp).1)
    obtain ⟨n, hn⟩ := ih Q H rfl b (fun p hp => (v p hp).2)
    exact ⟨n + 1, _, step.glued_ordinary_step I G Q inj (fun p hp => (v p hp).1) sat, hn⟩

theorem source_valid {W : TCsort → Type} {U V : RelativeMuRVObjectScheme S W} {k : ℕ}
    (F : RelativeMuRVPathScheme k U V) {annular : Bool} {p : SortedAssignment Z W}
    (v : F.valid annular p) : U.valid p := by
  cases F with
  | iso => exact v.1
  | cons => exact v.1.1.1

theorem target_valid {W : TCsort → Type} {U V : RelativeMuRVObjectScheme S W} {k : ℕ}
    (F : RelativeMuRVPathScheme k U V) {annular : Bool} {p : SortedAssignment Z W}
    (v : F.valid annular p) : V.valid p := by
  induction F with
  | iso => exact v.2.1
  | cons _ _ ih => exact ih v.2

theorem target_degree {W : TCsort → Type} {U V : RelativeMuRVObjectScheme S W} {k : ℕ}
    (F : RelativeMuRVPathScheme k U V) : V.labels.data.degree = k + 1 := by
  induction F with
  | iso f => exact f.right_degree
  | cons _ _ ih => exact ih

end RelativeMuRVPathScheme

namespace RelativeMuRVCommonPathScheme

theorem glued_isp {k : ℕ} (F : RelativeMuRVCommonPathScheme A B k) (I : RVAlgebraInputs S)
    (inj : Set.InjOn (fun t => t ∘ J.select) J.labels)
    (sat : ∀ p ∈ J.labels,
      RVCountableSaturation ((M₀).termGenerated (namedTuple S (rvTupleAssignment p))))
    (G : GluedMuRVObject J A) (H : GluedMuRVObject J B)
    (a : A.labels.data.degree = k + 1) (b : B.labels.data.degree = k + 1)
    (v : ∀ p ∈ J.labels, F.valid false (rvTupleAssignment p)) :
    Isp (G.regrade a) (H.regrade b) := by
  let Q : GluedMuRVObject J F.target :=
    GluedMuRVObject.ofValid (fun p hp => F.left.target_valid (v p hp).1)
  obtain ⟨m, hm⟩ := F.left.glued_ordinary_path I inj sat G Q a F.left.target_degree (fun p hp => (v p hp).1)
  obtain ⟨n, hn⟩ := F.right.glued_ordinary_path I inj sat H Q b F.left.target_degree (fun p hp => (v p hp).2)
  exact isp_of_glued_class_paths I ⟨_, m, n, hm, hn⟩

end RelativeMuRVCommonPathScheme

namespace RelativeRVIndex

@[expose] def restrict516 (J : MuRVIndex S h d) (D : Set (Fin h → RV))
    (hD : isRVSet M₀ S D) : MuRVIndex S h d where
  labels := J.labels ∩ D
  definable := isRVSet_inter J.definable hD
  select := J.select
  active := fun p hp => J.active p hp.1
  finite := fun p => (J.finite p).subset (fun _ hq => ⟨hq.1.1, hq.2⟩)

end RelativeRVIndex

namespace GluedMuRVObject

variable (G : GluedMuRVObject J A)

@[expose] def indexLocus (D : Set (Fin h → RV)) : Set (Fin G.obj.arity → RV) :=
  G.obj.carrier ∩ (fun x => x ∘ Fin.cast G.arity_eq.symm ∘ rvHead (b := A.labels.data.arity)) ⁻¹' D

theorem indexLocus_definable {D : Set (Fin h → RV)} (hD : isRVSet M₀ S D) :
    isRVSet M₀ S (G.indexLocus D) :=
  isRVSet_inter G.obj.definable (isRVSet_precomp (Fin.cast G.arity_eq.symm ∘ rvHead) hD)

@[expose] def restrictIndex {D : Set (Fin h → RV)} (hD : isRVSet M₀ S D) :
    GluedMuRVObject (RelativeRVIndex.restrict516 J D hD) A where
  obj := G.obj.restrict (G.indexLocus D) (G.indexLocus_definable hD) inter_subset_left
  arity_eq := G.arity_eq
  carrier_iff x := by
    have eq : (x ∘ Fin.cast G.arity_eq) ∘ Fin.cast G.arity_eq.symm = x :=
      funext fun i => congrArg x (Fin.ext rfl)
    change (x ∘ Fin.cast G.arity_eq ∈ G.obj.carrier ∧
      ((x ∘ Fin.cast G.arity_eq) ∘ Fin.cast G.arity_eq.symm) ∘ rvHead ∈ D) ↔
      x ∈ gluedRVTags (J.labels ∩ D) A.labels.data.tags
    rw [eq, G.carrier_iff]
    exact ⟨fun ⟨⟨hp, ha⟩, hD'⟩ => ⟨⟨hp, hD'⟩, ha⟩,
      fun ⟨⟨hp, hD'⟩, ha⟩ => ⟨⟨hp, ha⟩, hD'⟩⟩
  label_mem x := by
    let y : G.obj.carrier := ⟨x.val, x.property.1⟩
    exact ⟨⟨(G.label_mem y).1, x.property.2⟩, (G.label_mem y).2⟩
  form_mem x := G.form_mem ⟨x.val, x.property.1⟩

theorem indexLocus_partition {q : ℕ} (D : Fin q → Set (Fin h → RV))
    (disj : Pairwise fun i j => Disjoint (D i) (D j)) (cover : ⋃ i, D i = J.labels) :
    (Pairwise fun i j => Disjoint (G.indexLocus (D i)) (G.indexLocus (D j))) ∧
      (⋃ i, G.indexLocus (D i)) = G.obj.carrier := by
  refine ⟨fun i j hij => disjoint_left.mpr (fun x hx hy => disjoint_left.mp (disj hij) hx.2 hy.2), ?_⟩
  refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (cover.symm ▸ G.index_mem ⟨x, hx⟩)
  exact mem_iUnion.mpr ⟨i, hx, hi⟩

end GluedMuRVObject

/-- Finite selection of path schemes followed by gluing on each definable piece of a retained index. -/
theorem glued_isp_of_cover {k : ℕ} (I : RVAlgebraInputs S)
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (R h))
      (BaseAssignments S.carrier (R h)))
    (satFiber : ∀ p ∈ J.labels,
      RVCountableSaturation ((M₀).termGenerated (namedTuple S (rvTupleAssignment p))))
    (inj : Set.InjOn (fun t => t ∘ J.select) J.labels)
    (G : GluedMuRVObject J A) (H : GluedMuRVObject J B)
    (a : A.labels.data.degree = k + 1) (b : B.labels.data.degree = k + 1)
    (pathCover : ∀ p ∈ J.labels, ∃ F : RelativeMuRVCommonPathScheme A B k, F.valid false (rvTupleAssignment p)) :
    Isp (G.regrade a) (H.regrade b) := by
  let D := {p : SortedAssignment Z (R h) | p .rv ∈ J.labels}
  have defD : SortedDefinableOver M₀ S.carrier D := J.definable
  have η (p : SortedAssignment Z (R h)) : rvTupleAssignment (p .rv) = p := by
    funext s i
    cases s
    · exact i.elim
    · rfl
  have hcover : ∀ p ∈ D, ∃ F : RelativeMuRVCommonPathScheme A B k, F.valid false p :=
    fun p hp => η p ▸ pathCover (p .rv) hp
  obtain ⟨C, pieces, defPieces, valid, disj, union⟩ :=
    RelativeMuRVCommonPathScheme.uniform false I.interpret sat D defD hcover
  let e := Fintype.equivFin {F // F ∈ C}
  let Q (i : Fin (Fintype.card {F // F ∈ C})) := {p : Fin h → RV | rvTupleAssignment p ∈ pieces (e.symm i)}
  have defQ (i : Fin (Fintype.card {F // F ∈ C})) : isRVSet M₀ S (Q i) := by
    unfold isRVSet
    convert defPieces (e.symm i) using 1
    ext p
    change rvTupleAssignment (p .rv) ∈ pieces (e.symm i) ↔ _
    rw [η]
  have disjQ : Pairwise fun i j => Disjoint (Q i) (Q j) :=
    fun i j hij => disjoint_left.mpr fun _ hp hq => disjoint_left.mp
      (disj (fun he => hij (e.symm.injective he))) hp hq
  have unionQ : ⋃ i, Q i = J.labels := by
    ext p
    rw [mem_iUnion]
    change (∃ i, rvTupleAssignment p ∈ pieces (e.symm i)) ↔ rvTupleAssignment p ∈ D
    rw [← union, mem_iUnion]
    exact e.symm.exists_congr fun i => Iff.rfl
  obtain ⟨⟨⟨aDegree, aArity, aTags, haTags⟩, aGraph, haGraph, aBound⟩, aForm, haForm⟩ := A
  obtain ⟨⟨⟨bDegree, bArity, bTags, hbTags⟩, bGraph, hbGraph, bBound⟩, bForm, hbForm⟩ := B
  change aDegree = k + 1 at a
  change bDegree = k + 1 at b
  subst aDegree bDegree
  obtain ⟨disjG, unionG⟩ := G.indexLocus_partition Q disjQ unionQ
  obtain ⟨disjH, unionH⟩ := H.indexLocus_partition Q disjQ unionQ
  refine isp_of_partition I (G.indexLocus ∘ Q) (H.indexLocus ∘ Q)
    (fun i => G.indexLocus_definable (defQ i)) (fun i => H.indexLocus_definable (defQ i))
    disjG disjH unionG unionH fun i => ?_
  exact (e.symm i).val.glued_isp (J := RelativeRVIndex.restrict516 J (Q i) (defQ i)) I (fun _ hp _ hq => inj hp.1 hq.1)
    (fun p hp => satFiber p hp.1) (G.restrictIndex (defQ i)) (H.restrictIndex (defQ i)) rfl rfl
    (fun p hp => valid (e.symm i) (rvTupleAssignment p) hp.2)

/-- The retained labels may have finite fibers on the index. Separate the indices before gluing. -/
theorem glued_isp_of_finite_index_cover {k : ℕ} (I : RVAlgebraInputs S)
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (R h))
      (BaseAssignments S.carrier (R h)))
    (satFiber : ∀ p ∈ J.labels,
      RVCountableSaturation ((M₀).termGenerated (namedTuple S (rvTupleAssignment p))))
    (G : GluedMuRVObject J A) (H : GluedMuRVObject J B)
    (a : A.labels.data.degree = k + 1) (b : B.labels.data.degree = k + 1)
    (pathCover : ∀ p ∈ J.labels, ∃ F : RelativeMuRVCommonPathScheme A B k, F.valid false (rvTupleAssignment p)) :
    Isp (G.regrade a) (H.regrade b) := by
  obtain ⟨q, Q, defQ, disjQ, unionQ, inj⟩ := relativeRVIndex_exists_injective_partition I.toRVRegularityInputs J
  obtain ⟨⟨⟨aDegree, aArity, aTags, haTags⟩, aGraph, haGraph, aBound⟩, aForm, haForm⟩ := A
  obtain ⟨⟨⟨bDegree, bArity, bTags, hbTags⟩, bGraph, hbGraph, bBound⟩, bForm, hbForm⟩ := B
  change aDegree = k + 1 at a
  change bDegree = k + 1 at b
  subst aDegree bDegree
  obtain ⟨disjG, unionG⟩ := G.indexLocus_partition Q disjQ unionQ
  obtain ⟨disjH, unionH⟩ := H.indexLocus_partition Q disjQ unionQ
  refine isp_of_partition I (G.indexLocus ∘ Q) (H.indexLocus ∘ Q)
    (fun i => G.indexLocus_definable (defQ i)) (fun i => H.indexLocus_definable (defQ i))
    disjG disjH unionG unionH fun i => ?_
  exact glued_isp_of_cover (J := RelativeRVIndex.restrict516 J (Q i) (defQ i)) I sat
    (fun p hp => satFiber p hp.1) (fun _ hp _ hq => inj i hp.2 hq.2)
    (G.restrictIndex (defQ i)) (H.restrictIndex (defQ i)) rfl rfl (fun p hp => pathCover p hp.1)

end

/-! ### Valuation bounds for annular blowups over retained indices -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set
open scoped IntegrationTCVF.Section3

private theorem doublyBounded_range_of_label_bound {k : ℕ} (U : MuRVObject M₀ S k)
    {δ : O.ValueGroup} (hδ : δ ≠ 0)
    (h : ∀ x : U.carrier, ∀ j, δ ≤ unsignedValue O (U.label x j) ∧
      unsignedValue O (U.label x j) ≤ δ⁻¹) : U.IsDoublyBounded := by
  let b := Units.mk0 δ hδ
  refine ⟨Additive.ofMul b⁻¹, fun x j => abs_le.mpr ?_⟩
  constructor
  · rw [← ofMul_inv, inv_inv, Additive.ofMul_le]
    exact Units.val_le_val.mp (by
      simpa only [b, signedLabel_snd (U.nonzero x j), Units.val_mk0] using (h x j).1)
  · rw [Additive.ofMul_le]
    exact Units.val_le_val.mp (by
      simpa only [b, signedLabel_snd (U.nonzero x j), Units.val_inv_eq_inv_val, Units.val_mk0] using (h x j).2)

private theorem label_range_doublyBounded {k : ℕ} {U : MuRVObject M₀ S k}
    (h : U.IsDoublyBounded) : IsDoublyBoundedRV O (range U.label) := by
  obtain ⟨γ, h⟩ := h
  let g : O.ValueGroupˣ := Additive.toMul γ
  refine (isDoublyBoundedRV_iff _).mpr ⟨g⁻¹, inv_ne_zero (Units.ne_zero g), ?_⟩
  rintro u ⟨x, rfl⟩ j
  have h₁ : g⁻¹ ≤ (signedLabel O hO.out (U.label x j)).2 := (abs_le.mp (h x j)).1
  have h₂ : (signedLabel O hO.out (U.label x j)).2 ≤ g := (abs_le.mp (h x j)).2
  rw [← Units.val_le_val, signedLabel_snd (U.nonzero x j)] at h₁ h₂
  exact ⟨by simpa only [Units.val_inv_eq_inv_val] using h₁,
    by simpa only [Units.val_inv_eq_inv_val, inv_inv] using h₂⟩

/-- A nonzero RV-valued function has bounded values on a doubly bounded measured RV object.
The finite fibers of its label map give a finite definable partition on which labels are injective. -/
private theorem values_doublyBounded_of_graph (I : ContractionComparisonInputs S)
    {k : ℕ} {U : MuRVObject M₀ S k} (hU : U.IsDoublyBounded)
    (f : U.carrier → RV) (hf : ∀ x, f x ≠ 0)
    (defF : SortedDefinableOver M₀ S.carrier (rvGraph (X := Z) (fun x (_ : Fin 1) => f x))) :
    IsDoublyValueBounded (range fun x : U.carrier => fun _ : Unit => unsignedValue O (f x)) := by
  classical
  let _ := rvLinearOrder O hO.out
  let lt (x y : Fin U.arity → RV) := toLex x < toLex y
  have hlt := canonical_lex_definable (J := L) O hO.out P S (n := U.arity)
  let A := U.toRVObject
  obtain ⟨N, _, cover⟩ := A.tag_partition lt (fun D hD hanti hne => I.algebra.sat D hD hanti hne)
  let Q (i : Fin N) := A.tagPiece lt i.val
  have hQ (i : Fin N) : isRVSet M₀ S (Q i) := A.tagPiece_definable lt hlt i.val
  let X (i : Fin N) := U.restrict (Q i) (hQ i) (fun _ hx => hx.1)
  let val (i : Fin N) (x : (X i).carrier) := f ⟨x.val, x.property.1⟩
  let V (i : Fin N) := range (X i).label
  let Y (i : Fin N) := range fun x : (X i).carrier => fun _ : Unit => unsignedValue O (val i x)
  have bounds (i : Fin N) : IsDoublyValueBounded (Y i) := by
    have inj : Function.Injective (X i).label := by
      intro a b he
      have e := A.tagPiece_injective lt (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
        (fun a b hne => lt_or_gt_of_ne (fun h => hne (toLex.injective h))) i.val
        (a₁ := a) (a₂ := b) he
      exact e
    let e : (X i).carrier ≃ V i := Equiv.ofInjective _ inj
    let g (t : Fin k → RV) := if ht : t ∈ V i then unsignedValue O (val i (e.symm ⟨t, ht⟩)) else 1
    have gr (x : (X i).carrier) : g ((X i).label x) = unsignedValue O (val i x) := by
      have h : (X i).label x ∈ V i := mem_range_self x
      rw [show g ((X i).label x) = unsignedValue O (val i (e.symm (e x))) from dite_eq_left h]
      rw [e.symm_apply_apply]
    have defVal : SortedDefinableOver M₀ S.carrier
        (rvGraph (X := Z) (fun x : (X i).carrier => fun _ : Fin 1 => val i x)) :=
      rvGraph_restrict (fun _ hx => hx.1) _ defF (hQ i)
    have hLabel : IsDoublyBoundedRV O (V i) := isDoublyBoundedRV_mono (label_range_doublyBounded hU)
      (by rintro _ ⟨x, rfl⟩; exact mem_range_self (⟨x.val, x.property.1⟩ : U.carrier))
    let p : Fin U.arity ⊕ Fin k → Fin (k + 1) ⊕ Fin U.arity :=
      Sum.elim Sum.inr (Sum.inl ∘ Fin.castSucc)
    let q : Fin U.arity ⊕ Fin 1 → (Fin (k + 1) ⊕ Fin U.arity) ⊕ Fin 1 :=
      Sum.map Sum.inr id
    have hG : ValueGraphDefinable (L := L) O P (V i) g := by
      have hp' : isRVSet M₀ S {s : Fin U.arity ⊕ Fin k → RV |
          ∃ x : (X i).carrier, x.val = s ∘ Sum.inl ∧ (X i).label x = s ∘ Sum.inr} := (X i).graph
      have hq' : isRVSet M₀ S {s : Fin U.arity ⊕ Fin 1 → RV |
          ∃ x : (X i).carrier, x.val = s ∘ Sum.inl ∧ (fun _ : Fin 1 => val i x) = s ∘ Sum.inr} := defVal
      have hp := isRVSet_precomp p hp'
      have hq := isRVSet_precomp q hq'
      have hv := isRVSet_unsignedValue_eq (S := S) (.inr 0 : (Fin (k + 1) ⊕ Fin U.arity) ⊕ Fin 1)
        (.inl (.inl (Fin.last k)))
      have hd := isRVSet_project (isRVSet_inter hp (isRVSet_project (isRVSet_inter hq hv)))
      unfold ValueGraphDefinable
      convert (SortedDefinableOver.mono hd fun _ => subset_univ _) using 1
      ext z
      symm
      let a := z .rv
      change (∃ t : Fin U.arity → RV,
        (∃ x : (X i).carrier, x.val = t ∧ (X i).label x = Fin.init a) ∧
        ∃ v : Fin 1 → RV, (∃ x : (X i).carrier, x.val = t ∧ (fun _ : Fin 1 => val i x) = v) ∧
          unsignedValue O (v 0) = unsignedValue O (a (Fin.last k))) ↔
        Fin.init a ∈ V i ∧ unsignedValue O (a (Fin.last k)) = g (Fin.init a)
      constructor
      · rintro ⟨t, ⟨x, hx, hl⟩, v, ⟨y, hy, hv'⟩, he⟩
        have hxy : y = x := Subtype.ext (hy.trans hx.symm)
        subst y
        refine ⟨⟨x, hl⟩, ?_⟩
        exact he.symm.trans ((congrArg (unsignedValue O) (congrFun hv' 0).symm).trans ((gr x).symm.trans (congrArg g hl)))
      · rintro ⟨⟨x, hx⟩, he⟩
        exact ⟨x.val, ⟨x, rfl, hx⟩, (fun _ => val i x), ⟨x, rfl, rfl⟩, (he.trans ((congrArg g hx).symm.trans (gr x))).symm⟩
    have hn (t : Fin k → RV) (ht : t ∈ V i) : g t ≠ 0 := by
      obtain ⟨x, rfl⟩ := ht
      rw [gr]
      exact unsignedValue_ne_zero O (hf _)
    have := I.covariance.value_bound (V i) g hLabel hn hG
    apply this.subset
    rintro _ ⟨x, rfl⟩
    exact ⟨(X i).label x, mem_range_self x, funext fun _ => gr x⟩
  apply (isDoublyValueBounded_iUnion bounds).subset
  rintro _ ⟨x, rfl⟩
  have hx : x.val ∈ ⋃ i : Fin N, Q i := cover.symm ▸ x.property
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i, ⟨⟨x.val, hi⟩, rfl⟩⟩

/-- A measured RV isomorphism carries double boundedness to its target. -/
theorem MuRVObject.isDoublyBounded_of_iso516 (I : ContractionComparisonInputs S)
    {k : ℕ} {U V : MuRVObject M₀ S k} (hU : U.IsDoublyBounded) (iso : U.Isomorphic V) :
    V.IsDoublyBounded := by
  obtain ⟨F⟩ := iso
  let Y (j : Fin k) := range fun x : U.carrier => fun _ : Unit => unsignedValue O (V.label (F.toEquiv x) j)
  have hY (j : Fin k) : IsDoublyValueBounded (Y j) := by
    let f (y : V.carrier) : (univ : Set (Fin 1 → RV)) := ⟨fun _ => V.label y j, mem_univ _⟩
    have hF := definable_rvGraph_comp F.toEquiv f F.definable
      (rvGraph_comp_coords V.label V.graph (fun _ : Fin 1 => j))
    exact values_doublyBounded_of_graph I hU _ (fun x => V.nonzero (F.toEquiv x) j) hF
  obtain ⟨δ, hδ, hb⟩ := isDoublyValueBounded_iUnion hY
  exact doublyBounded_range_of_label_bound V hδ fun x j =>
    hb _ (mem_iUnion.mpr ⟨j, ⟨F.toEquiv.symm x, funext fun _ => congrArg (fun y => unsignedValue O (V.label y j)) (F.toEquiv.apply_symm_apply x)⟩⟩) ()

/-- An annular aperture has a positive uniform lower value bound on a doubly bounded object. -/
theorem Aperture.annular_lower_bound516 (I : ContractionComparisonInputs S)
    {k : ℕ} {U : MuRVObject M₀ S k} (hU : U.IsDoublyBounded) (t : Aperture U) (ht : t.IsAnnular) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ x, γ ≤ unsignedValue O (t.point x) := by
  obtain ⟨γ, hγ, hb⟩ := values_doublyBounded_of_graph I hU t.point ht t.graph
  exact ⟨γ, hγ, fun x => (hb _ (mem_range_self x) ()).1⟩

end

/-! ### Gluing annular measured blowup paths over a retained RV index -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set
open scoped IntegrationTCVF.Section3

local notation "R" n => RVVariables (Fin n)

variable {h d : ℕ} {J : MuRVIndex S h d} {A B : RelativeMuRVObjectScheme S (R h)}

namespace GluedMuRVObject

private theorem restriction_partition_db {k : ℕ} (I : RVAlgebraInputs S) (G : GluedMuRVObject J A)
    (e : A.labels.data.degree = k) {n : ℕ}
    (cuts : Fin n → Set (SortedAssignment Z (SumVariables (R h) (R A.labels.data.arity))))
    (defCuts : ∀ i, SortedDefinableOver M₀ S.carrier (cuts i))
    (db : (G.regrade e).IsDoublyBounded)
    (dbPieces : ∀ i, ((G.restrict (defCuts i)).regrade e).IsDoublyBounded)
    (partition : ∀ p ∈ J.labels, FiberPartitionScheme A.labels.data.tags cuts (rvTupleAssignment p)) :
    (muRVdb M₀ S).lpcls ⟨G.regrade e, db⟩ =
      ∑ i, (muRVdb M₀ S).lpcls ⟨(G.restrict (defCuts i)).regrade e, dbPieces i⟩ := by
  obtain ⟨⟨⟨aDegree, aArity, tags, htags⟩, graph, defGraph, bound⟩, form, defForm⟩ := A
  dsimp only at e
  subst aDegree
  have hd : Pairwise (fun i j => Disjoint (G.locus (cuts i)) (G.locus (cuts j))) := by
    intro i j hij
    refine disjoint_left.mpr fun x hx hy => ?_
    let y : G.obj.carrier := ⟨x, hx.1⟩
    exact (partition (G.index y) (G.index_mem y)).2 i j hij
      (rvTupleAssignment (G.tail y)) ⟨hx.2.2, hy.2.2⟩
  have hu : (⋃ i, G.locus (cuts i)) = G.obj.carrier := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro x hx
    let y : G.obj.carrier := ⟨x, hx⟩
    obtain ⟨i, hi⟩ := ((partition (G.index y) (G.index_mem y)).1
      (rvTupleAssignment (G.tail y))).mp (G.tail_mem y)
    exact mem_iUnion.mpr ⟨i, hx, G.index_mem y, hi⟩
  exact lpcls_rvdb_partition I ⟨G.obj, db⟩ (G.locus ∘ cuts)
    (fun i => G.locus_definable (defCuts i)) hd hu

end GluedMuRVObject

namespace RelativeMuRVPathStepScheme

variable {k : ℕ} (F : RelativeMuRVPathStepScheme A k)

theorem glued_annular_step (I : ContractionComparisonInputs S) (G : GluedMuRVObject J A)
    (H : GluedMuRVObject J F.result) (inj : Set.InjOn (fun t => t ∘ J.select) J.labels)
    (v : ∀ p ∈ J.labels, F.valid true (rvTupleAssignment p))
    (sat : ∀ p ∈ J.labels,
      RVCountableSaturation ((M₀).termGenerated (namedTuple S (rvTupleAssignment p))))
    (db : (G.regrade F.data.degree).IsDoublyBounded) :
    ∃ dbH : (H.regrade (k := k + 1) rfl).IsDoublyBounded,
      MuRVDbClassStep (d + (k + 1))
        ((muRVdb M₀ S).lpcls ⟨G.regrade F.data.degree, db⟩)
        ((muRVdb M₀ S).lpcls ⟨H.regrade (k := k + 1) rfl, dbH⟩) := by
  let gA (i : Fin (F.data.count + 1)) := G.restrict (F.data.cuts_definable i)
  let gC (i : Fin F.data.count) : GluedMuRVObject J (F.data.center i).center :=
    GluedMuRVObject.ofValid (fun p hp => ((v p hp).1.2.2 i).2.1)
  let gO (i : Fin F.data.count) : GluedMuRVObject J ((F.data.center i).output (F.outputBound i)) :=
    GluedMuRVObject.ofValid (fun p hp => (v p hp).2 i)
  let gF (i : Fin (F.data.count + 1)) : GluedMuRVObject J (F.summand i) :=
    Fin.cases (motive := fun i => GluedMuRVObject J (F.summand i)) (gA 0) gO i
  have dbPieces (i : Fin (F.data.count + 1)) : ((gA i).regrade F.data.degree).IsDoublyBounded := by
    obtain ⟨_, e⟩ := G.regrade_restrict F.data.degree (F.data.cuts_definable i)
    rw [show (gA i).regrade F.data.degree = _ from e]
    exact MuRVObject.restrict_isDoublyBounded db _ _ _
  let rest : (muRVdb M₀ S).Obj (d + (k + 1)) := ⟨(gA 0).regrade F.data.degree, dbPieces 0⟩
  let U (i : Fin F.data.count) := (gC i).regrade (F.data.center i).hom.left_degree
  let V (i : Fin F.data.count) := (gO i).regrade (F.data.center i).hom.left_degree
  have centers (i : Fin F.data.count) : ((gA i.succ).regrade F.data.degree).Isomorphic (U i) :=
    MuRVObject.isomorphic_symm' I.algebra <|
      (F.data.center i).hom.glued_isomorphic_of_sat I.algebra (gC i) (gA i.succ) inj
        (fun p hp => ((v p hp).1.2.2 i).2.2.1)
        (fun p hp => ((v p hp).1.2.2 i).2.1) (fun p hp => ((v p hp).1.2.2 i).1) sat
  let UC (i : Fin F.data.count) : (muRVdb M₀ S).Obj (d + (k + 1)) :=
    ⟨U i, MuRVObject.isDoublyBounded_of_iso516 I (dbPieces i.succ) (centers i)⟩
  have hv (i : Fin (F.data.count + 1)) (p : Fin h → RV) (hp : p ∈ J.labels) :
      (F.summand i).valid (rvTupleAssignment p) :=
    Fin.cases (A.restrict_valid (F.data.cuts_definable 0) (v p hp).1.1) (fun i => (v p hp).2 i) i
  have hsource : (muRVdb M₀ S).lpcls ⟨G.regrade F.data.degree, db⟩ =
      (muRVdb M₀ S).lpcls rest + ∑ i, (muRVdb M₀ S).lpcls (UC i) := by
    rw [G.restriction_partition_db I.algebra F.data.degree F.data.cuts F.data.cuts_definable db dbPieces
      (fun p hp => (v p hp).1.2.1), Fin.sum_univ_succ]
    congr 1
    exact Finset.sum_congr rfl fun i _ => GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ S) (centers i)
  have output (i : Fin F.data.count) := (F.data.center i).glued_output (F.outputBound i)
    I.algebra (gC i) (gO i) true (fun p hp => (v p hp).1.2.2 i) (fun p hp => (v p hp).2 i)
  choose t ht hj hiso using output
  have annular (i : Fin F.data.count) : (t i).IsAnnular := fun x => (ht i x).1
  let slot (i : Fin F.data.count) := Fin.natAdd d (F.data.center i).slot
  let E (i : Fin F.data.count) := elementaryBlowup (U i) (slot i) (hj i) (t i)
  have dbE (i : Fin F.data.count) : (E i).IsDoublyBounded :=
    elementaryBlowup_isDoublyBounded (UC i).2 (slot i) (hj i) (t i) (annular i)
      ((t i).annular_lower_bound516 I (UC i).2 (annular i))
  have dbV (i : Fin F.data.count) : (V i).IsDoublyBounded :=
    MuRVObject.isDoublyBounded_of_iso516 I (dbE i) (hiso i)
  let VC (i : Fin F.data.count) : (muRVdb M₀ S).Obj (d + (k + 1)) := ⟨V i, dbV i⟩
  let Q (i : Fin (F.data.count + 1)) := (gF i).regrade (F.summand_degree i)
  have isoH : (H.regrade (k := k + 1) rfl).Isomorphic (tagSum Q) :=
    RelativeMuRVTagSum.glued_isomorphic_tagSum F.summand F.summand_degree I.algebra H gF hv
  let Qdb : Fin (F.data.count + 1) → (muRVdb M₀ S).Obj (d + (k + 1)) := Fin.cons rest VC
  have hQ (i : Fin (F.data.count + 1)) : (Qdb i).1 = Q i :=
    Fin.cases rfl (fun _ => rfl) i
  have bq (i : Fin (F.data.count + 1)) : (Q i).IsDoublyBounded := hQ i ▸ (Qdb i).2
  have isoH' : (tagSum Q).Isomorphic (H.regrade (k := k + 1) rfl) :=
    MuRVObject.isomorphic_symm' I.algebra isoH
  have hbH := MuRVObject.isDoublyBounded_of_iso516 I (tagSum_isDoublyBounded bq) isoH'
  refine ⟨hbH, ?_⟩
  have htarget : (muRVdb M₀ S).lpcls ⟨H.regrade (k := k + 1) rfl, hbH⟩ =
      (muRVdb M₀ S).lpcls rest + ∑ i, (muRVdb M₀ S).lpcls (VC i) := by
    have hQ' : (fun i => (Qdb i).1) = Q := funext hQ
    have iso : (muRVdb M₀ S).Iso ⟨H.regrade (k := k + 1) rfl, hbH⟩
        ⟨tagSum (fun i => (Qdb i).1), tagSum_isDoublyBounded (fun i => (Qdb i).2)⟩ := by
      change (H.regrade (k := k + 1) rfl).Isomorphic (tagSum (fun i => (Qdb i).1))
      rw [hQ']
      exact isoH
    refine (GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ S) iso).trans ?_
    rw [lpcls_tagSum_db I.algebra Qdb, Fin.sum_univ_succ]
    rfl
  rw [hsource, htarget, show (∑ i, (muRVdb M₀ S).lpcls (VC i)) =
    ∑ i, (muRVdb M₀ S).lpcls ⟨E i, dbE i⟩ from Finset.sum_congr rfl fun i _ => by
      have hh : (muRVdb M₀ S).Iso ⟨E i, dbE i⟩ (VC i) := hiso i
      exact (GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ S) hh).symm]
  exact glued_blowupDbClassStep I.algebra rest UC slot hj t annular dbE

end RelativeMuRVPathStepScheme

namespace RelativeMuRVPathScheme

theorem glued_annular_path {k : ℕ} (F : RelativeMuRVPathScheme k A B)
    (I : ContractionComparisonInputs S) (inj : Set.InjOn (fun t => t ∘ J.select) J.labels)
    (sat : ∀ p ∈ J.labels,
      RVCountableSaturation ((M₀).termGenerated (namedTuple S (rvTupleAssignment p))))
    (G : GluedMuRVObject J A) (H : GluedMuRVObject J B)
    (a : A.labels.data.degree = k + 1) (b : B.labels.data.degree = k + 1)
    (db : (G.regrade a).IsDoublyBounded)
    (v : ∀ p ∈ J.labels, F.valid true (rvTupleAssignment p)) :
    ∃ hb : (H.regrade b).IsDoublyBounded, ∃ n, BlowupSteps (MuRVDbClassStep (d + (k + 1))) n
      ((muRVdb M₀ S).lpcls ⟨G.regrade a, db⟩) ((muRVdb M₀ S).lpcls ⟨H.regrade b, hb⟩) := by
  induction F with
  | iso f =>
    have h := f.glued_isomorphic_of_sat I.algebra G H inj (fun p hp => (v p hp).2.2)
        (fun p hp => (v p hp).1) (fun p hp => (v p hp).2.1) sat
    exact ⟨MuRVObject.isDoublyBounded_of_iso516 I db h, 0,
      GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ S) h⟩
  | cons step tail ih =>
    let Q : GluedMuRVObject J step.result :=
      GluedMuRVObject.ofValid (fun p hp => step.result_valid (v p hp).1)
    obtain ⟨dbQ, hstep⟩ := step.glued_annular_step I G Q inj (fun p hp => (v p hp).1) sat db
    obtain ⟨hb, n, hn⟩ := ih Q H rfl b dbQ (fun p hp => (v p hp).2)
    exact ⟨hb, n + 1, _, hstep, hn⟩

end RelativeMuRVPathScheme

namespace RelativeMuRVCommonPathScheme

theorem glued_ispDb {k : ℕ} (F : RelativeMuRVCommonPathScheme A B k) (I : ContractionComparisonInputs S)
    (inj : Set.InjOn (fun t => t ∘ J.select) J.labels)
    (sat : ∀ p ∈ J.labels,
      RVCountableSaturation ((M₀).termGenerated (namedTuple S (rvTupleAssignment p))))
    (G : GluedMuRVObject J A) (H : GluedMuRVObject J B)
    (a : A.labels.data.degree = k + 1) (b : B.labels.data.degree = k + 1)
    (dbG : (G.regrade a).IsDoublyBounded) (dbH : (H.regrade b).IsDoublyBounded)
    (v : ∀ p ∈ J.labels, F.valid true (rvTupleAssignment p)) :
    IspDb ⟨G.regrade a, dbG⟩ ⟨H.regrade b, dbH⟩ := by
  let Q : GluedMuRVObject J F.target :=
    GluedMuRVObject.ofValid (fun p hp => F.left.target_valid (v p hp).1)
  obtain ⟨dbQ, m, hm⟩ := F.left.glued_annular_path I inj sat G Q a F.left.target_degree dbG
    (fun p hp => (v p hp).1)
  obtain ⟨_, n, hn⟩ := F.right.glued_annular_path I inj sat H Q b F.left.target_degree dbH
    (fun p hp => (v p hp).2)
  exact ispDb_of_glued_class_paths I.algebra
    ⟨(muRVdb M₀ S).lpcls ⟨Q.regrade F.left.target_degree, dbQ⟩, m, n, hm, hn⟩

end RelativeMuRVCommonPathScheme

/-- Finite selection and gluing of annular path schemes over a retained index. -/
theorem glued_ispDb_of_cover {k : ℕ} (I : ContractionComparisonInputs S)
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (R h))
      (BaseAssignments S.carrier (R h)))
    (satFiber : ∀ p ∈ J.labels,
      RVCountableSaturation ((M₀).termGenerated (namedTuple S (rvTupleAssignment p))))
    (inj : Set.InjOn (fun t => t ∘ J.select) J.labels)
    (G : GluedMuRVObject J A) (H : GluedMuRVObject J B)
    (a : A.labels.data.degree = k + 1) (b : B.labels.data.degree = k + 1)
    (dbG : (G.regrade a).IsDoublyBounded) (dbH : (H.regrade b).IsDoublyBounded)
    (pathCover : ∀ p ∈ J.labels, ∃ F : RelativeMuRVCommonPathScheme A B k, F.valid true (rvTupleAssignment p)) :
    IspDb ⟨G.regrade a, dbG⟩ ⟨H.regrade b, dbH⟩ := by
  let D := {p : SortedAssignment Z (R h) | p .rv ∈ J.labels}
  have defD : SortedDefinableOver M₀ S.carrier D := J.definable
  have η (p : SortedAssignment Z (R h)) : rvTupleAssignment (p .rv) = p := by
    funext s i
    cases s
    · exact i.elim
    · rfl
  have hcover : ∀ p ∈ D, ∃ F : RelativeMuRVCommonPathScheme A B k, F.valid true p :=
    fun p hp => η p ▸ pathCover (p .rv) hp
  obtain ⟨C, pieces, defPieces, valid, disj, union⟩ :=
    RelativeMuRVCommonPathScheme.uniform true I.algebra.interpret sat D defD hcover
  let e := Fintype.equivFin {F // F ∈ C}
  let Q (i : Fin (Fintype.card {F // F ∈ C})) := {p : Fin h → RV | rvTupleAssignment p ∈ pieces (e.symm i)}
  have defQ (i : Fin (Fintype.card {F // F ∈ C})) : isRVSet M₀ S (Q i) := by
    unfold isRVSet
    convert defPieces (e.symm i) using 1
    ext p
    change rvTupleAssignment (p .rv) ∈ pieces (e.symm i) ↔ _
    rw [η]
  have disjQ : Pairwise fun i j => Disjoint (Q i) (Q j) :=
    fun i j hij => disjoint_left.mpr fun _ hp hq => disjoint_left.mp
      (disj (fun he => hij (e.symm.injective he))) hp hq
  have unionQ : ⋃ i, Q i = J.labels := by
    ext p
    rw [mem_iUnion]
    change (∃ i, rvTupleAssignment p ∈ pieces (e.symm i)) ↔ rvTupleAssignment p ∈ D
    rw [← union, mem_iUnion]
    exact e.symm.exists_congr fun i => Iff.rfl
  obtain ⟨⟨⟨aDegree, aArity, aTags, haTags⟩, aGraph, haGraph, aBound⟩, aForm, haForm⟩ := A
  obtain ⟨⟨⟨bDegree, bArity, bTags, hbTags⟩, bGraph, hbGraph, bBound⟩, bForm, hbForm⟩ := B
  change aDegree = k + 1 at a
  change bDegree = k + 1 at b
  subst aDegree bDegree
  obtain ⟨disjG, unionG⟩ := G.indexLocus_partition Q disjQ unionQ
  obtain ⟨disjH, unionH⟩ := H.indexLocus_partition Q disjQ unionQ
  refine ispDb_of_partition I.algebra (G.indexLocus ∘ Q) (H.indexLocus ∘ Q)
    (fun i => G.indexLocus_definable (defQ i)) (fun i => H.indexLocus_definable (defQ i))
    disjG disjH unionG unionH fun i => ?_
  exact (e.symm i).val.glued_ispDb (J := RelativeRVIndex.restrict516 J (Q i) (defQ i)) I (fun _ hp _ hq => inj hp.1 hq.1)
    (fun p hp => satFiber p hp.1) (G.restrictIndex (defQ i)) (H.restrictIndex (defQ i)) rfl rfl
    (MuRVObject.restrict_isDoublyBounded dbG _ _ _)
    (MuRVObject.restrict_isDoublyBounded dbH _ _ _)
    (fun p hp => valid (e.symm i) (rvTupleAssignment p) hp.2)

/-- The retained labels may have finite fibers on the index in the annular category as well. -/
theorem glued_ispDb_of_finite_index_cover {k : ℕ} (I : ContractionComparisonInputs S)
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (R h))
      (BaseAssignments S.carrier (R h)))
    (satFiber : ∀ p ∈ J.labels,
      RVCountableSaturation ((M₀).termGenerated (namedTuple S (rvTupleAssignment p))))
    (G : GluedMuRVObject J A) (H : GluedMuRVObject J B)
    (a : A.labels.data.degree = k + 1) (b : B.labels.data.degree = k + 1)
    (dbG : (G.regrade a).IsDoublyBounded) (dbH : (H.regrade b).IsDoublyBounded)
    (pathCover : ∀ p ∈ J.labels, ∃ F : RelativeMuRVCommonPathScheme A B k, F.valid true (rvTupleAssignment p)) :
    IspDb ⟨G.regrade a, dbG⟩ ⟨H.regrade b, dbH⟩ := by
  obtain ⟨q, Q, defQ, disjQ, unionQ, inj⟩ :=
    relativeRVIndex_exists_injective_partition I.algebra.toRVRegularityInputs J
  obtain ⟨⟨⟨aDegree, aArity, aTags, haTags⟩, aGraph, haGraph, aBound⟩, aForm, haForm⟩ := A
  obtain ⟨⟨⟨bDegree, bArity, bTags, hbTags⟩, bGraph, hbGraph, bBound⟩, bForm, hbForm⟩ := B
  change aDegree = k + 1 at a
  change bDegree = k + 1 at b
  subst aDegree bDegree
  obtain ⟨disjG, unionG⟩ := G.indexLocus_partition Q disjQ unionQ
  obtain ⟨disjH, unionH⟩ := H.indexLocus_partition Q disjQ unionQ
  refine ispDb_of_partition I.algebra (G.indexLocus ∘ Q) (H.indexLocus ∘ Q)
    (fun i => G.indexLocus_definable (defQ i)) (fun i => H.indexLocus_definable (defQ i))
    disjG disjH unionG unionH fun i => ?_
  exact glued_ispDb_of_cover (J := RelativeRVIndex.restrict516 J (Q i) (defQ i)) I sat
    (fun p hp => satFiber p hp.1) (fun _ hp _ hq => inj i hp.2 hq.2)
    (G.restrictIndex (defQ i)) (H.restrictIndex (defQ i)) rfl rfl
    (MuRVObject.restrict_isDoublyBounded dbG _ _ _) (MuRVObject.restrict_isDoublyBounded dbH _ _ _)
    (fun p hp => pathCover p hp.1)

end

/-! ### Annular fiberwise comparison over the names of common unary histories -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

local notation "W" => MixedVariables 1 Empty
local notation "RVV" n => RVVariables (Fin n)
local notation "FAM" => RetainedFieldFamily M₀ S
local notation "T(" q ")" => SortedStructure.termGenerated M₀ (namedTuple S (rvTupleAssignment (X := Z) q))

variable {k r s h : ℕ}

/-- For one history the descended rows inherit the pointwise common-blowup comparison. -/
theorem ispDb_descended_measuredFieldRow
    (Ia : ∀ a : Fin 1 → K, ContractionComparisonInputs (baseAt S a))
    (A B : FAM 1 k) (eA : Fin r ≃ A.tags) (eB : Fin s ≃ B.tags)
    (jA : A.tags) (jB : B.tags) (nzA : ∀ p ∈ A.carrier, p.2 jA ≠ 0)
    (nzB : ∀ p ∈ B.carrier, p.2 jB ≠ 0)
    (cmpField : retainedFieldwiseComparison .proper A B jA jB nzA nzB)
    (boundA boundB : ℕ)
    {R : SortedAssignment Z W → SortedAssignment Z (RVVariables (Fin h)) → Prop}
    (dR : DefinableRelation M₀ S.carrier R) {q : Fin h → RV0 O}
    {a : Fin 1 → K} (ha : R (fieldTupleAssignment a) (rvTupleAssignment q))
    (inc : ∀ t, (T(q)).carrier t ⊆ (baseAt S a).carrier t)
    (down : RVDefinitionsDescend (T(q)) (baseAt S a))
    (agreeA : ∀ p', R p' (rvTupleAssignment q) → RelativeRVTest.Agree
      (RetainedFieldFamily.measuredFieldRow A eA jA boundA).tests (fieldTupleAssignment a) p')
    (agreeB : ∀ p', R p' (rvTupleAssignment q) → RelativeRVTest.Agree
      (RetainedFieldFamily.measuredFieldRow B eB jB boundB).tests (fieldTupleAssignment a) p')
    (vA : (RetainedFieldFamily.measuredFieldRow A eA jA boundA).valid (fieldTupleAssignment a))
    (vB : (RetainedFieldFamily.measuredFieldRow B eB jB boundB).valid (fieldTupleAssignment a))
    (wA : ((RetainedFieldFamily.measuredFieldRow A eA jA boundA).descend dR).valid (rvTupleAssignment q))
    (wB : ((RetainedFieldFamily.measuredFieldRow B eB jB boundB).descend dR).valid (rvTupleAssignment q)) :
    retainedRVComparison .proper (((RetainedFieldFamily.measuredFieldRow A eA jA boundA).descend dR).realize (rvTupleAssignment q) wA)
      (((RetainedFieldFamily.measuredFieldRow B eB jB boundB).descend dR).realize (rvTupleAssignment q) wB) := by
  let Iₐ := (Ia a).algebra
  let FA := RetainedFieldFamily.measuredFieldRow A eA jA boundA
  let FB := RetainedFieldFamily.measuredFieldRow B eB jB boundB
  let UA := baseChangeObj inc ((FA.descend dR).realize (rvTupleAssignment q) wA)
  let UB := baseChangeObj inc ((FB.descend dR).realize (rvTupleAssignment q) wB)
  have base_id {d : ℕ} {X : MuRVObject M₀ (baseAt S a) d} :
      baseChangeObj (fun _ => Subset.rfl) X = X := by cases X; rfl
  have isoA : UA.Isomorphic (FA.realize (fieldTupleAssignment a) vA) := by
    have hh := measuredFieldRow_descend_isomorphic A eA jA boundA dR ha agreeA
      vA wA Iₐ (fun _ => Subset.rfl) inc
    exact (base_id (X := FA.realize (fieldTupleAssignment a) vA)) ▸ hh
  have isoB : UB.Isomorphic (FB.realize (fieldTupleAssignment a) vB) := by
    have hh := measuredFieldRow_descend_isomorphic B eB jB boundB dR ha agreeB
      vB wB Iₐ (fun _ => Subset.rfl) inc
    exact (base_id (X := FB.realize (fieldTupleAssignment a) vB)) ▸ hh
  have e₁ := RetainedFieldFamily.measuredFieldRow_isomorphic A eA jA nzA boundA a vA Iₐ
  have e₂ := RetainedFieldFamily.measuredFieldRow_isomorphic B eB jB nzB boundB a vB Iₐ
  have homA := MuRVObject.isomorphic_trans' Iₐ isoA e₁
  have homB := MuRVObject.isomorphic_trans' Iₐ isoB e₂
  obtain ⟨dbA, dbB, cmp⟩ := cmpField a r s eA eB
  have hA : UA.IsDoublyBounded := MuRVObject.isDoublyBounded_of_iso516 (Ia a) dbA
    (MuRVObject.isomorphic_symm' Iₐ homA)
  have hB : UB.IsDoublyBounded := MuRVObject.isDoublyBounded_of_iso516 (Ia a) dbB
    (MuRVObject.isomorphic_symm' Iₐ homB)
  have eqA : (muRVdb M₀ (baseAt S a)).lpcls ⟨_, dbA⟩ = (muRVdb M₀ (baseAt S a)).lpcls ⟨UA, hA⟩ :=
    GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ (baseAt S a)) (MuRVObject.isomorphic_symm' Iₐ homA)
  have eqB : (muRVdb M₀ (baseAt S a)).lpcls ⟨_, dbB⟩ = (muRVdb M₀ (baseAt S a)).lpcls ⟨UB, hB⟩ :=
    GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ (baseAt S a)) (MuRVObject.isomorphic_symm' Iₐ homB)
  exact ⟨hA, hB, ispDb_of_rvDefinitionsDescend inc down (corollary_5_7_db Iₐ eqA eqB cmp)⟩

variable {d : ℕ} {J : MuRVIndex S h d} {A B : RelativeMuRVObjectScheme S (RVV h)}

private theorem glued_ispDb_of_injective_iso_cover (I : RVAlgebraInputs S)
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (RVV h)) (BaseAssignments S.carrier (RVV h)))
    (satFiber : ∀ p ∈ J.labels,
      RVCountableSaturation ((M₀).termGenerated (namedTuple S (rvTupleAssignment p))))
    (inj : InjOn (fun t => t ∘ J.select) J.labels)
    (G : GluedMuRVObject J A) (H : GluedMuRVObject J B)
    (a : A.labels.data.degree = k) (b : B.labels.data.degree = k)
    (dbG : (G.regrade a).IsDoublyBounded) (dbH : (H.regrade b).IsDoublyBounded)
    (vA : ∀ p ∈ J.labels, A.valid (rvTupleAssignment p))
    (vB : ∀ p ∈ J.labels, B.valid (rvTupleAssignment p))
    (pathCover : ∀ p ∈ J.labels, ∃ F : RelativeMuRVIsomorphismScheme A B k, F.valid (rvTupleAssignment p)) :
    IspDb ⟨G.regrade a, dbG⟩ ⟨H.regrade b, dbH⟩ := by
  let D : Set (SortedAssignment Z (RVV h)) := {p | p .rv ∈ J.labels}
  have dD : SortedDefinableOver M₀ S.carrier D := J.definable
  have eta (p : SortedAssignment Z (RVV h)) : rvTupleAssignment (p .rv) = p := by
    funext s i
    cases s
    · exact i.elim
    · rfl
  let T := RelativeMuRVIsomorphismScheme A B k
  let V (F : T) : Set (SortedAssignment Z (RVV h)) := {p | F.valid p}
  obtain ⟨C, pieces, defPieces, valid, disj, union⟩ :=
    finite_definable_partition_of_cover sat D dD V (fun F => F.valid_definable I.interpret)
      (fun p hp => eta p ▸ pathCover (p .rv) hp)
  let e := Fintype.equivFin {F // F ∈ C}
  let Q (i : Fin (Fintype.card {F // F ∈ C})) := {p : Fin h → RV0 O | rvTupleAssignment p ∈ pieces (e.symm i)}
  have defQ (i : Fin (Fintype.card {F // F ∈ C})) : isRVSet M₀ S (Q i) := by
    unfold isRVSet
    convert defPieces (e.symm i) using 1
    ext p
    change rvTupleAssignment (p .rv) ∈ pieces (e.symm i) ↔ _
    rw [eta]
  have disjQ : Pairwise fun i j => Disjoint (Q i) (Q j) :=
    fun i j hij => disjoint_left.mpr fun _ hp hq => disjoint_left.mp
      (disj (fun he => hij (e.symm.injective he))) hp hq
  have unionQ : ⋃ i, Q i = J.labels := by
    ext p
    change (p ∈ ⋃ i, Q i) ↔ rvTupleAssignment p ∈ D
    rw [← union, mem_iUnion, mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩, fun ⟨i, hi⟩ => ⟨e i, by
      change rvTupleAssignment p ∈ pieces (e.symm (e i))
      rwa [Equiv.symm_apply_apply]⟩⟩
  obtain ⟨⟨⟨aDegree, aArity, aTags, haTags⟩, aGraph, haGraph, aBound⟩, aForm, haForm⟩ := A
  obtain ⟨⟨⟨bDegree, bArity, bTags, hbTags⟩, bGraph, hbGraph, bBound⟩, bForm, hbForm⟩ := B
  change aDegree = k at a
  change bDegree = k at b
  subst aDegree bDegree
  obtain ⟨disjG, unionG⟩ := G.indexLocus_partition Q disjQ unionQ
  obtain ⟨disjH, unionH⟩ := H.indexLocus_partition Q disjQ unionQ
  refine ispDb_of_partition I (G.indexLocus ∘ Q) (H.indexLocus ∘ Q)
    (fun i => G.indexLocus_definable (defQ i)) (fun i => H.indexLocus_definable (defQ i))
    disjG disjH unionG unionH fun i => ?_
  have iso := (e.symm i).val.glued_isomorphic_of_sat
    (J := RelativeRVIndex.restrict516 J (Q i) (defQ i)) I
    (G.restrictIndex (defQ i)) (H.restrictIndex (defQ i)) (fun _ hp _ hq => inj hp.1 hq.1)
    (fun p hp => valid (e.symm i) hp.2) (fun p hp => vA p hp.1) (fun p hp => vB p hp.1)
    (fun p hp => satFiber p hp.1)
  exact ⟨_, _, 0, 0, rfl, rfl, iso⟩

/-- Fiberwise measured isomorphisms give isomorphic blowups of the glued objects. -/
theorem glued_ispDb_of_iso_cover (I : RVAlgebraInputs S)
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (RVV h)) (BaseAssignments S.carrier (RVV h)))
    (satFiber : ∀ p ∈ J.labels,
      RVCountableSaturation ((M₀).termGenerated (namedTuple S (rvTupleAssignment p))))
    (G : GluedMuRVObject J A) (H : GluedMuRVObject J B)
    (a : A.labels.data.degree = k) (b : B.labels.data.degree = k)
    (dbG : (G.regrade a).IsDoublyBounded) (dbH : (H.regrade b).IsDoublyBounded)
    (vA : ∀ p ∈ J.labels, A.valid (rvTupleAssignment p))
    (vB : ∀ p ∈ J.labels, B.valid (rvTupleAssignment p))
    (pathCover : ∀ p ∈ J.labels, ∃ F : RelativeMuRVIsomorphismScheme A B k, F.valid (rvTupleAssignment p)) :
    IspDb ⟨G.regrade a, dbG⟩ ⟨H.regrade b, dbH⟩ := by
  obtain ⟨q, Q, defQ, disjQ, unionQ, inj⟩ := relativeRVIndex_exists_injective_partition I.toRVRegularityInputs J
  obtain ⟨⟨⟨aDegree, aArity, aTags, haTags⟩, aGraph, haGraph, aBound⟩, aForm, haForm⟩ := A
  obtain ⟨⟨⟨bDegree, bArity, bTags, hbTags⟩, bGraph, hbGraph, bBound⟩, bForm, hbForm⟩ := B
  change aDegree = k at a
  change bDegree = k at b
  subst aDegree bDegree
  obtain ⟨disjG, unionG⟩ := G.indexLocus_partition Q disjQ unionQ
  obtain ⟨disjH, unionH⟩ := H.indexLocus_partition Q disjQ unionQ
  refine ispDb_of_partition I (G.indexLocus ∘ Q) (H.indexLocus ∘ Q)
    (fun i => G.indexLocus_definable (defQ i)) (fun i => H.indexLocus_definable (defQ i))
    disjG disjH unionG unionH fun i => ?_
  exact glued_ispDb_of_injective_iso_cover (J := RelativeRVIndex.restrict516 J (Q i) (defQ i)) I sat
    (fun p hp => satFiber p hp.1) (fun _ hp _ hq => inj i hp.2 hq.2)
    (G.restrictIndex (defQ i)) (H.restrictIndex (defQ i)) rfl rfl
    (MuRVObject.restrict_isDoublyBounded dbG _ _ _) (MuRVObject.restrict_isDoublyBounded dbH _ _ _)
    (fun p hp => vA p hp.1) (fun p hp => vB p hp.1) (fun p hp => pathCover p hp.1)

/-- Glue the annular comparison of the realized fibers, including in degree zero. -/
theorem glued_ispDb_of_ispDb_fibers (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (a : A.labels.data.degree = k) (b : B.labels.data.degree = k)
    (vA : ∀ q ∈ J.labels, A.valid (rvTupleAssignment q))
    (vB : ∀ q ∈ J.labels, B.valid (rvTupleAssignment q))
    (G : GluedMuRVObject J A) (H : GluedMuRVObject J B)
    (dbG : (G.regrade a).IsDoublyBounded) (dbH : (H.regrade b).IsDoublyBounded)
    (localIsp : ∀ q (hq : q ∈ J.labels),
      retainedRVComparison .proper (a ▸ A.realize (rvTupleAssignment q) (vA q hq))
        (b ▸ B.realize (rvTupleAssignment q) (vB q hq))) :
    IspDb ⟨G.regrade a, dbG⟩ ⟨H.regrade b, dbH⟩ := by
  have base (q : Fin h → RV0 O) : S.adjoinRV (range q) = T(q) :=
    sortedSubstructure_eq_of_carriers (S.adjoinRV_range q)
  let alg (q : Fin h → RV0 O) : RVAlgebraInputs (T(q)) :=
    (base q) ▸ rvAlgebraInputs_adjoinRV I Ia q
  have sat (q : Fin h → RV0 O) (n : ℕ) :
      RealizesFinitelySatisfiableTypes M₀
        (WithBase (T(q)).carrier (RVV n)) (BaseAssignments (T(q)).carrier (RVV n)) :=
    (base q) ▸ saturation_adjoinRV Ia q n
  cases k with
  | zero =>
    apply glued_ispDb_of_iso_cover I.algebra (I.lift.satRV h) (fun q _ => (alg q).sat) G H a b dbG dbH vA vB
    intro q hq
    obtain ⟨_, _, cmp⟩ := localIsp q hq
    obtain ⟨f⟩ := ContractionPair.ispDb_zero_isomorphic cmp
    exact RelativeMuRVIsomorphismScheme.exists_of_hom (rvTupleAssignment q) (vA q hq) (vB q hq)
      a b (alg q).toRVRegularityInputs f
  | succ k =>
    apply glued_ispDb_of_finite_index_cover I (I.lift.satRV h) (fun q _ => (alg q).sat) G H a b dbG dbH
    intro q hq
    obtain ⟨cA, cB, cmp⟩ := localIsp q hq
    exact RelativeMuRVCommonPathScheme.exists_of_ispDb (rvTupleAssignment q) (alg q)
      (sat q) (vA q hq) (vB q hq) a b cA cB cmp

end

/-! ### Definability and parameter descent for a shared proper unary history -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

local notation "W" => MixedVariables 1 Empty
local notation "R" n => RVVariables (Fin n)

namespace ProperSharedUnaryHistory

variable {D : Set K} (H : ProperSharedUnaryHistory S D)

@[expose] def relation (p : SortedAssignment Z W) (q : SortedAssignment Z (R H.arity)) : Prop :=
  p .vf 0 ∈ D ∧ H.history (p .vf 0) = q .rv

theorem mixedPred_history : MixedPred S (fun (v : Fin 1 → K) (t : Fin H.arity → RV0 O) =>
    v 0 ∈ D ∧ H.history (v 0) = t) :=
  H.graph.exists_vf.congr fun v t => by
    change (∃ w : Fin 1 → K, v 0 ∈ D ∧ H.field (v 0) = w 0 ∧ H.history (v 0) = t) ↔ _
    exact ⟨fun ⟨_, h, _, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨fun _ => H.field (v 0), h, rfl, h'⟩⟩

theorem relation_definable : DefinableRelation M₀ S.carrier H.relation := by
  let ren : ∀ s, VRVars (Fin 1) (Fin H.arity) s → SumVariables W (R H.arity) s
    | .vf => Sum.inl
    | .rv => Sum.inr
  exact H.mixedPred_history.pullback_relabel ren

theorem history_lead {x : K} (hx : x ∈ D) :
    rv O (H.field x) = H.history x H.lead := (H.bijective.mapsTo hx).2

/-- A proper history class is exactly one open disc. -/
theorem fiber_eq_openDisc {x : K} (hx : x ∈ D) :
    {y ∈ D | H.history y = H.history x} = openDisc O x (O.valuation (H.field x)) := by
  ext y
  constructor
  · rintro ⟨hy, he⟩
    have hf : rv O (H.field y) = rv O (H.field x) :=
      (H.history_lead hy).trans ((congrFun he H.lead).trans (H.history_lead hx).symm)
    change O.valuation (y - x) < O.valuation (H.field x)
    rw [← H.subtract y hy x hx he]
    exact (rv_eq_rv_iff_valuation O (H.nonzero x hx)).mp hf
  · intro hy
    let z := y - x + H.field x
    have he : rv O z = H.history x H.lead := by
      refine ((rv_eq_rv_iff_valuation O (H.nonzero x hx)).mpr ?_).trans (H.history_lead hx)
      change O.valuation (z - H.field x) < O.valuation (H.field x)
      rw [show z - H.field x = y - x from add_sub_cancel_right _ _]
      exact hy
    obtain ⟨w, hw, eq⟩ := H.bijective.surjOn
      (show (z, H.history x) ∈ _ from ⟨mem_image_of_mem H.history hx, he⟩)
    have hh := congrArg Prod.snd eq
    have hd := H.subtract w hw x hx hh
    rw [show H.field w = z from congrArg Prod.fst eq, show z - H.field x = y - x from add_sub_cancel_right _ _] at hd
    have ex : w = y := sub_left_inj.mp hd.symm
    exact ⟨ex ▸ hw, ex ▸ hh⟩

theorem translate_at {x y : K} (hx : x ∈ D)
    (near : O.valuation (y - x) < O.valuation (H.field x)) :
    y ∈ D ∧ H.history y = H.history x ∧ H.field y = y - x + H.field x := by
  obtain ⟨hy, he⟩ := (H.fiber_eq_openDisc hx).symm ▸
    (show y ∈ openDisc O x (O.valuation (H.field x)) from near)
  exact ⟨hy, he, (sub_eq_iff_eq_add.mp (H.subtract y hy x hx he))⟩

theorem exists_field_base (I : ContractionComparisonInputs S)
    (Ia : ∀ a : Fin 1 → K, ContractionComparisonInputs (baseAt S a))
    {q : Fin H.arity → RV0 O} (hq : q ∈ H.history '' D) :
    ∃ x : K, H.relation (fieldTupleAssignment (fun _ : Fin 1 => x)) (rvTupleAssignment q) ∧
      (∀ s, ((M₀).termGenerated (namedTuple S (rvTupleAssignment q))).carrier s ⊆
        (baseAt S (fun _ : Fin 1 => x)).carrier s) ∧
      RVDefinitionsDescend ((M₀).termGenerated (namedTuple S (rvTupleAssignment q)))
        (baseAt S (fun _ : Fin 1 => x)) := by
  obtain ⟨x, hx, rfl⟩ := hq
  refine exists_field_base_of_definable_disc I Ia H.relation_definable ?_
    (H.history x) x ((map_ne_zero O.valuation).mpr (H.nonzero x hx)) ?_
  · intro p u v hu hv
    funext s j
    cases s
    · exact j.elim
    · exact congrFun (hu.2.symm.trans hv.2) j
  · exact H.fiber_eq_openDisc hx

theorem labels_definable : isRVSet M₀ S (H.history '' D) := by
  have h : MixedPred S (fun (v : Empty ⊕ Fin 1 → K) (t : Fin H.arity → RV0 O) =>
      v (.inr 0) ∈ D ∧ H.history (v (.inr 0)) = t) :=
    H.mixedPred_history.comap Sum.inr id
  let ρ : ∀ s, VRVars Empty (Fin H.arity) s → (R H.arity) s
    | .vf => Empty.elim
    | .rv => id
  unfold isRVSet
  convert h.exists_vf.pullback_relabel ρ using 1
  ext q
  change (∃ x ∈ D, H.history x = q .rv) ↔ ∃ v : Fin 1 → K, v 0 ∈ D ∧ H.history (v 0) = q .rv
  exact ⟨fun ⟨x, hx, he⟩ => ⟨fun _ => x, hx, he⟩, fun ⟨v, hv, he⟩ => ⟨v 0, hv, he⟩⟩

/-- The last leading term is retained in the measured structural label. -/
@[expose] def index : MuRVIndex S H.arity 1 where
  labels := H.history '' D
  definable := H.labels_definable
  select _ := H.lead
  active := by
    rintro _ ⟨x, hx, rfl⟩ i
    change H.history x H.lead ≠ 0
    rw [← H.history_lead hx]
    exact (map_ne_zero (rv O)).mpr (H.nonzero x hx)
  finite := fun t => (H.finiteFibers (t 0)).subset (fun q hq => ⟨hq.1, congrFun hq.2 0⟩)

end ProperSharedUnaryHistory

end

/-! ### Comparing proper unary lifts presented as translations of one formed source -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

local notation "Pt[" m "]" => (Fin 1 → K) × (Fin m → RV0 O)

/-- Two proper unary lifts of the same formed source, whose point maps locally translate the
field coordinate while fixing the tags, have common annular measured blowups. -/
theorem compareDiamondLifts_of_common_source_translation (I : ContractionComparisonInputs S)
    {s : ℕ} {X Y : (muRVdb M₀ S).Obj 1}
    (hcX : IsDoublyBoundedRV O X.1.carrier) (hcY : IsDoublyBoundedRV O Y.1.carrier)
    {D : Set (Pt[s])} {f : Pt[s] → Pt[X.1.arity]} {g : Pt[s] → Pt[Y.1.arity]}
    (hf : BijOn f D (fromSorted (MuRVObject.lift X.1).carrier))
    (hg : BijOn g D (fromSorted (MuRVObject.lift Y.1).carrier))
    (defF : MixedPred S (GraphOn D f)) (defG : MixedPred S (GraphOn D g))
    (forms : ∀ p ∈ D, MuVFObject.formExt (MuRVObject.lift X.1) (f p) =
      MuVFObject.formExt (MuRVObject.lift Y.1) (g p))
    (trF : ∀ p ∈ D, ∀ x : Fin 1 → K, O.valuation (x 0 - p.1 0) < O.valuation ((f p).1 0) →
      (x, p.2) ∈ D ∧ f (x, p.2) = (fun _ => x 0 - p.1 0 + (f p).1 0, (f p).2))
    (trG : ∀ p ∈ D, ∀ x : Fin 1 → K, O.valuation (x 0 - p.1 0) < O.valuation ((g p).1 0) →
      (x, p.2) ∈ D ∧ g (x, p.2) = (fun _ => x 0 - p.1 0 + (g p).1 0, (g p).2)) :
    IspDb X Y := by
  classical
  let A := fromSorted (MuRVObject.lift X.1).carrier
  let B := fromSorted (MuRVObject.lift Y.1).carrier
  let h (p : Pt[X.1.arity]) := if hp : p ∈ A then g (hf.surjOn hp).choose else (0, 0)
  have eval (p : Pt[s]) (hp : p ∈ D) : h (f p) = g p := by
    have hmem : f p ∈ A := hf.mapsTo hp
    rw [show h (f p) = _ from dite_eq_left hmem]
    exact congrArg g (hf.injOn (hf.surjOn hmem).choose_spec.1 hp (hf.surjOn hmem).choose_spec.2)
  have hb : BijOn h A B := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := hf.surjOn hq
      rw [eval p hp]
      exact hg.mapsTo hp
    · intro q hq q' hq' he
      obtain ⟨p, hp, rfl⟩ := hf.surjOn hq
      obtain ⟨p', hp', rfl⟩ := hf.surjOn hq'
      rw [eval p hp, eval p' hp'] at he
      exact congrArg f (hg.injOn hp hp' he)
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := hg.surjOn hq
      exact ⟨f p, hf.mapsTo hp, eval p hp⟩
  have defH : MixedPred S (GraphOn A h) := by
    let vρ : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) ⊕ Fin 1 := Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)
    let vσ : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) ⊕ Fin 1 := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
    let tρ : Fin s ⊕ Fin X.1.arity → (Fin X.1.arity ⊕ Fin Y.1.arity) ⊕ Fin s :=
      Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)
    let tσ : Fin s ⊕ Fin Y.1.arity → (Fin X.1.arity ⊕ Fin Y.1.arity) ⊕ Fin s :=
      Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
    refine (((defF.comap vρ tρ).and (defG.comap vσ tσ)).exists_mixed).congr fun v t => ?_
    let x := (v ∘ Sum.inl, t ∘ Sum.inl)
    let y := (v ∘ Sum.inr, t ∘ Sum.inr)
    change (∃ (u : Fin 1 → K) (z : Fin s → RV0 O),
      ((u, z) ∈ D ∧ f (u, z) = x) ∧ ((u, z) ∈ D ∧ g (u, z) = y)) ↔ x ∈ A ∧ h x = y
    constructor
    · rintro ⟨u, z, ⟨hp, hx⟩, _, hy⟩
      exact ⟨hx ▸ hf.mapsTo hp, (congrArg h hx).symm.trans ((eval _ hp).trans hy)⟩
    · rintro ⟨hx, hy⟩
      obtain ⟨⟨u, z⟩, hp, he⟩ := hf.surjOn hx
      exact ⟨u, z, ⟨hp, he⟩, ⟨hp, (eval _ hp).symm.trans ((congrArg h he).trans hy)⟩⟩
  obtain ⟨hX, dbX⟩ := MuRVObject.isProperInvariant_lift X.1 X.2 hcX
  obtain ⟨hY, dbY⟩ := MuRVObject.isProperInvariant_lift Y.1 Y.2 hcY
  have tr : ∀ q ∈ A, MuVFObject.formExt (MuRVObject.lift X.1) q =
      MuVFObject.formExt (MuRVObject.lift Y.1) (h q) ∧
      ∀ x : Fin 1 → K, O.valuation (x 0 - q.1 0) <
        min (O.valuation (q.1 0)) (O.valuation ((h q).1 0)) →
        (x, q.2) ∈ A ∧ h (x, q.2) = (fun _ => x 0 - q.1 0 + (h q).1 0, (h q).2) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hf.surjOn hq
    rw [eval p hp]
    refine ⟨forms p hp, fun x hx => ?_⟩
    let u : Fin 1 → K := fun _ => x 0 - (f p).1 0 + p.1 0
    have diff : u 0 - p.1 0 = x 0 - (f p).1 0 := add_sub_cancel_right _ _
    have nearF : O.valuation (u 0 - p.1 0) < O.valuation ((f p).1 0) := by
      rw [diff]
      exact hx.trans_le (min_le_left _ _)
    have nearG : O.valuation (u 0 - p.1 0) < O.valuation ((g p).1 0) := by
      rw [diff]
      exact hx.trans_le (min_le_right _ _)
    obtain ⟨hu, hfu⟩ := trF p hp u nearF
    obtain ⟨_, hgu⟩ := trG p hp u nearG
    have hxF : f (u, p.2) = (x, (f p).2) := hfu.trans (Prod.ext
      (funext fun i => (congrArg (· + (f p).1 0) diff).trans
        ((sub_add_cancel _ _).trans (congrArg x (Fin.eq_zero i).symm))) rfl)
    have hxG : g (u, p.2) = (fun _ => x 0 - (f p).1 0 + (g p).1 0, (g p).2) :=
      hgu.trans (Prod.ext (funext fun _ => congrArg (· + (g p).1 0) diff) rfl)
    exact ⟨hxF ▸ hf.mapsTo hu, hxF ▸ (eval _ hu).trans hxG⟩
  obtain ⟨F⟩ := exists_unaryDiamondStep_of_translation I hX hY dbX dbY hb defH tr
  exact compareDiamondLifts I X Y hcX hcY F

/-- The old-label fiber of a proper head provides the raw translation data for its lift. -/
theorem ContractionHead.proper_raw_unary_fiber {k s r : ℕ}
    {A : RetainedFieldFamily M₀ S 1 k} {U : RetainedFieldFamily M₀ S 0 (k + 1)} {f}
    (H : ContractionHead .proper A U f) (a : Fin s ≃ A.tags) (e : Fin r ≃ U.tags)
    (b : Fin k → RV0 O) (i : A.tags) (j : U.tags) (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0)
    (keep : ∀ p ∈ A.carrier, (f p).2 j = p.2 i) :
    let D := {p ∈ numberedFamily A a | (p.2 ∘ a.symm) ∘ A.select = b}
    let F := numberedMap a e f
    let X := MuRVObject.lift (unaryTerminalFiber U e b j nz)
    BijOn F D (fromSorted X.carrier) ∧ MixedPred (S.adjoinRV (range b)) (GraphOn D F) ∧
      ∀ p ∈ D, MuVFObject.formExt X (F p) = p.2 (a.symm i) ∧
        ∀ x : Fin 1 → K, O.valuation (x 0 - p.1 0) < O.valuation ((F p).1 0) →
          (x, p.2) ∈ D ∧ F (x, p.2) = (fun _ => x 0 - p.1 0 + (F p).1 0, (F p).2) := by
  intro D F X
  have nonzero (p : Pt[s]) (hp : p ∈ numberedFamily A a) : (F p).1 0 ≠ 0 :=
    H.proper_new_lead_ne_zero (p.1, p.2 ∘ a.symm) hp
  have he : {p ∈ numberedFamily A a | (p.2 ∘ a.symm) ∘ A.select = b ∧ (F p).1 0 ≠ 0} = D := by
    ext p
    exact ⟨fun hp => ⟨hp.1, hp.2.1⟩, fun hp => ⟨hp.1, hp.2, nonzero p hp.1⟩⟩
  exact ⟨he ▸ H.bijOn_lift_unaryTerminalFiber a e b j nz,
    he ▸ H.graph_lift_unaryTerminalFiber a e b j nz, fun p hp => by
      refine ⟨H.unaryTerminalFiber_preserves_form a e b i j nz keep p hp.1 hp.2 (nonzero p hp.1), ?_⟩
      intro x hx
      obtain ⟨hx', hEq⟩ := H.unary_head_translation_at (p.1, p.2 ∘ a.symm) hp.1
        (nonzero p hp.1) x hx
      refine ⟨⟨hx', hp.2⟩, ?_⟩
      exact congrArg (fun w => (w.1, w.2 ∘ e)) hEq⟩

end

/-! ### The translation chart of a proper shared history with the original RV tags retained -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

local notation "Pt[" m "]" => (Fin 1 → K) × (Fin m → RV)

namespace ProperSharedUnaryHistory

variable {D : Set K} (H : ProperSharedUnaryHistory S D) {r : ℕ}

/-- Apply the field history and append the unchanged numbered tags. -/
@[expose] def chart (p : Pt[r]) : Pt[H.arity + r] :=
  (fun _ => H.field (p.1 0), concatRV (X := Z) (H.history (p.1 0)) p.2)

/-- The shared history gives a translating chart from the old-label fiber onto the lift of its
terminal family. The structural coordinates of the terminal family are read from the retained
old labels and the new leading term. -/
theorem raw_terminal_fiber {k : ℕ} {A : RetainedFieldFamily M₀ S 1 k}
    {U : RetainedFieldFamily M₀ S 0 (k + 1)}
    (a : Fin r ≃ A.tags) (e : Fin (H.arity + r) ≃ U.tags)
    (b : Fin k → RV) (bnz : ∀ l, b l ≠ 0)
    (i : A.tags) (j : U.tags) (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0)
    (keep : e.symm j = rvTail (a.symm i))
    (dom : ∀ p ∈ A.carrier, p.1 0 ∈ D)
    (same : ∀ x ∈ D, ∀ y ∈ D, H.history x = H.history y →
      ∀ t, ((fun _ => x), t) ∈ A.carrier ↔ ((fun _ => y), t) ∈ A.carrier)
    (car : ∀ t : Fin (H.arity + r) → RV,
      (Fin.elim0, t ∘ e.symm) ∈ U.carrier ↔ ∃ x ∈ D,
        ((fun _ => x), (t ∘ rvTail) ∘ a.symm) ∈ A.carrier ∧
        H.history x = t ∘ rvHead ∧ ∀ l, ((t ∘ rvTail) ∘ a.symm) (A.select l) ≠ 0)
    (old : ∀ l : Fin k, e.symm (U.select l.castSucc) = rvTail (a.symm (A.select l)))
    (lead : e.symm (U.select (Fin.last k)) = rvHead H.lead) :
    let D' := {p ∈ numberedFamily A a | (p.2 ∘ a.symm) ∘ A.select = b}
    let F := H.chart (r := r)
    let X := MuRVObject.lift (unaryTerminalFiber U e b j nz)
    BijOn F D' (fromSorted X.carrier) ∧ MixedPred (S.adjoinRV (range b)) (GraphOn D' F) ∧
      ∀ p ∈ D', MuVFObject.formExt X (F p) = p.2 (a.symm i) ∧
        ∀ x : Fin 1 → K, O.valuation (x 0 - p.1 0) < O.valuation ((F p).1 0) →
          (x, p.2) ∈ D' ∧ F (x, p.2) = (fun _ => x 0 - p.1 0 + (F p).1 0, (F p).2) := by
  intro D' F X
  let T := S.adjoinRV (range b)
  have scalar (v : Fin 1 → K) : (fun _ : Fin 1 => v 0) = v :=
    funext fun i => congrArg v (Fin.eq_zero i).symm
  have oldEq (t : Fin (H.arity + r) → RV) :
      (t ∘ e.symm) ∘ U.select ∘ Fin.castSucc = ((t ∘ rvTail) ∘ a.symm) ∘ A.select :=
    funext fun l => congrArg t (old l)
  have maps : MapsTo F D' (fromSorted X.carrier) := by
    intro p hp
    have hx : p.1 0 ∈ D := dom (p.1, p.2 ∘ a.symm) hp.1
    apply (mem_lift_unaryTerminalFiber U e b j nz _ _).mpr
    change (Fin.elim0, (F p).2 ∘ e.symm) ∈ U.carrier ∧
      ((F p).2 ∘ e.symm) ∘ U.select ∘ Fin.castSucc = b ∧
      (F p).2 (e.symm (U.select (Fin.last k))) = rv O (H.field (p.1 0)) ∧ H.field (p.1 0) ≠ 0
    have head : (F p).2 ∘ rvHead = H.history (p.1 0) := concatRV_head (X := Z) _ _
    have tail : (F p).2 ∘ rvTail = p.2 := concatRV_tail (X := Z) _ _
    refine ⟨(car _).mpr ⟨p.1 0, hx, ?_, head.symm, ?_⟩, ?_, ?_, H.nonzero _ hx⟩
    · rw [scalar p.1, tail]
      exact hp.1
    · rw [tail]
      exact fun l => congrFun hp.2 l ▸ bnz l
    · rw [oldEq, tail]
      exact hp.2
    · rw [lead]
      exact (congrFun head H.lead).trans (H.history_lead hx).symm
  have inj : InjOn F D' := by
    intro p hp q hq he
    have hx : p.1 0 ∈ D := dom (p.1, p.2 ∘ a.symm) hp.1
    have hy : q.1 0 ∈ D := dom (q.1, q.2 ∘ a.symm) hq.1
    have hf := congrFun (congrArg Prod.fst he) 0
    have hh := congrArg (fun w : Pt[H.arity + r] => w.2 ∘ rvHead (b := r)) he
    have ht := congrArg (fun w : Pt[H.arity + r] => w.2 ∘ rvTail (a := H.arity)) he
    change concatRV (X := Z) (H.history (p.1 0)) p.2 ∘ rvHead =
      concatRV (X := Z) (H.history (q.1 0)) q.2 ∘ rvHead at hh
    change concatRV (X := Z) (H.history (p.1 0)) p.2 ∘ rvTail =
      concatRV (X := Z) (H.history (q.1 0)) q.2 ∘ rvTail at ht
    rw [concatRV_head, concatRV_head] at hh
    rw [concatRV_tail, concatRV_tail] at ht
    exact Prod.ext ((scalar p.1).symm.trans ((congrArg (fun x : K => fun _ : Fin 1 => x)
      (H.bijective.injOn hx hy (Prod.ext hf hh))).trans (scalar q.1))) ht
  have surj : SurjOn F D' (fromSorted X.carrier) := by
    rintro ⟨v, t⟩ ht
    obtain ⟨hU, hold, hl, _⟩ := (mem_lift_unaryTerminalFiber U e b j nz v t).mp ht
    obtain ⟨x, hx, hA, hh, _⟩ := (car t).mp hU
    rw [lead] at hl
    obtain ⟨y, hy, he⟩ := H.bijective.surjOn (show (v 0, t ∘ rvHead (b := r)) ∈ _ from
      ⟨⟨x, hx, hh⟩, hl.symm⟩)
    have hhy : H.history y = t ∘ rvHead (b := r) := congrArg Prod.snd he
    have hs := (same x hx y hy (hh.trans hhy.symm) ((t ∘ rvTail) ∘ a.symm)).mp hA
    refine ⟨(fun _ => y, t ∘ rvTail), ⟨hs, (oldEq t).symm.trans hold⟩, ?_⟩
    exact Prod.ext ((congrArg (fun w : K => fun _ : Fin 1 => w) (congrArg Prod.fst he)).trans (scalar v))
      ((congrArg (fun w => concatRV (X := Z) w (t ∘ rvTail)) hhy).trans (concatRV_split (X := Z) t))
  have defF : MixedPred T (GraphOn D' F) := by
    let v₁ : Fin 1 → (Fin 1 ⊕ Fin 1) := Sum.inl
    let ts : Fin r → Fin r ⊕ Fin (H.arity + r) := Sum.inl
    let th : Fin H.arity → Fin r ⊕ Fin (H.arity + r) := Sum.inr ∘ rvHead
    let tt : Fin r → Fin r ⊕ Fin (H.arity + r) := Sum.inr ∘ rvTail
    have hA : MixedPred S (fun (v : Fin 1 → K) (t : A.tags → RV) => (v, t) ∈ A.carrier) := A.definable
    have hS : MixedPred T (fun (v : Fin 1 ⊕ Fin 1 → K) (t : Fin r ⊕ Fin (H.arity + r) → RV) =>
        (v ∘ v₁, t ∘ ts ∘ a.symm) ∈ A.carrier ∧
          v (.inl 0) ∈ D ∧ H.field (v (.inl 0)) = v (.inr 0) ∧ H.history (v (.inl 0)) = t ∘ th) :=
      ((hA.comap v₁ (ts ∘ a.symm)).and (H.graph.comap id th)).mono (S.subset_adjoinRV (range b))
    have he : MixedPred T (fun (_ : Fin 1 ⊕ Fin 1 → K) (t : Fin r ⊕ Fin (H.arity + r) → RV) =>
        t ∘ ts = t ∘ tt) := by
      refine (MixedPred.iInter fun l => MixedPred.eq_rv (ts l) (tt l)).congr fun _ _ => ?_
      exact ⟨fun h => funext h, congrFun⟩
    have hb : MixedPred T (fun (_ : Fin 1 ⊕ Fin 1 → K) (t : Fin r ⊕ Fin (H.arity + r) → RV) =>
        t ∘ ts ∘ a.symm ∘ A.select = b) := by
      refine (MixedPred.iInter fun l : Fin k =>
        mixedPred_rv_eq_param (S := T) (I := Fin 1 ⊕ Fin 1) (R := Fin r ⊕ Fin (H.arity + r))
          (ts (a.symm (A.select l))) (b l) (S.subset_adjoinRV_rv _ (mem_range_self l))).congr ?_
      intro v t
      exact ⟨fun h => funext h, congrFun⟩
    refine ((hS.and he).and hb).congr fun v t => ?_
    let x : Pt[r] := (v ∘ Sum.inl, t ∘ Sum.inl)
    let y : Pt[H.arity + r] := (v ∘ Sum.inr, t ∘ Sum.inr)
    change ((((x.1, x.2 ∘ a.symm) ∈ A.carrier ∧ x.1 0 ∈ D ∧ H.field (x.1 0) = y.1 0 ∧
        H.history (x.1 0) = y.2 ∘ rvHead) ∧ x.2 = y.2 ∘ rvTail) ∧
        (x.2 ∘ a.symm) ∘ A.select = b) ↔ x ∈ D' ∧ F x = y
    constructor
    · rintro ⟨⟨⟨hx, _, hf, hh⟩, ht⟩, hb⟩
      exact ⟨⟨hx, hb⟩, Prod.ext ((congrArg (fun z : K => fun _ : Fin 1 => z) hf).trans (scalar y.1))
        ((congrArg₂ (concatRV (X := Z)) hh ht).trans (concatRV_split (X := Z) y.2))⟩
    · rintro ⟨hx, hxy⟩
      have hh : H.history (x.1 0) = y.2 ∘ rvHead (b := r) :=
        (concatRV_head (X := Z) _ _).symm.trans (congrArg (fun t => t ∘ rvHead) (congrArg Prod.snd hxy))
      have ht : x.2 = y.2 ∘ rvTail (a := H.arity) :=
        (concatRV_tail (X := Z) _ _).symm.trans (congrArg (fun t => t ∘ rvTail) (congrArg Prod.snd hxy))
      exact ⟨⟨⟨hx.1, dom _ hx.1, congrFun (congrArg Prod.fst hxy) 0, hh⟩, ht⟩, hx.2⟩
  refine ⟨⟨maps, inj, surj⟩, defF, fun p hp => ⟨?_, ?_⟩⟩
  · have hw := unaryTerminalFiber_formExt U e b j nz _ _ (maps hp)
    have ht : (F p).2 ∘ rvTail = p.2 := concatRV_tail (X := Z) _ _
    rw [keep] at hw
    exact hw.trans (congrFun ht (a.symm i))
  · intro x hx
    have hd := dom (p.1, p.2 ∘ a.symm) hp.1
    obtain ⟨hxD, he, hf⟩ := H.translate_at hd hx
    have hs := (same (p.1 0) hd (x 0) hxD he.symm (p.2 ∘ a.symm)).mp ((scalar p.1).symm ▸ hp.1)
    refine ⟨⟨scalar x ▸ hs, hp.2⟩, Prod.ext (funext fun _ => hf) ?_⟩
    exact congrArg (fun t => concatRV (X := Z) t p.2) he

end ProperSharedUnaryHistory

end

/-! ### Gluing a finite cover of measured isomorphisms, including degree-zero rows -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 FirstOrder Set

local notation "R" n => RVVariables (Fin n)

variable {h d k : ℕ} {J : MuRVIndex S h d} {A B : RelativeMuRVObjectScheme S (R h)}

private theorem glued_isp_of_injective_iso_cover (I : RVAlgebraInputs S)
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (R h)) (BaseAssignments S.carrier (R h)))
    (satFiber : ∀ p ∈ J.labels,
      RVCountableSaturation ((M₀).termGenerated (namedTuple S (rvTupleAssignment p))))
    (inj : InjOn (fun t => t ∘ J.select) J.labels)
    (G : GluedMuRVObject J A) (H : GluedMuRVObject J B)
    (a : A.labels.data.degree = k) (b : B.labels.data.degree = k)
    (vA : ∀ p ∈ J.labels, A.valid (rvTupleAssignment p))
    (vB : ∀ p ∈ J.labels, B.valid (rvTupleAssignment p))
    (pathCover : ∀ p ∈ J.labels, ∃ F : RelativeMuRVIsomorphismScheme A B k, F.valid (rvTupleAssignment p)) :
    Isp (G.regrade a) (H.regrade b) := by
  let D : Set (SortedAssignment Z (R h)) := {p | p .rv ∈ J.labels}
  have dD : SortedDefinableOver M₀ S.carrier D := J.definable
  have eta (p : SortedAssignment Z (R h)) : rvTupleAssignment (p .rv) = p := by
    funext s i
    cases s
    · exact i.elim
    · rfl
  let T := RelativeMuRVIsomorphismScheme A B k
  let V (F : T) : Set (SortedAssignment Z (R h)) := {p | F.valid p}
  obtain ⟨C, pieces, defPieces, valid, disj, union⟩ :=
    finite_definable_partition_of_cover sat D dD V (fun F => F.valid_definable I.interpret)
      (fun p hp => eta p ▸ pathCover (p .rv) hp)
  let e := Fintype.equivFin {F // F ∈ C}
  let Q (i : Fin (Fintype.card {F // F ∈ C})) := {p : Fin h → RV0 O | rvTupleAssignment p ∈ pieces (e.symm i)}
  have defQ (i : Fin (Fintype.card {F // F ∈ C})) : isRVSet M₀ S (Q i) := by
    unfold isRVSet
    convert defPieces (e.symm i) using 1
    ext p
    change rvTupleAssignment (p .rv) ∈ pieces (e.symm i) ↔ _
    rw [eta]
  have disjQ : Pairwise fun i j => Disjoint (Q i) (Q j) :=
    fun i j hij => disjoint_left.mpr fun _ hp hq => disjoint_left.mp
      (disj (fun he => hij (e.symm.injective he))) hp hq
  have unionQ : ⋃ i, Q i = J.labels := by
    ext p
    change (p ∈ ⋃ i, Q i) ↔ rvTupleAssignment p ∈ D
    rw [← union, mem_iUnion, mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩, fun ⟨i, hi⟩ => ⟨e i, by
      change rvTupleAssignment p ∈ pieces (e.symm (e i))
      rwa [Equiv.symm_apply_apply]⟩⟩
  obtain ⟨⟨⟨aDegree, aArity, aTags, haTags⟩, aGraph, haGraph, aBound⟩, aForm, haForm⟩ := A
  obtain ⟨⟨⟨bDegree, bArity, bTags, hbTags⟩, bGraph, hbGraph, bBound⟩, bForm, hbForm⟩ := B
  change aDegree = k at a
  change bDegree = k at b
  subst aDegree bDegree
  obtain ⟨disjG, unionG⟩ := G.indexLocus_partition Q disjQ unionQ
  obtain ⟨disjH, unionH⟩ := H.indexLocus_partition Q disjQ unionQ
  refine isp_of_partition I (G.indexLocus ∘ Q) (H.indexLocus ∘ Q)
    (fun i => G.indexLocus_definable (defQ i)) (fun i => H.indexLocus_definable (defQ i))
    disjG disjH unionG unionH fun i => ?_
  have iso := (e.symm i).val.glued_isomorphic_of_sat
    (J := RelativeRVIndex.restrict516 J (Q i) (defQ i)) I
    (G.restrictIndex (defQ i)) (H.restrictIndex (defQ i)) (fun _ hp _ hq => inj hp.1 hq.1)
    (fun p hp => valid (e.symm i) hp.2) (fun p hp => vA p hp.1) (fun p hp => vB p hp.1)
    (fun p hp => satFiber p hp.1)
  exact ⟨_, _, 0, 0, rfl, rfl, iso⟩

/-- Fiberwise measured isomorphisms give isomorphic blowups of the glued objects. -/
theorem glued_isp_of_iso_cover (I : RVAlgebraInputs S)
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (R h)) (BaseAssignments S.carrier (R h)))
    (satFiber : ∀ p ∈ J.labels,
      RVCountableSaturation ((M₀).termGenerated (namedTuple S (rvTupleAssignment p))))
    (G : GluedMuRVObject J A) (H : GluedMuRVObject J B)
    (a : A.labels.data.degree = k) (b : B.labels.data.degree = k)
    (vA : ∀ p ∈ J.labels, A.valid (rvTupleAssignment p))
    (vB : ∀ p ∈ J.labels, B.valid (rvTupleAssignment p))
    (pathCover : ∀ p ∈ J.labels, ∃ F : RelativeMuRVIsomorphismScheme A B k, F.valid (rvTupleAssignment p)) :
    Isp (G.regrade a) (H.regrade b) := by
  obtain ⟨q, Q, defQ, disjQ, unionQ, inj⟩ := relativeRVIndex_exists_injective_partition I.toRVRegularityInputs J
  obtain ⟨⟨⟨aDegree, aArity, aTags, haTags⟩, aGraph, haGraph, aBound⟩, aForm, haForm⟩ := A
  obtain ⟨⟨⟨bDegree, bArity, bTags, hbTags⟩, bGraph, hbGraph, bBound⟩, bForm, hbForm⟩ := B
  change aDegree = k at a
  change bDegree = k at b
  subst aDegree bDegree
  obtain ⟨disjG, unionG⟩ := G.indexLocus_partition Q disjQ unionQ
  obtain ⟨disjH, unionH⟩ := H.indexLocus_partition Q disjQ unionQ
  refine isp_of_partition I (G.indexLocus ∘ Q) (H.indexLocus ∘ Q)
    (fun i => G.indexLocus_definable (defQ i)) (fun i => H.indexLocus_definable (defQ i))
    disjG disjH unionG unionH fun i => ?_
  exact glued_isp_of_injective_iso_cover (J := RelativeRVIndex.restrict516 J (Q i) (defQ i)) I sat
    (fun p hp => satFiber p hp.1) (fun _ hp _ hq => inj i hp.2 hq.2)
    (G.restrictIndex (defQ i)) (H.restrictIndex (defQ i)) rfl rfl
    (fun p hp => vA p hp.1) (fun p hp => vB p hp.1) (fun p hp => pathCover p hp.1)

end

end IntegrationTCVF.Section5

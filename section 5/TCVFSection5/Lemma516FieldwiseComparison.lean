module

public import Section5.UnaryFieldwiseContractions
public import TCVFSection5.Lemma516Bookends
public import TCVFSection5.Lemma516ObjectsAndApertures
public import TCVFSection5.Lemma516PathGluing
public import TCVFSection5.Lemma516Terminals
public import Section5.PreparedUnaryRVIndex
public import Section5.PreparedFieldRowEndpoints
import all TCVFSection5.Lemma516Bookends
public import TCVFSection5.Lemma516UnaryComparison

/-!
# Measured rows of retained field fibers

Prepares the tests of a finite unary witness cover, names uniform measured
rows, and identifies terminal components with rows glued over their old labels.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

/-! ### Preparation of the tests of a finite unary witness cover -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section5 FirstOrder Set RelativeRVTest

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "W" => MixedVariables 1 Empty

/-- Prepare a single unary history which determines the selected witness and all its RV tests. -/
theorem prepare_relative_witness_cover {ι : Type u}
    (I : UnaryFieldwiseHypotheses O hO.out P S)
    (D : Set (SortedAssignment Z W)) (hD : SortedDefinableOver M₀ S.carrier D)
    (valid : ι → SortedAssignment Z W → Prop)
    (hvalid : ∀ i, SortedDefinableOver M₀ S.carrier {p | valid i p})
    (tests : ι → List (RelativeRVTest M₀ S W))
    (cover : ∀ p ∈ D, ∃ i, valid i p) :
    ∃ (C : Finset ι) (pieces : {i // i ∈ C} → Set (SortedAssignment Z W))
      (centers : List (S.carrier .vf)),
      let H := (UnaryPreparation.regularize (O := O)).prepare Subtype.val centers
      (∀ i, SortedDefinableOver M₀ S.carrier (pieces i)) ∧
      (∀ i p, p ∈ pieces i → valid i.val p) ∧
      Pairwise (fun i j => Disjoint (pieces i) (pieces j)) ∧ (⋃ i, pieces i) = D ∧
      ∀ i (p p' : SortedAssignment Z W), H.label (p .vf 0) = H.label (p' .vf 0) →
        (p ∈ pieces i ↔ p' ∈ pieces i) ∧ Agree (tests i.val) p p' := by
  obtain ⟨C, pieces, hpieces, hvalid', hd, hu⟩ := finite_definable_partition_of_cover
    I.satCover D hD (fun i => {p | valid i p}) hvalid cover
  let allTests (i : {i // i ∈ C}) := ofBase (hpieces i) :: tests i.val
  obtain ⟨centers, hcenters⟩ := prepare_relative_rv_tests O hO.out P S (ofFamily allTests)
    I.fieldTerms I.minusOne I.minusOne_realizes I.fieldTerms_realize I.satTests I.immediate
  refine ⟨C, pieces, centers, hpieces, hvalid', hd, hu, ?_⟩
  intro i p p' he
  have h := agree_family allTests (hcenters p p' he) i
  refine ⟨same_ofBase (hpieces i) (h _ (List.mem_cons_self ..)), ?_⟩
  exact fun T hT => h T (List.mem_cons_of_mem _ hT)

end

/-! ### Uniform measured rows of the top-degree fibers of a retained family -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {n k r : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "R" a => RVVariables (Fin a)
local notation "W" => MixedVariables n Empty
local notation "Fam" => RetainedFieldFamily M₀ S

namespace ContractionComparisonInputs

/-- The empty field tuple gives the unary preparation hypotheses at the original base. -/
def unaryFieldwise (I : ContractionComparisonInputs S) : UnaryFieldwiseHypotheses O hO.out P S :=
  (generated_base_emptyField S (fieldTupleAssignment (Fin.elim0 : Fin 0 → K))) ▸
    I.fieldwise.unary 0 (fieldTupleAssignment Fin.elim0)

theorem rv_neg_one_mem (I : ContractionComparisonInputs S) : rv O (-1) ∈ S.carrier .rv := by
  let B := vfReductOfSortedSubstructure O hO.out P S
  have h : (-1 : K) ∈ B := by
    rw [← I.head.minusOne_realizes]
    exact I.head.minusOne.realize_mem (S := B) Empty.elim (fun i => i.elim)
  have hr := S.rvMap_mem h
  rwa [canonicalStructure_rvMap] at hr

end ContractionComparisonInputs

namespace RetainedFieldFamily

@[expose] def topFieldFiberTags (A : Fam n k) (idx : Fin r ≃ A.tags) :
    Set (SortedAssignment Z (SumVariables W (R r))) :=
  A.fieldFiberTags idx ∩ {p | ∀ i, p .rv (.inr (idx.symm (A.select i))) ≠ 0}

theorem topFieldFiberTags_definable (A : Fam n k) (idx : Fin r ≃ A.tags) :
    SortedDefinableOver M₀ S.carrier (topFieldFiberTags A idx) := by
  have h := SortedDefinableOver.iInter fun i : Fin k =>
    (SortedDefinableOver.coordinate_eq_parameter (M := M₀) (Var := SumVariables W (R r))
      .rv (.inr (idx.symm (A.select i))) (baseRVZero (M := M₀) S)).compl
  convert (A.fieldFiberTags_definable idx).inter h using 1
  ext p
  simp only [topFieldFiberTags, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
  rfl

theorem topFieldFiberTags_mem (A : Fam n k) (idx : Fin r ≃ A.tags)
    (p : SortedAssignment Z W) (t : SortedAssignment Z (R r)) :
    appendAssignments p t ∈ topFieldFiberTags A idx ↔
      (p .vf, t .rv ∘ idx.symm) ∈ A.carrier ∧ ∀ i, t .rv (idx.symm (A.select i)) ≠ 0 :=
  Iff.rfl

@[expose] def measuredFieldRow (A : Fam n k) (idx : Fin r ≃ A.tags) (j : A.tags) (b : ℕ) :
    RelativeMuRVObjectScheme S W where
  labels := RelativeRVObjectScheme.ofProjection (topFieldFiberTags_definable (P := P) A idx)
    (idx.symm ∘ A.select) b
  weights := relativeProjectionGraph (topFieldFiberTags A idx) (fun _ : Fin 1 => idx.symm j)
  weights_definable := relativeProjectionGraph_definable (topFieldFiberTags_definable (P := P) A idx) _

theorem measuredFieldRow_exists_bound (A : Fam n k) (idx : Fin r ≃ A.tags)
    (j : A.tags) (nz : ∀ p ∈ A.carrier, p.2 j ≠ 0)
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (SumVariables W (R k)))
      (BaseAssignments S.carrier (SumVariables W (R k)))) :
    ∃ b, ∀ p, (measuredFieldRow A idx j b).valid p := by
  have finite (p : SortedAssignment Z W) (v : SortedAssignment Z (R k)) :
      {t | appendAssignments p t ∈ topFieldFiberTags A idx ∧
        v .rv = t .rv ∘ idx.symm ∘ A.select}.Finite := by
    apply (((A.atFieldTuple p).terminalLabels_finite idx (v .rv)).preimage
      (f := fun t : SortedAssignment Z (R r) => t .rv) ?_).subset
    · rintro t ⟨ht, hv⟩
      exact ⟨((topFieldFiberTags_mem A idx p t).mp ht).1, hv.symm⟩
    · intro t _ t' _ h
      funext s i
      cases s
      · exact i.elim
      · exact congrFun h i
  obtain ⟨b, hb⟩ := relative_projection_scheme_valid (topFieldFiberTags_definable A idx)
    (idx.symm ∘ A.select) (baseRVZero (M := M₀) S)
    (fun p t ht => ((topFieldFiberTags_mem A idx p t).mp ht).2) finite sat
  refine ⟨b, fun p => ⟨hb p, ?_, ?_, ?_⟩⟩
  · intro t
    constructor
    · intro ht
      exact ⟨rvTupleAssignment (fun _ => t .rv (idx.symm j)),
        (relativeProjectionGraph_iff ..).2 ⟨ht, rfl⟩⟩
    · rintro ⟨w, hw⟩
      exact ((relativeProjectionGraph_iff ..).1 hw).1
  · intro t w w' hw hw'
    have h := ((relativeProjectionGraph_iff ..).1 hw).2.trans
      ((relativeProjectionGraph_iff ..).1 hw').2.symm
    funext s i
    cases s
    · exact i.elim
    · exact congrFun h i
  · intro t w hw
    obtain ⟨ht, rfl'⟩ := (relativeProjectionGraph_iff ..).1 hw
    rw [rfl']
    exact nz _ ((topFieldFiberTags_mem A idx p t).mp ht).1

/-- The realized measured row has the carrier and form of the selected top component. -/
theorem measuredFieldRow_isomorphic (A : Fam n k) (idx : Fin r ≃ A.tags)
    (j : A.tags) (nz : ∀ p ∈ A.carrier, p.2 j ≠ 0)
    (b : ℕ) (a : Fin n → K) (v : (measuredFieldRow A idx j b).valid (fieldTupleAssignment a))
    (I : RVAlgebraInputs (baseAt S a)) :
    ((measuredFieldRow A idx j b).realize (fieldTupleAssignment a) v).Isomorphic
      (retainedFiberComponent A a idx j nz k) := by
  let p : SortedAssignment Z W := fieldTupleAssignment a
  let F := measuredFieldRow A idx j b
  let U := F.realize p v
  let Q := retainedFiberLe A a idx
  have he (t : Fin r → RV0 O) : t ∈ U.carrier ↔ t ∈ Q.degreeSet k := by
    refine (topFieldFiberTags_mem A idx p (rvTupleAssignment t)).trans
      (Iff.trans ?_ (mem_top_degree_iff Q (t := t)).symm)
    exact
      ⟨fun ⟨ht, hn⟩ => ⟨ht, hn⟩, fun ⟨ht, hn⟩ => ⟨ht, hn⟩⟩
  refine MuRVObject.isomorphic_of_reindex I.laws I.sat U _ (Equiv.refl _) he 1 ?_ ?_
  · intro t
    let y : (Q.component k).carrier := ⟨t.val, (he _).mp t.property⟩
    have h := relativeTagLabel_in_graph (M := M₀) p v.1
      (⟨t.val, t.property⟩ : relativeTagSet p F.labels.data.tags)
    exact (top_label_eq Q y).trans ((relativeProjectionGraph_iff ..).mp h).2.symm
  · intro t
    have h := ((relativeProjectionGraph_iff ..).mp (F.realize_form_graph p v t)).2
    rw [residueRV_sign_one]
    change U.form t = t.val (idx.symm j) * (1 : RV0 O)
    exact (congrFun h 0).trans (mul_one (M := RV0 O) _).symm

end RetainedFieldFamily

/-- The nonzero part of the prepared history, glued to the measured top-field tags,
is the carrier of the top terminal component. -/
theorem prepared_measuredFieldRow_carrier {h : ℕ}
    (I : UnaryFieldwiseHypotheses O hO.out P S)
    (A : Fam 1 k) (idx : Fin r ≃ A.tags) (j : A.tags) (bound : ℕ)
    (cs : List (S.carrier .vf)) (e : Fin h ≃ HistoryIndex cs.length)
    (D : Set (fieldAssignment 1 Z)) (hD : SortedDefinableOver M₀ S.carrier D)
    (contains : ∀ p u, appendAssignments p u ∈ A.fieldFiberTags idx → p ∈ D)
    (same : let H := (UnaryPreparation.regularize (O := O)).prepare Subtype.val cs
      ∀ x y t, H.label x = H.label y →
        (((fun _ => x), t) ∈ A.carrier ↔ ((fun _ => y), t) ∈ A.carrier)) :
    let H := HeadContractionData.ofUnaryCenters O hO.out P S A cs I.minusOne I.minusOne_realizes
      I.fieldTerms I.fieldTerms_realize same
    let order := preparedHeadTagOrder O hO.out P S A idx cs e
    let F := (RetainedFieldFamily.measuredFieldRow A idx j bound).descend
      (preparedHistoryRelation_definable O hO.out P S cs e I.fieldTerms I.minusOne
        I.minusOne_realizes I.fieldTerms_realize hD)
    let history := {t ∈ preparedHistoryLabels O hO.out P S cs e D | t (e.symm (lastIndex cs.length)) ≠ 0}
    (retainedTerminalLe H.target order).degreeSet (k + 1) = gluedRVTags history F.labels.data.tags := by
  intro H order F history
  ext t
  let a : Fin h → RV0 O := t ∘ rvHead
  let u : Fin r → RV0 O := t ∘ rvTail
  let tags := t ∘ order.symm
  let T := (UnaryPreparation.regularize (O := O)).prepare Subtype.val cs
  let Q := retainedTerminalLe H.target order
  have head : tags ∘ Sum.inl = a ∘ e.symm := by
    funext i
    rfl
  have tail : tags ∘ Sum.inr = u ∘ idx.symm := by
    funext i
    rfl
  have terminal :
      t ∈ Q.carrier ↔ ∃ x, (((fun _ => x), u ∘ idx.symm) ∈ A.carrier) ∧
        T.label x = decodeHistory O cs.length (a ∘ e.symm) := by
    change (∃ x, (Fin.cons x Fin.elim0, tags ∘ Sum.inr) ∈ A.carrier ∧
      T.label x = decodeHistory O cs.length (tags ∘ Sum.inl)) ↔ _
    have coords (x : K) : (Fin.cons x (Fin.elim0 : Fin 0 → K)) = fun _ => x :=
      funext fun i => Fin.eq_zero i ▸ rfl
    simp only [coords, head, tail]
  have old (i : Fin k) (ht : t ∈ Q.carrier) :
      Q.label ⟨t, ht⟩ (Fin.castSucc i) = u (idx.symm (A.select i)) := by
    change tags (Fin.lastCases (.inl (lastIndex cs.length)) (Sum.inr ∘ A.select) (Fin.castSucc i)) = _
    rw [Fin.lastCases_castSucc]
    exact congrFun tail (A.select i)
  have lead (ht : t ∈ Q.carrier) : Q.label ⟨t, ht⟩ (Fin.last k) = a (e.symm (lastIndex cs.length)) := by
    change tags (Fin.lastCases (.inl (lastIndex cs.length)) (Sum.inr ∘ A.select) (Fin.last k)) = _
    rw [Fin.lastCases_last]
    exact congrFun head (lastIndex cs.length)
  change t ∈ Q.degreeSet (k + 1) ↔ a ∈ history ∧
    appendAssignments (rvTupleAssignment a) (rvTupleAssignment u) ∈ descendFiberScheme
      (preparedHistoryRelation O hO.out P S cs e D) (RetainedFieldFamily.topFieldFiberTags A idx)
  refine (mem_top_degree_iff Q (t := t)).trans ?_
  constructor
  · rintro ⟨ht, nz⟩
    obtain ⟨x, hx, hist⟩ := terminal.mp ht
    let p : fieldAssignment 1 Z := fieldTupleAssignment (fun _ => x)
    have hp := contains p (rvTupleAssignment u) hx
    exact ⟨⟨⟨p, hp, hist⟩, lead ht ▸ nz (Fin.last k)⟩, p, ⟨hp, hist⟩,
      (RetainedFieldFamily.topFieldFiberTags_mem A idx p (rvTupleAssignment u)).mpr
        ⟨hx, fun i => fun he => nz (Fin.castSucc i) ((old i ht).trans he)⟩⟩
  · rintro ⟨⟨_, nz⟩, p, ⟨_, hist⟩, hu⟩
    obtain ⟨hp, oldNZ⟩ := (RetainedFieldFamily.topFieldFiberTags_mem A idx p
      (rvTupleAssignment u)).mp hu
    have eq : (fun _ : Fin 1 => p .vf 0) = p .vf := funext fun i => Fin.eq_zero i ▸ rfl
    have ht := terminal.mpr ⟨p .vf 0, eq.symm ▸ hp, hist⟩
    exact ⟨ht, Fin.lastCases ((lead ht).symm ▸ nz) (fun i => (old i ht).symm ▸ oldNZ i)⟩

/-- Read the prepared leading term before the old head-start labels. -/
@[expose] def preparedHeadReadingOrder (k : ℕ) : Fin (k + 1) ≃ Fin (1 + k) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin k) (Fin 1)).trans finSumFinEquiv)

/-- The glued top row of the prepared history has the same labels and form as its top terminal
component, with the new leading term read first. -/
theorem prepared_measuredFieldRow_isomorphic {h : ℕ}
    (I : ContractionComparisonInputs S)
    (A : Fam 1 k) (idx : Fin r ≃ A.tags) (j : A.tags) (nz : ∀ p ∈ A.carrier, p.2 j ≠ 0)
    (bound : ℕ) (cs : List (S.carrier .vf)) (e : Fin h ≃ HistoryIndex cs.length)
    (D : Set (fieldAssignment 1 Z)) (hD : SortedDefinableOver M₀ S.carrier D)
    (contains : ∀ p u, appendAssignments p u ∈ A.fieldFiberTags idx → p ∈ D)
    (same : let H := (UnaryPreparation.regularize (O := O)).prepare Subtype.val cs
      ∀ x y t, H.label x = H.label y →
        (((fun _ => x), t) ∈ A.carrier ↔ ((fun _ => y), t) ∈ A.carrier))
    (J : MuRVIndex S h 1)
    (index : J.labels = {t ∈ preparedHistoryLabels O hO.out P S cs e D |
      t (e.symm (lastIndex cs.length)) ≠ 0})
    (sel : J.select 0 = e.symm (lastIndex cs.length)) :
    let Iu := I.unaryFieldwise
    let H := HeadContractionData.ofUnaryCenters O hO.out P S A cs Iu.minusOne Iu.minusOne_realizes
      Iu.fieldTerms Iu.fieldTerms_realize same
    let order := preparedHeadTagOrder O hO.out P S A idx cs e
    let F := (RetainedFieldFamily.measuredFieldRow A idx j bound).descend
      (preparedHistoryRelation_definable O hO.out P S cs e Iu.fieldTerms Iu.minusOne
        Iu.minusOne_realizes Iu.fieldTerms_realize hD)
    ∀ G : GluedMuRVObject J F,
      ∃ hnz : ∀ p ∈ H.target.carrier, p.2 (.inr j) ≠ 0,
        G.obj.Isomorphic ((retainedTerminalComponent H.target order (.inr j) hnz).relabel
          (preparedHeadReadingOrder k)) := by
  intro Iu H order F G
  have hnonzero : ∀ p ∈ H.target.carrier, p.2 (.inr j) ≠ 0 := by
    intro p hp
    obtain ⟨x, hx, _⟩ := hp
    exact nz (Fin.cons x p.1, p.2 ∘ Sum.inr) hx
  refine ⟨hnonzero, ?_⟩
  let Q := retainedTerminalLe H.target order
  let V := retainedTerminalComponent H.target order (.inr j) hnonzero
  have hcarrier : Q.degreeSet (k + 1) = gluedRVTags J.labels F.labels.data.tags :=
    index.symm ▸ prepared_measuredFieldRow_carrier Iu A idx j bound cs e D hD contains same
  let ren : Fin V.arity ≃ Fin G.obj.arity := finCongr G.arity_eq.symm
  have mem (x : Fin G.obj.arity → RV0 O) : x ∈ G.obj.carrier ↔ x ∘ ren ∈ V.carrier := by
    have eq : (x ∘ ren) ∘ Fin.cast G.arity_eq = x := funext fun i => congrArg x (Fin.ext rfl)
    change _ ↔ x ∘ ren ∈ Q.degreeSet (k + 1)
    exact (eq ▸ G.carrier_iff (x ∘ ren)).trans
      (Iff.of_eq (congrArg ((x ∘ ren) ∈ ·) hcarrier.symm))
  refine MuRVObject.isomorphic_of_reindex I.algebra.laws I.algebra.sat G.obj
    (V.relabel (preparedHeadReadingOrder k)) ren mem 1 ?_ ?_
  · intro x
    let y : (Q.component (k + 1)).carrier := ⟨x.val ∘ ren, (mem _).mp x.property⟩
    have head : G.obj.label x (Fin.castAdd k 0) = (x.val ∘ ren ∘ order.symm) (.inl (lastIndex cs.length)) := by
      have eq := congrFun (G.label_index x) 0
      change G.obj.label x (Fin.castAdd k 0) = G.index x (J.select 0) at eq
      rw [eq, sel]
      rfl
    have tail (i : Fin k) : G.obj.label x (Fin.natAdd 1 i) =
        (x.val ∘ ren ∘ order.symm) (.inr (A.select i)) := by
      obtain ⟨p, _, row⟩ := G.label_tail_mem x
      exact congrFun ((relativeProjectionGraph_iff ..).mp row).2 i
    have hlabels : G.obj.label x ∘ preparedHeadReadingOrder k =
        (Q.component (k + 1)).label y := by
      rw [top_label_eq Q y]
      funext i
      refine Fin.lastCases ?_ (fun q => ?_) i
      · have hl : preparedHeadReadingOrder k (Fin.last k) = Fin.castAdd k 0 := by
          change preparedHeadReadingOrder k (finSumFinEquiv (Sum.inr (0 : Fin 1))) = _
          simp [preparedHeadReadingOrder]
        change G.obj.label x (preparedHeadReadingOrder k (Fin.last k)) =
          (x.val ∘ ren ∘ order.symm)
            (Fin.lastCases (.inl (lastIndex cs.length)) (Sum.inr ∘ A.select) (Fin.last k))
        rwa [hl, Fin.lastCases_last]
      · have hl : preparedHeadReadingOrder k (Fin.castSucc q) = Fin.natAdd 1 q := by
          change preparedHeadReadingOrder k (finSumFinEquiv (Sum.inl q : Fin k ⊕ Fin 1)) = _
          simp [preparedHeadReadingOrder]
        change G.obj.label x (preparedHeadReadingOrder k (Fin.castSucc q)) =
          (x.val ∘ ren ∘ order.symm)
            (Fin.lastCases (.inl (lastIndex cs.length)) (Sum.inr ∘ A.select) (Fin.castSucc q))
        rw [hl, Fin.lastCases_castSucc]
        exact tail q
    exact funext fun i =>
      (congrFun hlabels ((preparedHeadReadingOrder k).symm i)).symm.trans
        (congrArg (G.obj.label x) ((preparedHeadReadingOrder k).apply_symm_apply i))
  · intro x
    obtain ⟨p, _, row⟩ := G.form_mem x
    have eq := congrFun ((relativeProjectionGraph_iff ..).mp row).2 0
    rw [residueRV_sign_one]
    change G.obj.form x = (x.val ∘ ren ∘ order.symm) (.inr j) * (1 : RV0 O)
    exact eq.trans (mul_one (M := RV0 O) _).symm

/-- Distinct histories with the same retained coordinates can be put on distinct definable pieces. -/
theorem relativeRVIndex_exists_injective_partition {h d : ℕ} (I : RVRegularityInputs S)
    (J : RelativeRVIndex (X := Z) M₀ S h d) :
    ∃ (q : ℕ) (pieces : Fin q → Set (Fin h → RV0 O)),
      (∀ i, isRVSet M₀ S (pieces i)) ∧ Pairwise (fun i i' => Disjoint (pieces i) (pieces i')) ∧
      (⋃ i, pieces i) = J.labels ∧
      ∀ i, Set.InjOn (fun t => t ∘ J.select) (pieces i) := by
  let U : RVObject M₀ S d :=
    { arity := h
      carrier := J.labels
      definable := J.definable
      label := fun x => x.val ∘ J.select
      graph := rvGraph_comp_coords (fun x => x.val) (definable_identity_label M₀ S J.definable) J.select
      nonzero := fun x => J.active x.val x.property
      finiteFibers := fun v => (J.finite v).preimage Subtype.val_injective.injOn |>.subset
        (fun x hx => ⟨x.property, hx⟩) }
  let _ := rvLinearOrder O hO.out
  let lt (a b : Fin h → RV0 O) := toLex a < toLex b
  have hlt := canonical_lex_definable (J := L) O hO.out P S (n := h)
  obtain ⟨q, disjoint, covers⟩ := U.tag_partition lt (fun D hD hanti hne => I.sat D hD hanti hne)
  refine ⟨q, fun i => U.tagPiece lt i.val, fun i => U.tagPiece_definable lt hlt i.val,
    disjoint, covers, ?_⟩
  intro i a ha b hb he
  exact congrArg Subtype.val (U.tagPiece_injective lt (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
    (fun a b hne => lt_or_gt_of_ne (fun eq => hne (toLex.injective eq))) i.val
    (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) he)

/-- Prepare the path tests together with the two full carriers. Lower-degree rows can affect
the preparation of the carrier even though only the top-degree rows enter the comparison. -/
theorem prepare_measured_witness_cover {ι : Type u} {k : ℕ}
    (I : UnaryFieldwiseHypotheses O hO.out P S)
    (A B : Fam 1 k) (eA : Fin r ≃ A.tags) {s : ℕ} (eB : Fin s ≃ B.tags)
    (D : Set (fieldAssignment 1 Z)) (hD : SortedDefinableOver M₀ S.carrier D)
    (valid : ι → fieldAssignment 1 Z → Prop)
    (hvalid : ∀ i, SortedDefinableOver M₀ S.carrier {p | valid i p})
    (tests : ι → List (RelativeRVTest M₀ S (MixedVariables 1 Empty)))
    (cover : ∀ p ∈ D, ∃ i, valid i p)
    (baseA : ∀ p t, appendAssignments p t ∈ A.fieldFiberTags eA → p ∈ D)
    (baseB : ∀ p t, appendAssignments p t ∈ B.fieldFiberTags eB → p ∈ D) :
    ∃ (C : Finset ι) (pieces : {i // i ∈ C} → Set (fieldAssignment 1 Z))
      (centers : List (S.carrier .vf)),
      let H := (UnaryPreparation.regularize (O := O)).prepare Subtype.val centers
      (∀ i, SortedDefinableOver M₀ S.carrier (pieces i)) ∧
      (∀ i p, p ∈ pieces i → valid i.val p) ∧
      Pairwise (fun i j => Disjoint (pieces i) (pieces j)) ∧ (⋃ i, pieces i) = D ∧
      (∀ i (p p' : fieldAssignment 1 Z), H.label (p .vf 0) = H.label (p' .vf 0) →
        (p ∈ pieces i ↔ p' ∈ pieces i) ∧ RelativeRVTest.Agree (tests i.val) p p') ∧
      (∀ x y t, H.label x = H.label y →
        (((fun _ => x), t) ∈ A.carrier ↔ ((fun _ => y), t) ∈ A.carrier)) ∧
      (∀ x y t, H.label x = H.label y →
        (((fun _ => x), t) ∈ B.carrier ↔ ((fun _ => y), t) ∈ B.carrier)) := by
  let tA := RelativeRVTest.ofSet (A.fieldFiberTags_definable eA)
  let tB := RelativeRVTest.ofSet (B.fieldFiberTags_definable eB)
  obtain ⟨C, pieces, centers, defPieces, pathValid, disj, exhaustive, agrees⟩ :=
    prepare_relative_witness_cover I D hD valid hvalid (fun i => tA :: tB :: tests i) cover
  let H := (UnaryPreparation.regularize (O := O)).prepare Subtype.val centers
  have constant {m : ℕ} (U : Fam 1 k) (e : Fin m ≃ U.tags)
      (base : ∀ p t, appendAssignments p t ∈ U.fieldFiberTags e → p ∈ D)
      (test : ∀ i : {i // i ∈ C}, RelativeRVTest.ofSet (U.fieldFiberTags_definable e) ∈
        tA :: tB :: tests i.val) :
      ∀ x y t, H.label x = H.label y →
        (((fun _ => x), t) ∈ U.carrier ↔ ((fun _ => y), t) ∈ U.carrier) := by
    intro x y t h
    let p (z : K) : fieldAssignment 1 Z := fieldTupleAssignment (fun _ => z)
    let u : SortedAssignment Z (R m) := rvTupleAssignment (t ∘ e)
    have coords : (t ∘ e) ∘ e.symm = t :=
      funext fun i => congrArg t (e.apply_symm_apply i)
    have mem (z : K) : appendAssignments (p z) u ∈ U.fieldFiberTags e ↔
        ((fun _ => z), t) ∈ U.carrier := by
      change ((fun _ => z), (t ∘ e) ∘ e.symm) ∈ U.carrier ↔ _
      rw [coords]
    have transport (z w : K) (hz : H.label z = H.label w) (hm : ((fun _ => z), t) ∈ U.carrier) :
        ((fun _ => w), t) ∈ U.carrier := by
      have ht := (mem z).mpr hm
      obtain ⟨i, _⟩ := mem_iUnion.mp (exhaustive.symm ▸ base _ _ ht)
      exact (mem w).mp (((agrees i (p z) (p w) hz).2 _ (test i) u).mp ht)
    exact ⟨transport x y h, transport y x h.symm⟩
  refine ⟨C, pieces, centers, defPieces, pathValid, disj, exhaustive, ?_,
    constant A eA baseA (fun _ => List.mem_cons_self ..),
    constant B eB baseB (fun _ => List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
  intro i p p' h
  exact ⟨(agrees i p p' h).1,
    fun T ht => (agrees i p p' h).2 T (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))⟩

end

/-! ### Identifying the terminal component with the gluing over its old head-start labels -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "RV" => RV0 O
local notation "Fam" => RetainedFieldFamily M₀ S

variable {k r s : ℕ}

/-- The old labels that occur in the full-support terminal component. -/
@[expose] def terminalHeadSupport (U : Fam 0 (k + 1)) (e : Fin r ≃ U.tags) :
    Set (Fin k → RV) :=
  (fun t => t ∘ U.terminalOldHead e) '' (retainedTerminalLe U e).degreeSet (k + 1)

theorem terminalHeadSupport_definable (U : Fam 0 (k + 1)) (e : Fin r ≃ U.tags) :
    isRVSet M₀ S (terminalHeadSupport U e) := by
  let Q := retainedTerminalLe U e
  let f (x : Q.degreeSet (k + 1)) := x.val ∘ U.terminalOldHead e
  have h := (Q.component (k + 1)).definable
  have hd := definable_range_of_rvGraph (X := Z) f
    (rvGraph_comp_coords (fun x : Q.degreeSet (k + 1) => x.val)
      (definable_identity_label M₀ S h) (U.terminalOldHead e))
  have eq : terminalHeadSupport U e = range f := by
    ext b
    exact ⟨fun ⟨t, ht, he⟩ => ⟨⟨t, ht⟩, he⟩, fun ⟨t, he⟩ => ⟨t.val, t.property, he⟩⟩
  exact eq.symm ▸ hd

/-- Index the unary rows by the old structural labels themselves. -/
@[expose] def terminalHeadIndex {D : Set (Fin k → RV)} (hd : isRVSet M₀ S D)
    (hnz : ∀ b ∈ D, ∀ i, b i ≠ 0) : MuRVIndex S k k where
  labels := D
  definable := hd
  select := id
  active := hnz
  finite b := (finite_singleton b).subset fun _ h => h.2

theorem terminalHeadSupport_nonzero (U : Fam 0 (k + 1)) (e : Fin r ≃ U.tags)
    (b : Fin k → RV) (hb : b ∈ terminalHeadSupport U e) (i : Fin k) : b i ≠ 0 := by
  obtain ⟨t, ht, rfl⟩ := hb
  exact ((mem_top_degree_iff (retainedTerminalLe U e)).mp ht).2 (Fin.castSucc i)

theorem terminalHeadSupport_doublyBounded (U : Fam 0 (k + 1)) (e : Fin r ≃ U.tags)
    (hU : IsDoublyBoundedRV O (Prod.snd '' U.carrier)) :
    IsDoublyBoundedRV O (terminalHeadSupport U e) := by
  obtain ⟨δ, hδ, h⟩ := (isDoublyBoundedRV_iff _).mp hU
  refine (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, ?_⟩
  rintro _ ⟨t, ht, rfl⟩ i
  have hm : (Fin.elim0, t ∘ e.symm) ∈ U.carrier := ht.1
  exact h (t ∘ e.symm) ⟨_, hm, rfl⟩ (U.select (Fin.castSucc i))

/-- Use all old labels from both endpoints in the same gluing. -/
@[expose] def unaryTerminalIndex (U V : Fam 0 (k + 1)) (e : Fin r ≃ U.tags)
    (f : Fin s ≃ V.tags) : MuRVIndex S k k := by
  let D := terminalHeadSupport U e ∪ terminalHeadSupport V f
  have hD : isRVSet M₀ S D := by
    unfold isRVSet
    exact (terminalHeadSupport_definable U e).union (terminalHeadSupport_definable V f)
  exact terminalHeadIndex hD (fun b hb i => hb.elim (fun h => terminalHeadSupport_nonzero U e b h i)
    (fun h => terminalHeadSupport_nonzero V f b h i))

theorem unaryTerminalIndex_doublyBounded (U V : Fam 0 (k + 1)) (e : Fin r ≃ U.tags)
    (f : Fin s ≃ V.tags) (hU : IsDoublyBoundedRV O (Prod.snd '' U.carrier))
    (hV : IsDoublyBoundedRV O (Prod.snd '' V.carrier)) :
    IsDoublyBoundedRV O (unaryTerminalIndex U V e f).labels := by
  obtain ⟨δ, hδ, h⟩ := (isDoublyBoundedRV_iff _).mp (terminalHeadSupport_doublyBounded U e hU)
  obtain ⟨ε, hε, h'⟩ := (isDoublyBoundedRV_iff _).mp (terminalHeadSupport_doublyBounded V f hV)
  have hn := (lt_min (zero_lt_iff.mpr hδ) (zero_lt_iff.mpr hε)).ne'
  refine (isDoublyBoundedRV_iff _).mpr ⟨min δ ε, hn, fun t ht i => ?_⟩
  have bound (a : O.ValueGroup) (ha : a ≠ 0) (he : min δ ε ≤ a)
      (hb : a ≤ unsignedValue O (t i) ∧ unsignedValue O (t i) ≤ a⁻¹) :
      min δ ε ≤ unsignedValue O (t i) ∧ unsignedValue O (t i) ≤ (min δ ε)⁻¹ :=
    ⟨he.trans hb.1, hb.2.trans (inv_le_inv₀ (zero_lt_iff.mpr ha) (zero_lt_iff.mpr hn) |>.mpr he)⟩
  change t ∈ terminalHeadSupport U e ∪ terminalHeadSupport V f at ht
  exact ht.elim (fun ht => bound δ hδ (min_le_left _ _) (h t ht i))
    (fun ht => bound ε hε (min_le_right _ _) (h' t ht i))

/-- The extra index coordinates in the glued object repeat coordinates already present in the
terminal tags. Dropping these repeated coordinates gives the measured terminal object. -/
theorem glued_unaryTerminalFiber_isomorphic (I : RVAlgebraInputs S)
    (U : Fam 0 (k + 1)) (e : Fin r ≃ U.tags) (j : U.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) (bound : ℕ)
    {J : MuRVIndex S k k} (sel : J.select = id)
    (covers : terminalHeadSupport U e ⊆ J.labels)
    (G : GluedMuRVObject J (unaryTerminalFiberScheme U e j bound)) :
    G.obj.Isomorphic (retainedTerminalComponent U e j nz) := by
  let Q := retainedTerminalLe U e
  let V := retainedTerminalComponent U e j nz
  let old := U.terminalOldHead e
  let lead := U.terminalNewLead e
  have ht (t : Fin r → RV) : t ∈ V.carrier ↔
      t ∈ U.terminalLabels e ∧ (∀ i, t (old i) ≠ 0) ∧ t lead ≠ 0 := by
    refine (mem_top_degree_iff Q).trans ?_
    exact ⟨fun ⟨h, h₀⟩ => ⟨h, (fun i => h₀ (Fin.castSucc i)), h₀ (Fin.last k)⟩,
      fun ⟨h, ho, hl⟩ => ⟨h, Fin.lastCases hl ho⟩⟩
  have hr (b : Fin k → RV) (t : Fin r → RV) :
      appendAssignments (rvTupleAssignment (X := Z) b) (rvTupleAssignment t) ∈
        (unaryTerminalFiberScheme U e j bound).labels.data.tags ↔
      (t ∈ U.terminalLabels e ∧ t ∘ old = b) ∧ t lead ≠ 0 := Iff.rfl
  have supported (x : G.obj.carrier) : G.tail x ∈ V.carrier := by
    obtain ⟨⟨hm, he⟩, hl⟩ := (hr _ _).mp (G.tail_mem x)
    refine (ht _).mpr ⟨hm, ?_, hl⟩
    intro i
    rw [show G.tail x (old i) = G.index x i from congrFun he i]
    have ha := J.active _ (G.index_mem x) i
    change G.index x (J.select i) ≠ (0 : RV) at ha
    simpa only [sel, id_eq] using ha
  let f (x : G.obj.carrier) : V.carrier := ⟨G.tail x, supported x⟩
  let g : G.obj.carrier ≃ V.carrier := Equiv.ofBijective f (by
    constructor
    · intro x y h
      have he : G.tail x = G.tail y := congrArg Subtype.val h
      apply G.point_injective _ he
      rw [← ((hr _ _).mp (G.tail_mem x)).1.2, ← ((hr _ _).mp (G.tail_mem y)).1.2, he]
    · intro y
      obtain ⟨hm, _, hl⟩ := (ht _).mp y.property
      have hb : y.val ∘ old ∈ J.labels := covers ⟨y.val, y.property, rfl⟩
      let hx := (hr _ _).mpr ⟨⟨hm, rfl⟩, hl⟩
      exact ⟨G.point (y.val ∘ old) y.val hb hx, Subtype.ext (G.tail_point _ _ hb hx)⟩)
  have hg : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := Z) (fun x : G.obj.carrier => (g x).val)) := by
    have hh := rvGraph_comp_coords (fun x : G.obj.carrier => x.val)
      (definable_identity_label M₀ S G.obj.definable)
      (Fin.cast G.arity_eq.symm ∘ rvTail (a := k))
    exact hh
  refine rvHom_of_perm I.laws I.sat G.obj V g hg 1 ?_ ?_
  · intro x
    change (Q.component (k + 1)).label (g x) = G.obj.label x
    refine (top_label_eq Q (g x)).trans (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun q => ?_) i
    · have he := ((relativeProjectionGraph_iff ..).mp (G.label_tail_mem x)).2
      exact (congrFun he (0 : Fin 1)).symm
    · have he := ((hr _ _).mp (G.tail_mem x)).1.2
      have hlabel := congrFun (G.label_index x) q
      change G.obj.label x (Fin.castSucc q) = G.index x (J.select q) at hlabel
      rw [sel] at hlabel
      exact (congrFun he q).trans hlabel.symm
  · intro x
    rw [residueRV_sign_one]
    let w : RV := G.tail x (e.symm j)
    change G.obj.form x = w * (1 : RV)
    exact (congrFun ((relativeProjectionGraph_iff ..).mp (G.form_mem x)).2 0).trans
      (mul_one w).symm

/-- Undo the common reading order used to glue the terminal objects. -/
theorem isp_of_relabel_equiv (I : RVAlgebraInputs S) (neg : rv O (-1) ∈ S.carrier .rv)
    {a b : ℕ} (e : Fin a ≃ Fin b) {U V : MuRVObject M₀ S a}
    (h : Isp (U.relabel e) (V.relabel e)) : Isp U V := by
  have eq : a = b := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst b
  have iso (X : MuRVObject M₀ S a) : ((X.relabel e).relabel e.symm).Isomorphic X := by
    refine MuRVObject.isomorphic_of_reindex I.laws I.sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1 ?_ ?_
    · intro t
      funext i
      change X.label t i = X.label t (e.symm (e i))
      rw [e.symm_apply_apply]
    · intro t
      rw [residueRV_sign_one]
      exact (mul_one (X.form t)).symm
  exact corollary_5_7 I (GradedScissors.lpcls_eq_of_iso (iso U))
    (GradedScissors.lpcls_eq_of_iso (iso V)) (isp_relabel_perm I neg e.symm h)

end

end IntegrationTCVF.Section5

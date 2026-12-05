module

public import TCVFSection5.Lemma516FinalSameSource
public import TCVFSection5.Lemma524SlicesAndTags
public import TCVFSection5.Lemma524Translation
public import TCVFSection5.Lemma516FinalComparison
import all TCVFSection5.Lemma516Bookends
import all TCVFSection5.Lemma516PathSchemes
import all TCVFSection5.ContractionComparison
import all TCVFSection5.Lemma516FinalSameSource
import all TCVFSection5.Lemma524SlicesAndTags
import all TCVFSection5.Lemma514Preparation
import all TCVFSection4.FormGraph
import all TCVFSection5.Lemma516FinalBases

/-!
# Contractions with fixed initial labels

Glue plane terminal fibers over the initial RV labels and restrict pseudo and proper heads to a
fixed tuple of those labels. For proper runs the plane comparisons propagate through the common
tail.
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

/-! ## Plane terminal fibers and gluing -/

section

local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Z" => CanonicalSort O
local notation "R" h => RVVariables (Fin h)
local notation "RV" => RV0 O

variable {k r s : ℕ}

section TerminalRows

@[expose] def planeOldSelect (U : Fam 0 (k + 2)) (idx : Fin r ≃ U.tags) :
    Fin k → Fin r := U.terminalSelect idx ∘ Fin.castAdd 2
@[expose] def planeNewSelect (U : Fam 0 (k + 2)) (idx : Fin r ≃ U.tags) :
    Fin 2 → Fin r := U.terminalSelect idx ∘ Fin.natAdd k

@[expose] def planeRowTags (U : Fam 0 (k + 2)) (idx : Fin r ≃ U.tags) :
    Set (SortedAssignment Z (SumVariables (R k) (R r))) :=
  {p | p .rv ∘ Sum.inr ∈ U.terminalLabels idx ∧
    (p .rv ∘ Sum.inr) ∘ planeOldSelect U idx = p .rv ∘ Sum.inl ∧
    ∀ i, p .rv (.inr (planeNewSelect U idx i)) ≠ 0}

theorem planeRowTags_definable (U : Fam 0 (k + 2)) (idx : Fin r ≃ U.tags) :
    SortedDefinableOver M₀ S.carrier (planeRowTags U idx) := by
  let W := SumVariables (R k) (R r)
  have d := (U.terminalLabels_definable idx).pullback_relabel (fun z : TCsort => Sum.inr (α := (R k) z))
  have eqs := SortedDefinableOver.iInter (fun i : Fin k => SortedDefinableOver.coordinate_eq
    (M := M₀) (A := S.carrier) (Var := W) .rv (.inr (planeOldSelect U idx i)) (.inl i))
  have nz := SortedDefinableOver.iInter (fun i : Fin 2 =>
    (SortedDefinableOver.coordinate_eq_parameter (M := M₀) (Var := W) .rv
      (.inr (planeNewSelect U idx i)) (baseRVZero S)).compl)
  convert d.inter (eqs.inter nz) using 1
  ext p
  simp only [planeRowTags, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
  exact and_congr_right (fun _ => and_congr_left' ⟨congrFun, funext⟩)

@[expose] def planeTerminalScheme (U : Fam 0 (k + 2)) (idx : Fin r ≃ U.tags)
    (j : U.tags) (bound : ℕ) : RelativeMuRVObjectScheme S (R k) where
  labels := RelativeRVObjectScheme.ofProjection (planeRowTags_definable U idx) (planeNewSelect U idx) bound
  weights := relativeProjectionGraph (planeRowTags U idx) (fun _ : Fin 1 => idx.symm j)
  weights_definable := relativeProjectionGraph_definable (planeRowTags_definable U idx) _

/-- Definability and finiteness of the terminal family give one uniform row bound. -/
theorem planeTerminalScheme_exists_bound (U : Fam 0 (k + 2)) (idx : Fin r ≃ U.tags)
    (I : ContractionComparisonInputs S) (j : U.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) :
    ∃ b, ∀ p, (planeTerminalScheme U idx j b).valid p := by
  have hFin (p : SortedAssignment Z (R k)) (v : SortedAssignment Z (R 2)) :
      {t : SortedAssignment Z (R r) | appendAssignments p t ∈ planeRowTags U idx ∧
        ∀ i : Fin 2, t .rv (planeNewSelect U idx i) = v .rv i}.Finite := by
    have hinj : Function.Injective (fun t : SortedAssignment Z (R r) => t .rv) := by
      intro a b he
      funext z i
      cases z with
      | vf => exact i.elim
      | rv => exact congrFun he i
    refine ((U.terminalLabels_finite idx (Fin.append (p .rv) (v .rv))).preimage hinj.injOn).subset ?_
    rintro t ⟨⟨ht, hOld, _⟩, hNew⟩
    refine ⟨ht, funext fun i => ?_⟩
    induction i using Fin.addCases with
    | left i => exact (congrFun hOld i).trans (Fin.append_left _ _ _).symm
    | right i => exact (hNew i).trans (Fin.append_right _ _ _).symm
  obtain ⟨b, hb⟩ := relative_projection_scheme_valid (planeRowTags_definable U idx)
    (planeNewSelect U idx) (baseRVZero S) (fun _ _ h i => h.2.2 i) (by
      intro p v
      exact (hFin p v).subset fun t ht => ⟨ht.1, congrFun ht.2.symm⟩) (saturation_sum_rv516 I k 2)
  refine ⟨b, fun p => ⟨hb p, ?_, ?_, ?_⟩⟩
  · intro t
    constructor
    · intro ht
      exact ⟨rvTupleAssignment (fun _ => t .rv (idx.symm j)),
        (relativeProjectionGraph_iff ..).2 ⟨ht, rfl⟩⟩
    · rintro ⟨w, hw⟩
      exact ((relativeProjectionGraph_iff ..).1 hw).1
  · intro t w w' hw hw'
    have he := ((relativeProjectionGraph_iff ..).1 hw).2.trans
      ((relativeProjectionGraph_iff ..).1 hw').2.symm
    funext z i
    cases z with
    | vf => exact i.elim
    | rv => exact congrFun he i
  · intro t w hw
    obtain ⟨ht, he⟩ := (relativeProjectionGraph_iff ..).1 hw
    rw [he]
    exact nz _ ht.1

/-- The top degree two of a terminal fiber, with its old selectors fixed. -/
@[expose] def planeTerminalFiber (U : Fam 0 (k + 2)) (idx : Fin r ≃ U.tags)
    (b : Fin k → RV) (j : U.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) : MuRVObject M₀ (S.adjoinRV (range b)) 2 := by
  let T := S.adjoinRV (range b)
  let D := {t ∈ U.terminalLabels idx | t ∘ planeOldSelect U idx = b ∧
    ∀ i, t (planeNewSelect U idx i) ≠ 0}
  have hOld : isRVSet M₀ T {t : Fin r → RV | t ∘ planeOldSelect U idx = b} := by
    convert isRVSet_iInter (fun i : Fin k => isRVSet_eq_param (S := T)
      (planeOldSelect U idx i) (b i) (S.subset_adjoinRV_rv _ (mem_range_self i))) using 1
    ext t
    simp only [mem_ofPred_eq, mem_iInter, funext_iff, Function.comp_apply]
  have hNew : isRVSet M₀ T {t : Fin r → RV | ∀ i, t (planeNewSelect U idx i) ≠ 0} := by
    simpa only [Set.compl_ofPred, Set.iInter_ofPred] using
      isRVSet_iInter (fun i : Fin 2 =>
        isRVSet_compl (isRVSet_eq_param (S := T) (planeNewSelect U idx i) 0 (baseRVZero T).property))
  have hD : isRVSet M₀ T D :=
    ((U.terminalLabels_definable idx).mono (S.subset_adjoinRV _)).inter (hOld.inter hNew)
  have hFin (v : Fin 2 → RV) : {t ∈ D | t ∘ planeNewSelect U idx = v}.Finite := by
    refine (U.terminalLabels_finite idx (Fin.append b v)).subset ?_
    rintro t ⟨⟨ht, ho, _⟩, hn⟩
    refine ⟨ht, funext fun i => ?_⟩
    induction i using Fin.addCases with
    | left i => exact (congrFun ho i).trans (Fin.append_left _ _ _).symm
    | right i => exact (congrFun hn i).trans (Fin.append_right _ _ _).symm
  let W : RVObject M₀ T 2 := projectedRVObject D (planeNewSelect U idx) hD (fun _ ht i => ht.2.2 i) hFin
  exact
    { toRVObject := W
      form := fun t => t.val (idx.symm j)
      form_ne_zero := fun t => nz (Fin.elim0, t.val ∘ idx.symm) t.property.1
      form_graph := rvGraph_comp_coords (fun t : W.carrier => t.val)
        (definable_identity_label M₀ T W.definable) (fun _ : Fin 1 => idx.symm j) }

end TerminalRows

section Gluing

@[expose] def planeHeadSupport (U : Fam 0 (k + 2)) (idx : Fin r ≃ U.tags) : Set (Fin k → RV) :=
  (fun t => t ∘ planeOldSelect U idx) '' (retainedTerminalLe U idx).degreeSet (k + 2)

theorem planeHeadSupport_definable (U : Fam 0 (k + 2)) (idx : Fin r ≃ U.tags) :
    isRVSet M₀ S (planeHeadSupport U idx) := by
  let Q := retainedTerminalLe U idx
  let f (x : Q.degreeSet (k + 2)) := x.val ∘ planeOldSelect U idx
  have hd := definable_range_of_rvGraph (X := Z) f
    (rvGraph_comp_coords (fun x : Q.degreeSet (k + 2) => x.val)
      (definable_identity_label M₀ S (Q.component (k + 2)).definable) (planeOldSelect U idx))
  have he : planeHeadSupport U idx = range f := by
    ext b
    exact ⟨fun ⟨t, ht, he⟩ => ⟨⟨t, ht⟩, he⟩, fun ⟨t, he⟩ => ⟨t.val, t.property, he⟩⟩
  exact he.symm ▸ hd

theorem planeHeadSupport_nonzero (U : Fam 0 (k + 2)) (idx : Fin r ≃ U.tags)
    (b : Fin k → RV) (hb : b ∈ planeHeadSupport U idx) (i : Fin k) :
    b i ≠ 0 := by
  obtain ⟨t, ht, rfl⟩ := hb
  exact ((mem_top_degree_iff (retainedTerminalLe U idx)).mp ht).2 (Fin.castAdd 2 i)

@[expose] def planeTerminalIndex (U V : Fam 0 (k + 2)) (idx : Fin r ≃ U.tags)
    (idx' : Fin s ≃ V.tags) : MuRVIndex S k k := by
  let D := planeHeadSupport U idx ∪ planeHeadSupport V idx'
  have hd : isRVSet M₀ S D := by
    unfold isRVSet
    exact (planeHeadSupport_definable U idx).union (planeHeadSupport_definable V idx')
  exact terminalHeadIndex hd (fun b hb i => hb.elim (fun h => planeHeadSupport_nonzero U idx b h i)
      (fun h => planeHeadSupport_nonzero V idx' b h i))

theorem glued_planeTerminalFiber_isomorphic (U : Fam 0 (k + 2)) (idx : Fin r ≃ U.tags)
    (I : RVAlgebraInputs S) (j : U.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) (bound : ℕ)
    {J : MuRVIndex S k k} (sel : J.select = id) (covers : planeHeadSupport U idx ⊆ J.labels)
    (G : GluedMuRVObject J (planeTerminalScheme U idx j bound)) :
    G.obj.Isomorphic (retainedTerminalComponent U idx j nz) := by
  let Q := retainedTerminalLe U idx
  let V := retainedTerminalComponent U idx j nz
  let old := planeOldSelect U idx
  let new := planeNewSelect U idx
  have ht (t : Fin r → RV) : t ∈ V.carrier ↔
      t ∈ U.terminalLabels idx ∧ (∀ i, t (old i) ≠ 0) ∧ ∀ i, t (new i) ≠ 0 := by
    refine (mem_top_degree_iff Q).trans ?_
    exact ⟨fun ⟨h, hn⟩ => ⟨h, fun i => hn (Fin.castAdd 2 i), fun i => hn (Fin.natAdd k i)⟩,
      fun ⟨h, ho, hn⟩ => ⟨h, Fin.addCases ho hn⟩⟩
  have hr (b : Fin k → RV) (t : Fin r → RV) :
      appendAssignments (rvTupleAssignment (X := Z) b) (rvTupleAssignment t) ∈
        (planeTerminalScheme U idx j bound).labels.data.tags ↔
      t ∈ U.terminalLabels idx ∧ t ∘ old = b ∧ ∀ i, t (new i) ≠ 0 := Iff.rfl
  have supported (x : G.obj.carrier) : G.tail x ∈ V.carrier := by
    obtain ⟨hm, he, hn⟩ := (hr _ _).mp (G.tail_mem x)
    refine (ht _).mpr ⟨hm, ?_, hn⟩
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
      rw [← ((hr _ _).mp (G.tail_mem x)).2.1, ← ((hr _ _).mp (G.tail_mem y)).2.1, he]
    · intro y
      obtain ⟨hm, _, hn⟩ := (ht _).mp y.property
      have hb : y.val ∘ old ∈ J.labels := covers ⟨y.val, y.property, rfl⟩
      let hx := (hr _ _).mpr ⟨hm, rfl, hn⟩
      exact ⟨G.point (y.val ∘ old) y.val hb hx, Subtype.ext (G.tail_point _ _ hb hx)⟩)
  have hg : SortedDefinableOver M₀ S.carrier (rvGraph (X := Z) (fun x : G.obj.carrier => (g x).val)) :=
    rvGraph_comp_coords (fun x : G.obj.carrier => x.val)
      (definable_identity_label M₀ S G.obj.definable)
      (Fin.cast G.arity_eq.symm ∘ rvTail (a := k))
  refine rvHom_of_perm I.laws I.sat G.obj V g hg 1 ?_ ?_
  · intro x
    refine (top_label_eq Q (g x)).trans (funext fun i => ?_)
    induction i using Fin.addCases with
    | left i =>
      have he := ((hr _ _).mp (G.tail_mem x)).2.1
      have hl := congrFun (G.label_index x) i
      change G.obj.label x (Fin.castAdd 2 i) = G.index x (J.select i) at hl
      rw [sel] at hl
      exact (congrFun he i).trans hl.symm
    | right i =>
      have he := ((relativeProjectionGraph_iff ..).mp (G.label_tail_mem x)).2
      exact (congrFun he i).symm
  · intro x
    rw [residueRV_sign_one]
    let w : RV := G.tail x (idx.symm j)
    change G.obj.form x = w * (1 : RV)
    exact (congrFun ((relativeProjectionGraph_iff ..).mp (G.form_mem x)).2 0).trans (mul_one w).symm

end Gluing

private theorem planeTerminalScheme_eq (U : Fam 0 (k + 2)) (idx : Fin r ≃ U.tags)
    (j : U.tags) (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) (m : ℕ) (b : Fin k → RV)
    (v : (planeTerminalScheme U idx j m).valid (rvTupleAssignment (X := Z) b)) :
    let inc : ∀ z, (S.adjoinRV (range b)).carrier z ⊆
        ((M₀).termGenerated (namedTuple S (rvTupleAssignment b))).carrier z :=
      fun z => (S.adjoinRV_range b z).le
    (planeTerminalScheme U idx j m).realize (rvTupleAssignment (X := Z) b) v =
      baseChangeObj inc (planeTerminalFiber U idx b j nz) := by
  intro inc
  let p := rvTupleAssignment (X := Z) b
  let G := planeTerminalScheme U idx j m
  let X := G.realize p v
  let Y := baseChangeObj inc (planeTerminalFiber U idx b j nz)
  refine muRVObject_eq_of_data (U := Y) (V := X) rfl (by ext t; rfl) ?_
  intro t
  have hl := (G.realize_labelRelation p v (rvTupleAssignment t.val)
    (rvTupleAssignment (X.label t))).2 ⟨t.property, rfl⟩
  have hf := G.realize_form_graph p v t
  exact ⟨((relativeProjectionGraph_iff ..).mp hl).2,
    congrFun ((relativeProjectionGraph_iff ..).mp hf).2 0⟩

/-- Glue comparisons of the two new leading terms while retaining the named old labels. -/
theorem compare_planeTerminals_of_fibers {kind : SpecialKind}
    (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (U V : Fam 0 (k + 2)) (idx : Fin r ≃ U.tags) (idx' : Fin s ≃ V.tags)
    (j : U.tags) (j' : V.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) (nz' : ∀ p ∈ V.carrier, p.2 j' ≠ 0)
    (properU : kind = .proper → IsDoublyBoundedRV O (Prod.snd '' U.carrier))
    (properV : kind = .proper → IsDoublyBoundedRV O (Prod.snd '' V.carrier))
    (localCmp : ∀ b ∈ (planeTerminalIndex U V idx idx').labels, retainedRVComparison kind
      (planeTerminalFiber U idx b j nz) (planeTerminalFiber V idx' b j' nz')) :
    retainedRVComparison kind (retainedTerminalComponent U idx j nz)
      (retainedTerminalComponent V idx' j' nz') := by
  let D := planeTerminalIndex U V idx idx'
  obtain ⟨m, hU⟩ := planeTerminalScheme_exists_bound U idx I j nz
  obtain ⟨n, hV⟩ := planeTerminalScheme_exists_bound V idx' I j' nz'
  let X := planeTerminalScheme U idx j m
  let Y := planeTerminalScheme V idx' j' n
  let G : GluedMuRVObject D X := GluedMuRVObject.ofValid (fun p _ => hU (rvTupleAssignment p))
  let G' : GluedMuRVObject D Y := GluedMuRVObject.ofValid (fun p _ => hV (rvTupleAssignment p))
  have isoU : (G.regrade rfl).Isomorphic (retainedTerminalComponent U idx j nz) :=
    glued_planeTerminalFiber_isomorphic U idx I.algebra j nz m rfl subset_union_left G
  have isoV : (G'.regrade rfl).Isomorphic (retainedTerminalComponent V idx' j' nz') :=
    glued_planeTerminalFiber_isomorphic V idx' I.algebra j' nz' n rfl subset_union_right G'
  have alg (b : Fin k → RV) :
      RVAlgebraInputs ((M₀).termGenerated (namedTuple S (rvTupleAssignment b))) :=
    adjoinRV_eq_generated516 (S := S) b ▸ rvAlgebraInputs_adjoinRV I Ia b
  have satFiber (b : Fin k → RV) (_ : b ∈ D.labels) :
      RVCountableSaturation ((M₀).termGenerated (namedTuple S (rvTupleAssignment b))) :=
    (alg b).sat
  have inj : Set.InjOn (fun b => b ∘ D.select) D.labels := fun _ _ _ _ h => h
  have cover (b : Fin k → RV) (hb : b ∈ D.labels) :
      ∃ F : RelativeMuRVCommonPathScheme X Y 1,
        F.valid (match kind with | .pseudo => false | .proper => true) (rvTupleAssignment b) := by
    let p := rvTupleAssignment (X := Z) b
    have cmp := retainedRVComparison_baseChange_eq (adjoinRV_eq_generated516 (S := S) b)
      (fun z => (S.adjoinRV_range b z).le) (localCmp b hb)
    rw [← planeTerminalScheme_eq U idx j nz m b (hU p),
      ← planeTerminalScheme_eq V idx' j' nz' n b (hV p)] at cmp
    cases kind with
    | pseudo =>
      exact RelativeMuRVCommonPathScheme.exists_of_isp p (alg b)
        (saturation_namedRV516 Ia b) (hU p) (hV p) rfl rfl cmp
    | proper =>
      obtain ⟨dbX, dbY, cmp⟩ := cmp
      exact RelativeMuRVCommonPathScheme.exists_of_ispDb p (alg b)
        (saturation_namedRV516 Ia b) (hU p) (hV p) rfl rfl dbX dbY cmp
  cases kind with
  | pseudo =>
    exact corollary_5_7 I.algebra ((muRV_lpcls_eq_iff I.algebra).mpr isoU)
      ((muRV_lpcls_eq_iff I.algebra).mpr isoV)
      (glued_isp_of_cover I.algebra (I.lift.satRV k) satFiber inj G G' rfl rfl cover)
  | proper =>
    have bound (W : Fam 0 (k + 2)) {s' : ℕ} (idxW : Fin s' ≃ W.tags)
        (jW : W.tags) (nzW : ∀ p ∈ W.carrier, p.2 jW ≠ 0)
        (hW : IsDoublyBoundedRV O (Prod.snd '' W.carrier)) :
        (retainedTerminalComponent W idxW jW nzW).IsDoublyBounded := by
      obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedRV_iff _).mp hW
      refine component_isDoublyBounded_of_labels (retainedTerminalLe W idxW) (k + 2) hδ ?_
      intro x i
      have hx : (Fin.elim0, x.val ∘ idxW.symm) ∈ W.carrier := x.property
      exact hb (x.val ∘ idxW.symm) ⟨_, hx, rfl⟩ (W.select i)
    have dbU := bound U idx j nz (properU rfl)
    have dbV := bound V idx' j' nz' (properV rfl)
    have dbG := MuRVObject.isDoublyBounded_of_iso516 I dbU (MuRVObject.isomorphic_symm' I.algebra isoU)
    have dbG' := MuRVObject.isDoublyBounded_of_iso516 I dbV (MuRVObject.isomorphic_symm' I.algebra isoV)
    exact ⟨dbU, dbV, corollary_5_7_db I.algebra (U := ⟨_, dbG⟩) (V := ⟨_, dbG'⟩)
      ((muRVdb_lpcls_eq_iff I.algebra).mpr isoU) ((muRVdb_lpcls_eq_iff I.algebra).mpr isoV)
      (glued_ispDb_of_cover I (I.lift.satRV k) satFiber inj G G' rfl rfl dbG dbG' cover)⟩

end

/-! ## Fixing labels in pseudo contractions -/

section

local notation "Fam" => RetainedFieldFamily M₀
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I

variable {n k d : ℕ}

/-- The equality to the named head-start tuple is a definable condition on the tags. -/
theorem fixedHeadLabels_definable {I : Type} (old : Fin k → I) (q : Fin k → RV0 O) :
    isRVSet M₀ (S.adjoinRV (range q)) {t : I → RV0 O | t ∘ old = q} := by
  have h := isRVSet_iInter (S := S.adjoinRV (range q)) fun i : Fin k =>
    isRVSet_eq_param (S := S.adjoinRV (range q)) (old i) (q i)
      (S.subset_adjoinRV_rv _ (mem_range_self i))
  simpa only [Set.iInter_ofPred, funext_iff, Function.comp_apply] using h

/-- Retain all tags, name the selected prefix, and use the remaining entries as the head start. -/
@[expose] def fixedHeadFamily (A : Fam S n (k + d)) (q : Fin k → RV0 O)
    {T : SortedSubstructure M₀} (inc : ∀ s, (S.adjoinRV (range q)).carrier s ⊆ T.carrier s) :
    Fam T n d where
  tags := A.tags
  finiteTags := A.finiteTags
  select := A.select ∘ Fin.natAdd k
  carrier := {p | p ∈ A.carrier ∧ p.2 ∘ A.select ∘ Fin.castAdd d = q}
  definable := by
    let R : Fam (S.adjoinRV (range q)) n (k + d) :=
      { A with definable := A.definable.mono (S.subset_adjoinRV (range q)) }
    exact ((R.restrictTags _ (fixedHeadLabels_definable (A.select ∘ Fin.castAdd d) q)).definable).mono inc
  finiteFibers a v := (A.finiteFibers a (Fin.append q v)).subset fun t ht => by
    refine ⟨ht.1.1, ?_⟩
    funext i
    induction i using Fin.addCases with
    | left i => exact (congrFun ht.1.2 i).trans (Fin.append_left q v i).symm
    | right i => exact (congrFun ht.2 i).trans (Fin.append_right q v i).symm

theorem fixedHeadFamily_permuteVF (A : Fam S n (k + d)) (q : Fin k → RV0 O)
    {T : SortedSubstructure M₀} (inc : ∀ s, (S.adjoinRV (range q)).carrier s ⊆ T.carrier s)
    (σ : Equiv.Perm (Fin n)) :
    (fixedHeadFamily A q inc).permuteVF σ = fixedHeadFamily (A.permuteVF σ) q inc := by
  rfl

/-- Permute the active selectors while keeping every fixed selector in place. -/
@[expose] def activeHeadPermutation (e : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (k + d)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin k)) e).trans finSumFinEquiv)

@[simp] theorem activeHeadPermutation_castAdd (e : Equiv.Perm (Fin d)) (i : Fin k) :
    activeHeadPermutation e (Fin.castAdd d i) = Fin.castAdd d i := by
  simp [activeHeadPermutation]

@[simp] theorem activeHeadPermutation_natAdd (e : Equiv.Perm (Fin d)) (i : Fin d) :
    activeHeadPermutation (k := k) e (Fin.natAdd k i) = Fin.natAdd k (e i) := by
  simp [activeHeadPermutation]

/-- At the full endpoint, exchange just the two labels introduced by the first two heads. -/
@[expose] def firstTwoRunLabelSwapWithHead (k n : ℕ) (e : d = (k + 2) + n) : Equiv.Perm (Fin d) :=
  (finCongr e).trans ((extendRunPermutation n (activeHeadPermutation (k := k) order21)).trans
    (finCongr e.symm))

private theorem firstTwoRunLabelSwapWithHead_val (k n : ℕ) (e : d = (k + 2) + n) (i : Fin d) :
    (firstTwoRunLabelSwapWithHead k n e i).val =
      if i.val = k then k + 1 else if i.val = k + 1 then k else i.val := by
  subst d
  change (extendRunPermutation n (activeHeadPermutation (k := k) order21) i).val = _
  induction i using Fin.addCases with
  | left i =>
    rw [extendRunPermutation_castAdd]
    induction i using Fin.addCases with
    | left i =>
      rw [activeHeadPermutation_castAdd]
      simp only [Fin.val_castAdd]
      have h₀ : i.val ≠ k := i.isLt.ne
      have h₁ : i.val ≠ k + 1 := by omega
      simp only [h₀, h₁, ite_false]
    | right i =>
      rw [activeHeadPermutation_natAdd]
      have e₀ : order21 0 = 1 := Equiv.swap_apply_left _ _
      have e₁ : order21 1 = 0 := Equiv.swap_apply_right _ _
      fin_cases i
      · change k + (order21 (0 : Fin 2)).val = _
        rw [e₀]
        simp
      · change k + (order21 (1 : Fin 2)).val = _
        rw [e₁]
        simp
  | right i =>
    rw [extendRunPermutation_natAdd]
    simp only [Fin.val_natAdd]
    have h₀ : k + 2 + i.val ≠ k := by omega
    have h₁ : k + 2 + i.val ≠ k + 1 := by omega
    simp only [h₀, h₁, ite_false]

theorem terminalReadingOrder_firstTwoSwapWithHead (k : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
    (hd : k + (n + 2) = (k + 2) + n) :
    (terminalReadingOrder (k := k) σ).trans (firstTwoRunLabelSwapWithHead k n hd) =
      terminalReadingOrder ((Equiv.swap 0 1).trans σ) := by
  apply Equiv.ext
  intro i
  change firstTwoRunLabelSwapWithHead k n hd (terminalReadingOrder σ i) =
    terminalReadingOrder ((Equiv.swap 0 1).trans σ) i
  induction i using Fin.addCases with
  | left i =>
    rw [terminalReadingOrder_apply, terminalReadingOrder_apply, Fin.addCases_left, Fin.addCases_left]
    apply Fin.ext
    rw [firstTwoRunLabelSwapWithHead_val]
    let j := σ.symm i
    simp only [Fin.val_natAdd, Equiv.symm_trans_apply, Equiv.symm_swap]
    change (if k + j.val = k then k + 1 else if k + j.val = k + 1 then k else k + j.val) =
      k + ((Equiv.swap (0 : Fin (n + 2)) 1) j).val
    by_cases h₀ : j = 0
    · rw [h₀, Equiv.swap_apply_left]
      simp
    by_cases h₁ : j = 1
    · rw [h₁, Equiv.swap_apply_right]
      simp
    rw [Equiv.swap_apply_of_ne_of_ne h₀ h₁]
    have h0 : k + j.val ≠ k := fun e => h₀ (Fin.ext (by change j.val = 0; omega))
    have h1 : k + j.val ≠ k + 1 := fun e => h₁ (Fin.ext (by change j.val = 1; omega))
    simp only [h0, h1, ite_false]
  | right i =>
    rw [terminalReadingOrder_apply, terminalReadingOrder_apply, Fin.addCases_right, Fin.addCases_right]
    apply Fin.ext
    rw [firstTwoRunLabelSwapWithHead_val]
    simp only [Fin.val_castAdd]
    have h₀ : i.val ≠ k := i.isLt.ne
    have h₁ : i.val ≠ k + 1 := by omega
    simp only [h₀, h₁, ite_false]

theorem fixedHeadFamily_reselect (A : Fam S n (k + d)) (q : Fin k → RV0 O)
    {T : SortedSubstructure M₀} (inc : ∀ s, (S.adjoinRV (range q)).carrier s ⊆ T.carrier s)
    (e : Equiv.Perm (Fin d)) :
    fixedHeadFamily (retainedReselect A (activeHeadPermutation e)) q inc =
      retainedReselect (fixedHeadFamily A q inc) e := by
  have sel : (fixedHeadFamily (retainedReselect A (activeHeadPermutation e)) q inc).select =
      (retainedReselect (fixedHeadFamily A q inc) e).select := by
    funext i
    simp [fixedHeadFamily, retainedReselect, Function.comp_def]
  have car : (fixedHeadFamily (retainedReselect A (activeHeadPermutation e)) q inc).carrier =
      (retainedReselect (fixedHeadFamily A q inc) e).carrier := by
    ext p
    change (p ∈ A.carrier ∧ p.2 ∘ A.select ∘ activeHeadPermutation e ∘ Fin.castAdd d = q) ↔
      p ∈ A.carrier ∧ p.2 ∘ A.select ∘ Fin.castAdd d = q
    have eq : (activeHeadPermutation e) ∘ Fin.castAdd d = (Fin.castAdd d : Fin k → Fin (k + d)) := by
      funext i
      exact activeHeadPermutation_castAdd e i
    change (p ∈ A.carrier ∧ p.2 ∘ A.select ∘ ((activeHeadPermutation e) ∘ Fin.castAdd d) = q) ↔ _
    rw [eq]
  unfold fixedHeadFamily retainedReselect at sel car ⊢
  congr

theorem baseChange_planeTerminalFiber_isomorphic (A : Fam S 0 (k + 2))
    (q : Fin k → RV0 O) {T : SortedSubstructure M₀}
    (inc : ∀ s, (S.adjoinRV (range q)).carrier s ⊆ T.carrier s)
    (I : RVAlgebraInputs T) {r : ℕ} (tags : Fin r ≃ A.tags) (j : A.tags)
    (nz : ∀ p ∈ A.carrier, p.2 j ≠ 0) :
    (baseChangeObj inc (planeTerminalFiber A tags q j nz)).Isomorphic
      (retainedTerminalComponent (fixedHeadFamily A q inc) tags j (fun p hp => nz p hp.1)) := by
  let X := baseChangeObj inc (planeTerminalFiber A tags q j nz)
  let Y := retainedTerminalLe (fixedHeadFamily A q inc) tags
  have he (t : Fin r → RV0 O) : t ∈ X.carrier ↔ t ∈ Y.degreeSet 2 := by
    refine Iff.trans ?_ (mem_top_degree_iff Y (t := t)).symm
    change (t ∈ A.terminalLabels tags ∧ t ∘ planeOldSelect A tags = q ∧ ∀ i, t (planeNewSelect A tags i) ≠ 0) ↔
      ∃ _ : t ∈ A.terminalLabels tags ∧ t ∘ planeOldSelect A tags = q, ∀ i, t (planeNewSelect A tags i) ≠ 0
    exact ⟨fun ⟨ht, ho, hn⟩ => ⟨⟨ht, ho⟩, hn⟩, fun ⟨⟨ht, ho⟩, hn⟩ => ⟨ht, ho, hn⟩⟩
  refine MuRVObject.isomorphic_of_reindex I.laws I.sat _ _ (Equiv.refl _) he 1
    (fun x => ?_) (fun x => ?_)
  · let y : (Y.component 2).carrier := ⟨x.val, (he x.val).mp x.property⟩
    exact top_label_eq Y y
  · rw [residueRV_sign_one]
    exact (mul_one (M := RV0 O) (x.val (tags.symm j))).symm

/-- A tagged pseudo head preserves each named initial label and can be restricted to that fiber. -/
@[expose] def taggedHeadFixedHead {A : Fam S (n + 1) (k + d)} (H : TaggedHeadContractionData A)
    (q : Fin k → RV0 O) {T : SortedSubstructure M₀}
    (inc : ∀ s, (S.adjoinRV (range q)).carrier s ⊆ T.carrier s) :
    TaggedHeadContractionData (fixedHeadFamily A q inc) where
  length := H.length
  preparation := H.preparation
  mapGraph := H.mapGraph.mono (fun s => (S.subset_adjoinRV (range q) s).trans (inc s))
  constant b t x y e := and_congr_left' (H.constant b t x y e)
  finiteOffsets := H.finiteOffsets
  finalLead := H.finalLead

theorem taggedHeadFixedHead_target {A : Fam S (n + 1) (k + d)} (H : TaggedHeadContractionData A)
    (q : Fin k → RV0 O) {T : SortedSubstructure M₀}
    (inc : ∀ s, (S.adjoinRV (range q)).carrier s ⊆ T.carrier s) :
    (taggedHeadFixedHead H q inc).target = fixedHeadFamily (d := d + 1) H.target q inc := by
  have hsel : (taggedHeadFixedHead H q inc).target.select =
      (fixedHeadFamily (d := d + 1) H.target q inc).select := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      have e : Fin.natAdd k (Fin.last d) = Fin.last (k + d) := Fin.ext rfl
      change (taggedHeadFixedHead H q inc).target.select (Fin.last d) =
        H.target.select (Fin.natAdd k (Fin.last d))
      rw [e, H.target_select_last]
      exact (taggedHeadFixedHead H q inc).target_select_last
    | cast i =>
      have e : Fin.natAdd k (Fin.castSucc i) = Fin.castSucc (Fin.natAdd k i) := Fin.ext rfl
      change (taggedHeadFixedHead H q inc).target.select (Fin.castSucc i) =
        H.target.select (Fin.natAdd k (Fin.castSucc i))
      rw [e, H.target_select_castSucc, (taggedHeadFixedHead H q inc).target_select_castSucc]
      rfl
  have hcar : (taggedHeadFixedHead H q inc).target.carrier =
      (fixedHeadFamily (d := d + 1) H.target q inc).carrier := by
    ext p
    have he : p.2 ∘ H.target.select ∘ Fin.castAdd (d + 1) = p.2 ∘ Sum.inr ∘ A.select ∘ Fin.castAdd d := by
      funext i
      change p.2 (H.target.select (Fin.castAdd (d + 1) i)) = p.2 (.inr (A.select (Fin.castAdd d i)))
      have eq : Fin.castAdd (d + 1) i = Fin.castSucc (Fin.castAdd d i) := Fin.ext rfl
      rw [eq, H.target_select_castSucc]
      rfl
    change (∃ x, ((Fin.cons x p.1, p.2 ∘ Sum.inr) ∈ A.carrier ∧
      p.2 ∘ Sum.inr ∘ A.select ∘ Fin.castAdd d = q) ∧
        (H.preparation p.1 (p.2 ∘ Sum.inr)).label x = decodeHistory O H.length (p.2 ∘ Sum.inl)) ↔
      ((∃ x, (Fin.cons x p.1, p.2 ∘ Sum.inr) ∈ A.carrier ∧
        (H.preparation p.1 (p.2 ∘ Sum.inr)).label x = decodeHistory O H.length (p.2 ∘ Sum.inl)) ∧
        p.2 ∘ H.target.select ∘ Fin.castAdd (d + 1) = q)
    rw [he]
    exact ⟨fun ⟨x, ⟨hx, ht⟩, e⟩ => ⟨⟨x, hx, e⟩, ht⟩,
      fun ⟨⟨x, hx, e⟩, ht⟩ => ⟨x, ⟨hx, ht⟩, e⟩⟩
  unfold TaggedHeadContractionData.target fixedHeadFamily at hsel hcar ⊢
  congr

theorem ContractionHead.fixedHead_pseudo {A : Fam S (n + 1) (k + d)}
    {B : Fam S n (k + (d + 1))} {f} (H : ContractionHead .pseudo A B f) (q : Fin k → RV0 O)
    {T : SortedSubstructure M₀} (inc : ∀ s, (S.adjoinRV (range q)).carrier s ⊆ T.carrier s) :
    ContractionHead .pseudo (fixedHeadFamily A q inc) (fixedHeadFamily (d := d + 1) B q inc) f := by
  cases H with
  | pseudo H =>
    let C := taggedHeadFixedHead H q inc
    have h : C.target = fixedHeadFamily (d := d + 1) H.target q inc := taggedHeadFixedHead_target H q inc
    have transfer (V : Fam T n (d + 1)) (hv : C.target = V) :
        ContractionHead .pseudo (fixedHeadFamily A q inc) V
          (cast (congrArg (fun X : Fam T n (d + 1) =>
            Pt (n + 1) (fixedHeadFamily A q inc).tags → Pt (n + 1) X.tags) hv) C.liftPoint) := by
      subst V
      exact .pseudo C
    exact transfer _ h

namespace ContractionPair

variable {m : ℕ}

private theorem fixedHead_formGraph (A : ContractionPair S n m k) (q : Fin k → RV0 O)
    {T : SortedSubstructure M₀} (inc : ∀ s, (S.adjoinRV (range q)).carrier s ⊆ T.carrier s) :
    formGraph A.form '' {p | p ∈ A.carrier ∧ p.2 ∘ Fin.castLE A.head.le = q} =
      (fixedHeadFamily (d := 0) A.graphFamily q inc).carrier := by
  ext p
  constructor
  · rintro ⟨x, ⟨hx, he⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, funext fun i => ?_⟩
    change Fin.snoc (α := fun _ => RV0 O) x.2 (A.form x)
      (Fin.castSucc (Fin.castLE A.head.le i)) = q i
    exact (Fin.snoc_castSucc _ _ _).trans (congrFun he i)
  · rintro ⟨⟨x, hx, e⟩, he⟩
    subst p
    refine ⟨x, ⟨hx, funext fun i => ?_⟩, rfl⟩
    have h := congrFun he i
    change Fin.snoc (α := fun _ => RV0 O) x.2 (A.form x)
      (Fin.castSucc (Fin.castLE A.head.le i)) = q i at h
    rwa [Fin.snoc_castSucc] at h

/-- The restriction to one fixed initial label tuple is a pair with zero head start. -/
@[expose] def fixedHead (A : ContractionPair S n m k) (q : Fin k → RV0 O)
    {T : SortedSubstructure M₀} (inc : ∀ s, (S.adjoinRV (range q)).carrier s ⊆ T.carrier s) :
    ContractionPair T n m 0 where
  carrier := {p | p ∈ A.carrier ∧ p.2 ∘ Fin.castLE A.head.le = q}
  definable := (fixedHeadFamily (d := 0) (A.head.family A.definable) q inc).definable
  head :=
    { le := Nat.zero_le _
      nonzero := fun _ _ i => i.elim0
      finite := fun a _ => (A.head.finite a q).subset fun _ hp => hp.1 }
  form := A.form
  nonzero := fun p hp => A.nonzero p hp.1
  graph := by
    rw [A.fixedHead_formGraph q inc]
    exact (fixedHeadFamily (d := 0) A.graphFamily q inc).definable

theorem fixedHead_graphFamily (A : ContractionPair S n m k) (q : Fin k → RV0 O)
    {T : SortedSubstructure M₀} (inc : ∀ s, (S.adjoinRV (range q)).carrier s ⊆ T.carrier s) :
    (A.fixedHead q inc).graphFamily = fixedHeadFamily (d := 0) A.graphFamily q inc := by
  have h := A.fixedHead_formGraph q inc
  unfold graphFamily fixedHeadFamily at h ⊢
  unfold fixedHead
  congr 1
  funext i
  exact i.elim0

/-- Fix the initial labels of a plane contraction and read its two remaining selected labels. -/
theorem exists_fixedHeadPlane_pseudo (A : ContractionPair S 2 m k) {σ : Equiv.Perm (Fin 2)}
    {U : Fam S 1 (k + 1)} {V : Fam S 0 (k + 2)} {f g}
    (H : ContractionHead .pseudo (A.graphFamily.permuteVF σ) U f)
    (J : ContractionHead .pseudo U V g) (q : Fin k → RV0 O)
    {T : SortedSubstructure M₀} (inc : ∀ s, (S.adjoinRV (range q)).carrier s ⊆ T.carrier s)
    (I : RVAlgebraInputs T) {r : ℕ} (tags : Fin r ≃ V.tags)
    (j : V.tags) (nz : ∀ p ∈ V.carrier, p.2 j ≠ 0)
    (keep : ∀ p ∈ (A.graphFamily.permuteVF σ).carrier, (g (contractHead f p)).2 j = p.2 (Fin.last m)) :
    let B := A.fixedHead q inc
    let V' := fixedHeadFamily (d := 2) V q inc
    ∃ C : StandardContraction .pseudo B.graphFamily σ,
      ((retainedTerminalComponent V' tags j (fun p hp => nz p hp.1)).relabel σ).Isomorphic (B.measured C) := by
  let B := A.fixedHead q inc
  let V' := fixedHeadFamily (d := 2) V q inc
  have e : B.graphFamily.permuteVF σ = fixedHeadFamily (d := 0) (A.graphFamily.permuteVF σ) q inc :=
    (congrArg (fun X => X.permuteVF σ) (A.fixedHead_graphFamily q inc)).trans
      (fixedHeadFamily_permuteVF (d := 0) A.graphFamily q inc σ)
  have H' := (H.fixedHead_pseudo q inc).changeSource e
  have J' := J.fixedHead_pseudo q inc
  let C : StandardContraction .pseudo B.graphFamily σ :=
    { StandardContraction.ofTwoHeads (kind := .pseudo) B.graphFamily_headStart (fun h => nomatch h) H' J' with
      arity := r
      tags := tags }
  have keepC (p) (hp : p ∈ (B.graphFamily.permuteVF σ).carrier) :
      (C.lift p).2 j = p.2 (Fin.last m) := by
    have hp' : p ∈ (fixedHeadFamily (d := 0) (A.graphFamily.permuteVF σ) q inc).carrier :=
      cast_retained_mem e hp
    exact keep p hp'.1
  have h := B.measured_isomorphic_relabel_terminalComponent C I j (fun p hp => nz p hp.1) keepC
  rw [terminalRelabelPermutation_zero] at h
  exact ⟨C, h⟩

end ContractionPair

end

/-! ## Fixing labels in proper contractions -/

section

variable {T : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "Fam" => RetainedFieldFamily M₀
local notation "Pt" => fun (n : ℕ) (R : Type) => (Fin n → K) × (R → RV0 O)
local notation "Top" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

local instance properFixedHeadTopology : TopologicalSpace K := Preorder.topology K

variable {n r s : ℕ}

private theorem properInvariant_restrict_tags {R : Type} {A : Set (Pt n R)}
    (hA : IsProperInvariant O A) (Q : (R → RV0 O) → Prop) :
    IsProperInvariant O {p ∈ A | Q p.2} := by
  obtain ⟨δ, hδ, hb⟩ := (isBoundedVF_iff _).mp hA.bounded
  obtain ⟨γ, hγ, hi⟩ := hA.radius
  refine ⟨(isBoundedVF_iff _).mpr ⟨δ, hδ, fun a ⟨p, hp, h⟩ =>
    hb a ⟨p, hp.1, h⟩⟩, isDoublyBoundedRV_mono hA.doublyBounded (image_mono inter_subset_left),
    γ, hγ, fun t => ?_⟩
  exact isInvariant_iff.mpr fun a b he => and_congr
    ((isInvariant_iff.mp (hi t)) _ _ he) Iff.rfl

private theorem properDomain_restrict_tags {A : Set (Pt (n + 1) (Fin r))}
    (hA : SpecialKind.Domain O .proper A) (Q : (Fin r → RV0 O) → Prop) :
    SpecialKind.Domain O .proper {p ∈ A | Q p.2} :=
  ⟨properInvariant_restrict_tags hA.1 Q, isDoublyBoundedVF_mono hA.2.1 (image_mono inter_subset_left),
    isDoublyBoundedRV_mono hA.2.2 (image_mono inter_subset_left)⟩

private theorem specialCont_mono_base {kind : SpecialKind}
    {A : Set (Pt (n + 1) (Fin r))} {f : Pt (n + 1) (Fin r) → Pt (n + 1) (Fin s)}
    (inc : ∀ s, S.carrier s ⊆ T.carrier s)
    (h : IsContSpecialCovariant S kind A f) :
    IsContSpecialCovariant T kind A f := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, ?_⟩
  induction h with
  | id A hA => exact .id A hA
  | regularize A hA => exact .regularize A hA
  | centripetal A W hW hdef hcont hA =>
    exact .centripetal A W hW
      ⟨hdef.locus.mono inc, hdef.focus.mono inc, hdef.radiusOther.mono inc, hdef.radiusFocus.mono inc,
        inc _ hdef.center, inc _ hdef.liftPoint⟩ hcont hA
  | comp hf hg ihf ihg => exact .comp ihf ihg
  | congr hf he ih => exact .congr ih he

private theorem properSpecialCont_mono_base
    {A : Set (Pt (n + 1) (Fin r))} {f : Pt (n + 1) (Fin r) → Pt (n + 1) (Fin s)}
    (inc : ∀ s, S.carrier s ⊆ T.carrier s)
    (h : IsContProperSpecialCovariant S A f) :
    IsContProperSpecialCovariant T A f := by
  cases h with
  | special h => exact .special (specialCont_mono_base inc h)
  | prepared b hb hb0 hA hi h =>
    exact .prepared b (inc _ hb) hb0 hA hi (specialCont_mono_base inc h)

/-- A chain restricts to any definable predicate on its original tag tuple. -/
private theorem specialCont_restrict_tags {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : Set (Pt (n + 1) (Fin r))} {f : Pt (n + 1) (Fin r) → Pt (n + 1) (Fin s)}
    (hA : MixedPred S (fun v t => (v, t) ∈ A))
    (h : IsContSpecialCovariant S .proper A f) :
    ∃ e : Fin r → Fin s, (∀ p ∈ A, (f p).2 ∘ e = p.2) ∧
      ∀ Q : (Fin r → RV0 O) → Prop, MixedPred S (I := Empty) (fun _ t => Q t) →
        IsContSpecialCovariant S .proper {p ∈ A | Q p.2} f := by
  obtain ⟨l, h⟩ := h
  induction h with
  | id A ha =>
    exact ⟨id, fun _ _ => rfl, fun Q _ => .id _ (properDomain_restrict_tags ha Q)⟩
  | regularize A ha =>
    exact ⟨Fin.natAdd (n + 1), fun _ _ => funext fun i => Fin.append_right _ _ i,
      fun Q _ => .regularize _ (properDomain_restrict_tags ha Q)⟩
  | centripetal A C hC hc hcont ha =>
    refine ⟨Fin.castSucc, fun p _ => funext fun i => by simp [Centripetal.lift],
      fun Q hQ => ?_⟩
    let B := {p ∈ A | Q p.2}
    have hB : MixedPred S (fun v t => (v, t) ∈ B) :=
      hA.and (hQ.comap Empty.elim id)
    have hBd := properDomain_restrict_tags ha Q
    have inv u (hu : u ∈ C.locus) (hu' : u ∈ polydiscRVMap O '' B) :
        IsInvariant O (fun i => if i = C.coord then C.radiusFocus u else C.radiusOther u)
          {a | (a, u.2) ∈ B ∧ rv O ∘ a = u.1} := by
      obtain ⟨p, hp, he⟩ := hu'
      have hQu : Q u.2 := congrArg Prod.snd he ▸ hp.2
      simpa only [B, mem_ofPred_eq, hQu, and_true] using hC.invariant u hu
    have hvalid := hC.restrictLocus inter_subset_left inv (fun _ => ⟨hBd.1, hBd.2.1⟩)
    apply (IsContSpecialCovariant.centripetal B (C.restrictLocus B) hvalid (hc.restrictLocus hB)
      (fun t => (hcont t).mono fun a ha => ⟨ha.1.1, ha.2.1⟩) hBd).congr
    exact Centripetal.restrictLocus_lift_eqOn
  | @comp l m r s t A f g hf hg ihf ihg =>
    obtain ⟨e, he, hres⟩ := ihf hA
    have hSpec : IsSpecialCovariant S .proper A f := ⟨_, hf.toOfLength⟩
    have hDef := mixedPred_image (hSpec.mixedPred_graph hF hA)
    obtain ⟨e', he', hres'⟩ := ihg hDef
    refine ⟨e' ∘ e, fun p hp => (congrArg (· ∘ e) (he' _ (mem_image_of_mem _ hp))).trans (he p hp),
      fun Q hQ => ?_⟩
    have eq : f '' {p | p ∈ A ∧ Q p.2} = {q | q ∈ f '' A ∧ Q (q.2 ∘ e)} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨mem_image_of_mem _ hq.1, (he q hq.1).symm ▸ hq.2⟩
      · rintro ⟨⟨q, hq, rfl⟩, hQ⟩
        exact ⟨q, ⟨hq, he q hq ▸ hQ⟩, rfl⟩
    exact (hres Q hQ).comp (eq.symm ▸ hres' (fun t => Q (t ∘ e)) (hQ.comap id e))
  | congr hf he ih =>
    obtain ⟨e, hold, hres⟩ := ih hA
    exact ⟨e, fun p hp => he hp ▸ hold p hp, fun Q hQ =>
      (hres Q hQ).congr (he.mono inter_subset_left)⟩

private theorem properSpecialCont_restrict_tags {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : Set (Pt (n + 1) (Fin r))} {f : Pt (n + 1) (Fin r) → Pt (n + 1) (Fin s)}
    (hA : MixedPred S (fun v t => (v, t) ∈ A))
    (h : IsContProperSpecialCovariant S A f)
    (Q : (Fin r → RV0 O) → Prop) (hQ : MixedPred S (I := Empty) (fun _ t => Q t)) :
    IsContProperSpecialCovariant S {p ∈ A | Q p.2} f := by
  cases h with
  | special h =>
    obtain ⟨_, _, hr⟩ := specialCont_restrict_tags hF hA h
    exact .special (hr Q hQ)
  | @prepared b hb hb0 hp hi g hg =>
    have hbG := ((hA.comap Sum.inl Sum.inl).and (mixedPred_boundedPreparation_graph hF hb))
    have hbOld (p : Pt (n + 1) (Fin r)) :
        (boundedPreparation O b p).2 ∘ Fin.castAdd (n + 1) = p.2 :=
      funext fun j => by simp [boundedPreparation, Fin.append_left]
    have he : boundedPreparation O b '' {p ∈ A | Q p.2} =
        {p ∈ boundedPreparation O b '' A | Q (p.2 ∘ Fin.castAdd (n + 1))} := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨mem_image_of_mem _ hx.1, (hbOld x).symm ▸ hx.2⟩
      · rintro ⟨⟨x, hx, rfl⟩, he'⟩
        exact ⟨x, ⟨hx, hbOld x ▸ he'⟩, rfl⟩
    obtain ⟨_, _, hr⟩ := specialCont_restrict_tags hF (mixedPred_image hbG) hg
    refine .prepared b hb hb0 (properInvariant_restrict_tags hp Q) (fun t => ?_) ?_
    · exact isInvariant_iff.mpr fun a b h => and_congr ((isInvariant_iff.mp (hi t)) _ _ h) Iff.rfl
    · rw [he]
      exact hr _ (hQ.comap id (Fin.castAdd (n + 1)))

private theorem properCovariant_restrict_tags {n' : ℕ} {A : Set (Pt n (Fin r))}
    {f : Pt n (Fin r) → Pt n' (Fin s)} (h : IsProperCovariant (L := L) O P A f)
    (Q : (Fin r → RV0 O) → Prop)
    (hg : MixedPred S (GraphOn {p ∈ A | Q p.2} f)) :
    IsProperCovariant (L := L) O P {p ∈ A | Q p.2} f := by
  let B := {p ∈ A | Q p.2}
  have hBA : B ⊆ A := inter_subset_left
  have bounded {n'' v : ℕ} {X Y : Set (Pt n'' (Fin v))}
      (h : IsBoundedVF O (Prod.fst '' X)) (hs : Y ⊆ X) : IsBoundedVF O (Prod.fst '' Y) := by
    obtain ⟨δ, hδ, hb⟩ := (isBoundedVF_iff _).mp h
    exact (isBoundedVF_iff _).mpr ⟨δ, hδ, fun x hx => hb x (image_mono hs hx)⟩
  have hIdx : fiberIndex B f ⊆ fiberIndex A f := fun t ⟨x, hx⟩ => ⟨x, hx.1.1, hx.2⟩
  have hdIdx : isRVSet M₀ Top (fiberIndex B f) := by
    have h := ((hg.comap (Sum.inr : Fin n ⊕ Fin n' → Empty ⊕ (Fin n ⊕ Fin n'))
      (Sum.elim (Fin.castAdd s) (Fin.natAdd r))).exists_vf)
    refine isRVSet_of_mixedPred ((MixedPred.toTop h).congr fun _ t => ?_)
    change (∃ x : Fin n ⊕ Fin n' → K, (x ∘ Sum.inl, leftPart t) ∈ B ∧
      f (x ∘ Sum.inl, leftPart t) = (x ∘ Sum.inr, rightPart t)) ↔ t ∈ fiberIndex B f
    exact ⟨fun ⟨x, hx, hfx⟩ => ⟨x ∘ Sum.inl, hx, congrArg Prod.snd hfx⟩,
      fun ⟨x, hx, hfx⟩ => ⟨Sum.elim x (f (x, leftPart t)).1, hx, Prod.ext rfl hfx⟩⟩
  obtain ⟨δ, ε, hδ, hε, hr⟩ := h.radii
  refine ⟨bounded h.bounded_dom hBA, bounded h.bounded_ran (image_mono hBA),
    isDoublyBoundedRV_mono h.doublyBounded_dom (image_mono hBA),
    isDoublyBoundedRV_mono h.doublyBounded_ran (image_mono (image_mono hBA)),
    δ, ε, valueGraphDefinable_restrict hδ hdIdx hIdx, valueGraphDefinable_restrict hε hdIdx hIdx,
    fun t ht => ?_⟩
  have hta := hIdx ht
  obtain ⟨a, ha⟩ := ht
  have hQ : Q (leftPart t) := ha.1.2
  have hdom : fiberDom B f (leftPart t) (rightPart t) = fiberDom A f (leftPart t) (rightPart t) :=
    Set.ext fun a => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hQ⟩, h.2⟩⟩
  have hran : fiberRan B f (leftPart t) (rightPart t) = fiberRan A f (leftPart t) (rightPart t) :=
    congrArg (fun D => fiberMap f (leftPart t) '' D) hdom
  change _ ∧ _ ∧ _ ∧ _ ∧ IsInvariant O _ (fiberRan B f (leftPart t) (rightPart t))
  rw [hdom, hran]
  exact hr t hta

private theorem baseAt_le_baseAt (inc : ∀ s, S.carrier s ⊆ T.carrier s) (a : Fin n → K) :
    ∀ s, (baseAt S a).carrier s ⊆ (baseAt T a).carrier s := by
  refine termGenerated_carrier_subset_of_generators (baseAt T a)
    (namedTuple S (fieldTupleAssignment a)) ?_
  intro s i
  rcases i with i | i
  · exact le_baseAt a s (inc _ i.property)
  · exact ((M₀).termGeneratedAssignment (namedTuple T (fieldTupleAssignment a)) s (.inr i)).property

/-- A proper head restricts to a fixed tuple of its initial RV labels. -/
theorem ContractionHead.fixedHead_proper {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {k d : ℕ} {A : Fam S (n + 1) (k + d)} {U : Fam S n (k + d + 1)} {f}
    (H : ContractionHead .proper A U f) (q : Fin k → RV0 O)
    (inc : ∀ s, (S.adjoinRV (range q)).carrier s ⊆ T.carrier s) :
    ContractionHead .proper (fixedHeadFamily A q inc) (fixedHeadFamily (d := d + 1) U q inc) f := by
  cases H with
  | proper H =>
    let S' := fixedHeadFamily A q inc
    let T' := fixedHeadFamily (d := d + 1) U q inc
    have hST : ∀ s, S.carrier s ⊆ T.carrier s :=
      fun s => (S.subset_adjoinRV (range q) s).trans (inc s)
    have old (p : Pt (n + 1) A.tags) (hp : p ∈ A.carrier) :
        (f p).2 ∘ U.select ∘ Fin.castAdd (d + 1) = p.2 ∘ A.select ∘ Fin.castAdd d := by
      funext i
      have equal : Fin.castAdd (d + 1) i = Fin.castSucc (Fin.castAdd d i) := Fin.ext rfl
      change (f p).2 (U.select (Fin.castAdd (d + 1) i)) = p.2 (A.select (Fin.castAdd d i))
      rw [equal, H.selected]
      exact congrFun (H.keep p hp).2 (A.select (Fin.castAdd d i))
    let D := numberedFamily A H.src
    let D' := numberedFamily S' H.src
    let G := numberedMap H.src H.dst f
    let Q (t : Fin H.srcArity → RV0 O) := t ∘ H.src.symm ∘ A.select ∘ Fin.castAdd d = q
    have hQ : MixedPred T (I := Empty) (fun _ t => Q t) :=
      mixedPred_of_isRVSet
        ((fixedHeadLabels_definable (S := S) (H.src.symm ∘ A.select ∘ Fin.castAdd d) q).mono inc) id
    have hGraph : MixedPred T (GraphOn D' G) := by
      have hOld : MixedPred T (GraphOn D G) := H.graph.mono hST
      have h := hOld.and (hQ.comap Empty.elim Sum.inl)
      exact h.congr fun _ _ => ⟨fun ⟨⟨hp, hf⟩, hq⟩ => ⟨⟨hp, hq⟩, hf⟩,
        fun ⟨⟨hp, hq⟩, hf⟩ => ⟨⟨hp, hf⟩, hq⟩⟩
    refine .proper
      { srcArity := H.srcArity
        dstArity := H.dstArity
        src := H.src
        dst := H.dst
        old := H.old
        keep := fun p hp => H.keep p hp.1
        selected := ?_
        image := ?_
        sourceProper := properInvariant_restrict_tags H.sourceProper (fun t => t ∘ A.select ∘ Fin.castAdd d = q)
        targetProper := properInvariant_restrict_tags H.targetProper (fun t => t ∘ U.select ∘ Fin.castAdd (d + 1) = q)
        graph := hGraph
        continuous := fun s t => (H.continuous s t).mono fun a ha => ⟨ha.1.1, ha.2⟩
        covariant := properCovariant_restrict_tags H.covariant Q hGraph
        special := ?_ }
    · intro i
      have hi : Fin.natAdd k (Fin.castSucc i) = Fin.castSucc (Fin.natAdd k i) := Fin.ext rfl
      change U.select (Fin.natAdd k (Fin.castSucc i)) = H.old (A.select (Fin.natAdd k i))
      rw [hi, H.selected]
    · ext p
      have lead : U.select (Fin.natAdd k (Fin.last d)) = U.select (Fin.last (k + d)) :=
        congrArg U.select (Fin.ext rfl)
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h := mem_image_of_mem f hx.1
        rw [H.image] at h
        refine ⟨⟨h.1, (old x hx.1).trans hx.2⟩, ?_⟩
        change rv O ((f x).1 0) = (f x).2 (U.select (Fin.natAdd k (Fin.last d)))
        rw [lead]
        exact h.2
      · intro hp
        have h : p ∈ f '' A.carrier := by
          rw [H.image]
          exact ⟨hp.1.1, hp.2.trans (congrArg p.2 lead)⟩
        obtain ⟨x, hx, rfl⟩ := h
        exact ⟨x, ⟨hx, (old x hx).symm.trans hp.1.2⟩, rfl⟩
    · intro a
      have genS := generated_centerAssignment S a
      have genT := generated_centerAssignment T a
      let incA := baseAt_le_baseAt hST a
      have hSpec : IsContProperSpecialCovariant (baseAt T a) (headFiber D a) (headFiberMap G a) :=
        properSpecialCont_mono_base incA (genS ▸ unaryProperSpecial_toContinuous (H.special a))
      have hD : MixedPred S (fun v t => (v,t) ∈ D) := mixedPred_graph_domain H.graph
      have hD₀ : MixedPred (baseAt S a) (fun v t => (v, t) ∈ headFiber D a) := by
        let ix : Fin (n + 1) → Fin 1 ⊕ Fin n := Fin.cases (.inl 0) Sum.inr
        have h := mixedPred_fixTail (hD.comap ix id) a
        refine (genS ▸ h).congr fun v t => ?_
        have eq : Sum.elim v a ∘ ix = Fin.cons (v 0) a :=
          funext fun i => Fin.cases rfl (fun _ => rfl) i
        rw [eq]
        rfl
      exact genT.symm ▸ (properSpecialCont_restrict_tags hF (hD₀.mono incA) hSpec Q
        (hQ.mono (le_baseAt a))).toProper

/-- Fixing old RV labels keeps the form and proper invariance of the pair. -/
theorem ContractionPair.fixedHead_proper {n m k : ℕ} (A : ContractionPair S n m k)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (q : Fin k → RV0 O) (inc : ∀ s, (S.adjoinRV (range q)).carrier s ⊆ T.carrier s) :
    IsProperInvariantPair (L := L) (P := P) (A.fixedHead q inc).carrier (A.fixedHead q inc).form := by
  let B := A.fixedHead q inc
  let Q (t : Fin m → RV0 O) := t ∘ Fin.castLE A.head.le = q
  have hg₀ : MixedPred T (fun v t => (v, t) ∈ IntegrationTCVF.Section4.formGraph A.form '' B.carrier) :=
    MixedPred.of_set B.graph
  let e : Fin (m + 1) → Fin m ⊕ Fin 1 := Fin.lastCases (.inr 0) Sum.inl
  have hg : MixedPred T (GraphOn B.carrier (formValue A.form)) := by
    refine (hg₀.comap (Sum.inl : Fin n → Fin n ⊕ Fin 0) e).congr fun v t => ?_
    have ht : t ∘ e = Fin.snoc (t ∘ Sum.inl) (t (.inr 0)) := by
      funext j
      exact Fin.lastCases (by simp [e]) (fun i => by simp [e]) j
    change (v ∘ Sum.inl, t ∘ e) ∈ IntegrationTCVF.Section4.formGraph A.form '' B.carrier ↔ _
    rw [ht]
    change v ∘ Sum.inl ∈ vfFiber (IntegrationTCVF.Section4.formGraph A.form '' B.carrier)
      (Fin.snoc (t ∘ Sum.inl) (t (.inr 0))) ↔ _
    rw [vfFiber_formGraph_image, Fin.init_snoc, Fin.snoc_last]
    have ht' : (fun _ : Fin 1 => t (Sum.inr 0)) = t ∘ Sum.inr :=
      funext fun i => congrArg (t ∘ Sum.inr) (Fin.eq_zero i).symm
    rw [ht']
    exact and_congr_right fun _ => ⟨fun h => Prod.ext (Subsingleton.elim _ _) h, congrArg Prod.snd⟩
  exact ⟨properInvariant_restrict_tags hA.1 Q, properCovariant_restrict_tags hA.2 Q hg⟩

end

/-! ## Comparing the first two proper heads -/

section

namespace ContractionPair

variable {T : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "Fam" => RetainedFieldFamily M₀ S
local instance fixedHeadProperTopology : TopologicalSpace K := Preorder.topology K

variable {m k : ℕ}

private theorem exists_fixedHeadPlane_proper (I : ContractionComparisonInputs T)
    (A : ContractionPair S 2 m k) (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    {σ : Equiv.Perm (Fin 2)} {U : Fam 1 (k + 1)} {V : Fam 0 (k + 2)} {f g}
    (H : ContractionHead .proper (A.graphFamily.permuteVF σ) U f)
    (J : ContractionHead .proper U V g) (q : Fin k → RV0 O)
    (inc : ∀ s, (S.adjoinRV (range q)).carrier s ⊆ T.carrier s)
    {r : ℕ} (tags : Fin r ≃ V.tags) (j : V.tags) (nz : ∀ p ∈ V.carrier, p.2 j ≠ 0)
    (keep : ∀ p ∈ (A.graphFamily.permuteVF σ).carrier, (g (contractHead f p)).2 j = p.2 (Fin.last m)) :
    let B := A.fixedHead q inc
    let V' := fixedHeadFamily (d := 2) V q inc
    ∃ C : StandardContraction .proper B.graphFamily σ,
      ((retainedTerminalComponent V' tags j (fun p hp => nz p hp.1)).relabel σ).Isomorphic (B.measured C) := by
  let B := A.fixedHead q inc
  let V' := fixedHeadFamily (d := 2) V q inc
  have e : B.graphFamily.permuteVF σ = fixedHeadFamily (d := 0) (A.graphFamily.permuteVF σ) q inc :=
    (congrArg (fun X => X.permuteVF σ) (A.fixedHead_graphFamily q inc)).trans
      (fixedHeadFamily_permuteVF (d := 0) A.graphFamily q inc σ)
  have H' := (H.fixedHead_proper I.covariance.section2.terms q inc).changeSource e
  have J' := J.fixedHead_proper I.covariance.section2.terms q inc
  have hB : IsProperInvariant O B.graphFamily.carrier :=
    (A.fixedHead_proper hA q inc).isProperInvariant_formGraph I.covariance
  let C : StandardContraction .proper B.graphFamily σ :=
    { StandardContraction.ofTwoHeads (kind := .proper) B.graphFamily_headStart (fun _ => hB) H' J' with
      arity := r
      tags := tags }
  have keepC (p) (hp : p ∈ (B.graphFamily.permuteVF σ).carrier) :
      (C.lift p).2 j = p.2 (Fin.last m) := keep p (cast_retained_mem e hp).1
  have h := B.measured_isomorphic_relabel_terminalComponent C I.algebra j (fun p hp => nz p hp.1) keepC
  rw [terminalRelabelPermutation_zero] at h
  exact ⟨C, h⟩

private theorem compare_fixedHeadPlane_proper {r s : ℕ} (A : ContractionPair S 2 m k)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (Ia : ∀ {t : ℕ} (a : Fin t → K), ContractionComparisonInputs (baseAt S a))
    {U U' : Fam 1 (k + 1)} {V V' : Fam 0 (k + 2)} {f f' g g'}
    (H : ContractionHead .proper (A.graphFamily.permuteVF order12) U f) (J : ContractionHead .proper U V g)
    (H' : ContractionHead .proper (A.graphFamily.permuteVF order21) U' f') (J' : ContractionHead .proper U' V' g')
    (tags : Fin r ≃ V.tags) (tags' : Fin s ≃ V'.tags) (j : V.tags) (j' : V'.tags)
    (nz : ∀ p ∈ V.carrier, p.2 j ≠ 0) (nz' : ∀ p ∈ V'.carrier, p.2 j' ≠ 0)
    (keep : ∀ p ∈ (A.graphFamily.permuteVF order12).carrier, (g (contractHead f p)).2 j = p.2 (Fin.last m))
    (keep' : ∀ p ∈ (A.graphFamily.permuteVF order21).carrier, (g' (contractHead f' p)).2 j' = p.2 (Fin.last m))
    (q : Fin k → RV0 O) :
    retainedRVComparison .proper (planeTerminalFiber V tags q j nz)
      (planeTerminalFiber (retainedReselect V' (activeHeadPermutation order21)) tags' q j' nz') := by
  obtain ⟨a, _, inc, down⟩ := exists_baseAt_rv_definition_descent Ia q
  let I := Ia a
  let B := A.fixedHead q inc
  let W := fixedHeadFamily V q inc
  let W' := fixedHeadFamily V' q inc
  let Y := retainedReselect V' (activeHeadPermutation order21)
  obtain ⟨C, hC⟩ := A.exists_fixedHeadPlane_proper I hA H J q inc tags j nz keep
  obtain ⟨D, hD⟩ := A.exists_fixedHeadPlane_proper I hA H' J' q inc tags' j' nz' keep'
  have hC' : (retainedTerminalComponent W tags j (fun p hp => nz p hp.1)).Isomorphic (B.measured C) := by
    simpa only [order12, MuRVObject.relabel_refl_eq] using hC
  have hD' := retainedTerminalComponent_reselect_iso I.algebra W' tags' j' (fun p hp => nz' p hp.1) order21
  rw [show order21.symm = order21 from Equiv.symm_swap _ _] at hD'
  have he : fixedHeadFamily Y q inc = retainedReselect W' order21 := fixedHeadFamily_reselect V' q inc order21
  have hF := baseChange_planeTerminalFiber_isomorphic V q inc I.algebra tags j nz
  have hG := baseChange_planeTerminalFiber_isomorphic Y q inc I.algebra tags' j' nz'
  have transport (X : RetainedFieldFamily M₀ (baseAt S a) 0 2) (eX : fixedHeadFamily Y q inc = X) :
      ∀ (jX : X.tags) (hX : ∀ p ∈ X.carrier, p.2 jX ≠ 0) (tX : Fin s ≃ X.tags),
        (cast (congrArg (fun T : RetainedFieldFamily M₀ (baseAt S a) 0 2 => Fin s ≃ T.tags) eX) tags' = tX) →
        (cast (congrArg (fun T : RetainedFieldFamily M₀ (baseAt S a) 0 2 => T.tags) eX) j' = jX) →
      (baseChangeObj inc (planeTerminalFiber Y tags' q j' nz')).Isomorphic
        (retainedTerminalComponent X tX jX hX) := by
    subst X
    intro jX hX tX et ej
    subst tX jX
    exact hG
  have hG' := transport _ he j' (fun p hp => nz' p hp.1) tags' rfl rfl
  have isoC := MuRVObject.isomorphic_trans' I.algebra hF hC'
  have isoD := MuRVObject.isomorphic_trans' I.algebra hG'
    (MuRVObject.isomorphic_trans' I.algebra (MuRVObject.isomorphic_symm' I.algebra hD') hD)
  have hbC := MuRVObject.isDoublyBounded_of_iso516 I (B.proper_measured_doublyBounded C)
    (MuRVObject.isomorphic_symm' I.algebra isoC)
  have hbD := MuRVObject.isDoublyBounded_of_iso516 I (B.proper_measured_doublyBounded D)
    (MuRVObject.isomorphic_symm' I.algebra isoD)
  have cmp := B.compareProperPlane_orders I (comparisonInputs_baseAt_append Ia a) (A.fixedHead_proper hA q inc) C D
  refine ⟨hbC, hbD, ispDb_of_rvDefinitionsDescend inc down ?_⟩
  exact corollary_5_7_db I.algebra
    ((muRVdb_lpcls_eq_iff I.algebra).mpr isoC).symm ((muRVdb_lpcls_eq_iff I.algebra).mpr isoD).symm cmp

/-- The proper plane comparison can be glued over all previously selected labels. -/
theorem compare_firstTwoHeads_headStart_proper {n : ℕ} (A : ContractionPair S (n + 2) m k)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    {U U' : Fam (n + 1) (k + 1)} {V V' : Fam n (k + 2)} {f f' g g'}
    (H : ContractionHead .proper A.graphFamily U f) (J : ContractionHead .proper U V g)
    (H' : ContractionHead .proper (A.graphFamily.permuteVF (Equiv.swap 0 1)) U' f')
    (J' : ContractionHead .proper U' V' g') :
    ∃ (j : V.tags) (j' : V'.tags) (nz : ∀ p ∈ V.carrier, p.2 j ≠ 0)
      (nz' : ∀ p ∈ V'.carrier, p.2 j' ≠ 0),
      (∀ p ∈ A.graphFamily.carrier, (g (contractHead f p)).2 j = p.2 (Fin.last m)) ∧
      (∀ p ∈ (A.graphFamily.permuteVF (Equiv.swap 0 1)).carrier,
        (g' (contractHead f' p)).2 j' = p.2 (Fin.last m)) ∧
      retainedFieldwiseComparison .proper V (retainedReselect V' (activeHeadPermutation order21)) j j' nz nz' := by
  obtain ⟨jU, hU, keepH⟩ := H.oldFormTag (Fin.last m) (fun _ hp => A.graphFamily_form_ne_zero hp)
  obtain ⟨jV, hV, keepJ⟩ := J.oldFormTag jU hU
  obtain ⟨jU', hU', keepH'⟩ := H'.oldFormTag (Fin.last m) (fun p hp =>
    A.graphFamily_form_ne_zero (p := (p.1 ∘ (Equiv.swap 0 1).symm, p.2)) hp)
  obtain ⟨jV', hV', keepJ'⟩ := J'.oldFormTag jU' hU'
  have keep (p) (hp : p ∈ A.graphFamily.carrier) : (g (contractHead f p)).2 jV = p.2 (Fin.last m) :=
    (keepJ _ (H.image_contractHead.2.subset (mem_image_of_mem _ hp))).trans (keepH p hp)
  have keep' (p) (hp : p ∈ (A.graphFamily.permuteVF (Equiv.swap 0 1)).carrier) :
      (g' (contractHead f' p)).2 jV' = p.2 (Fin.last m) :=
    (keepJ' _ (H'.image_contractHead.2.subset (mem_image_of_mem _ hp))).trans (keepH' p hp)
  refine ⟨jV, jV', hV, hV', keep, keep', ?_⟩
  intro a r s tags tags'
  let B := A.firstTwoSlice a
  have hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form := A.firstTwoCarrier_proper hA a
  have left : B.graphFamily.permuteVF order12 = A.graphFamily.firstTwoSlice (fieldTupleAssignment a) :=
    (RetainedFieldFamily.permuteVF_refl _).trans (A.firstTwoSlice_graphFamily a)
  have right : B.graphFamily.permuteVF order21 =
      (A.graphFamily.permuteVF (Equiv.swap 0 1)).firstTwoSlice (fieldTupleAssignment a) := by
    rw [A.firstTwoSlice_graphFamily a, RetainedFieldFamily.firstTwoSlice_swap]
    rfl
  obtain ⟨F, G, HF, HG, hLeft⟩ := twoFieldSlice_form H a left (H.twoFieldSlice_proper J a)
    (Fin.last m) jV (Fin.last m) keep (fun _ _ => rfl)
  obtain ⟨F', G', HF', HG', hRight⟩ := twoFieldSlice_form H' a right (H'.twoFieldSlice_proper J' a)
    (Fin.last m) jV' (Fin.last m) keep' (fun _ _ => rfl)
  let L := V.atFieldTuple (fieldTupleAssignment a)
  let R := V'.atFieldTuple (fieldTupleAssignment a)
  have nzL (p) (hp : p ∈ L.carrier) := hV (a, p.2) hp
  have nzR (p) (hp : p ∈ R.carrier) := hV' (a, p.2) hp
  have bound {X : Fam n (k + 2)} (p : IsProperInvariant O X.carrier) :
      IsDoublyBoundedRV O (Prod.snd '' (X.atFieldTuple (fieldTupleAssignment a)).carrier) := by
    refine isDoublyBoundedRV_mono p.doublyBounded ?_
    rintro t ⟨w, hw, rfl⟩
    exact ⟨(a, w.2), hw, rfl⟩
  have hVb : IsProperInvariant O V.carrier := by cases J with | proper J => exact J.targetProper
  have hVb' : IsProperInvariant O V'.carrier := by cases J' with | proper J' => exact J'.targetProper
  exact compare_planeTerminals_of_fibers (kind := .proper) (Ia a) (comparisonInputs_baseAt_append Ia a)
    L (retainedReselect R (activeHeadPermutation order21)) tags tags' jV jV' nzL nzR
    (fun _ => bound hVb) (fun _ => bound hVb') (fun q _ =>
      B.compare_fixedHeadPlane_proper hB (comparisonInputs_baseAt_append Ia a) HF HG HF' HG'
        tags tags' jV jV' nzL nzR hLeft hRight q)

/-- For a proper run, exchange its first two heads and then compare the common tail. -/
theorem compare_firstTwoRuns_headStart_proper {n d : ℕ} (A : ContractionPair S (n + 2) m k)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    {V V' : Fam 0 d} {f f'}
    (C : ContractionRun .proper A.graphFamily V f)
    (D : ContractionRun .proper (A.graphFamily.permuteVF (Equiv.swap 0 1)) V' f')
    (hd : d = (k + 2) + n) :
    ∃ (j : V.tags) (j' : V'.tags) (nz : ∀ p ∈ V.carrier, p.2 j ≠ 0)
      (nz' : ∀ p ∈ V'.carrier, p.2 j' ≠ 0),
      (∀ p ∈ A.graphFamily.carrier, (f p).2 j = p.2 (Fin.last m)) ∧
      (∀ p ∈ (A.graphFamily.permuteVF (Equiv.swap 0 1)).carrier, (f' p).2 j' = p.2 (Fin.last m)) ∧
      retainedFieldwiseComparison .proper V (retainedReselect V' (firstTwoRunLabelSwapWithHead k n hd))
        j j' nz nz' := by
  cases C with
  | next H C =>
    cases C with
    | next J C =>
      cases D with
      | next H' D =>
        cases D with
        | next J' D =>
          have step : RetainedHeadComparison .proper S :=
            retainedHeadComparison_proper_of_unary (fun a =>
              unaryRetainedHeadComparison_proper516 (Ia a) (comparisonInputs_baseAt_append Ia a))
          obtain ⟨jV, jV', hV, hV', keep, keep', common⟩ :=
            A.compare_firstTwoHeads_headStart_proper hA Ia H J H' J'
          have DR := D.reselect (activeHeadPermutation (k := k) (d := 2) order21)
          obtain ⟨j, j', nz, nz', form, form', terminal⟩ :=
            contractionRun_retainedFieldwiseComparison .proper step C DR jV jV' hV hV' common
          refine ⟨j, j', nz, nz', ?_, ?_, terminal⟩
          · intro p hp
            have h₁ := H.image_contractHead.2.subset (mem_image_of_mem _ hp)
            have h₂ := J.image_contractHead.2.subset (mem_image_of_mem _ h₁)
            exact (form _ h₂).trans (keep _ hp)
          · intro p hp
            have h₁ := H'.image_contractHead.2.subset (mem_image_of_mem _ hp)
            have h₂ := J'.image_contractHead.2.subset (mem_image_of_mem _ h₁)
            exact (form' _ h₂).trans (keep' _ hp)

end ContractionPair

end

end IntegrationTCVF.Section5

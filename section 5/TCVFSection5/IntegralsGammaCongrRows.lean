module

import all TCVFSection5.IntegralsGammaCongrRepresentatives

/-!
RV witnesses for signed diamond isomorphisms and definable comparisons of RV rows.
Bounded annular paths and finite-fiber recoding give common signed forms.
-/

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set
open scoped BigOperators Classical

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Γ₀" => WithZero (SignedValueGroup O)
local notation "sv" => signedValue O hO.out

attribute [local instance] instPreorderTopologyGamma

variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n : ℕ}

private def RVBridge {T : SortedSubstructure M₀} {k : ℕ}
    (U V : (muRVdb M₀ T).Obj k) : Prop :=
  ∃ X Y : (muRVdb M₀ T).Obj k,
    X.1.toGamma = Y.1.toGamma ∧ IspDb U X ∧ IspDb V Y

private theorem rvBridge_of_gammaHom {T : SortedSubstructure M₀}
    (I : ContractionComparisonInputs T)
    (Ia : ∀ {d : ℕ} (b : Fin d → K), ContractionComparisonInputs (baseAt T b))
    {k : ℕ} (U V : (muRVdb M₀ T).Obj k)
    (bU : IsDoublyBoundedRV O U.1.carrier)
    (bV : IsDoublyBoundedRV O V.1.carrier)
    (f : Nonempty (GammaDiamondHom
      (MuGammaRVObject.lift U.1.toGamma) (MuGammaRVObject.lift V.1.toGamma))) :
    RVBridge U V := by
  let hU := MuRVObject.isProperInvariantObject_lift I.covariance U.1 U.2 bU
  let hV := MuRVObject.isProperInvariantObject_lift I.covariance V.1 V.2 bV
  obtain ⟨B, hB, eB, g⟩ := lemma_4_30_hom I.covariance I.vf I.points f.some
    (MuRVObject.lift U.1) hU (MuRVObject.lift_toGamma U.1)
  let W : (muVFDiamond T).Obj k := ⟨B, hB⟩
  let Z : (muVFDiamond T).Obj k := ⟨MuRVObject.lift V.1, hV⟩
  have he : diamondToGammaObj I.covariance W = diamondToGammaObj I.covariance Z :=
    Subtype.ext (eB.trans (MuRVObject.lift_toGamma V.1).symm)
  obtain ⟨X, Y, e, hX, hY⟩ :=
    exists_common_rvdb_decoration I.algebra I.vf I.preparation I.lift I.covariance W Z he
  have hu := diamondLiftClass_eq I.algebra I.covariance I.vf I.preparation I.lift U bU
  have hv := diamondLiftClass_eq I.algebra I.covariance I.vf I.preparation I.lift V bV
  have hg := (muVFDiamondLevels_lpcls_eq_iff_hom I.covariance I.vf
    (A := ⟨MuRVObject.lift U.1, hU⟩) (B := W)).mpr g
  exact ⟨X, Y, e, ispDb_of_diamondLiftClass_eq I Ia U X (hu.trans (hg.trans hX.symm)),
    ispDb_of_diamondLiftClass_eq I Ia V Y (hv.trans hY.symm)⟩

local notation "Rows" j => RelativeMuRVObjectScheme S (RVVariables (Fin j))
private abbrev rvBase (S : SortedSubstructure M₀) {j : ℕ} (q : Fin j → RV0 O) :=
  (M₀).termGenerated (namedTuple S (rvTupleAssignment q))

local notation "RvBase" q => rvBase S q

private abbrev rowRealize {j k : ℕ} (X : Rows j) (dx : X.labels.data.degree = k)
    (q : Fin j → RV0 O) (hx : X.valid (rvTupleAssignment q)) :
    MuRVObject M₀ (RvBase q) k :=
  dx ▸ X.realize (rvTupleAssignment q) hx

private def RowCmp {j k : ℕ} (X Y : Rows j)
    (dx : X.labels.data.degree = k) (dy : Y.labels.data.degree = k)
    (q : Fin j → RV0 O) : Prop :=
  ∃ (hx : X.valid (rvTupleAssignment q)) (hy : Y.valid (rvTupleAssignment q)),
    ∃ (bu : (rowRealize X dx q hx).IsDoublyBounded)
      (bv : (rowRealize Y dy q hy).IsDoublyBounded),
      IspDb ⟨rowRealize X dx q hx, bu⟩ ⟨rowRealize Y dy q hy, bv⟩

private theorem rowBound_iff {j k : ℕ} (X : Rows j) (dx : X.labels.data.degree = k)
    (q : Fin j → RV0 O) (hx : X.valid (rvTupleAssignment q)) :
    RelativeLabelDoublyBounded X.labels.graph (rvTupleAssignment q) ↔
      (rowRealize X dx q hx).IsDoublyBounded := by
  subst k
  exact relativeLabelDoublyBounded_iff (rvTupleAssignment q)
    (X.realize (rvTupleAssignment q) hx) (X.realize_labelRelation _ hx)

private def BoundedPath {j d : ℕ} {X Y : Rows j}
    (F : RelativeMuRVPathScheme d X Y) (p : SortedAssignment (CanonicalSort O) (RVVariables (Fin j))) :
    Prop := by
  induction F with
  | @iso A B f =>
    exact A.valid p ∧ B.valid p ∧ f.valid p ∧
      RelativeLabelDoublyBounded A.labels.graph p ∧ RelativeLabelDoublyBounded B.labels.graph p
  | @cons A B step tail ih =>
    exact step.valid true p ∧ RelativeLabelDoublyBounded A.labels.graph p ∧ ih

private theorem boundedPath_definable {j d : ℕ} {X Y : Rows j}
    (F : RelativeMuRVPathScheme d X Y) {T : OrderedFieldTerms L}
    (hT : InterpretsOrderedFieldTerms (A := K) T) :
    SortedDefinableOver M₀ S.carrier {p | BoundedPath F p} := by
  induction F with
  | @iso A B f =>
    exact A.valid_definable.inter (B.valid_definable.inter ((f.valid_definable hT).inter
      ((relativeLabelDoublyBounded_definable A.labels.definable).inter
        (relativeLabelDoublyBounded_definable B.labels.definable))))
  | @cons A B step tail ih =>
    exact (step.valid_definable true hT).inter
      ((relativeLabelDoublyBounded_definable A.labels.definable).inter ih)

private theorem exists_boundedPath {j d : ℕ} {A B : Rows j} (q : Fin j → RV0 O)
    (I : RVAlgebraInputs (RvBase q))
    (sat : ∀ l, RealizesFinitelySatisfiableTypes M₀
      (WithBase (RvBase q).carrier (RVVariables (Fin l)))
      (BaseAssignments (RvBase q).carrier (RVVariables (Fin l))))
    (hA : A.valid (rvTupleAssignment q)) (hB : B.valid (rvTupleAssignment q))
    (dA : A.labels.data.degree = d + 1) (dB : B.labels.data.degree = d + 1)
    (bA : (rowRealize A dA q hA).IsDoublyBounded)
    (bB : (rowRealize B dB q hB).IsDoublyBounded)
    {m : ℕ} {Y : (muRVdb M₀ (RvBase q)).Obj (d + 1)}
    (h : IsDbBlowupOfLength m ⟨rowRealize A dA q hA, bA⟩ Y)
    (f : Y.1.Isomorphic (rowRealize B dB q hB)) :
    ∃ F : RelativeMuRVPathScheme d A B, BoundedPath F (rvTupleAssignment q) := by
  have hbound := (rowBound_iff A dA q hA).mpr bA
  induction m generalizing A with
  | zero =>
    have e : rowRealize A dA q hA = Y.val := congrArg Subtype.val h
    obtain ⟨F, hF⟩ := RelativeMuRVIsomorphismScheme.exists_of_hom (rvTupleAssignment q) hA hB dA dB
      I.toRVRegularityInputs (by change (rowRealize A dA q hA).Hom _; rw [e]; exact f.some)
    exact ⟨.iso F, hA, hB, hF, hbound, (rowBound_iff B dB q hB).mpr bB⟩
  | succ m ih =>
    obtain ⟨X, ⟨D, hD, eqX⟩, hpath⟩ := h
    obtain ⟨step, v, e⟩ := RelativeMuRVPathStepScheme.exists_of_actual_eq true
      (rvTupleAssignment q) hA dA I sat D (by simp) (fun _ => hD)
    have eX : step.result.realize (rvTupleAssignment q) (step.result_valid v) = X.val :=
      e.trans eqX.symm
    have bStep : (step.result.realize (rvTupleAssignment q) (step.result_valid v)).IsDoublyBounded :=
      eX.symm ▸ X.property
    have eSub : (⟨_, bStep⟩ : (muRVdb M₀ (RvBase q)).Obj (d + 1)) = X := Subtype.ext eX
    obtain ⟨tail, hv⟩ := ih (step.result_valid v) rfl bStep (eSub.symm ▸ hpath)
      ((rowBound_iff step.result rfl q (step.result_valid v)).mpr bStep)
    exact ⟨.cons step tail, v, hbound, hv⟩

private theorem realizeAnnularOutput {j d : ℕ} {A : Rows j}
    (C : RelativeMuRVCenterScheme A d) (q : Fin j → RV0 O)
    (v : C.valid true (rvTupleAssignment q)) (b : ℕ)
    (vb : (C.output b).valid (rvTupleAssignment q))
    (I : RVRegularityInputs (RvBase q)) :
    let U := rowRealize C.center C.hom.left_degree q v.2.1
    ∃ (h : FiniteDelete U C.slot) (t : Aperture U), t.IsAnnular ∧
      rowRealize (C.output b) C.hom.left_degree q vb = elementaryBlowup U C.slot h t := by
  obtain ⟨center, F, slot, bound, G, hG⟩ := C
  have hd := F.left_degree
  obtain ⟨⟨⟨degree, arity, tags, htags⟩, graph, hgraph, bound'⟩, weights, hweights⟩ := center
  change degree = d + 1 at hd
  subst degree
  let B : Rows j := ⟨⟨⟨d + 1, arity, tags, htags⟩, graph, hgraph, bound'⟩, weights, hweights⟩
  let C : RelativeMuRVCenterScheme A d := ⟨B, F, slot, bound, G, hG⟩
  let p := rvTupleAssignment (X := CanonicalSort O) q
  change C.valid true p at v
  let U := B.realize p v.2.1
  let V := (C.output b).realize p vb
  obtain ⟨t, ht, hann⟩ := B.exists_aperture p v.2.1 true hG v.2.2.2.2.1
  let hj : FiniteDelete U slot := (C.realize true p v I).2.1
  let Y := elementaryBlowup U slot hj t
  change ∃ (h : FiniteDelete U slot) (t : Aperture U), t.IsAnnular ∧
    V = elementaryBlowup U slot h t
  refine ⟨hj, t, fun x => (hann x).1, ?_⟩
  have hm (w : Fin (arity + 2) → RV0 O) : w ∈ V.carrier ↔ w ∈ Y.carrier :=
    C.outputTags_at true p v t ht (rvTupleAssignment w)
  refine muRVObject_eq_of_data (U := Y) (V := V) rfl (by ext w; exact hm w) ?_
  intro x
  let y : Y.carrier := ⟨x.val, (hm _).mp x.property⟩
  change V.label x = Y.label y ∧ V.form x = Y.form y
  have hl := ((C.output b).realize_labelRelation p vb
    (rvTupleAssignment x.val) (rvTupleAssignment (V.label x))).mpr ⟨x.property, rfl⟩
  have hw := (C.output b).realize_form_graph p vb x
  exact ⟨(C.outputLabels_at true p v t ht y _).mp hl,
    (C.outputWeights_at true p v t ht y (rvTupleAssignment (fun _ : Fin 1 => V.form x))).mp hw⟩

private theorem realizeAnnularStep {j d : ℕ} {A : Rows j}
    (D : RelativeMuRVPathStepScheme A d) (q : Fin j → RV0 O)
    (v : D.valid true (rvTupleAssignment q)) (I : RVAlgebraInputs (RvBase q))
    (bA : (rowRealize A D.data.degree q v.1.1).IsDoublyBounded)
    (bB : (D.result.realize (rvTupleAssignment q) (D.result_valid v)).IsDoublyBounded) :
    DbBlowupStep ⟨rowRealize A D.data.degree q v.1.1, bA⟩
      ⟨D.result.realize (rvTupleAssignment q) (D.result_valid v), bB⟩ := by
  have hd := D.data.degree
  obtain ⟨⟨⟨degree, arity, tags, htags⟩, graph, hgraph, bound⟩, weights, hweights⟩ := A
  change degree = d + 1 at hd
  subst degree
  let A : Rows j := ⟨⟨⟨d + 1, arity, tags, htags⟩, graph, hgraph, bound⟩, weights, hweights⟩
  let p := rvTupleAssignment (X := CanonicalSort O) q
  let U := A.realize p v.1.1
  let cut (i : Fin (D.data.count + 1)) : Set (Fin arity → RV0 O) :=
    relativeTagSet p (D.data.cuts i)
  let loci (i : Fin D.data.count) := U.carrier ∩ cut i.succ
  have hL (i : Fin D.data.count) : isRVSet M₀ (RvBase q) (loci i) :=
    U.definable.inter (realized_relative_tag_definable p (D.data.cuts_definable i.succ))
  have disj : Pairwise fun (i j : Fin D.data.count) => Disjoint (loci i) (loci j) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy =>
      v.1.2.1.2 i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) (rvTupleAssignment x) ⟨hx.2, hy.2⟩
  let V (i : Fin D.data.count) := rowRealize (D.data.center i).center
    (D.data.center i).hom.left_degree q (v.1.2.2 i).2.1
  have h (i : Fin D.data.count) := (D.data.center i).realize true p (v.1.2.2 i) I.toRVRegularityInputs
  have hiso (i : Fin D.data.count) :
      (V i).Isomorphic (U.restrict (loci i) (hL i) inter_subset_left) :=
    MuRVObject.isomorphic_trans' I (h i).1
      (A.restrict_realize_isomorphic (D.data.cuts_definable i.succ) p v.1.1 I.toRVRegularityInputs)
  choose hj t ht he using fun i => realizeAnnularOutput (D.data.center i) q (v.1.2.2 i)
    (D.outputBound i) (v.2 i) I.toRVRegularityInputs
  let B : BlowupData U := ⟨D.data.count, loci, hL, fun _ => inter_subset_left, disj, V,
    fun i => (hiso i).some, fun i => (D.data.center i).slot, hj, t⟩
  have hcut (x : Fin arity → RV0 O) :
      x ∈ cut 0 ↔ x ∈ U.carrier \ B.locusUnion := by
    constructor
    · intro hx
      refine ⟨(v.1.2.1.1 _).mpr ⟨0, hx⟩, ?_⟩
      rintro hu
      obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      exact v.1.2.1.2 0 i.succ (Fin.succ_ne_zero i).symm _ ⟨hx, hi.2⟩
    · rintro ⟨hx, hs⟩
      obtain ⟨i, hi⟩ := (v.1.2.1.1 _).mp hx
      exact Fin.cases (fun h => h) (fun l hl => (hs (mem_iUnion.mpr ⟨l, hx, hl⟩)).elim) i hi
  have summandValid (i : Fin (D.data.count + 1)) : (D.summand i).valid p := by
    refine Fin.cases ?_ (fun i => v.2 i) i
    exact A.restrict_valid (D.data.cuts_definable 0) v.1.1
  refine ⟨B, fun i => ⟨ht i, (h i).2.2.2 rfl⟩, ?_⟩
  change D.result.realize p (D.result_valid v) = B.result
  refine (RelativeMuRVTagSum.realize_eq D.summand D.summand_degree
    p summandValid (D.result_valid v)).trans ?_
  unfold BlowupData.result
  apply congrArg tagSum
  funext i
  refine Fin.cases ?_ (fun i => he i) i
  exact A.restrict_realize_eq (D.data.cuts_definable 0) p v.1.1 B.isRVSet_compl sdiff_subset hcut

private theorem BoundedPath.realize {j d : ℕ} {A B : Rows j}
    (F : RelativeMuRVPathScheme d A B) (q : Fin j → RV0 O)
    (I : RVAlgebraInputs (RvBase q)) (v : BoundedPath F (rvTupleAssignment q))
    (dA : A.labels.data.degree = d + 1) (dB : B.labels.data.degree = d + 1) :
    ∃ (hA : A.valid (rvTupleAssignment q)) (hB : B.valid (rvTupleAssignment q))
      (bA : (rowRealize A dA q hA).IsDoublyBounded)
      (_bB : (rowRealize B dB q hB).IsDoublyBounded)
      (X : (muRVdb M₀ (RvBase q)).Obj (d + 1)) (m : ℕ),
      IsDbBlowupOfLength m ⟨rowRealize A dA q hA, bA⟩ X ∧
        X.1.Isomorphic (rowRealize B dB q hB) := by
  induction F with
  | @iso A B f =>
    obtain ⟨hA, hB, hf, hbA, hbB⟩ := v
    exact ⟨hA, hB, (rowBound_iff A dA q hA).mp hbA, (rowBound_iff B dB q hB).mp hbB,
      _, 0, rfl, f.isomorphic _ hf hA hB I.toRVRegularityInputs⟩
  | @cons A B step tail ih =>
    obtain ⟨hs, hb, ht⟩ := v
    obtain ⟨_, hB, br, bB, X, m, hm, hi⟩ := ih ht rfl dB
    let ba := (rowBound_iff A dA q hs.1.1).mp hb
    exact ⟨hs.1.1, hB, ba, bB, X, m + 1, ⟨_, realizeAnnularStep step q hs I ba br, hm⟩, hi⟩

private theorem rowCmp_definable_piece {j k : ℕ} (I : ContractionComparisonInputs S)
    (Ia : ∀ {d : ℕ} (a : Fin d → K), ContractionComparisonInputs (baseAt S a))
    (A B : Rows j) (dA : A.labels.data.degree = k) (dB : B.labels.data.degree = k)
    (q : Fin j → RV0 O) (hq : RowCmp A B dA dB q) :
    ∃ D : Set (Fin j → RV0 O), isRVSet M₀ S D ∧ q ∈ D ∧
      ∀ z ∈ D, RowCmp A B dA dB z := by
  have base (z : Fin j → RV0 O) : S.adjoinRV (range z) = RvBase z :=
    sortedSubstructure_eq_of_carriers (S.adjoinRV_range z)
  let alg (z : Fin j → RV0 O) : RVAlgebraInputs (RvBase z) :=
    base z ▸ rvAlgebraInputs_adjoinRV I Ia z
  have sat (z : Fin j → RV0 O) (l : ℕ) : RealizesFinitelySatisfiableTypes M₀
      (WithBase (RvBase z).carrier (RVVariables (Fin l)))
      (BaseAssignments (RvBase z).carrier (RVVariables (Fin l))) :=
    base z ▸ saturation_adjoinRV Ia z l
  obtain ⟨ha, hb, ba, bb, h⟩ := hq
  cases k with
  | zero =>
    obtain ⟨f⟩ := ContractionPair.ispDb_zero_isomorphic h
    obtain ⟨F, hF⟩ := RelativeMuRVIsomorphismScheme.exists_of_hom (rvTupleAssignment q)
      ha hb dA dB (alg q).toRVRegularityInputs f
    let good (p : SortedAssignment (CanonicalSort O) (RVVariables (Fin j))) :=
      A.valid p ∧ B.valid p ∧ F.valid p ∧
      RelativeLabelDoublyBounded A.labels.graph p ∧ RelativeLabelDoublyBounded B.labels.graph p
    have hg : SortedDefinableOver M₀ S.carrier {p | good p} :=
      A.valid_definable.inter (B.valid_definable.inter ((F.valid_definable I.algebra.interpret).inter
        ((relativeLabelDoublyBounded_definable A.labels.definable).inter
          (relativeLabelDoublyBounded_definable B.labels.definable))))
    refine ⟨{z | good (rvTupleAssignment z)}, ?_,
      ⟨ha, hb, hF, (rowBound_iff A dA q ha).mpr ba, (rowBound_iff B dB q hb).mpr bb⟩, ?_⟩
    · obtain ⟨φ, hφ⟩ := hg
      exact ⟨φ, fun p => (Iff.of_eq (congrArg good (rvTuple_eta p))).trans (hφ p)⟩
    · rintro z ⟨va, vb, vf, bza, bzb⟩
      exact ⟨va, vb, (rowBound_iff A dA z va).mp bza, (rowBound_iff B dB z vb).mp bzb,
        _, _, 0, 0, rfl, rfl, F.isomorphic _ vf va vb (alg z).toRVRegularityInputs⟩
  | succ d =>
    obtain ⟨X, Y, m, l, hm, hl, f⟩ := h
    obtain ⟨C, vc, dc, ec⟩ := relative_muRVObject_scheme_of_actual_eq (rvTupleAssignment q)
      Y.1 (sat q (d + 1))
    change rowRealize C dc q vc = Y.val at ec
    let bc : (rowRealize C dc q vc).IsDoublyBounded := ec.symm ▸ Y.2
    obtain ⟨F, hF⟩ := exists_boundedPath q (alg q) (sat q) ha vc dA dc ba bc hm (ec.symm ▸ f)
    obtain ⟨G, hG⟩ := exists_boundedPath q (alg q) (sat q) hb vc dB dc bb bc hl
      (ec.symm ▸ MuRVObject.isomorphic_refl (alg q).laws (alg q).sat Y.1)
    refine ⟨{z | BoundedPath F (rvTupleAssignment z) ∧ BoundedPath G (rvTupleAssignment z)}, ?_,
      ⟨hF, hG⟩, ?_⟩
    · obtain ⟨φ, hφ⟩ := (boundedPath_definable F I.algebra.interpret).inter
        (boundedPath_definable G I.algebra.interpret)
      refine ⟨φ, fun p => ?_⟩
      change (BoundedPath F (rvTupleAssignment (p .rv)) ∧
        BoundedPath G (rvTupleAssignment (p .rv))) ↔ _
      rw [rvTuple_eta]
      exact hφ p
    · rintro z ⟨hF, hG⟩
      obtain ⟨va, _, bza, _, P, a, hp, fp⟩ := BoundedPath.realize F z (alg z) hF dA dc
      obtain ⟨vb, _, bzb, _, Q, b, hq, fq⟩ := BoundedPath.realize G z (alg z) hG dB dc
      exact ⟨va, vb, bza, bzb, P, Q, a, b, hp, hq,
        MuRVObject.isomorphic_trans' (alg z) fp (MuRVObject.isomorphic_symm' (alg z) fq)⟩

/-- The label and finite-fiber rank code used for both decorations. -/
private theorem exists_rank_code (I : RVAlgebraInputs S)
    {k : ℕ} (U : MuRVObject M₀ S k) (hU : U.IsDoublyBounded) :
    ∃ c : U.carrier → Fin (k + 1) → RV0 O, Function.Injective c ∧
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) c) ∧
      (∀ x, Fin.init (c x) = U.label x) ∧ IsDoublyBoundedRV O (range c) := by
  let F := I.terms
  let hF := I.interpret
  classical
  letI rvOrder := rvLinearOrder O hO.out
  let lt (x y : Fin U.arity → RV0 O) := toLex x < toLex y
  let R := U.toRVObject
  have hlt := canonical_lex_definable (J := L) O hO.out P S (n := U.arity)
  obtain ⟨n, hdisj, hcover⟩ := R.tag_partition lt (fun D hD hanti hne => I.sat D hD hanti hne)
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
    letI residueOrder := residueLinearOrder O hO.out
    letI residueOrderedRing := residue_isOrderedRing O hO.out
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
  refine ⟨code, hinj, hcode, fun x => Fin.init_snoc _ _, ?_⟩
  · obtain ⟨δ, hδ, hb⟩ := RVObject.exists_label_bound (U := R) hU
    have hmin : min δ 1 ≠ 0 := ne_of_gt (lt_min (zero_lt_iff.mpr hδ) zero_lt_one)
    have hinv : δ⁻¹ ≤ (min δ 1)⁻¹ := (inv_le_inv₀ (zero_lt_iff.mpr hδ)
      (zero_lt_iff.mpr hmin)).mpr (min_le_left _ _)
    refine (isDoublyBoundedRV_iff (range code)).mpr ⟨min δ 1, hmin, ?_⟩
    rintro _ ⟨x, rfl⟩ j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simpa only [code, Fin.snoc_last, hunit] using And.intro (min_le_right δ 1)
        ((one_le_inv₀ (zero_lt_iff.mpr hmin)).mpr (min_le_right δ 1))
    · simpa only [code, Fin.snoc_castSucc] using
        And.intro ((min_le_left δ 1).trans (hb x l).1) ((hb x l).2.trans hinv)

private theorem recode_rvBridge {T : SortedSubstructure M₀}
    (I : RVAlgebraInputs T) {k : ℕ} {U V : (muRVdb M₀ T).Obj k} (h : RVBridge U V) :
    ∃ (X Y : (muRVdb M₀ T).Obj k) (ax : X.1.arity = k + 1) (ay : Y.1.arity = k + 1),
      let cx := fun t : Fin (k + 1) → RV0 O => t ∘ Fin.cast ax
      let cy := fun t : Fin (k + 1) → RV0 O => t ∘ Fin.cast ay
      (∀ t, cx t ∈ X.1.carrier ↔ cy t ∈ Y.1.carrier) ∧
      (∀ (t) (hx : cx t ∈ X.1.carrier), X.1.label ⟨cx t, hx⟩ = Fin.init t) ∧
      (∀ (t) (hy : cy t ∈ Y.1.carrier), Y.1.label ⟨cy t, hy⟩ = Fin.init t) ∧
      (∀ (t) (hx : cx t ∈ X.1.carrier) (hy : cy t ∈ Y.1.carrier),
        sv (X.1.form ⟨cx t, hx⟩) = sv (Y.1.form ⟨cy t, hy⟩)) ∧
      IsDoublyBoundedRV O {t | cx t ∈ X.1.carrier} ∧ IspDb U X ∧ IspDb V Y := by
  obtain ⟨⟨⟨R, f, hf, hfg⟩, dbf⟩, ⟨⟨R', g, hg, hgg⟩, dbg⟩, e, hfU, hgV⟩ := h
  have he := congrArg MuGammaRVObject.toRVObject e
  change R = R' at he
  subst R'
  let A : MuRVObject M₀ T k := ⟨R, f, hf, hfg⟩
  let B : MuRVObject M₀ T k := ⟨R, g, hg, hgg⟩
  have hfg' (x : R.carrier) : sv (f x) = sv (g x) := by
    change A.toGamma = B.toGamma at e
    have hs := (MuGammaRVObject.mk.inj e).2
    exact (signedLabel_coe O hO.out (hf x)).symm.trans
      ((congrArg (fun t : SignedValueGroup O => (t : Γ₀))
        (congrFun (eq_of_heq hs) x)).trans (signedLabel_coe O hO.out (hg x)))
  obtain ⟨c, hc, dc, hl, hb⟩ := exists_rank_code I A dbf
  let W := range c
  let E := Equiv.ofInjective c hc
  have hi := definable_rvGraph_inverse (M := M₀) (A := T.carrier) E dc
  let recode (Z : MuRVObject M₀ T k) (hZ : Z.toRVObject = R) : MuRVObject M₀ T k := by
    obtain ⟨R', w, hw, dw⟩ := Z
    change R' = R at hZ
    subst R'
    exact { arity := k + 1
            carrier := W
            definable := definable_range_of_rvGraph c dc
            label := R.label ∘ E.symm
            graph := definable_rvGraph_comp E.symm
              (fun x => (⟨R.label x, mem_univ _⟩ : (univ : Set (Fin k → RV0 O)))) hi R.graph
            nonzero := fun x => R.nonzero (E.symm x)
            finiteFibers := fun a => (R.finiteFibers a).preimage (f := E.symm) E.symm.injective.injOn
            form := w ∘ E.symm
            form_ne_zero := fun x => hw (E.symm x)
            form_graph := definable_rvGraph_comp E.symm
              (fun x => (⟨fun _ => w x, mem_univ _⟩ : (univ : Set (Fin 1 → RV0 O)))) hi dw }
  let X := recode A rfl
  let Y := recode B rfl
  have hx : X.IsDoublyBounded := ⟨dbf.choose, fun x => dbf.choose_spec (E.symm x)⟩
  have hy : Y.IsDoublyBounded := hx
  have label (x : R.carrier) : R.label (E.symm (E x)) = R.label x :=
    congrArg R.label (E.symm_apply_apply x)
  have isoX : A.Isomorphic X := isomorphic_of_diamond_recoding I.laws I.sat E dc label
    (fun x => congrArg f (E.symm_apply_apply x))
  have isoY : B.Isomorphic Y := isomorphic_of_diamond_recoding I.laws I.sat E dc label
    (fun x => congrArg g (E.symm_apply_apply x))
  let cmp := lemma524IspDb_equivalence I k
  refine ⟨⟨X, hx⟩, ⟨Y, hy⟩, rfl, rfl, fun t => Iff.rfl, ?_, ?_, ?_, ?_,
    cmp.trans hfU ⟨_, _, 0, 0, rfl, rfl, isoX⟩, cmp.trans hgV ⟨_, _, 0, 0, rfl, rfl, isoY⟩⟩
  · intro t ht
    change t ∈ W at ht
    change R.label (E.symm (⟨t, ht⟩ : W)) = Fin.init t
    exact (hl (E.symm ⟨t, ht⟩)).symm.trans (congrArg Fin.init (congrArg Subtype.val (E.apply_symm_apply ⟨t, ht⟩)))
  · intro t ht
    change t ∈ W at ht
    change R.label (E.symm (⟨t, ht⟩ : W)) = Fin.init t
    exact (hl (E.symm ⟨t, ht⟩)).symm.trans (congrArg Fin.init (congrArg Subtype.val (E.apply_symm_apply ⟨t, ht⟩)))
  · exact fun t ht _ => hfg' (E.symm ⟨t ∘ Fin.cast rfl, ht⟩)
  · change IsDoublyBoundedRV O W
    exact hb

end IntegrationTCVF.Section5

module

public import TCVFSection5.Lemma516WeightsAndJacobians
public import TCVFSection5.Lemma516ObjectsAndApertures
public import Section5.DefinableBijectionSchemes
public import Section5.RelativeElementaryDescent
public import TCVFSection5.RVMorphismAlgebra
public import Section5.RelativeFiberPartitions
import Mathlib.Combinatorics.Pigeonhole

/-!
# Relative measured isomorphisms and blowup data

Realizes named isomorphisms on fibers and describes the admissible centers, locus
restrictions, and tagged sums needed to name elementary blowup steps.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

/-! ### Relative measured morphisms between named RV objects -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {W : TCsort → Type}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "R" n => RVVariables (Fin n)
local notation "RV" => RV0 O

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem rvTuple_eta {n : ℕ} (a : SortedAssignment Z (R n)) :
    rvTupleAssignment (a .rv) = a := by
  funext s i
  cases s
  · exact i.elim
  · rfl

private theorem muRVObject_eq_of_data {T : SortedSubstructure M₀} {k : ℕ}
    {U V : MuRVObject M₀ T k} (h : V.arity = U.arity)
    (hc : V.carrier = (fun t : Fin V.arity → RV0 O => t ∘ Fin.cast h.symm) ⁻¹' U.carrier)
    (hv : ∀ x : V.carrier, let y : U.carrier := ⟨x.val ∘ Fin.cast h.symm,
      Eq.mp (congrArg (x.val ∈ ·) hc) x.property⟩; V.label x = U.label y ∧ V.form x = U.form y) :
    V = U := by
  obtain ⟨⟨uArity, uCarrier, uDef, uLabel, uGraph, uNonzero, uFinite⟩, uForm, uNz, uFormGraph⟩ := U
  obtain ⟨⟨vArity, vCarrier, vDef, vLabel, vGraph, vNonzero, vFinite⟩, vForm, vNz, vFormGraph⟩ := V
  change vArity = uArity at h
  subst vArity
  have e : vCarrier = uCarrier := hc
  subst vCarrier
  have el : vLabel = uLabel := funext fun x => (hv x).1
  have ef : vForm = uForm := funext fun x => (hv x).2
  subst vLabel
  subst vForm
  rfl

/-- An actual measured object can be recovered exactly from its named carrier and graphs. -/
theorem relative_muRVObject_scheme_of_actual_eq (p : SortedAssignment Z W) {k : ℕ}
    (U : MuRVObject M₀ ((M₀).termGenerated (namedTuple S p)) k)
    (sat : let T := (M₀).termGenerated (namedTuple S p)
      RealizesFinitelySatisfiableTypes M₀ (WithBase T.carrier (R k))
        (BaseAssignments T.carrier (R k))) :
    ∃ (A : RelativeMuRVObjectScheme S W) (v : A.valid p)
      (hd : A.labels.data.degree = k), hd ▸ A.realize p v = U := by
  obtain ⟨A, v, hd, ha, hc, h⟩ := relative_muRVObject_scheme_of_actual p U sat
  obtain ⟨⟨⟨degree, arity, tags, hTags⟩, graph, hGraph, bound⟩, weights, hWeights⟩ := A
  change degree = k at hd
  subst degree
  exact ⟨_, v, rfl, muRVObject_eq_of_data ha hc h⟩

/-- A weight scheme with coordinate projections to two fixed relative measured objects. -/
structure RelativeMuRVIsomorphismScheme
    (A B : RelativeMuRVObjectScheme S W) (k : ℕ) where
  weight : RelativeWeightScheme (L := L) (O := O) (P := P) S W k
  source_arity : weight.sourceArity = A.labels.data.arity
  target : Fin B.labels.data.arity → Fin weight.arity
  left_degree : A.labels.data.degree = k
  right_degree : B.labels.data.degree = k

namespace RelativeMuRVIsomorphismScheme

variable {A B : RelativeMuRVObjectScheme S W} {k : ℕ}
  (F : RelativeMuRVIsomorphismScheme A B k)

@[expose] def source : Fin A.labels.data.arity → Fin F.weight.arity :=
  F.weight.source ∘ Fin.cast F.source_arity.symm

@[expose] def graph :
    Set (SortedAssignment Z (SumVariables (SumVariables W (R A.labels.data.arity))
      (R B.labels.data.arity))) :=
  {q | ∃ d : Fin F.weight.arity → RV0 O,
    appendRVAssignment (fun s => q s ∘ Sum.inl ∘ Sum.inl) d ∈ F.weight.graph ∧
      (∀ i, d (F.source i) = q .rv (.inl (.inr i))) ∧
      ∀ j, d (F.target j) = q .rv (.inr j)}

theorem graph_definable : SortedDefinableOver M₀ S.carrier F.graph := by
  let Q := SumVariables (SumVariables W (R A.labels.data.arity)) (R B.labels.data.arity)
  let T := SumVariables Q (R F.weight.arity)
  let ρ : ∀ s, AddRVBlock W F.weight.arity s → T s
    | .vf => Sum.inl ∘ Sum.inl ∘ Sum.inl
    | .rv => Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr
  have hs (i : Fin A.labels.data.arity) := SortedDefinableOver.coordinate_eq (M := M₀)
    (A := S.carrier) (Var := T) .rv (.inr (F.source i)) (.inl (.inl (.inr i)))
  have ht (i : Fin B.labels.data.arity) := SortedDefinableOver.coordinate_eq (M := M₀)
    (A := S.carrier) (Var := T) .rv (.inr (F.target i)) (.inl (.inr i))
  have h := definable_project_mixed <| (F.weight.graph_definable.pullback_relabel ρ).inter
    ((SortedDefinableOver.iInter hs).inter (SortedDefinableOver.iInter ht))
  convert h using 1
  ext q
  simp only [graph, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  have eq (d : SortedAssignment Z (R F.weight.arity)) :
      (fun s => appendAssignments q d s ∘ ρ s) =
        appendRVAssignment (fun s => q s ∘ Sum.inl ∘ Sum.inl) (d .rv) := by
    funext s i
    cases s
    · rfl
    · cases i <;> rfl
  change _ ↔ ∃ d : SortedAssignment Z (R F.weight.arity),
    (fun s => appendAssignments q d s ∘ ρ s) ∈ F.weight.graph ∧ _
  simp only [eq]
  exact ⟨fun ⟨d, hd, hs', ht'⟩ => ⟨rvTupleAssignment d, hd, hs', ht'⟩,
    fun ⟨d, hd, hs', ht'⟩ => ⟨d .rv, hd, hs', ht'⟩⟩

theorem mem_graph_iff (p : SortedAssignment Z W)
    (a : SortedAssignment Z (R A.labels.data.arity))
    (b : SortedAssignment Z (R B.labels.data.arity)) :
    appendAssignments (appendAssignments p a) b ∈ F.graph ↔
      ∃ d, appendRVAssignment p d ∈ F.weight.graph ∧ d ∘ F.source = a .rv ∧
        d ∘ F.target = b .rv := by
  change (∃ d, appendRVAssignment p d ∈ F.weight.graph ∧
    (∀ i, d (F.source i) = a .rv i) ∧ ∀ j, d (F.target j) = b .rv j) ↔ _
  simp only [funext_iff, Function.comp_apply]

/-- The projected graph is a bijection and each row carries the named endpoint labels and forms. -/
@[expose] def valid (p : SortedAssignment Z W) : Prop :=
  F.weight.valid p ∧ FiberBijectionScheme A.labels.data.tags B.labels.data.tags F.graph p ∧
  ∀ d, appendRVAssignment p d ∈ F.weight.graph →
    appendAssignments (appendAssignments p (rvTupleAssignment (d ∘ F.source)))
      (rvTupleAssignment (d ∘ F.weight.leftLabel ∘ Fin.cast F.left_degree)) ∈ A.labels.graph ∧
    appendAssignments (appendAssignments p (rvTupleAssignment (d ∘ F.target)))
      (rvTupleAssignment (d ∘ F.weight.rightLabel ∘ Fin.cast F.right_degree)) ∈ B.labels.graph ∧
    appendAssignments (appendAssignments p (rvTupleAssignment (d ∘ F.source)))
      (rvTupleAssignment (fun _ : Fin 1 => d F.weight.leftForm)) ∈ A.weights ∧
    appendAssignments (appendAssignments p (rvTupleAssignment (d ∘ F.target)))
      (rvTupleAssignment (fun _ : Fin 1 => d F.weight.rightForm)) ∈ B.weights

private def rowRelabel {a b : ℕ} (i : Fin a → Fin F.weight.arity) (j : Fin b → Fin F.weight.arity) :
    ∀ s, SumVariables (SumVariables W (R a)) (R b) s → SumVariables W (R F.weight.arity) s
  | .vf => Sum.elim (Sum.elim Sum.inl PEmpty.elim) PEmpty.elim
  | .rv => Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ i)) (Sum.inr ∘ j)

private theorem rowRelabel_eq {a b : ℕ} (i : Fin a → Fin F.weight.arity)
    (j : Fin b → Fin F.weight.arity) (p : SortedAssignment Z W)
    (d : SortedAssignment Z (R F.weight.arity)) :
    (fun s => appendAssignments p d s ∘ F.rowRelabel i j s) =
      appendAssignments (appendAssignments p (rvTupleAssignment (d .rv ∘ i)))
        (rvTupleAssignment (d .rv ∘ j)) := by
  funext s t
  rcases t with (t | t) | t
  · cases s <;> rfl
  · cases s
    · exact t.elim
    · rfl
  · cases s
    · exact t.elim
    · rfl

theorem valid_definable {T : OrderedFieldTerms L} (hT : InterpretsOrderedFieldTerms (A := K) T) :
    SortedDefinableOver M₀ S.carrier {p | F.valid p} := by
  let l := F.source
  let r := F.target
  let ul := F.weight.leftLabel ∘ Fin.cast F.left_degree
  let ur := F.weight.rightLabel ∘ Fin.cast F.right_degree
  let wl (_ : Fin 1) := F.weight.leftForm
  let wr (_ : Fin 1) := F.weight.rightForm
  have hw := F.weight.graph_definable.pullback_relabel (rvBlockToSumVariables W)
  have h := definable_forall_assignments <| hw.compl.union <|
    (A.labels.definable.pullback_relabel (F.rowRelabel l ul)).inter
      ((B.labels.definable.pullback_relabel (F.rowRelabel r ur)).inter
        ((A.weights_definable.pullback_relabel (F.rowRelabel l wl)).inter
          (B.weights_definable.pullback_relabel (F.rowRelabel r wr))))
  have ht : ∀ (p : SortedAssignment Z W) (d : SortedAssignment Z (R F.weight.arity)),
      (fun s => appendAssignments p d s ∘ rvBlockToSumVariables W s) =
        appendRVAssignment p (d .rv) := by
    intro p d
    funext s i
    cases s <;> rfl
  have hb := fiberBijectionScheme_definable A.labels.data.definable B.labels.data.definable
    F.graph_definable
  convert (F.weight.valid_definable hT).inter (hb.inter h) using 1
  ext p
  simp only [valid, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff,
    ht, F.rowRelabel_eq, ← imp_iff_not_or]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h d hd => h (d .rv) hd, fun h d hd => h (rvTupleAssignment d) hd⟩

/-- The only extra rows used by the morphism scheme are its weighted graph and exceptional set. -/
@[expose] def tests : List (RelativeRVTest M₀ S W) := F.weight.tests



/-- Realize the projected fiber bijection between the carriers of two named objects. -/
@[expose] def fiberEquiv (p : SortedAssignment Z W) (hF : F.valid p) (hA : A.valid p)
    (hB : B.valid p) : (A.realize p hA).carrier ≃ (B.realize p hB).carrier := by
  have eta {n : ℕ} (a : SortedAssignment Z (R n)) : rvTupleAssignment (a .rv) = a := by
    funext s i
    cases s
    · exact i.elim
    · rfl
  let e {D : RelativeMuRVObjectScheme S W} (v : D.valid p) :
      (D.realize p v).carrier ≃
        {x : SortedAssignment Z (R D.labels.data.arity) | appendAssignments p x ∈ D.labels.data.tags} :=
    { toFun := fun x => ⟨rvTupleAssignment x.val, x.property⟩
      invFun := fun x => ⟨x.val .rv, eta x.val ▸ x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun x => Subtype.ext (eta x.val) }
  exact (e hA).trans (hF.2.1.equiv.trans (e hB).symm)

theorem fiberEquiv_graph (p : SortedAssignment Z W) (hF : F.valid p) (hA : A.valid p)
    (hB : B.valid p) (x : (A.realize p hA).carrier) (y : Fin B.labels.data.arity → RV0 O) :
    appendAssignments (appendAssignments p (rvTupleAssignment x.val)) (rvTupleAssignment y) ∈ F.graph ↔
      (F.fiberEquiv p hF hA hB x).val = y := by
  have h := hF.2.1.equiv_graph ⟨rvTupleAssignment x.val, x.property⟩ (rvTupleAssignment y)
  exact h.trans ⟨fun e => congrFun e .rv, fun e => (rvTuple_eta _).symm.trans (congrArg rvTupleAssignment e)⟩

theorem fiberEquiv_definable (p : SortedAssignment Z W) (hF : F.valid p) (hA : A.valid p)
    (hB : B.valid p) :
    SortedDefinableOver M₀ ((M₀).termGenerated (namedTuple S p)).carrier
      (rvGraph (X := Z) fun x => (F.fiberEquiv p hF hA hB x).val) := by
  let ρ : ∀ s, SumVariables (R A.labels.data.arity) (R B.labels.data.arity) s →
      RVVariables (Fin A.labels.data.arity ⊕ Fin B.labels.data.arity) s
    | .vf => Sum.elim PEmpty.elim PEmpty.elim
    | .rv => id
  have hg := (definable_relation_scheme_at_fiber p F.graph F.graph_definable).pullback_relabel ρ
  convert hg using 1 <;> try rfl
  apply heq_of_eq
  ext q
  let x := q .rv ∘ Sum.inl
  let y := q .rv ∘ Sum.inr
  have h₁ : (fun s => (q s ∘ ρ s) ∘ Sum.inl) = rvTupleAssignment x := by
    funext s i
    cases s
    · exact i.elim
    · rfl
  have h₂ : (fun s => (q s ∘ ρ s) ∘ Sum.inr) = rvTupleAssignment y := by
    funext s i
    cases s
    · exact i.elim
    · rfl
  change (∃ a : (A.realize p hA).carrier, a.val = x ∧
      (F.fiberEquiv p hF hA hB a).val = y) ↔
    appendAssignments (appendAssignments p (fun s => (q s ∘ ρ s) ∘ Sum.inl))
      (fun s => (q s ∘ ρ s) ∘ Sum.inr) ∈ F.graph
  rw [h₁, h₂]
  constructor
  · rintro ⟨a, ha, hya⟩
    rw [← ha]
    exact (F.fiberEquiv_graph p hF hA hB a y).mpr hya
  · intro hw
    have hx := (hF.2.1.1 (rvTupleAssignment x)).mpr ⟨rvTupleAssignment y, hw⟩
    let a : (A.realize p hA).carrier := ⟨x, hx⟩
    exact ⟨a, rfl, (F.fiberEquiv_graph p hF hA hB a y).mp hw⟩


/-- A valid attached morphism scheme realizes a measured isomorphism over the named base. -/
theorem isomorphic (p : SortedAssignment Z W) (hF : F.valid p)
    (hA : A.valid p) (hB : B.valid p)
    (I : RVRegularityInputs ((M₀).termGenerated (namedTuple S p))) :
    (F.left_degree ▸ A.realize p hA).Isomorphic (F.right_degree ▸ B.realize p hB) := by
  have hAd := F.left_degree
  have hBd := F.right_degree
  obtain ⟨⟨⟨aDegree, aArity, ATag, hATag⟩, ALabel, hALabel, aBound⟩, AWeight, hAWeight⟩ := A
  obtain ⟨⟨⟨bDegree, bArity, BTag, hBTag⟩, BLabel, hBLabel, bBound⟩, BWeight, hBWeight⟩ := B
  change aDegree = k at hAd
  change bDegree = k at hBd
  subst aDegree
  subst bDegree
  let A' : RelativeMuRVObjectScheme S W :=
    ⟨⟨⟨k, aArity, ATag, hATag⟩, ALabel, hALabel, aBound⟩, AWeight, hAWeight⟩
  let B' : RelativeMuRVObjectScheme S W :=
    ⟨⟨⟨k, bArity, BTag, hBTag⟩, BLabel, hBLabel, bBound⟩, BWeight, hBWeight⟩
  let U := A'.realize p hA
  let V := B'.realize p hB
  let e := F.fiberEquiv p hF hA hB
  change U.Isomorphic V
  have hgraph (x : U.carrier) (y : Fin bArity → RV0 O) :
      (e x).val = y ↔ ∃ d, appendRVAssignment p d ∈ F.weight.graph ∧
        d ∘ F.source = x.val ∧ d ∘ F.target = y :=
    (F.fiberEquiv_graph p hF hA hB x y).symm.trans
      (F.mem_graph_iff p (rvTupleAssignment x.val) (rvTupleAssignment y))
  have hrows (x : U.carrier) (d : Fin F.weight.arity → RV0 O)
      (hd : appendRVAssignment p d ∈ F.weight.graph)
      (hx : d ∘ F.source = x.val) (hy : d ∘ F.target = (e x).val) :
      U.label x = d ∘ F.weight.leftLabel ∧ V.label (e x) = d ∘ F.weight.rightLabel ∧
      U.form x = d F.weight.leftForm ∧ V.form (e x) = d F.weight.rightForm := by
    obtain ⟨hl, hr, hw, hw'⟩ := hF.2.2 _ hd
    change appendAssignments (appendAssignments p (rvTupleAssignment (d ∘ F.source)))
      (rvTupleAssignment (d ∘ F.weight.leftLabel)) ∈ ALabel at hl
    change appendAssignments (appendAssignments p (rvTupleAssignment (d ∘ F.target)))
      (rvTupleAssignment (d ∘ F.weight.rightLabel)) ∈ BLabel at hr
    rw [hx] at hl hw
    rw [hy] at hr hw'
    have hAL : RelativeRVWitness ATag ALabel ((M₀).funMap .rvZero (fun i => i.elim0))
        aBound p := hA.1
    have hBL : RelativeRVWitness BTag BLabel ((M₀).funMap .rvZero (fun i => i.elim0))
        bBound p := hB.1
    have hUL := relativeTagLabel_in_graph (M := M₀) p hAL x
    have hVL := relativeTagLabel_in_graph (M := M₀) p hBL (e x)
    exact ⟨congrFun (hA.1.2.1 _ _ _ hUL hl) .rv, congrFun (hB.1.2.1 _ _ _ hVL hr) .rv,
      congrFun (congrFun (hA.2.2.1 _ _ _ (A'.realize_form_graph p hA x) hw) .rv) 0,
      congrFun (congrFun (hB.2.2.1 _ _ _ (B'.realize_form_graph p hB (e x)) hw') .rv) 0⟩
  refine RelativeWeightScheme.realize_isomorphic p F.weight hF.1 I e
    (F.fiberEquiv_definable p hF hA hB) F.source_arity ?_ ?_
  · ext z
    constructor
    · rintro ⟨d, hd, hz₁, hz₂⟩
      have hx := (hF.2.1.1 (rvTupleAssignment (d ∘ F.source))).mpr
        ⟨rvTupleAssignment (d ∘ F.target),
          (F.mem_graph_iff p (rvTupleAssignment (d ∘ F.source))
            (rvTupleAssignment (d ∘ F.target))).mpr ⟨d, hd, rfl, rfl⟩⟩
      let x : U.carrier := ⟨d ∘ F.source, hx⟩
      have hy := (hgraph x (d ∘ F.target)).mpr ⟨d, hd, rfl, rfl⟩
      obtain ⟨hl, hr, _, _⟩ := hrows x d hd rfl hy.symm
      exact ⟨x, Prod.ext (hl.trans hz₁.symm) (hr.trans hz₂.symm)⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨d, hd, hx, hy⟩ := (hgraph x (e x).val).mp rfl
      obtain ⟨hl, hr, _, _⟩ := hrows x d hd hx hy
      exact ⟨d, hd, hl, hr⟩
  · intro x
    obtain ⟨d, hd, hx, hy⟩ := (hgraph x (e x).val).mp rfl
    exact ⟨d, hd, hx.symm, hrows x d hd hx hy⟩


/-- Name a measured isomorphism of the realized fibers using fixed-base rows. -/
theorem exists_of_hom (p : SortedAssignment Z W) (hA : A.valid p) (hB : B.valid p)
    (hAd : A.labels.data.degree = k) (hBd : B.labels.data.degree = k)
    (I : RVRegularityInputs ((M₀).termGenerated (namedTuple S p)))
    (f : (hAd ▸ A.realize p hA).Hom (hBd ▸ B.realize p hB)) :
    ∃ F : RelativeMuRVIsomorphismScheme A B k, F.valid p := by
  obtain ⟨⟨⟨aDegree, aArity, ATag, hATag⟩, ALabel, hALabel, aBound⟩, AWeight, hAWeight⟩ := A
  obtain ⟨⟨⟨bDegree, bArity, BTag, hBTag⟩, BLabel, hBLabel, bBound⟩, BWeight, hBWeight⟩ := B
  change aDegree = k at hAd
  change bDegree = k at hBd
  subst aDegree
  subst bDegree
  let A' : RelativeMuRVObjectScheme S W :=
    ⟨⟨⟨k, aArity, ATag, hATag⟩, ALabel, hALabel, aBound⟩, AWeight, hAWeight⟩
  let B' : RelativeMuRVObjectScheme S W :=
    ⟨⟨⟨k, bArity, BTag, hBTag⟩, BLabel, hBLabel, bBound⟩, BWeight, hBWeight⟩
  let U := A'.realize p hA
  let V := B'.realize p hB
  change U.Hom V at f
  obtain ⟨weight, hs, tgt, hvalid, hmatch, hfull⟩ := relativeWeightScheme_of_hom_complete p I f
  let F : RelativeMuRVIsomorphismScheme A' B' k := ⟨weight, hs, tgt, rfl, rfl⟩
  refine ⟨F, hvalid, ?_, ?_⟩
  · let e {D : RelativeMuRVObjectScheme S W} (v : D.valid p) :
        (D.realize p v).carrier ≃
          {x : SortedAssignment Z (R D.labels.data.arity) | appendAssignments p x ∈ D.labels.data.tags} :=
      { toFun := fun x => ⟨rvTupleAssignment x.val, x.property⟩
        invFun := fun x => ⟨x.val .rv, rvTuple_eta x.val ▸ x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun x => Subtype.ext (rvTuple_eta x.val) }
    apply fiberBijectionScheme_of_equiv p ((e hA).symm.trans (f.toEquiv.trans (e hB)))
    intro a b
    rw [F.mem_graph_iff]
    constructor
    · rintro ⟨d, hd, ha, hb⟩
      obtain ⟨x, hx, hy, -, -, -, -⟩ := (hmatch d).mp hd
      have ex : x.val = a .rv := hx.trans ha
      have ey : (f.toEquiv x).val = b .rv := hy.trans hb
      have ha' : appendAssignments p a ∈ ATag := rvTuple_eta a ▸ ex ▸ x.property
      refine ⟨ha', ?_⟩
      let a' : U.carrier := ⟨a .rv, rvTuple_eta a ▸ ha'⟩
      have he : x = a' := Subtype.ext ex
      change rvTupleAssignment ((f.toEquiv a').val) = b
      exact (congrArg (fun v : U.carrier => rvTupleAssignment ((f.toEquiv v).val)) he.symm).trans
        ((congrArg rvTupleAssignment ey).trans (rvTuple_eta b))
    · rintro ⟨ha, he⟩
      let x : U.carrier := ⟨a .rv, rvTuple_eta a ▸ ha⟩
      have ey : (f.toEquiv x).val = b .rv := congrFun he .rv
      obtain ⟨d, hx, hy, hl, hr, hw, hw'⟩ := hfull x
      exact ⟨d, (hmatch d).mpr ⟨x, hx, hy, hl, hr, hw, hw'⟩, hx.symm, hy.symm.trans ey⟩
  · intro d hd
    obtain ⟨x, hx, hy, hl, hr, hw, hw'⟩ := (hmatch d).mp hd
    change x.val = d ∘ F.source at hx
    change (f.toEquiv x).val = d ∘ F.target at hy
    have hAL : RelativeRVWitness ATag ALabel ((M₀).funMap .rvZero (fun i => i.elim0))
        aBound p := hA.1
    have hBL : RelativeRVWitness BTag BLabel ((M₀).funMap .rvZero (fun i => i.elim0))
        bBound p := hB.1
    have hUL := relativeTagLabel_in_graph (M := M₀) p hAL x
    have hVL := relativeTagLabel_in_graph (M := M₀) p hBL (f.toEquiv x)
    change appendAssignments (appendAssignments p (rvTupleAssignment x.val))
      (rvTupleAssignment (U.label x)) ∈ ALabel at hUL
    change appendAssignments (appendAssignments p (rvTupleAssignment (f.toEquiv x).val))
      (rvTupleAssignment (V.label (f.toEquiv x))) ∈ BLabel at hVL
    have hUW := A'.realize_form_graph p hA x
    have hVW := B'.realize_form_graph p hB (f.toEquiv x)
    change appendAssignments (appendAssignments p (rvTupleAssignment x.val))
      (rvTupleAssignment (fun _ : Fin 1 => U.form x)) ∈ AWeight at hUW
    change appendAssignments (appendAssignments p (rvTupleAssignment (f.toEquiv x).val))
      (rvTupleAssignment (fun _ : Fin 1 => V.form (f.toEquiv x))) ∈ BWeight at hVW
    rw [hx, hl] at hUL
    rw [hy, hr] at hVL
    rw [hx, hw] at hUW
    rw [hy, hw'] at hVW
    exact ⟨hUL, hVL, hUW, hVW⟩

variable {Q : TCsort → Type} [Finite (W .vf)] [Finite (W .rv)]

/-- Descend the morphism rows and both named objects through the same preparation. -/
@[expose] def descendAlong
    {H : SortedAssignment Z W → SortedAssignment Z Q → Prop}
    (hH : DefinableRelation (U := W) (V := Q) M₀ S.carrier H) :
    RelativeMuRVIsomorphismScheme (A.descend (Q := Q) (H := H) hH) (B.descend (Q := Q) (H := H) hH) k := by
  exact ⟨F.weight.descend (Q := Q) (H := H) hH, F.source_arity, F.target, F.left_degree, F.right_degree⟩


theorem descend_valid
    {H : SortedAssignment Z W → SortedAssignment Z Q → Prop}
    (hH : DefinableRelation (U := W) (V := Q) M₀ S.carrier H)
    {p : SortedAssignment Z W} {q : SortedAssignment Z Q} (hp : H p q)
    (hF : ∀ p', H p' q → RelativeRVTest.Agree F.tests p p')
    (hA : ∀ p', H p' q → RelativeRVTest.Agree A.tests p p')
    (hB : ∀ p', H p' q → RelativeRVTest.Agree B.tests p p')
    (v : F.valid p) : (F.descendAlong hH).valid q := by
  have hrow (t : Fin F.weight.arity → RV0 O) :
      appendRVAssignment q t ∈ (F.descendAlong hH).weight.graph ↔
        appendRVAssignment p t ∈ F.weight.graph :=
    descendRVBlock_at hp (fun p' h' => rvBlockTest_same F.weight.graph_definable
      (hF p' h' _ (by simp [tests, RelativeWeightScheme.tests]))) t
  have hgraph (a : SortedAssignment Z (R A.labels.data.arity))
      (b : SortedAssignment Z (R B.labels.data.arity)) :
      appendAssignments (appendAssignments q a) b ∈ (F.descendAlong hH).graph ↔
        appendAssignments (appendAssignments p a) b ∈ F.graph := by
    exact ((F.descendAlong hH).mem_graph_iff q a b).trans
      ((exists_congr fun d => and_congr_left fun _ => hrow d).trans (F.mem_graph_iff p a b).symm)
  have hAt := descendFiberScheme_at (A := A.labels.data.tags) hp
    (fun p' h' => hA p' h' (RelativeRVTest.ofSet A.labels.data.definable)
      (by simp [RelativeMuRVObjectScheme.tests]))
  have hBt := descendFiberScheme_at (A := B.labels.data.tags) hp
    (fun p' h' => hB p' h' (RelativeRVTest.ofSet B.labels.data.definable)
      (by simp [RelativeMuRVObjectScheme.tests]))
  refine ⟨F.weight.descend_valid hH hp hF v.1, ?_, ?_⟩
  · have hv := v.2.1
    unfold FiberBijectionScheme at hv ⊢
    refine ⟨fun a => (hAt a).trans ((hv.1 a).trans (exists_congr fun b => (hgraph a b).symm)),
      fun b => (hBt b).trans ((hv.2.1 b).trans (exists_congr fun a => (hgraph a b).symm)),
      fun a b b' e e' => hv.2.2.1 a b b' ((hgraph a b).mp e) ((hgraph a b').mp e'),
      fun b a a' e e' => hv.2.2.2 b a a' ((hgraph a b).mp e) ((hgraph a' b).mp e')⟩
  · intro d hd
    obtain ⟨hl, hr, hw, hw'⟩ := v.2.2 d ((hrow d).mp hd)
    refine ⟨(descendRelationScheme_at (G := A.labels.graph) hp ?_ _ _).mpr hl,
      (descendRelationScheme_at (G := B.labels.graph) hp ?_ _ _).mpr hr,
      (descendRelationScheme_at (G := A.weights) hp ?_ _ _).mpr hw,
      (descendRelationScheme_at (G := B.weights) hp ?_ _ _).mpr hw'⟩
    · exact fun p' h' => RelativeRVTest.same_ofGraph A.labels.definable
        (hA p' h' _ (by simp [RelativeMuRVObjectScheme.tests]))
    · exact fun p' h' => RelativeRVTest.same_ofGraph B.labels.definable
        (hB p' h' _ (by simp [RelativeMuRVObjectScheme.tests]))
    · exact fun p' h' => RelativeRVTest.same_ofGraph A.weights_definable
        (hA p' h' _ (by simp [RelativeMuRVObjectScheme.tests]))
    · exact fun p' h' => RelativeRVTest.same_ofGraph B.weights_definable
        (hB p' h' _ (by simp [RelativeMuRVObjectScheme.tests]))

end RelativeMuRVIsomorphismScheme

end

/-! ### First-order tests for the measured centers of a blowup step -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {W : TCsort → Type}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "R" n => RVVariables (Fin n)


theorem RelativeMuRVObjectScheme.realize_labelRelation (A : RelativeMuRVObjectScheme S W)
    (p : SortedAssignment Z W) (h : A.valid p)
    (a : SortedAssignment Z (R A.labels.data.arity))
    (b : SortedAssignment Z (R A.labels.data.degree)) :
    appendAssignments (appendAssignments p a) b ∈ A.labels.graph ↔
      RVObject.LabelRelation (A.realize p h).toRVObject a b := by
  have v : RelativeRVWitness A.labels.data.tags A.labels.graph
      ((M₀).funMap .rvZero (fun i => i.elim0)) A.labels.bound p := h.1
  constructor
  · intro hab
    have ha := (v.1 a).2 ⟨b, hab⟩
    let x : (A.realize p h).carrier := ⟨a .rv, rvTuple_eta a ▸ ha⟩
    have hm := relativeTagLabel_in_graph (M := M₀) p v x
    change appendAssignments (appendAssignments p (rvTupleAssignment (a .rv)))
      (rvTupleAssignment (relativeTagLabel p v x)) ∈ A.labels.graph at hm
    rw [rvTuple_eta a] at hm
    exact ⟨x.property, congrFun (v.2.1 a _ _ hm hab) .rv⟩
  · rintro ⟨ha, hb⟩
    let x : (A.realize p h).carrier := ⟨a .rv, ha⟩
    have hm := relativeTagLabel_in_graph (M := M₀) p v x
    change appendAssignments (appendAssignments p (rvTupleAssignment (a .rv)))
      (rvTupleAssignment (relativeTagLabel p v x)) ∈ A.labels.graph at hm
    have hy : rvTupleAssignment (relativeTagLabel p v x) = b :=
      (congrArg rvTupleAssignment hb).trans (rvTuple_eta b)
    rwa [rvTuple_eta a, hy] at hm

/-- The named graph gives an actual aperture on the realized fiber. -/
theorem RelativeMuRVObjectScheme.exists_aperture (A : RelativeMuRVObjectScheme S W)
    (p : SortedAssignment Z W) (h : A.valid p) (annular : Bool)
    {G : Set (SortedAssignment Z (SumVariables (SumVariables W (R A.labels.data.arity)) (R 1)))}
    (hG : SortedDefinableOver M₀ S.carrier G)
    (v : RelativeApertureValid A.labels.data.tags G annular p) :
    ∃ t : Aperture (A.realize p h),
      (∀ x, appendAssignments (appendAssignments p (rvTupleAssignment x.val))
        (rvTupleAssignment (fun _ : Fin 1 => t.point x)) ∈ G) ∧
      ∀ x, ApertureValueValid O annular (t.point x) := by
  let U := A.realize p h
  let a (x : U.carrier) := rvTupleAssignment x.val
  let witness (x : U.carrier) := (v.1 (a x)).1 x.property
  let w (x : U.carrier) := (witness x).choose
  have hw (x : U.carrier) : appendAssignments (appendAssignments p (a x)) (w x) ∈ G :=
    (witness x).choose_spec
  let t (x : U.carrier) := w x .rv 0
  have ht (x : U.carrier) : ApertureValueValid O annular (t x) :=
    v.2.2 (a x) (w x) (hw x)
  have he (x : U.carrier) : rvTupleAssignment (fun _ : Fin 1 => t x) = w x := by
    funext s i
    cases s
    · exact i.elim
    · exact congrArg (w x .rv) (Fin.fin_one_eq_zero i).symm
  let ρ : ∀ s, SumVariables (R A.labels.data.arity) (R 1) s →
      RVVariables (Fin U.arity ⊕ Fin 1) s
    | .vf => Sum.elim PEmpty.elim PEmpty.elim
    | .rv => id
  have hg := (definable_relation_scheme_at_fiber p G hG).pullback_relabel ρ
  have hg' : SortedDefinableOver M₀ ((M₀).termGenerated (namedTuple S p)).carrier
      (rvGraph (X := Z) fun x : U.carrier => fun _ : Fin 1 => t x) := by
    convert hg using 1
    ext q
    let x : Fin U.arity → RV0 O := q .rv ∘ Sum.inl
    let y : Fin 1 → RV0 O := q .rv ∘ Sum.inr
    have ex : (fun s => (q s ∘ ρ s) ∘ Sum.inl) = rvTupleAssignment x := by
      funext s i
      cases s
      · exact i.elim
      · rfl
    have ey : (fun s => (q s ∘ ρ s) ∘ Sum.inr) = rvTupleAssignment y := by
      funext s i
      cases s
      · exact i.elim
      · rfl
    change (∃ z : U.carrier, z.val = x ∧ (fun _ : Fin 1 => t z) = y) ↔
      appendAssignments (appendAssignments p (fun s => (q s ∘ ρ s) ∘ Sum.inl))
        (fun s => (q s ∘ ρ s) ∘ Sum.inr) ∈ G
    rw [ex, ey]
    constructor
    · rintro ⟨z, hx, hy⟩
      rw [← hx, ← hy, he]
      exact hw z
    · intro hxy
      have hx := (v.1 (rvTupleAssignment x)).2 ⟨rvTupleAssignment y, hxy⟩
      let z : U.carrier := ⟨x, hx⟩
      have eq := v.2.1 (a z) (w z) (rvTupleAssignment y) (hw z) hxy
      exact ⟨z, rfl, funext fun i => (congrFun (congrFun eq .rv) 0).trans
        (congrArg y (Fin.fin_one_eq_zero i).symm)⟩
  have hle (x : U.carrier) : unsignedValue O (t x) ≤ 1 := by
    rcases annular with _ | _
    · unfold ApertureValueValid at ht
      have hz : t x = 0 := ht x
      rw [hz, map_zero]
      exact zero_le_one
    · exact (ht x).2
  exact ⟨⟨t, hg', hle⟩, fun x => (he x).symm ▸ hw x, ht⟩

/-- One source of an elementary blowup, its measured map to the locus, and its aperture. -/
structure RelativeMuRVCenterScheme (A : RelativeMuRVObjectScheme S W) (k : ℕ) where
  center : RelativeMuRVObjectScheme S W
  hom : RelativeMuRVIsomorphismScheme center A (k + 1)
  slot : Fin (k + 1)
  deletionBound : ℕ
  aperture : Set (SortedAssignment Z (SumVariables (SumVariables W (R center.labels.data.arity)) (R 1)))
  aperture_definable : SortedDefinableOver M₀ S.carrier aperture

namespace RelativeMuRVCenterScheme

variable {A : RelativeMuRVObjectScheme S W} {k : ℕ} (C : RelativeMuRVCenterScheme A k)

@[expose] def deletedGraph :
    Set (SortedAssignment Z (SumVariables (SumVariables W (R C.center.labels.data.arity)) (R k))) :=
  relativeDeleteLabelGraph C.slot
    (C.hom.left_degree ▸ C.center.labels.graph)

theorem deletedGraph_definable : SortedDefinableOver M₀ S.carrier C.deletedGraph := by
  have transport {m d : ℕ}
      {G : Set (SortedAssignment Z (SumVariables (SumVariables W (R m)) (R d)))}
      (e : d = k + 1) (hG : SortedDefinableOver M₀ S.carrier G) :
      SortedDefinableOver M₀ S.carrier (e ▸ G :
        Set (SortedAssignment Z (SumVariables (SumVariables W (R m)) (R (k + 1))))) := by
    cases e
    exact hG
  exact relativeDeleteLabelGraph_definable C.slot
    (transport C.hom.left_degree C.center.labels.definable)

@[expose] def valid (annular : Bool) (p : SortedAssignment Z W) : Prop :=
  A.valid p ∧ C.center.valid p ∧ C.hom.valid p ∧
  RelativeRVWitness C.center.labels.data.tags C.deletedGraph (0 : RV0 O) C.deletionBound p ∧
  RelativeApertureValid C.center.labels.data.tags C.aperture annular p ∧
  (annular = true → RelativeLabelDoublyBounded C.center.labels.graph p)

theorem valid_definable (annular : Bool) {T : OrderedFieldTerms L}
    (hT : InterpretsOrderedFieldTerms (A := K) T) :
    SortedDefinableOver M₀ S.carrier {p | C.valid annular p} := by
  have hb : SortedDefinableOver M₀ S.carrier
      {p | annular = true → RelativeLabelDoublyBounded C.center.labels.graph p} := by
    cases annular
    · exact ⟨.imp .falsum .falsum, fun _ => ⟨fun _ h => h, fun _ h => Bool.false_ne_true h |>.elim⟩⟩
    · simpa only [true_implies] using relativeLabelDoublyBounded_definable C.center.labels.definable
  exact A.valid_definable.inter <| C.center.valid_definable.inter <|
    (C.hom.valid_definable hT).inter <| (relativeRVWitness_definable C.center.labels.data.definable
      C.deletedGraph_definable (baseRVZero S) C.deletionBound).inter <|
    (relativeApertureValid_definable C.center.labels.data.definable C.aperture_definable annular).inter hb

/-- The tests needed to descend a center and its measured isomorphism to a preparation history. -/
@[expose] def tests : List (RelativeRVTest M₀ S W) :=
  A.tests ++ C.center.tests ++ C.hom.tests ++ [RelativeRVTest.ofGraph C.aperture_definable]


/-- Recover the center, its admissible coordinate, and the measured locus map from the tests. -/
theorem realize (annular : Bool) (p : SortedAssignment Z W) (v : C.valid annular p)
    (I : RVRegularityInputs ((M₀).termGenerated (namedTuple S p))) :
    let U := C.hom.left_degree ▸ C.center.realize p v.2.1
    let V := C.hom.right_degree ▸ A.realize p v.1
    U.Isomorphic V ∧ FiniteDelete U C.slot ∧
    (∃ t : Aperture U, ∀ x, ApertureValueValid O annular (t.point x)) ∧
    (annular = true → U.IsDoublyBounded) := by
  obtain ⟨center, F, slot, b, G, hG⟩ := C
  have hd := F.left_degree
  obtain ⟨⟨⟨degree, arity, tags, htags⟩, graph, hgraph, bound⟩, weights, hweights⟩ := center
  change degree = k + 1 at hd
  subst degree
  let B : RelativeMuRVObjectScheme S W :=
    ⟨⟨⟨k + 1, arity, tags, htags⟩, graph, hgraph, bound⟩, weights, hweights⟩
  let C' : RelativeMuRVCenterScheme A k := ⟨B, F, slot, b, G, hG⟩
  change C'.valid annular p at v
  let U : MuRVObject M₀ ((M₀).termGenerated (namedTuple S p)) (k + 1) := B.realize p v.2.1
  change U.Isomorphic (F.right_degree ▸ A.realize p v.1) ∧ FiniteDelete U slot ∧ _
  have hlabel := B.realize_labelRelation p v.2.1
  refine ⟨F.isomorphic p v.2.2.1 v.2.1 v.1 I, ?_, ?_, ?_⟩
  · exact finiteDelete_of_relativeLabelBound p U slot hlabel v.2.2.2.1
  · obtain ⟨t, _, ht⟩ := B.exists_aperture p v.2.1 annular hG v.2.2.2.2.1
    exact ⟨t, ht⟩
  · intro ha
    exact (relativeLabelDoublyBounded_iff p U hlabel).mp (v.2.2.2.2.2 ha)



/-- Name an actual measured center and its aperture over the generated base. -/
theorem exists_of_actual (annular : Bool) (p : SortedAssignment Z W) (hA : A.valid p)
    (degree : A.labels.data.degree = k + 1)
    (I : RVRegularityInputs ((M₀).termGenerated (namedTuple S p)))
    (sat : ∀ d, let T := (M₀).termGenerated (namedTuple S p)
      RealizesFinitelySatisfiableTypes M₀ (WithBase T.carrier (R d))
        (BaseAssignments T.carrier (R d)))
    (U : MuRVObject M₀ ((M₀).termGenerated (namedTuple S p)) (k + 1))
    (f : U.Hom (degree ▸ A.realize p hA)) (j : Fin (k + 1)) (finiteDelete : FiniteDelete U j)
    (t : Aperture U) (hv : ∀ x, ApertureValueValid O annular (t.point x))
    (hb : annular = true → U.IsDoublyBounded) :
    ∃ (C : RelativeMuRVCenterScheme A k) (v : C.valid annular p),
      (C.hom.left_degree ▸ C.center.realize p v.2.1) = U ∧ C.slot = j := by
  obtain ⟨B, hB, hd, he⟩ := relative_muRVObject_scheme_of_actual_eq p U (sat (k + 1))
  subst U
  obtain ⟨⟨⟨degreeB, arity, tags, htags⟩, graph, hgraph, bound⟩, weights, hweights⟩ := B
  change degreeB = k + 1 at hd
  subst degreeB
  let B : RelativeMuRVObjectScheme S W :=
    ⟨⟨⟨k + 1, arity, tags, htags⟩, graph, hgraph, bound⟩, weights, hweights⟩
  let U : MuRVObject M₀ ((M₀).termGenerated (namedTuple S p)) (k + 1) := B.realize p hB
  change U.Hom (degree ▸ A.realize p hA) at f
  change Aperture U at t
  have memD (a : SortedAssignment Z (R arity)) :
      appendAssignments p a ∈ tags ↔ a .rv ∈ U.carrier := by
    change appendAssignments p a ∈ tags ↔ appendAssignments p (rvTupleAssignment (a .rv)) ∈ tags
    rw [rvTuple_eta a]
  have memG := B.realize_labelRelation p hB
  obtain ⟨F, hF⟩ := RelativeMuRVIsomorphismScheme.exists_of_hom p hB hA rfl degree I f
  obtain ⟨_, c, _, hc⟩ := relative_elementary_bounds_of_named_object p (baseRVZero S) rfl
    U.toRVObject j finiteDelete memD memG sat
  obtain ⟨G, hG, hvalid, _⟩ := relativeAperture_of_actual p U t memD annular hv
  let C : RelativeMuRVCenterScheme A k := ⟨B, F, j, c, G, hG⟩
  have v : C.valid annular p := ⟨hA, hB, hF, hc, hvalid,
    fun ha => (relativeLabelDoublyBounded_iff p U memG).mpr (hb ha)⟩
  exact ⟨C, v, rfl, rfl⟩

variable {Q : TCsort → Type} [Finite (W .vf)] [Finite (W .rv)]

/-- Descend a center and its aperture through the relation of a preparation. -/
@[expose] def descend
    {H : SortedAssignment Z W → SortedAssignment Z Q → Prop}
    (hH : DefinableRelation M₀ S.carrier H) : RelativeMuRVCenterScheme (A.descend hH) k where
  center := C.center.descend hH
  hom := C.hom.descendAlong hH
  slot := C.slot
  deletionBound := C.deletionBound
  aperture := descendRelationScheme H C.aperture
  aperture_definable := descendRelationScheme_definable hH C.aperture_definable

theorem deletedGraph_descend
    {H : SortedAssignment Z W → SortedAssignment Z Q → Prop}
    (hH : DefinableRelation M₀ S.carrier H) :
    (C.descend hH).deletedGraph = descendRelationScheme H C.deletedGraph := by
  obtain ⟨center, F, slot, b, G, hG⟩ := C
  have hd := F.left_degree
  obtain ⟨⟨⟨degree, arity, tags, htags⟩, graph, hgraph, bound⟩, weights, hweights⟩ := center
  change degree = k + 1 at hd
  subst degree
  exact (relativeDeleteLabelGraph_descend slot H graph).symm

theorem descend_valid
    {H : SortedAssignment Z W → SortedAssignment Z Q → Prop}
    (hH : DefinableRelation M₀ S.carrier H)
    {p : SortedAssignment Z W} {q : SortedAssignment Z Q} (hp : H p q)
    (same : ∀ p', H p' q → RelativeRVTest.Agree C.tests p p')
    {annular : Bool} (v : C.valid annular p) : (C.descend hH).valid annular q := by
  have hA p' h' : RelativeRVTest.Agree A.tests p p' :=
    fun T hT => same p' h' T (by simp [tests, hT])
  have hC p' h' : RelativeRVTest.Agree C.center.tests p p' :=
    fun T hT => same p' h' T (by simp [tests, hT])
  have hF p' h' : RelativeRVTest.Agree C.hom.tests p p' :=
    fun T hT => same p' h' T (by simp [tests, hT])
  have hapt p' h' := RelativeRVTest.same_ofGraph C.aperture_definable
    (same p' h' (RelativeRVTest.ofGraph C.aperture_definable) (by simp [tests]))
  have ht p' h' := hC p' h' (RelativeRVTest.ofSet C.center.labels.data.definable)
    (by simp [RelativeMuRVObjectScheme.tests])
  have hl p' h' := RelativeRVTest.same_ofGraph C.center.labels.definable
    (hC p' h' (RelativeRVTest.ofGraph C.center.labels.definable)
      (by simp [RelativeMuRVObjectScheme.tests]))
  have hdel (p' : SortedAssignment Z W) (h' : H p' q)
      (u : SortedAssignment Z (R C.center.labels.data.arity)) (w : SortedAssignment Z (R k)) :
      appendAssignments (appendAssignments p u) w ∈ C.deletedGraph ↔
        appendAssignments (appendAssignments p' u) w ∈ C.deletedGraph := by
    obtain ⟨center, F, slot, b, G, hG⟩ := C
    have hd := F.left_degree
    obtain ⟨⟨⟨degree, arity, tags, htags⟩, graph, hgraph, bound⟩, weights, hweights⟩ := center
    change degree = k + 1 at hd
    subst degree
    change _ ∈ relativeDeleteLabelGraph slot graph ↔ _ ∈ relativeDeleteLabelGraph slot graph
    rw [relativeDeleteLabelGraph_iff, relativeDeleteLabelGraph_iff]
    exact exists_congr fun t => and_congr_left fun _ => hl p' h' u t
  refine ⟨A.descend_valid hH hp hA v.1, C.center.descend_valid hH hp hC v.2.1,
    C.hom.descend_valid hH hp hF hC hA v.2.2.1, ?_, ?_, ?_⟩
  · change RelativeRVWitness (descendFiberScheme H C.center.labels.data.tags)
      (C.descend hH).deletedGraph (0 : RV0 O) C.deletionBound q
    rw [C.deletedGraph_descend hH]
    exact relativeRVWitness_descends hp ht hdel v.2.2.2.1
  · have v' := v.2.2.2.2.1
    have e (u : SortedAssignment Z (R C.center.labels.data.arity)) (w : SortedAssignment Z (R 1)) :
        appendAssignments (appendAssignments q u) w ∈ (C.descend hH).aperture ↔
          appendAssignments (appendAssignments p u) w ∈ C.aperture :=
      descendRelationScheme_at (G := C.aperture) hp hapt u w
    exact ⟨fun u => (descendFiberScheme_at hp ht u).trans
        ((v'.1 u).trans (exists_congr fun w => (e u w).symm)),
      fun u v w hv hw => v'.2.1 u v w ((e u v).mp hv) ((e u w).mp hw),
      fun u w hw => v'.2.2 u w ((e u w).mp hw)⟩
  · intro ha
    obtain ⟨g, hg, hb⟩ := v.2.2.2.2.2 ha
    exact ⟨g, hg, fun u w hw => hb u w
      ((descendRelationScheme_at (G := C.center.labels.graph) hp hl u w).mp hw)⟩

end RelativeMuRVCenterScheme

end

/-! ### Locus restrictions and finite collections of centers in a relative measured blowup -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {W : TCsort → Type}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "R" n => RVVariables (Fin n)

namespace RelativeMuRVObjectScheme

variable (A : RelativeMuRVObjectScheme S W)

/-- Restrict the carrier, label graph, and volume-form graph by the same locus. -/
@[expose] def restrict {D : Set (SortedAssignment Z (SumVariables W (R A.labels.data.arity)))}
    (hD : SortedDefinableOver M₀ S.carrier D) : RelativeMuRVObjectScheme S W where
  labels :=
    { data := ⟨A.labels.data.degree, A.labels.data.arity, A.labels.data.tags ∩ D,
          A.labels.data.definable.inter hD⟩
      graph := A.labels.graph ∩ {x | (fun s => x s ∘ Sum.inl) ∈ D}
      definable := A.labels.definable.inter (hD.pullback_relabel (fun _ => Sum.inl))
      bound := A.labels.bound }
  weights := A.weights ∩ {x | (fun s => x s ∘ Sum.inl) ∈ D}
  weights_definable := A.weights_definable.inter (hD.pullback_relabel (fun _ => Sum.inl))

theorem restrict_valid {D : Set (SortedAssignment Z (SumVariables W (R A.labels.data.arity)))}
    (hD : SortedDefinableOver M₀ S.carrier D)
    {p : SortedAssignment Z W} (v : A.valid p) : (A.restrict hD).valid p := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro u
    change (appendAssignments p u ∈ A.labels.data.tags ∧ appendAssignments p u ∈ D) ↔
      (∃ w, appendAssignments (appendAssignments p u) w ∈ A.labels.graph ∧ appendAssignments p u ∈ D)
    constructor
    · rintro ⟨hu, hD'⟩
      obtain ⟨w, hw⟩ := (v.1.1 u).mp hu
      exact ⟨w, hw, hD'⟩
    · rintro ⟨w, hw, hD'⟩
      exact ⟨(v.1.1 u).mpr ⟨w, hw⟩, hD'⟩
  · exact fun u w w' hw hw' => v.1.2.1 u w w' hw.1 hw'.1
  · exact fun u w hw => v.1.2.2.1 u w hw.1
  · exact fun w f hf => v.1.2.2.2 w f (fun i => (hf i).1)
  · intro u
    change (appendAssignments p u ∈ A.labels.data.tags ∧ appendAssignments p u ∈ D) ↔
      (∃ w, appendAssignments (appendAssignments p u) w ∈ A.weights ∧ appendAssignments p u ∈ D)
    constructor
    · rintro ⟨hu, hD'⟩
      obtain ⟨w, hw⟩ := (v.2.1 u).mp hu
      exact ⟨w, hw, hD'⟩
    · rintro ⟨w, hw, hD'⟩
      exact ⟨(v.2.1 u).mpr ⟨w, hw⟩, hD'⟩
  · exact fun u w w' hw hw' => v.2.2.1 u w w' hw.1 hw'.1
  · exact fun u w hw => v.2.2.2 u w hw.1

/-- The realized locus restriction agrees with the actual measured subobject. -/
theorem restrict_realize_isomorphic
    {D : Set (SortedAssignment Z (SumVariables W (R A.labels.data.arity)))}
    (hD : SortedDefinableOver M₀ S.carrier D)
    (p : SortedAssignment Z W) (v : A.valid p)
    (I : RVRegularityInputs ((M₀).termGenerated (namedTuple S p))) :
    let U := A.realize p v
    let locus := U.carrier ∩ relativeTagSet p D
    let hL := U.definable.inter (realized_relative_tag_definable p hD)
    ((A.restrict hD).realize p (A.restrict_valid hD v)).Isomorphic
      (U.restrict locus hL inter_subset_left) := by
  let B := A.restrict hD
  let vB := A.restrict_valid hD v
  let U := A.realize p v
  let V := B.realize p vB
  let locus := U.carrier ∩ relativeTagSet p D
  let Q := U.restrict locus (U.definable.inter (realized_relative_tag_definable p hD)) inter_subset_left
  change V.Isomorphic Q
  have he : V.carrier = Q.carrier := by
    ext x
    rfl
  let e : V.carrier ≃ Q.carrier := Set.equivOfEq he
  have hg : SortedDefinableOver M₀ ((M₀).termGenerated (namedTuple S p)).carrier
      (rvGraph (X := Z) fun x : V.carrier => (e x).val) :=
    definable_identity_label M₀ _ V.definable
  refine rvHom_of_perm I.laws I.sat V Q e hg 1 (fun x => ?_) (fun x => ?_)
  · let y : U.carrier := ⟨x.val, x.property.1⟩
    have hm := (B.realize_labelRelation p vB (rvTupleAssignment x.val)
      (rvTupleAssignment (V.label x))).mpr ⟨x.property, rfl⟩
    have hm' := (A.realize_labelRelation p v (rvTupleAssignment x.val)
      (rvTupleAssignment (V.label x))).mp hm.1
    change U.label y = V.label x
    exact hm'.2
  · let y : U.carrier := ⟨x.val, x.property.1⟩
    have hm := (B.realize_form_graph p vB x).1
    have hw := A.realize_form_graph p v y
    have eq := congrFun (congrFun (v.2.2.1 _ _ _ hm hw) .rv) 0
    have hsign : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin A.labels.data.degree)) : ℤ) : Residue O) = 1 :=
      by simp
    change V.form x = U.form y * residueRV O
      ((Equiv.Perm.sign (1 : Equiv.Perm (Fin A.labels.data.degree)) : ℤ) : Residue O)
    rw [hsign, residueRV_one, mul_one (M := RV0 O)]
    exact eq

end RelativeMuRVObjectScheme


/-- The named partition includes the complement first, followed by the blowup loci. -/
structure RelativeMuRVBlowupDataScheme (A : RelativeMuRVObjectScheme S W) (k : ℕ) where
  degree : A.labels.data.degree = k + 1
  count : ℕ
  cuts : Fin (count + 1) → Set (SortedAssignment Z (SumVariables W (R A.labels.data.arity)))
  cuts_definable : ∀ i, SortedDefinableOver M₀ S.carrier (cuts i)
  center : ∀ i : Fin count, RelativeMuRVCenterScheme (A.restrict (cuts_definable i.succ)) k

namespace RelativeMuRVBlowupDataScheme

variable {A : RelativeMuRVObjectScheme S W} {k : ℕ} (D : RelativeMuRVBlowupDataScheme A k)

@[expose] def valid (annular : Bool) (p : SortedAssignment Z W) : Prop :=
  A.valid p ∧ FiberPartitionScheme A.labels.data.tags D.cuts p ∧
  ∀ i, (D.center i).valid annular p

theorem valid_definable (annular : Bool) {T : OrderedFieldTerms L}
    (hT : InterpretsOrderedFieldTerms (A := K) T) :
    SortedDefinableOver M₀ S.carrier {p | D.valid annular p} := by
  convert A.valid_definable.inter ((fiberPartitionScheme_definable A.labels.data.definable
    D.cuts_definable).inter (SortedDefinableOver.iInter fun i => (D.center i).valid_definable annular hT))
    using 1
  ext p
  simp only [valid, mem_inter_iff, mem_iInter, mem_ofPred_eq]

/-- Recover a complete blowup step, with its complement and each named center. -/
theorem realize (annular : Bool) (p : SortedAssignment Z W) (v : D.valid annular p)
    (I : RVAlgebraInputs ((M₀).termGenerated (namedTuple S p))) :
    let U := D.degree ▸ A.realize p v.1
    ∃ B : BlowupData U, (annular = false → B.IsOrdinary) ∧ (annular = true → B.IsAnnular) := by
  have hd := D.degree
  obtain ⟨⟨⟨degree, arity, tags, htags⟩, graph, hgraph, bound⟩, weights, hweights⟩ := A
  change degree = k + 1 at hd
  subst degree
  let A' : RelativeMuRVObjectScheme S W :=
    ⟨⟨⟨k + 1, arity, tags, htags⟩, graph, hgraph, bound⟩, weights, hweights⟩
  let U : MuRVObject M₀ ((M₀).termGenerated (namedTuple S p)) (k + 1) := A'.realize p v.1
  change ∃ B : BlowupData U, _
  let cuts (i : Fin (D.count + 1)) : Set (Fin arity → RV0 O) :=
    relativeTagSet p (D.cuts i)
  let loci (i : Fin D.count) := U.carrier ∩ cuts i.succ
  have hL (i : Fin D.count) : isRVSet M₀ ((M₀).termGenerated (namedTuple S p))
      (loci i) := U.definable.inter (realized_relative_tag_definable p (D.cuts_definable i.succ))
  have disj : Pairwise fun (i j : Fin D.count) => Disjoint (loci i) (loci j) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy =>
      v.2.1.2 i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) (rvTupleAssignment x) ⟨hx.2, hy.2⟩
  let V (i : Fin D.count) : MuRVObject M₀ ((M₀).termGenerated (namedTuple S p)) (k + 1) :=
    (D.center i).hom.left_degree ▸ (D.center i).center.realize p (v.2.2 i).2.1
  have h (i : Fin D.count) := (D.center i).realize annular p (v.2.2 i) I.toRVRegularityInputs
  have hiso (i : Fin D.count) :
      (V i).Isomorphic (U.restrict (loci i) (hL i) inter_subset_left) := by
    have h₁ := (h i).1
    have h₂ := A'.restrict_realize_isomorphic (D.cuts_definable i.succ) p v.1 I.toRVRegularityInputs
    exact MuRVObject.isomorphic_trans' I h₁ h₂
  choose t ht using fun i => (h i).2.2.1
  let B : BlowupData U := ⟨D.count, loci, hL, fun _ => inter_subset_left, disj, V,
    fun i => (hiso i).some, fun i => (D.center i).slot, fun i => (h i).2.1, t⟩
  refine ⟨B, ?_, ?_⟩
  · intro ha i x
    exact Eq.mp (congrArg (fun b => ApertureValueValid O b ((t i).point x)) ha) (ht i x)
  · intro ha i
    refine ⟨fun x => ?_, (h i).2.2.2 ha⟩
    have hi : ApertureValueValid O true ((t i).point x) :=
      Eq.mp (congrArg (fun b => ApertureValueValid O b ((t i).point x)) ha) (ht i x)
    exact hi.1


/-- Name every locus and measured center of an actual blowup over the generated base. -/
theorem exists_of_actual (annular : Bool) (p : SortedAssignment Z W) (hA : A.valid p)
    (degree : A.labels.data.degree = k + 1)
    (I : RVAlgebraInputs ((M₀).termGenerated (namedTuple S p)))
    (sat : ∀ d, let T := (M₀).termGenerated (namedTuple S p)
      RealizesFinitelySatisfiableTypes M₀ (WithBase T.carrier (R d))
        (BaseAssignments T.carrier (R d)))
    (B : BlowupData (degree ▸ A.realize p hA))
    (hOrd : annular = false → B.IsOrdinary) (hAnn : annular = true → B.IsAnnular) :
    ∃ (D : RelativeMuRVBlowupDataScheme A k), D.valid annular p ∧ D.count = B.n := by
  obtain ⟨⟨⟨aDegree, arity, tags, htags⟩, graph, hgraph, bound⟩, weights, hweights⟩ := A
  change aDegree = k + 1 at degree
  subst aDegree
  let A : RelativeMuRVObjectScheme S W :=
    ⟨⟨⟨k + 1, arity, tags, htags⟩, graph, hgraph, bound⟩, weights, hweights⟩
  let U : MuRVObject M₀ ((M₀).termGenerated (namedTuple S p)) (k + 1) := A.realize p hA
  change BlowupData U at B
  let cut : Fin (B.n + 1) → Set (Fin arity → RV0 O) :=
    Fin.cons (U.carrier \ B.locusUnion) B.locus
  have hc (i : Fin (B.n + 1)) : isRVSet M₀ ((M₀).termGenerated (namedTuple S p)) (cut i) :=
    Fin.cases B.isRVSet_compl B.definable i
  have sub (i : Fin (B.n + 1)) : cut i ⊆ U.carrier :=
    Fin.cases sdiff_subset B.subset i
  have named (i : Fin (B.n + 1)) := definable_fiber_as_scheme p (fun a : SortedAssignment Z (R arity) =>
    a .rv ∈ cut i) (hc i)
  choose cuts hcuts matching using named
  have partition : FiberPartitionScheme tags cuts p := by
    refine ⟨?_, ?_⟩
    · intro a
      have e : appendAssignments p a ∈ tags ↔ a .rv ∈ U.carrier := by
        change appendAssignments p a ∈ tags ↔ appendAssignments p (rvTupleAssignment (a .rv)) ∈ tags
        have eq : rvTupleAssignment (a .rv) = a := by
          funext s j
          cases s
          · exact j.elim
          · rfl
        rw [eq]
      simp only [matching, e]
      constructor
      · intro ha
        by_cases hx : a .rv ∈ B.locusUnion
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact ⟨i.succ, hi⟩
        · exact ⟨0, ha, hx⟩
      · rintro ⟨i, hi⟩
        exact sub i hi
    · intro i j hij a
      simp only [matching]
      refine Fin.cases ?_ (fun l => ?_) i hij
      · refine Fin.cases (fun h => (h rfl).elim) (fun m _ h => ?_) j
        exact h.1.2 (mem_iUnion.mpr ⟨m, h.2⟩)
      · refine Fin.cases (fun _ h => ?_) (fun m h hm => ?_) j
        · exact h.2.2 (mem_iUnion.mpr ⟨l, h.1⟩)
        · exact Set.disjoint_left.mp (B.disjoint (fun e => h (congrArg Fin.succ e))) hm.1 hm.2
  have centers (i : Fin B.n) : ∃ C : RelativeMuRVCenterScheme (A.restrict (hcuts i.succ)) k,
      C.valid annular p := by
    let V := U.restrict (B.locus i) (B.definable i) (B.subset i)
    let A' := A.restrict (hcuts i.succ)
    have hAv := A.restrict_valid (hcuts i.succ) hA
    have he : U.carrier ∩ relativeTagSet p (cuts i.succ) = B.locus i := by
      ext a
      change a ∈ U.carrier ∧ appendAssignments p (rvTupleAssignment a) ∈ cuts i.succ ↔ _
      have hmatch : appendAssignments p (rvTupleAssignment a) ∈ cuts i.succ ↔ a ∈ B.locus i :=
        matching i.succ (rvTupleAssignment a)
      exact ⟨fun h => hmatch.mp h.2, fun h => ⟨B.subset i h, hmatch.mpr h⟩⟩
    have hiso := A.restrict_realize_isomorphic (hcuts i.succ) p hA I.toRVRegularityInputs
    have h' : (A'.realize p hAv).Isomorphic V := by
      let motive (T : Set (Fin U.arity → RV0 O)) : Prop :=
        ∀ (hT : isRVSet M₀ ((M₀).termGenerated (namedTuple S p)) T) (hTU : T ⊆ U.carrier),
          (A'.realize p hAv).Isomorphic (U.restrict T hT hTU)
      have hsource : motive (U.carrier ∩ relativeTagSet p (cuts i.succ)) := fun _ _ => hiso
      exact (Eq.mp (congrArg motive he) hsource) (B.definable i) (B.subset i)
    have h'' : (B.source i).Isomorphic (A'.realize p hAv) :=
      MuRVObject.isomorphic_trans' I ⟨B.hom i⟩ (MuRVObject.isomorphic_symm' I h')
    have hv (x : (B.source i).carrier) : ApertureValueValid O annular ((B.aperture i).point x) := by
      cases annular
      · exact hOrd rfl i x
      · exact ⟨(hAnn rfl i).1 x, (B.aperture i).nonneg x⟩
    obtain ⟨C, hv', _, _⟩ := RelativeMuRVCenterScheme.exists_of_actual annular p hAv rfl
      I.toRVRegularityInputs sat (B.source i) h''.some (B.coord i) (B.finiteDelete i)
      (B.aperture i) hv (fun ha => (hAnn ha i).2)
    exact ⟨C, hv'⟩
  choose F hF using centers
  exact ⟨⟨rfl, B.n, cuts, hcuts, F⟩, ⟨hA, partition, hF⟩, rfl⟩

end RelativeMuRVBlowupDataScheme

end

/-! ### The carrier, label and form tests for the tagged sum at the output of a measured blowup -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {W : TCsort → Type}
  {n : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "R" n => RVVariables (Fin n)

namespace RelativeMuRVTagSum

variable (A : Fin n → RelativeMuRVObjectScheme S W)

@[expose] def maxArity : ℕ :=
  Finset.univ.sup fun i => (A i).labels.data.arity

@[expose] def baseCoord (i : Fin n) :
    Fin (A i).labels.data.arity → Fin (maxArity A + n) :=
  Fin.castAdd n ∘ Fin.castLE (Finset.le_sup (f := fun i => (A i).labels.data.arity) (Finset.mem_univ i))

/-- The padded coordinates and tag used by the measured tagged sum. -/
@[expose] def padding (i : Fin n) : Set (Fin (maxArity A + n) → RV0 O) :=
  {x | (∀ j : Fin (maxArity A), (A i).labels.data.arity ≤ j.val → x (Fin.castAdd n j) = 0) ∧
    ∀ j : Fin n, x (Fin.natAdd (maxArity A) j) = tagSum.tagValue i j}

theorem padding_definable (i : Fin n) : isRVSet M₀ S (padding A i) := by
  let J := {j : Fin (maxArity A) // (A i).labels.data.arity ≤ j.val}
  have hz (j : J) := isRVSet_eq_param (S := S) (Fin.castAdd n j.val) (0 : RV0 O) zero_mem_base
  have ht (j : Fin n) : (tagSum.tagValue i j : RV0 O) ∈ S.carrier .rv := by
    by_cases e : j = i
    · simpa [tagSum.tagValue, e] using (one_mem_base (S := S))
    · simpa [tagSum.tagValue, e] using (zero_mem_base (S := S))
  convert isRVSet_inter (isRVSet_iInter hz) (isRVSet_iInter fun j =>
    isRVSet_eq_param (Fin.natAdd (maxArity A) j) (tagSum.tagValue i j) (ht j)) using 1
  ext x
  simp only [padding, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  exact and_congr_left fun _ => ⟨fun h j => h j.val j.property, fun h j hj => h ⟨j, hj⟩⟩

@[expose] def padRelabel : ∀ s, (R (maxArity A + n)) s → SumVariables W (R (maxArity A + n)) s
  | .vf => PEmpty.elim
  | .rv => Sum.inr

@[expose] def rowRelabel (i : Fin n) :
    ∀ s, SumVariables W (R (A i).labels.data.arity) s → SumVariables W (R (maxArity A + n)) s
  | .vf => Sum.elim Sum.inl PEmpty.elim
  | .rv => Sum.map id (baseCoord A i)

/-- Tagged union of named carrier rows. -/
@[expose] def tags : Set (SortedAssignment Z (SumVariables W (R (maxArity A + n)))) :=
  ⋃ i, {q | (fun s => q s ∘ rowRelabel A i s) ∈ (A i).labels.data.tags ∧
    q .rv ∘ Sum.inr ∈ padding A i}

theorem tags_definable : SortedDefinableOver M₀ S.carrier (tags A) :=
  SortedDefinableOver.iUnion fun i =>
    ((A i).labels.data.definable.pullback_relabel (rowRelabel A i)).inter
      ((padding_definable A i).pullback_relabel (padRelabel A))

@[expose] def graphRelabel {k : ℕ} (d : ∀ i, (A i).labels.data.degree = k) (i : Fin n) :
    ∀ s, SumVariables (SumVariables W (R (A i).labels.data.arity))
        (R (A i).labels.data.degree) s → SumVariables (SumVariables W (R (maxArity A + n))) (R k) s
  | .vf => Sum.map (rowRelabel A i .vf) PEmpty.elim
  | .rv => Sum.map (rowRelabel A i .rv) (Fin.cast (d i))

@[expose] def formRelabel (i : Fin n) :
    ∀ s, SumVariables (SumVariables W (R (A i).labels.data.arity)) (R 1) s →
      SumVariables (SumVariables W (R (maxArity A + n))) (R 1) s :=
  fun s => Sum.map (rowRelabel A i s) id

@[expose] def fullPadRelabel {k : ℕ} :
    ∀ s, (R (maxArity A + n)) s → SumVariables (SumVariables W (R (maxArity A + n))) (R k) s :=
  fun s => Sum.inl ∘ padRelabel A s

/-- Tagged union of the label graphs of equal-degree summands. -/
@[expose] def labels {k : ℕ} (d : ∀ i, (A i).labels.data.degree = k) :
    Set (SortedAssignment Z (SumVariables (SumVariables W (R (maxArity A + n))) (R k))) :=
  ⋃ i, {q | (fun s => q s ∘ graphRelabel A d i s) ∈ (A i).labels.graph ∧
    q .rv ∘ Sum.inl ∘ Sum.inr ∈ padding A i}

theorem labels_definable {k : ℕ} (d : ∀ i, (A i).labels.data.degree = k) :
    SortedDefinableOver M₀ S.carrier (labels A d) :=
  SortedDefinableOver.iUnion fun i =>
    ((A i).labels.definable.pullback_relabel (graphRelabel A d i)).inter
      ((padding_definable A i).pullback_relabel (fullPadRelabel A))

/-- Tagged union of the volume-form graphs. -/
@[expose] def forms :
    Set (SortedAssignment Z (SumVariables (SumVariables W (R (maxArity A + n))) (R 1))) :=
  ⋃ i, {q | (fun s => q s ∘ formRelabel A i s) ∈ (A i).weights ∧
    q .rv ∘ Sum.inl ∘ Sum.inr ∈ padding A i}

theorem forms_definable : SortedDefinableOver M₀ S.carrier (forms A) :=
  SortedDefinableOver.iUnion fun i =>
    ((A i).weights_definable.pullback_relabel (formRelabel A i)).inter
      ((padding_definable A i).pullback_relabel (fullPadRelabel A))


/-- The tagged sum presented by the component rows and a proposed label-fiber bound. -/
@[expose] def scheme {k : ℕ} (d : ∀ i, (A i).labels.data.degree = k) (bound : ℕ) :
    RelativeMuRVObjectScheme S W :=
  ⟨⟨⟨k, maxArity A + n, tags A, tags_definable A⟩, labels A d, labels_definable A d, bound⟩,
    forms A, forms_definable A⟩

theorem padding_unique {i j : Fin n} {x : Fin (maxArity A + n) → RV0 O}
    (hi : x ∈ padding A i) (hj : x ∈ padding A j) : i = j := by
  by_contra h
  have eq := (hi.2 i).symm.trans (hj.2 i)
  exact rv_one_ne_zero (by simpa [tagSum.tagValue, h] using eq)


theorem mem_tags_iff (p : SortedAssignment Z W)
    (u : SortedAssignment Z (R (maxArity A + n))) :
    appendAssignments p u ∈ tags A ↔ ∃ i, u .rv ∈ padding A i ∧
      appendAssignments p (rvTupleAssignment (u .rv ∘ baseCoord A i)) ∈ (A i).labels.data.tags := by
  have h (i : Fin n) : (fun s => appendAssignments p u s ∘ rowRelabel A i s) =
      appendAssignments p (rvTupleAssignment (u .rv ∘ baseCoord A i)) := by
    funext s j
    cases s
    · rcases j with j | j
      · rfl
      · exact j.elim
    · cases j <;> rfl
  simp only [tags, mem_iUnion, mem_ofPred_eq, h]
  exact exists_congr fun _ => and_comm

theorem mem_labels_iff {k : ℕ} (d : ∀ i, (A i).labels.data.degree = k)
    (p : SortedAssignment Z W) (u : SortedAssignment Z (R (maxArity A + n)))
    (v : SortedAssignment Z (R k)) :
    appendAssignments (appendAssignments p u) v ∈ labels A d ↔ ∃ i, u .rv ∈ padding A i ∧
      appendAssignments (appendAssignments p (rvTupleAssignment (u .rv ∘ baseCoord A i)))
        (rvTupleAssignment (v .rv ∘ Fin.cast (d i))) ∈ (A i).labels.graph := by
  have h (i : Fin n) :
      (fun s => appendAssignments (appendAssignments p u) v s ∘ graphRelabel A d i s) =
        appendAssignments (appendAssignments p (rvTupleAssignment (u .rv ∘ baseCoord A i)))
          (rvTupleAssignment (v .rv ∘ Fin.cast (d i))) := by
    funext s j
    rcases j with (j | j) | j
    · cases s <;> rfl
    · cases s
      · exact j.elim
      · rfl
    · cases s
      · exact j.elim
      · rfl
  simp only [labels, mem_iUnion, mem_ofPred_eq, h]
  exact exists_congr fun _ => and_comm

theorem mem_forms_iff (p : SortedAssignment Z W) (u : SortedAssignment Z (R (maxArity A + n)))
    (w : SortedAssignment Z (R 1)) :
    appendAssignments (appendAssignments p u) w ∈ forms A ↔ ∃ i, u .rv ∈ padding A i ∧
      appendAssignments (appendAssignments p (rvTupleAssignment (u .rv ∘ baseCoord A i))) w ∈
        (A i).weights := by
  have h (i : Fin n) :
      (fun s => appendAssignments (appendAssignments p u) w s ∘ formRelabel A i s) =
        appendAssignments (appendAssignments p (rvTupleAssignment (u .rv ∘ baseCoord A i))) w := by
    funext s j
    rcases j with (j | j) | j
    · cases s <;> rfl
    · cases s
      · exact j.elim
      · rfl
    · cases s <;> rfl
  simp only [forms, mem_iUnion, mem_ofPred_eq, h]
  exact exists_congr fun _ => and_comm


theorem baseCoord_injective_on_padding (i : Fin n) :
    Set.InjOn (fun x => x ∘ baseCoord A i) (padding A i) := by
  intro x hx y hy e
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · by_cases h : j.val < (A i).labels.data.arity
    · exact congrFun e ⟨j.val, h⟩
    · exact (hx.1 j (Nat.le_of_not_gt h)).trans (hy.1 j (Nat.le_of_not_gt h)).symm
  · exact (hx.2 j).trans (hy.2 j).symm

private def castAssignment {a b : ℕ} (d : a = b) :
    SortedAssignment Z (R b) ≃ SortedAssignment Z (R a) where
  toFun t := rvTupleAssignment (t .rv ∘ Fin.cast d)
  invFun t := rvTupleAssignment (t .rv ∘ Fin.cast d.symm)
  left_inv t := by
    cases d
    exact rvTuple_eta t
  right_inv t := by
    cases d
    exact rvTuple_eta t

/-- A common bound on the summand fibers gives a bound on the tagged sum. -/
theorem scheme_valid {k B : ℕ} (d : ∀ i, (A i).labels.data.degree = k)
    (p : SortedAssignment Z W) (v : ∀ i, (A i).valid p)
    (bound : ∀ i, (A i).labels.bound ≤ B) :
    (scheme A d (n * B)).valid p := by
  classical
  let base (i : Fin n) (u : SortedAssignment Z (R (maxArity A + n))) :=
    rvTupleAssignment (u .rv ∘ baseCoord A i)
  let label (i : Fin n) := castAssignment (O := O) (d i)
  have tags_at (u : SortedAssignment Z (R (maxArity A + n))) :=
    mem_tags_iff A p u
  have labels_at (u : SortedAssignment Z (R (maxArity A + n))) (w : SortedAssignment Z (R k)) :
      appendAssignments (appendAssignments p u) w ∈ labels A d ↔
        ∃ i, u .rv ∈ padding A i ∧ appendAssignments (appendAssignments p (base i u)) (label i w) ∈
          (A i).labels.graph := mem_labels_iff A d p u w
  have forms_at (u : SortedAssignment Z (R (maxArity A + n))) (w : SortedAssignment Z (R 1)) :=
    mem_forms_iff A p u w
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro u
    constructor
    · intro h
      obtain ⟨i, hp, ht⟩ := (tags_at u).mp h
      obtain ⟨w, hw⟩ := ((v i).1.1 (base i u)).mp ht
      refine ⟨(label i).symm w, (labels_at u _).mpr ⟨i, hp, ?_⟩⟩
      simpa only [Equiv.apply_symm_apply] using hw
    · rintro ⟨w, hw⟩
      obtain ⟨i, hp, hg⟩ := (labels_at u w).mp hw
      exact (tags_at u).mpr ⟨i, hp, ((v i).1.1 _).mpr ⟨_, hg⟩⟩
  · intro u w w' hw hw'
    obtain ⟨i, hp, hg⟩ := (labels_at u w).mp hw
    obtain ⟨i', hp', hg'⟩ := (labels_at u w').mp hw'
    have e := padding_unique A hp hp'
    subst i'
    exact (label i).injective ((v i).1.2.1 _ _ _ hg hg')
  · intro u w hw j
    obtain ⟨i, _, hg⟩ := (labels_at u w).mp hw
    have hn := (v i).1.2.2.1 _ _ hg (Fin.cast (d i).symm j)
    change w .rv (Fin.cast (d i) (Fin.cast (d i).symm j)) ≠ 0 at hn
    have e : Fin.cast (d i) (Fin.cast (d i).symm j) = j := Fin.ext rfl
    exact fun hz => hn ((congrArg (w .rv) e).trans hz)
  · intro w f hf inj
    have hw (j : Fin (n * B + 1)) := (labels_at (f j) w).mp (hf j)
    let idx (j : Fin (n * B + 1)) := (hw j).choose
    have hh : Fintype.card (Fin n) * B < Fintype.card (Fin (n * B + 1)) := by simp
    obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card idx hh
    let J := Finset.univ.filter (fun j => idx j = i)
    let e : J ≃ Fin J.card := Fintype.equivFinOfCardEq (Fintype.card_coe J)
    let g (j : Fin ((A i).labels.bound + 1)) : J :=
      e.symm (Fin.castLE ((Nat.succ_le_succ (bound i)).trans (Nat.succ_le_of_lt hi)) j)
    have eidx (j : Fin ((A i).labels.bound + 1)) : idx (g j).val = i :=
      (Finset.mem_filter.mp (g j).property).2
    have rows (j : Fin ((A i).labels.bound + 1)) :=
      (hw (g j).val).choose_spec
    apply (v i).1.2.2.2 (label i w) (fun j => base i (f (g j).val))
    · intro j
      exact (eidx j) ▸ (rows j).2
    · intro j j' eq
      have e₀ : (f (g j).val) .rv = (f (g j').val) .rv := baseCoord_injective_on_padding A i
        ((eidx j) ▸ (rows j).1) ((eidx j') ▸ (rows j').1) (congrFun eq .rv)
      have e₁ := inj ((rvTuple_eta _).symm.trans ((congrArg rvTupleAssignment e₀).trans (rvTuple_eta _)))
      exact Fin.castLE_injective _ (e.symm.injective (Subtype.ext e₁))
  · intro u
    constructor
    · intro h
      obtain ⟨i, hp, ht⟩ := (tags_at u).mp h
      obtain ⟨w, hw⟩ := ((v i).2.1 (base i u)).mp ht
      exact ⟨w, (forms_at u w).mpr ⟨i, hp, hw⟩⟩
    · rintro ⟨w, hw⟩
      obtain ⟨i, hp, hw⟩ := (forms_at u w).mp hw
      exact (tags_at u).mpr ⟨i, hp, ((v i).2.1 _).mpr ⟨_, hw⟩⟩
  · intro u w w' hw hw'
    obtain ⟨i, hp, hg⟩ := (forms_at u w).mp hw
    obtain ⟨i', hp', hg'⟩ := (forms_at u w').mp hw'
    have e := padding_unique A hp hp'
    subst i'
    exact (v i).2.2.1 _ _ _ hg hg'
  · intro u w hw
    obtain ⟨i, _, hw⟩ := (forms_at u w).mp hw
    exact (v i).2.2.2 _ _ hw

end RelativeMuRVTagSum

end

end IntegrationTCVF.Section5

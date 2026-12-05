module

public import TCVFSection3.RVCategories
public import TCVFSection3.CanonicalDefinability
public import Section5.RelativeRVObjectSchemes
public import Section5.FieldwiseContractionRelations
public import Section5.RelativeRVTests
public import TCVFSection5.Blowups
public import Section5.DefinableBijectionSchemes
public import Section5.RelativeElementarySchemes
import all TCVFSection5.Blowups
public import TCVFSection5.BlowupCongruence
import all TCVFSection5.BlowupCongruence

/-!
# Relative measured RV objects and blowup apertures

Names the carrier, structural labels, and volume form of a measured RV object by
formulas in a parameter tuple. Aperture tests and coordinate equivalences
describe the elementary blowups of these objects.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

/-! ### Measured RV objects presented by formulas with a free parameter tuple -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {W : TCsort → Type}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "R" n => RVVariables (Fin n)

/-- A relative label graph and a relative volume-form graph on the same tags. -/
structure RelativeMuRVObjectScheme
    (S : SortedSubstructure M₀) (W : TCsort → Type) where
  labels : RelativeRVObjectScheme M₀ S W
  weights : Set (SortedAssignment Z (SumVariables (SumVariables W (R labels.data.arity)) (R 1)))
  weights_definable : SortedDefinableOver M₀ S.carrier weights

namespace RelativeMuRVObjectScheme

variable (A : RelativeMuRVObjectScheme S W)

@[expose] def valid (p : SortedAssignment Z W) : Prop :=
  A.labels.valid (baseRVZero S) p ∧
  (∀ t, appendAssignments p t ∈ A.labels.data.tags ↔
    ∃ w, appendAssignments (appendAssignments p t) w ∈ A.weights) ∧
  (∀ t w w', appendAssignments (appendAssignments p t) w ∈ A.weights →
    appendAssignments (appendAssignments p t) w' ∈ A.weights → w = w') ∧
  ∀ t w, appendAssignments (appendAssignments p t) w ∈ A.weights → w .rv 0 ≠ 0

theorem valid_definable : SortedDefinableOver M₀ S.carrier {p | A.valid p} := by
  have htotal := definable_forall_iff_exists _ _ A.labels.data.definable A.weights_definable
  have hfun := definable_fiberwise_functional _ A.weights_definable
  let T := SumVariables (SumVariables W (R A.labels.data.arity)) (R 1)
  have hzero : SortedDefinableOver M₀ S.carrier
      {q : SortedAssignment Z T | q .rv (.inr 0) = 0} :=
    SortedDefinableOver.coordinate_eq_parameter .rv _ (baseRVZero S)
  have hnonzero := definable_forall_assignments
    (definable_forall_assignments (A.weights_definable.compl.union hzero.compl))
  convert (A.labels.valid_definable (baseRVZero S)).inter (htotal.inter (hfun.inter hnonzero)) using 1
  ext p
  simp only [valid, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, imp_iff_not_or]
  rfl

@[expose] def realize (p : SortedAssignment Z W) (h : A.valid p) :
    MuRVObject M₀ ((M₀).termGenerated (namedTuple S p)) A.labels.data.degree := by
  let U := A.labels.realize (baseRVZero S) rfl p h.1
  let value (t : U.carrier) := ((h.2.1 (rvTupleAssignment t.val)).1 t.property).choose
  have hm (t : U.carrier) : appendAssignments (appendAssignments p (rvTupleAssignment t.val))
      (value t) ∈ A.weights := ((h.2.1 (rvTupleAssignment t.val)).1 t.property).choose_spec
  refine
    { toRVObject := U
      form := fun t => value t .rv 0
      form_ne_zero := fun t => h.2.2.2 _ _ (hm t)
      form_graph := ?_ }
  let ρ : ∀ s, SumVariables (R A.labels.data.arity) (R 1) s →
      RVVariables (Fin A.labels.data.arity ⊕ Fin 1) s
    | .vf => Sum.elim (fun i => i.elim) (fun i => i.elim)
    | .rv => id
  have raw := (definable_relation_scheme_at_fiber p A.weights A.weights_definable).pullback_relabel ρ
  convert raw using 1 <;> try rfl
  apply heq_of_eq
  ext q
  let a := rvTupleAssignment (q .rv ∘ Sum.inl)
  let w := rvTupleAssignment (q .rv ∘ Sum.inr)
  change (∃ t : U.carrier, t.val = a .rv ∧ (fun _ : Fin 1 => value t .rv 0) = w .rv) ↔
    appendAssignments (appendAssignments p (fun s => ((q s ∘ ρ s) ∘ Sum.inl)))
      (fun s => ((q s ∘ ρ s) ∘ Sum.inr)) ∈ A.weights
  have ha : (fun s => (q s ∘ ρ s) ∘ Sum.inl) = a := by
    funext s i
    cases s
    · exact i.elim
    · rfl
  have hw : (fun s => (q s ∘ ρ s) ∘ Sum.inr) = w := by
    funext s i
    cases s
    · exact i.elim
    · rfl
  rw [ha, hw]
  constructor
  · rintro ⟨t, ht, ht'⟩
    have e : value t = w := by
      funext s i
      cases s
      · exact i.elim
      · exact (congrArg (value t .rv) (Fin.fin_one_eq_zero i)).trans (congrFun ht' i)
    have hta : rvTupleAssignment t.val = a := congrArg rvTupleAssignment ht
    rw [← hta, ← e]
    exact hm t
  · intro hmem
    have ht := (h.2.1 a).2 ⟨w, hmem⟩
    let t : U.carrier := ⟨a .rv, ht⟩
    have e : value t = w := h.2.2.1 _ _ _ (hm t) hmem
    exact ⟨t, rfl, funext fun i => (congrFun (congrFun e .rv) 0).trans
      (congrArg (w .rv) (Fin.fin_one_eq_zero i).symm)⟩

theorem realize_form_graph (p : SortedAssignment Z W) (h : A.valid p)
    (t : (A.realize p h).carrier) :
    appendAssignments (appendAssignments p (rvTupleAssignment t.val))
      (rvTupleAssignment (fun _ : Fin 1 => (A.realize p h).form t)) ∈ A.weights := by
  let w := ((h.2.1 (rvTupleAssignment t.val)).1 t.property).choose
  have he : rvTupleAssignment (fun _ : Fin 1 => (A.realize p h).form t) = w := by
    funext s i
    cases s
    · exact i.elim
    · exact congrArg (w .rv) (Fin.fin_one_eq_zero i).symm
  rw [he]
  exact ((h.2.1 (rvTupleAssignment t.val)).1 t.property).choose_spec

/-- The three definable rows that a preparation must keep constant. -/
@[expose] def tests : List (RelativeRVTest M₀ S W) :=
  [RelativeRVTest.ofSet A.labels.data.definable, RelativeRVTest.ofGraph A.labels.definable,
    RelativeRVTest.ofGraph A.weights_definable]

/-- Descend the object scheme along a definable relation to a prepared index. -/
@[expose] def descend {Q : TCsort → Type} [Finite (W .vf)] [Finite (W .rv)]
    {H : SortedAssignment Z W → SortedAssignment Z Q → Prop}
    (hH : DefinableRelation M₀ S.carrier H) : RelativeMuRVObjectScheme S Q where
  labels := A.labels.descend hH
  weights := descendRelationScheme H A.weights
  weights_definable := descendRelationScheme_definable hH A.weights_definable

theorem descend_valid {Q : TCsort → Type} [Finite (W .vf)] [Finite (W .rv)]
    {H : SortedAssignment Z W → SortedAssignment Z Q → Prop}
    (hH : DefinableRelation M₀ S.carrier H) {p : SortedAssignment Z W} {q : SortedAssignment Z Q}
    (hp : H p q) (same : ∀ p', H p' q → RelativeRVTest.Agree A.tests p p') (v : A.valid p) :
    (A.descend hH).valid q := by
  have tags p' h := same p' h (RelativeRVTest.ofSet A.labels.data.definable) (by simp [tests])
  have labels p' h := RelativeRVTest.same_ofGraph A.labels.definable
    (same p' h (RelativeRVTest.ofGraph A.labels.definable) (by simp [tests]))
  have weights p' h := RelativeRVTest.same_ofGraph A.weights_definable
    (same p' h (RelativeRVTest.ofGraph A.weights_definable) (by simp [tests]))
  refine ⟨A.labels.descend_valid (baseRVZero S) hH hp tags labels v.1, ?_⟩
  have ht (t : SortedAssignment Z (R A.labels.data.arity)) :=
    descendFiberScheme_at (A := A.labels.data.tags) hp tags t
  have hw (t : SortedAssignment Z (R A.labels.data.arity)) (w : SortedAssignment Z (R 1)) :=
    descendRelationScheme_at (G := A.weights) hp weights t w
  refine ⟨fun t => (ht t).trans ((v.2.1 t).trans (exists_congr fun w => (hw t w).symm)), ?_, ?_⟩
  · exact fun t w w' h₁ h₂ => v.2.2.1 t w w' ((hw t w).mp h₁) ((hw t w').mp h₂)
  · exact fun t w hm => v.2.2.2 t w ((hw t w).mp hm)

omit A in
/-- Glue a valid relative measured object while retaining the selected index coordinates among
its structural labels. The volume form is read from the relative weight graph. -/
theorem exists_glued_muRVObject {h d : ℕ} (I : RelativeRVIndex M₀ S h d)
    (A : RelativeMuRVObjectScheme S (R h))
    (valid : ∀ p ∈ I.labels, A.valid (rvTupleAssignment p)) :
    ∃ V : MuRVObject M₀ S (d + A.labels.data.degree), ∃ ha : V.arity = h + A.labels.data.arity,
      (∀ x, x ∘ Fin.cast ha ∈ V.carrier ↔ x ∈ gluedRVTags I.labels A.labels.data.tags) ∧
      (∀ x : V.carrier, RVObject.labelGraphTuple (x.val ∘ Fin.cast ha.symm) (V.label x) ∈
        gluedRVGraph I.select I.labels A.labels.graph) ∧
      ∀ x : V.carrier, let a := x.val ∘ Fin.cast ha.symm
        appendAssignments (appendAssignments (rvTupleAssignment (a ∘ rvHead))
          (rvTupleAssignment (a ∘ rvTail))) (rvTupleAssignment (fun _ : Fin 1 => V.form x)) ∈ A.weights := by
  obtain ⟨U, ha, hU, hlabel⟩ := gluedRVObject_exists I.select I.definable
    A.labels.data.definable A.labels.definable I.active I.finite
    (fun p hp => ⟨A.labels.bound, (valid p hp).1⟩)
  let a (x : U.carrier) := x.val ∘ Fin.cast ha.symm
  have hx (x : U.carrier) : a x ∈ gluedRVTags I.labels A.labels.data.tags :=
    (hU (a x)).1 (by
      have eq : a x ∘ Fin.cast ha = x.val := by funext i; exact congrArg x.val (Fin.ext rfl)
      exact eq.symm ▸ x.property)
  let p (x : U.carrier) := rvTupleAssignment (a x ∘ rvHead)
  let t (x : U.carrier) := rvTupleAssignment (a x ∘ rvTail)
  let v (x : U.carrier) := valid _ (hx x).1
  let w (x : U.carrier) := ((v x).2.1 (t x)).1 (hx x).2 |>.choose
  have hw (x : U.carrier) : appendAssignments (appendAssignments (p x) (t x)) (w x) ∈ A.weights :=
    (((v x).2.1 (t x)).1 (hx x).2).choose_spec
  let weight (x : U.carrier) := w x .rv 0
  have hw' (x : U.carrier) : appendAssignments (appendAssignments (p x) (t x))
      (rvTupleAssignment (fun _ : Fin 1 => weight x)) ∈ A.weights := by
    convert hw x using 2
    funext s i
    cases s
    · exact i.elim
    · exact congrArg (w x .rv) (Fin.fin_one_eq_zero i).symm
  have hform : SortedDefinableOver M₀ S.carrier (rvGraph (X := Z) (fun x : U.carrier => fun _ : Fin 1 => weight x)) := by
    let sel : Fin 0 → Fin h := Fin.elim0
    let ρ : ∀ s, RVVariables (Fin (h + A.labels.data.arity) ⊕ Fin 1) s →
        RVVariables (Fin U.arity ⊕ Fin 1) s
      | .vf => id
      | .rv => Sum.map (Fin.cast ha.symm) id
    have hG := (gluedRVGraph_definable sel I.definable A.weights_definable).pullback_relabel ρ
    convert hG using 1
    ext q
    let x := q .rv ∘ Sum.inl
    let y := q .rv ∘ Sum.inr
    change (∃ z : U.carrier, z.val = x ∧ (fun _ : Fin 1 => weight z) = y) ↔
      (x ∘ Fin.cast ha.symm ∘ rvHead) ∈ I.labels ∧
      y ∘ rvHead (a := 0) (b := 1) = x ∘ Fin.cast ha.symm ∘ rvHead ∘ sel ∧
      appendAssignments (appendAssignments (rvTupleAssignment (x ∘ Fin.cast ha.symm ∘ rvHead))
        (rvTupleAssignment (x ∘ Fin.cast ha.symm ∘ rvTail))) (rvTupleAssignment (y ∘ rvTail)) ∈ A.weights
    have htail : (rvTail (a := 0) (b := 1) : Fin 1 → Fin (0 + 1)) = id := by
      funext i
      exact (Fin.fin_one_eq_zero (rvTail (a := 0) i)).trans (Fin.fin_one_eq_zero i).symm
    rw [htail, Function.comp_id]
    constructor
    · rintro ⟨z, hz, hy⟩
      rw [← hz, ← hy]
      exact ⟨(hx z).1, funext fun i => i.elim0, hw' z⟩
    · rintro ⟨hp, _, hmem⟩
      have ht := ((valid _ hp).2.1 _).2 ⟨rvTupleAssignment y, hmem⟩
      have hcar : x ∘ Fin.cast ha.symm ∈ gluedRVTags I.labels A.labels.data.tags := ⟨hp, ht⟩
      have hmemU := (hU _).mpr hcar
      have same : (x ∘ Fin.cast ha.symm) ∘ Fin.cast ha = x := by
        funext i
        exact congrArg x (Fin.ext rfl)
      have hxU : x ∈ U.carrier := same ▸ hmemU
      let z : U.carrier := ⟨x, hxU⟩
      have eq : w z = rvTupleAssignment y := (v z).2.2.1 _ _ _ (hw z) hmem
      exact ⟨z, rfl, funext fun i => (congrFun (congrFun eq .rv) 0).trans
        (congrArg y (Fin.fin_one_eq_zero i).symm)⟩
  let V : MuRVObject M₀ S _ :=
    { toRVObject := U
      form := weight
      form_ne_zero := fun x => (v x).2.2.2 _ _ (hw x)
      form_graph := hform }
  exact ⟨V, ha, hU, hlabel, hw'⟩

end RelativeMuRVObjectScheme

/-- A local measured RV object has a fixed-base scheme for its carrier, labels and form. -/
theorem relative_muRVObject_scheme_of_actual (p : SortedAssignment Z W) {k : ℕ}
    (U : MuRVObject M₀ ((M₀).termGenerated (namedTuple S p)) k)
    (sat : let T := (M₀).termGenerated (namedTuple S p)
      RealizesFinitelySatisfiableTypes M₀ (WithBase T.carrier (R k))
        (BaseAssignments T.carrier (R k))) :
    ∃ (A : RelativeMuRVObjectScheme S W) (v : A.valid p),
      ∃ (hd : A.labels.data.degree = k) (ha : A.labels.data.arity = U.arity),
        let V := A.realize p v
        ∃ hc : V.carrier = (fun t : Fin V.arity → RV0 O => t ∘ Fin.cast ha.symm) ⁻¹' U.carrier,
          ∀ t : V.carrier,
            let x : U.carrier := ⟨t.val ∘ Fin.cast ha.symm, Eq.mp (congrArg (t.val ∈ ·) hc) t.property⟩
            V.label t ∘ Fin.cast hd.symm = U.label x ∧ V.form t = U.form x := by
  obtain ⟨D, G, hD, hG, memD, memG⟩ := relative_rv_labels_of_object p U.toRVObject
  obtain ⟨F, hF, memF⟩ := definable_relation_fiber_as_scheme p _
    (ObjectLift.relation_of_rvGraph U.form_graph)
  obtain ⟨b, hb⟩ := rvObject_uniform_label_bound U.toRVObject sat
  let A : RelativeMuRVObjectScheme S W := ⟨⟨⟨k, U.arity, D, hD⟩, G, hG, b⟩, F, hF⟩
  have hW : RelativeRVWitness D G (baseRVZero S).val b p :=
    relativeRVWitness_of_labelRelation p U.toRVObject memD memG _ rfl b hb
  have v : A.valid p := by
    refine ⟨hW, ?_, ?_, ?_⟩
    · intro t
      rw [show appendAssignments p t ∈ A.labels.data.tags ↔ t .rv ∈ U.carrier from memD t]
      constructor
      · intro ht
        exact ⟨rvTupleAssignment (fun _ : Fin 1 => U.form ⟨t .rv, ht⟩), (memF t _).2
          ⟨⟨t .rv, ht⟩, rfl, rfl⟩⟩
      · rintro ⟨w, hw⟩
        obtain ⟨x, hx, _⟩ := (memF t w).1 hw
        exact hx ▸ x.property
    · intro t w w' hw hw'
      obtain ⟨x, hx, ex⟩ := (memF t w).1 hw
      obtain ⟨y, hy, ey⟩ := (memF t w').1 hw'
      have hxy : x = y := Subtype.ext (hx.trans hy.symm)
      subst y
      funext s j
      cases s
      · exact j.elim
      · exact congrFun (ex.symm.trans ey) j
    · intro t w hw
      obtain ⟨x, _, hx⟩ := (memF t w).1 hw
      rw [← congrFun hx 0]
      exact U.form_ne_zero x
  refine ⟨A, v, rfl, rfl, ?_, ?_⟩
  · ext t
    change appendAssignments p (rvTupleAssignment t) ∈ D ↔ t ∈ U.carrier
    exact memD (rvTupleAssignment t)
  · intro t
    dsimp only
    have h0 : RelativeRVWitness D G ((M₀).funMap .rvZero (fun i => i.elim0)) b p := hW
    let t' : relativeTagSet p D := ⟨t.val, t.property⟩
    have hm := relativeTagLabel_in_graph (M := M₀) p h0 t'
    obtain ⟨_, he⟩ := (memG (rvTupleAssignment t.val) _).1 hm
    obtain ⟨x, ex, ew⟩ := (memF (rvTupleAssignment t.val) _).1 (A.realize_form_graph p v t)
    refine ⟨he.symm.trans (congrArg U.label (Subtype.ext ?_)),
      (congrFun ew 0).symm.trans (congrArg U.form (Subtype.ext ?_))⟩
    · exact funext fun j => rfl
    · exact ex.trans (funext fun _ => rfl)

end

/-! ### First-order validity of the aperture and structural-label graphs of a measured blowup -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "RV[" n "]" => RVVariables (Fin n)

/-- Ordinary apertures are zero, and annular apertures are nonzero with unsigned value at most one. -/
@[expose] def ApertureValueValid (O : ValuationSubring K) (annular : Bool) (t : RV0 O) : Prop :=
  if annular then t ≠ 0 ∧ unsignedValue O t ≤ 1 else t = 0

/-- Both types of aperture are tested in a single RV coordinate. -/
theorem isRVSet_apertureValueValid {S : SortedSubstructure M₀} {I : Type}
    (annular : Bool) (i : I) :
    isRVSet M₀ S {w : I → RV0 O | ApertureValueValid O annular (w i)} := by
  have hzero := isRVSet_eq_param (S := S) i (0 : RV0 O) zero_mem_base
  cases annular
  · exact hzero
  · have hle := (isRVSet_unsignedValue_lt_one (S := S) i).union (isRVSet_unit (S := S) i)
    unfold isRVSet
    convert hzero.compl.inter hle using 1
    ext w
    change (w .rv i ≠ 0 ∧ unsignedValue O (w .rv i) ≤ 1) ↔
      (w .rv i ≠ 0 ∧ (unsignedValue O (w .rv i) < 1 ∨ unsignedValue O (w .rv i) = 1))
    exact and_congr_right fun _ => le_iff_lt_or_eq

/-- A named aperture is total and single-valued on its specified locus and takes valid values. -/
@[expose] def RelativeApertureValid {W : TCsort → Type} {m : ℕ}
    (D : Set (SortedAssignment Z (SumVariables W RV[m])))
    (G : Set (SortedAssignment Z (SumVariables (SumVariables W RV[m]) RV[1])))
    (annular : Bool) (p : SortedAssignment Z W) : Prop :=
  (∀ u, appendAssignments p u ∈ D ↔ ∃ w, appendAssignments (appendAssignments p u) w ∈ G) ∧
  (∀ u v w, appendAssignments (appendAssignments p u) v ∈ G →
    appendAssignments (appendAssignments p u) w ∈ G → v = w) ∧
  ∀ u w, appendAssignments (appendAssignments p u) w ∈ G → ApertureValueValid O annular (w .rv 0)

/-- Validity of a relative aperture is definable in the base parameters of the source locus. -/
theorem relativeApertureValid_definable {S : SortedSubstructure M₀}
    {W : TCsort → Type} {m : ℕ}
    {D : Set (SortedAssignment Z (SumVariables W RV[m]))}
    {G : Set (SortedAssignment Z (SumVariables (SumVariables W RV[m]) RV[1]))}
    (hD : SortedDefinableOver M₀ S.carrier D) (hG : SortedDefinableOver M₀ S.carrier G)
    (annular : Bool) :
    SortedDefinableOver M₀ S.carrier {p | RelativeApertureValid D G annular p} := by
  have htotal := definable_forall_iff_exists _ _ hD hG
  have hfun := definable_fiberwise_functional _ hG
  let T := SumVariables (SumVariables W RV[m]) RV[1]
  let ρ : ∀ s, RV[1] s → T s
    | .vf => PEmpty.elim
    | .rv => Sum.inr
  have hval := (isRVSet_apertureValueValid (S := S) annular (0 : Fin 1)).pullback_relabel ρ
  have hall := definable_forall_assignments (definable_forall_assignments (hG.compl.union hval))
  convert htotal.inter (hfun.inter hall) using 1
  ext p
  simp only [RelativeApertureValid, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, imp_iff_not_or]
  rfl

/-- The graph of an actual aperture over a generated base has a valid relative presentation. -/
theorem relativeAperture_of_actual {S : SortedSubstructure M₀}
    {W : TCsort → Type} {k : ℕ} (p : SortedAssignment Z W)
    (U : MuRVObject M₀ ((M₀).termGenerated (namedTuple S p)) k) (t : Aperture U)
    {D : Set (SortedAssignment Z (SumVariables W RV[U.arity]))}
    (hD : ∀ u, appendAssignments p u ∈ D ↔ u .rv ∈ U.carrier)
    (annular : Bool) (hval : ∀ x, ApertureValueValid O annular (t.point x)) :
    ∃ G : Set (SortedAssignment Z (SumVariables (SumVariables W RV[U.arity]) RV[1])),
      SortedDefinableOver M₀ S.carrier G ∧ RelativeApertureValid D G annular p ∧
      ∀ u w, appendAssignments (appendAssignments p u) w ∈ G ↔
        ∃ x : U.carrier, x.val = u .rv ∧ t.point x = w .rv 0 := by
  let A (u : SortedAssignment Z RV[U.arity]) (w : SortedAssignment Z RV[1]) :=
    ∃ x : U.carrier, x.val = u .rv ∧ t.point x = w .rv 0
  let ρ : ∀ s, RVVariables (Fin U.arity ⊕ Fin 1) s → SumVariables RV[U.arity] RV[1] s
    | .vf => PEmpty.elim
    | .rv => id
  have hA : DefinableRelation M₀ ((M₀).termGenerated (namedTuple S p)).carrier A := by
    unfold DefinableRelation
    convert t.graph.pullback_relabel ρ using 1
    ext w
    change (∃ x : U.carrier, x.val = w .rv ∘ Sum.inl ∧ t.point x = w .rv (.inr 0)) ↔
      ∃ x : U.carrier, x.val = w .rv ∘ Sum.inl ∧ (fun _ : Fin 1 => t.point x) = w .rv ∘ Sum.inr
    exact exists_congr fun x => and_congr_right fun _ =>
      ⟨fun h => funext fun i => h.trans (congrArg (w .rv ∘ Sum.inr) (Fin.fin_one_eq_zero i)).symm,
        fun h => congrFun h 0⟩
  obtain ⟨G, hG, hm⟩ := definable_relation_fiber_as_scheme p A hA
  refine ⟨G, hG, ⟨?_, ?_, ?_⟩, hm⟩
  · intro u
    constructor
    · intro hu
      let x : U.carrier := ⟨u .rv, (hD u).mp hu⟩
      exact ⟨rvTupleAssignment (fun _ : Fin 1 => t.point x), (hm _ _).mpr ⟨x, rfl, rfl⟩⟩
    · rintro ⟨w, hw⟩
      obtain ⟨x, e, -⟩ := (hm _ _).mp hw
      exact (hD u).mpr (e ▸ x.property)
  · intro u v w hv hw
    obtain ⟨x, hx, hxv⟩ := (hm _ _).mp hv
    obtain ⟨y, hy, hyw⟩ := (hm _ _).mp hw
    have e : x = y := Subtype.ext (hx.trans hy.symm)
    have eq : v .rv 0 = w .rv 0 := hxv.symm.trans (e.symm ▸ hyw)
    funext s i
    cases s with
    | vf => exact i.elim
    | rv => simpa only [Fin.fin_one_eq_zero i] using eq
  · intro u w hw
    obtain ⟨x, -, e⟩ := (hm _ _).mp hw
    exact e ▸ hval x

/-- A first-order bound on the fibers of the deleted label graph gives finite deletion
for the realized source. -/
theorem finiteDelete_of_relativeLabelBound {S : SortedSubstructure M₀}
    {W : TCsort → Type} {k : ℕ} (p : SortedAssignment Z W)
    (U : MuRVObject M₀ ((M₀).termGenerated (namedTuple S p)) (k + 1)) (j : Fin (k + 1))
    {D : Set (SortedAssignment Z (SumVariables W RV[U.arity]))}
    {G : Set (SortedAssignment Z (SumVariables (SumVariables W RV[U.arity]) RV[k + 1]))}
    (hG : ∀ a b, appendAssignments (appendAssignments p a) b ∈ G ↔
      RVObject.LabelRelation U.toRVObject a b)
    {b : ℕ} (h : RelativeRVWitness D (relativeDeleteLabelGraph j G) (0 : RV0 O) b p) :
    FiniteDelete U j := by
  intro y
  let f (x : U.carrier) := rvTupleAssignment x.val
  have hinj : Function.Injective f := fun _ _ e => Subtype.ext (congrFun e .rv)
  have hfinite := h.finite_fiber (rvTupleAssignment y)
  apply ((hfinite.preimage hinj.injOn).image U.label).subset
  rintro v ⟨⟨x, rfl⟩, hx⟩
  refine ⟨x, ?_, rfl⟩
  change appendAssignments (appendAssignments p (f x)) (rvTupleAssignment y) ∈ relativeDeleteLabelGraph j G
  rw [relativeDeleteLabelGraph_iff]
  refine ⟨rvTupleAssignment (U.label x), (hG _ _).2 ⟨x.property, rfl⟩, ?_⟩
  funext s i
  cases s with
  | vf => exact i.elim
  | rv => exact congrFun hx i


/-- The labels in a fiber of a named graph lie between a nonzero unsigned value and its inverse. -/
@[expose] def RelativeLabelDoublyBounded {W : TCsort → Type} {m k : ℕ}
    (G : Set (SortedAssignment Z (SumVariables (SumVariables W RV[m]) RV[k])))
    (p : SortedAssignment Z W) : Prop :=
  ∃ b : RV0 O, b ≠ 0 ∧ ∀ u v, appendAssignments (appendAssignments p u) v ∈ G →
    ∀ j, unsignedValue O b ≤ unsignedValue O (v .rv j) ∧
      unsignedValue O (v .rv j) ≤ (unsignedValue O b)⁻¹

/-- Double boundedness of the label fiber is first order in the parameters of the graph. -/
theorem relativeLabelDoublyBounded_definable {S : SortedSubstructure M₀}
    {W : TCsort → Type} {m k : ℕ}
    {G : Set (SortedAssignment Z (SumVariables (SumVariables W RV[m]) RV[k]))}
    (hG : SortedDefinableOver M₀ S.carrier G) :
    SortedDefinableOver M₀ S.carrier {p | RelativeLabelDoublyBounded G p} := by
  let Q := SumVariables W RV[3]
  let T := SumVariables (SumVariables Q RV[m]) RV[k]
  let ρ : ∀ s, SumVariables (SumVariables W RV[m]) RV[k] s → T s :=
    fun _ => Sum.map (Sum.map Sum.inl id) id
  let rvOnly (U : TCsort → Type) : ∀ s, RVVariables (U .rv) s → U s
    | .vf => PEmpty.elim
    | .rv => id
  let b (i : Fin 3) : T .rv := .inl (.inl (.inr i))
  let v (j : Fin k) : T .rv := .inr j
  have hbounds := SortedDefinableOver.iInter fun j : Fin k =>
    (((isRVSet_unsignedValue_lt (S := S) (v j) (b 0)).compl.pullback_relabel (rvOnly T)).inter
      ((isRVSet_unsignedValue_lt (S := S) (b 1) (v j)).compl.pullback_relabel (rvOnly T)))
  have hall := definable_forall_assignments (definable_forall_assignments
    ((hG.pullback_relabel ρ).compl.union hbounds))
  have hnonzero := (isRVSet_eq_param (S := S) (.inr 0 : Q .rv) (0 : RV0 O)
    zero_mem_base).compl.pullback_relabel (rvOnly Q)
  have hone := (isRVSet_eq_param (S := S) (.inr 2 : Q .rv) (1 : RV0 O)
    one_mem_base).pullback_relabel (rvOnly Q)
  have hmul := (isRVSet_mul (S := S) (.inr 0 : Q .rv) (.inr 1) (.inr 2)).pullback_relabel (rvOnly Q)
  convert definable_project_mixed (hnonzero.inter (hone.inter (hmul.inter hall))) using 1
  ext p
  have hpack (t : SortedAssignment Z RV[3]) (u : SortedAssignment Z RV[m])
      (w : SortedAssignment Z RV[k]) :
      (fun s => appendAssignments (appendAssignments (appendAssignments p t) u) w s ∘ ρ s) =
        appendAssignments (appendAssignments p u) w := by
    funext s j
    rcases j with (j | j) | j <;> rfl
  simp only [RelativeLabelDoublyBounded, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff,
    mem_iInter]
  change _ ↔ ∃ t : SortedAssignment Z RV[3], t .rv 0 ≠ 0 ∧ t .rv 2 = 1 ∧
    t .rv 2 = t .rv 0 * t .rv 1 ∧ ∀ u w,
      (fun s => appendAssignments (appendAssignments (appendAssignments p t) u) w s ∘ ρ s) ∉ G ∨
        ∀ j, (¬ unsignedValue O (w .rv j) < unsignedValue O (t .rv 0)) ∧
          ¬ unsignedValue O (t .rv 1) < unsignedValue O (w .rv j)
  simp only [hpack, not_lt, ← imp_iff_not_or]
  constructor
  · rintro ⟨d, hd, h⟩
    refine ⟨rvTupleAssignment ![d, d⁻¹, 1], hd, rfl, ?_, ?_⟩
    · change (1 : RV0 O) = d * d⁻¹
      exact (mul_inv_cancel₀ (G₀ := RV0 O) hd).symm
    · intro u w hw j
      refine ⟨(h u w hw j).1, ?_⟩
      change unsignedValue O (w .rv j) ≤ unsignedValue O d⁻¹
      simpa only [unsignedValue_inv] using (h u w hw j).2
  · rintro ⟨t, ht, hone, hmul, h⟩
    have hinv : t .rv 1 = (t .rv 0)⁻¹ := calc
      _ = (t .rv 0)⁻¹ * (t .rv 0 * t .rv 1) := by
        rw [← mul_assoc (G := RV0 O), inv_mul_cancel₀ (G₀ := RV0 O) ht, one_mul (M := RV0 O)]
      _ = _ := by rw [← hmul, hone, mul_one (M := RV0 O)]
    refine ⟨t .rv 0, ht, fun u w hw j => ?_⟩
    simpa only [hinv, unsignedValue_inv] using h u w hw j

/-- The graph test agrees with double boundedness of a realized weighted object. -/
theorem relativeLabelDoublyBounded_iff {S : SortedSubstructure M₀}
    {W : TCsort → Type} {k : ℕ} (p : SortedAssignment Z W)
    (U : MuRVObject M₀ ((M₀).termGenerated (namedTuple S p)) k)
    {G : Set (SortedAssignment Z (SumVariables (SumVariables W RV[U.arity]) RV[k]))}
    (hG : ∀ a b, appendAssignments (appendAssignments p a) b ∈ G ↔
      RVObject.LabelRelation U.toRVObject a b) :
    RelativeLabelDoublyBounded G p ↔ U.IsDoublyBounded := by
  have hBounds (δ : O.ValueGroup) :
      (∀ u w, appendAssignments (appendAssignments p u) w ∈ G →
        ∀ j, δ ≤ unsignedValue O (w .rv j) ∧ unsignedValue O (w .rv j) ≤ δ⁻¹) ↔
      ∀ (x : U.carrier) (j : Fin k),
        δ ≤ unsignedValue O (U.label x j) ∧ unsignedValue O (U.label x j) ≤ δ⁻¹ := by
    constructor
    · intro h x j
      exact h (rvTupleAssignment x.val) (rvTupleAssignment (U.label x)) ((hG _ _).2 ⟨x.property, rfl⟩) j
    · intro h u w hw j
      obtain ⟨hu, he⟩ := (hG _ _).1 hw
      exact (congrFun he j) ▸ h ⟨u .rv, hu⟩ j
  constructor
  · rintro ⟨b, hb, h⟩
    have hd : unsignedValue O b ≠ 0 := unsignedValue_ne_zero O hb
    let d : O.ValueGroupˣ := Units.mk0 (unsignedValue O b) hd
    refine ⟨Additive.ofMul d⁻¹, fun x j => abs_le.mpr ?_⟩
    have hi := (hBounds _).1 h x j
    constructor
    · rw [← ofMul_inv, inv_inv, Additive.ofMul_le]
      exact Units.val_le_val.mp (by simpa only [d, signedLabel_snd (U.nonzero x j), Units.val_mk0] using hi.1)
    · rw [Additive.ofMul_le]
      exact Units.val_le_val.mp (by
        simpa only [d, signedLabel_snd (U.nonzero x j), Units.val_inv_eq_inv_val, Units.val_mk0] using hi.2)
  · rintro ⟨γ, h⟩
    obtain ⟨b, hb⟩ := unsignedValue_surjective O ((Additive.toMul γ)⁻¹ : O.ValueGroupˣ)
    have hn : b ≠ 0 := by
      rintro rfl
      exact Units.ne_zero _ (hb.symm.trans (unsignedValue O).map_zero)
    refine ⟨b, hn, (hBounds _).2 fun x j => ?_⟩
    obtain ⟨hl, hu⟩ := abs_le.mp (h x j)
    change Additive.ofMul (Additive.toMul γ)⁻¹ ≤ _ at hl
    change _ ≤ Additive.ofMul (Additive.toMul γ) at hu
    rw [Additive.ofMul_le] at hl hu
    have hl' := Units.val_le_val.mpr hl
    have hu' := Units.val_le_val.mpr hu
    rw [signedLabel_snd (U.nonzero x j)] at hl' hu'
    exact ⟨hb.symm ▸ hl', by simpa only [hb, Units.val_inv_eq_inv_val, inv_inv] using hu'⟩

end

/-! ### Elementary blowups over retained RV labels -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 IntegrationTCVF.Section3 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "RV" => RV0 O

/-- A coordinate has finite deletion in the glued object if it has finite deletion in each fiber
and the retained part of the label has finite fibers on the indices. -/
theorem finiteDelete_of_retained_labels {h d : ℕ} {U : MuRVObject M₀ S (h + (d + 1))}
    {j : Fin (d + 1)} {ι : Type*} (index : U.carrier → ι) (p : ι → Fin h → RV)
    (hp : ∀ a, (p ⁻¹' {a}).Finite)
    (l : U.carrier → Fin (d + 1) → RV)
    (hl : ∀ x, U.label x = combine (p (index x)) (l x))
    (hd : ∀ (i : ι) (b : Fin d → RV),
      {v | ∃ x : U.carrier, index x = i ∧ l x = v ∧ v ∘ j.succAbove = b}.Finite) :
    FiniteDelete (d := h + d) U (Fin.natAdd h j) := by
  intro y
  let a := y ∘ Fin.castAdd d
  let b := y ∘ Fin.natAdd h
  apply ((hp a).biUnion fun i _ => ((hd i b).image (combine a))).subset
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  change U.label x ∘ (Fin.natAdd h j).succAbove = y at hx
  rw [hl x, delete_prod_coord] at hx
  have ha : p (index x) = a := funext fun i =>
    (combine_castAdd (p (index x)) (l x ∘ j.succAbove) i).symm.trans (congrFun hx (Fin.castAdd d i))
  have hb : l x ∘ j.succAbove = b := funext fun i =>
    (combine_natAdd (p (index x)) (l x ∘ j.succAbove) i).symm.trans (congrFun hx (Fin.natAdd h i))
  refine mem_iUnion₂.mpr ⟨index x, ha, l x, ⟨x, rfl, rfl, hb⟩, ?_⟩
  rw [hl x, ha]

/-- A point of a blowup consists of its point in the original carrier and a permitted tagged
multiplier. -/
@[expose] def blowupCoordinatesEquiv {d : ℕ} (U : MuRVObject M₀ S d) (t : Aperture U) :
    blowupCarrier U t ≃ Σ x : U.carrier, multiplierSet O (t.point x) := by
  let f (w : blowupCarrier U t) : Σ x : U.carrier, multiplierSet O (t.point x) :=
    ⟨blowupBase U t w, ⟨(w.val (Fin.natAdd U.arity 0), w.val (Fin.natAdd U.arity 1)),
      w.property.choose_spec.2⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro w w' e
    have hb : blowupBase U t w = blowupBase U t w' := congrArg Sigma.fst e
    have hs : (f w).2.val = (f w').2.val := congrArg (fun q => q.2.val) e
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun r => ?_) (fun r => ?_) i
    · exact ((congrFun (blowupBase_val U t w) r).symm.trans (congrArg (fun x => x.val r) hb)).trans
        (congrFun (blowupBase_val U t w') r)
    · refine Fin.cases (congrArg Prod.fst hs) (fun r => ?_) r
      rw [Fin.fin_one_eq_zero r]
      exact congrArg Prod.snd hs
  · rintro ⟨x, s⟩
    let w := combine x.val (![s.val.1, s.val.2] : Fin 2 → RV)
    have hb : w ∘ Fin.castAdd 2 = x.val := funext fun i => combine_castAdd _ _ i
    have hs₀ : w (Fin.natAdd U.arity 0) = s.val.1 := combine_natAdd _ _ 0
    have hs₁ : w (Fin.natAdd U.arity 1) = s.val.2 := combine_natAdd _ _ 1
    have hw : w ∈ blowupCarrier U t := by
      refine ⟨x, hb.symm, ?_⟩
      rw [hs₀, hs₁]
      exact s.property
    refine ⟨⟨w, hw⟩, ?_⟩
    have hx : (f ⟨w, hw⟩).1 = x := Subtype.ext ((blowupBase_val U t ⟨w, hw⟩).trans hb)
    apply Sigma.ext hx
    exact (Subtype.heq_iff_coe_eq (fun z => by rw [hx])).mpr (Prod.ext hs₀ hs₁)

/-- An elementary blowup in a fiber coordinate retains the other label block and the form. -/
theorem elementaryBlowup_retains_labels {h d : ℕ} {U : MuRVObject M₀ S (h + (d + 1))}
    {j : Fin (d + 1)} (hj : FiniteDelete (d := h + d) U (Fin.natAdd h j))
    (t : Aperture U) (w : blowupCarrier U t) {a : Fin h → RV} {b : Fin (d + 1) → RV}
    (hab : U.label (blowupBase U t w) = combine a b) :
    (elementaryBlowup U (Fin.natAdd h j) hj t).label w =
      combine a (Function.update b j (w.val (Fin.natAdd U.arity 0) * b j)) ∧
    (elementaryBlowup U (Fin.natAdd h j) hj t).form w = U.form (blowupBase U t w) := by
  refine ⟨?_, rfl⟩
  change Function.update (U.label (blowupBase U t w)) (Fin.natAdd h j)
    (w.val (Fin.natAdd U.arity 0) * U.label (blowupBase U t w) (Fin.natAdd h j)) = _
  rw [hab, combine_natAdd, update_prod_coord]

end

end IntegrationTCVF.Section5

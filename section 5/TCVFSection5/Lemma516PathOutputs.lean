module

public import TCVFSection5.Lemma516PathSchemes
public import TCVFSection5.Lemma516PathGluing
import all TCVFSection5.Blowups
import all TCVFSection5.Lemma516PathSchemes

/-!
# Output schemes of measured blowup paths

Names the rows at the output of elementary blowups and iterates the construction
to represent finite ordinary and annular paths and their terminal isomorphisms.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

/-! ### Named output rows for elementary measured blowups -/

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

namespace RelativeMuRVCenterScheme

variable {A : RelativeMuRVObjectScheme S W} {k : ℕ} (C : RelativeMuRVCenterScheme A k)

local notation "m" => C.center.labels.data.arity
local notation "l" => C.center.labels.data.degree
local notation "V" => SumVariables W (R (m + 2))

@[expose] def oldTagCoord : ∀ s, (R m) s → (R (m + 2)) s
  | .vf => id
  | .rv => Fin.castAdd 2

@[expose] def oldTag (x : SortedAssignment Z V) : SortedAssignment Z (SumVariables W (R m)) :=
  fun s => x s ∘ Sum.map id (C.oldTagCoord s)

abbrev multCoord : V .rv := .inr (Fin.natAdd m 0)

abbrev tagCoord : V .rv := .inr (Fin.natAdd m 1)

/-- A tag row is a center tag together with an allowed tagged multiplier. -/
@[expose] def outputTags : Set (SortedAssignment Z V) :=
  {x | ∃ t : SortedAssignment Z (R 1),
    appendAssignments (C.oldTag x) t ∈ C.aperture ∧
      (x .rv C.multCoord, x .rv C.tagCoord) ∈ multiplierSet O (t .rv 0)}

theorem outputTags_definable : SortedDefinableOver M₀ S.carrier C.outputTags := by
  let T := SumVariables V (R 1)
  let ρ : ∀ s, SumVariables (SumVariables W (R m)) (R 1) s → T s :=
    fun s => Sum.map (Sum.map id (C.oldTagCoord s)) id
  let rvOnly : ∀ s, RVVariables (T .rv) s → T s
    | .vf => PEmpty.elim
    | .rv => id
  have hm := (isRVSet_multiplierSet (S := S) (.inr 0 : T .rv)
    (.inl C.multCoord) (.inl C.tagCoord)).pullback_relabel rvOnly
  convert definable_project_mixed ((C.aperture_definable.pullback_relabel ρ).inter hm) using 1
  ext x
  refine exists_congr fun t => and_congr_left fun _ => ?_
  have eq : (fun s => appendAssignments x t s ∘ ρ s) = appendAssignments (C.oldTag x) t := by
    funext s i
    rcases i with (i | i) | i <;> rfl
  change _ ↔ (fun s => appendAssignments x t s ∘ ρ s) ∈ C.aperture
  rw [eq]

/-- The output label keeps the unchanged coordinates and multiplies the chosen coordinate. -/
@[expose] def outputLabels : Set (SortedAssignment Z (SumVariables V (R l))) :=
  {q | let x : SortedAssignment Z V := fun s => q s ∘ Sum.inl
       let y : Fin l → RV0 O := q .rv ∘ Sum.inr
       let j : Fin l := Fin.cast C.hom.left_degree.symm C.slot
       x ∈ C.outputTags ∧ ∃ u : SortedAssignment Z (R l),
         appendAssignments (C.oldTag x) u ∈ C.center.labels.graph ∧
           y = Function.update (u .rv) j (x .rv C.multCoord * u .rv j)}

theorem outputLabels_definable : SortedDefinableOver M₀ S.carrier C.outputLabels := by
  let Q := SumVariables V (R l)
  let T := SumVariables Q (R l)
  let ρ : ∀ s, SumVariables (SumVariables W (R m)) (R l) s → T s :=
    fun s => Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.map id (C.oldTagCoord s)) Sum.inr
  let rvOnly : ∀ s, RVVariables (T .rv) s → T s
    | .vf => PEmpty.elim
    | .rv => id
  let j : Fin l := Fin.cast C.hom.left_degree.symm C.slot
  let y (i : Fin l) : T .rv := .inl (.inr i)
  let u (i : Fin l) : T .rv := .inr i
  let s : T .rv := .inl (.inl C.multCoord)
  have hu (i : Fin l) : SortedDefinableOver M₀ S.carrier
      {q : SortedAssignment Z T | q .rv (y i) = (Function.update (q .rv ∘ u) j
        (q .rv s * q .rv (u j))) i} := by
    by_cases hi : i = j
    · subst i
      convert (isRVSet_mul (S := S) s (u j) (y j)).pullback_relabel rvOnly using 1
      ext q
      change q .rv (y j) = Function.update (q .rv ∘ u) j (q .rv s * q .rv (u j)) j ↔
        q .rv (y j) = q .rv s * q .rv (u j)
      rw [Function.update_self]
    · convert (isRVSet_eq (S := S) (y i) (u i)).pullback_relabel rvOnly using 1
      ext q
      change q .rv (y i) = Function.update (q .rv ∘ u) j (q .rv s * q .rv (u j)) i ↔
        q .rv (y i) = q .rv (u i)
      rw [Function.update_of_ne hi]
      rfl
  have hg := C.center.labels.definable.pullback_relabel ρ
  have ht := C.outputTags_definable.pullback_relabel (fun _ => Sum.inl : ∀ s, V s → Q s)
  convert ht.inter (definable_project_mixed (hg.inter (SortedDefinableOver.iInter hu))) using 1
  ext q
  let x : SortedAssignment Z V := fun s => q s ∘ Sum.inl
  simp only [outputLabels, mem_ofPred_eq, mem_iInter, mem_inter_iff]
  refine and_congr_right fun _ => exists_congr fun v => ?_
  have eq : (fun s => appendAssignments q v s ∘ ρ s) = appendAssignments (C.oldTag x) v := by
    funext s i
    rcases i with (i | i) | i <;> rfl
  change _ ↔ (fun s => appendAssignments q v s ∘ ρ s) ∈ C.center.labels.graph ∧
    ∀ i, (q .rv ∘ Sum.inr) i = Function.update (v .rv) j (x .rv C.multCoord * v .rv j) i
  rw [eq]
  exact and_congr_right fun _ => funext_iff

/-- The form on the output is the pullback of the center form. -/
@[expose] def outputWeights : Set (SortedAssignment Z (SumVariables V (R 1))) :=
  {q | let x : SortedAssignment Z V := fun s => q s ∘ Sum.inl
       x ∈ C.outputTags ∧ appendAssignments (C.oldTag x) (fun s => q s ∘ Sum.inr) ∈ C.center.weights}

theorem outputWeights_definable : SortedDefinableOver M₀ S.carrier C.outputWeights := by
  let ρ : ∀ s, SumVariables (SumVariables W (R m)) (R 1) s → SumVariables V (R 1) s :=
    fun s => Sum.map (Sum.map id (C.oldTagCoord s)) id
  convert (C.outputTags_definable.pullback_relabel (fun _ => Sum.inl)).inter
    (C.center.weights_definable.pullback_relabel ρ) using 1
  ext q
  refine and_congr_right fun _ => ?_
  have eq : (fun s => q s ∘ ρ s) =
      appendAssignments (C.oldTag (fun s => q s ∘ Sum.inl)) (fun s => q s ∘ Sum.inr) := by
    funext s i
    rcases i with (i | i) | i <;> rfl
  change _ ↔ (fun s => q s ∘ ρ s) ∈ C.center.weights
  rw [eq]

/-- The carrier, label graph and form graph of the changed row are definable in the same parameters
as the center. -/
@[expose] def output (bound : ℕ) : RelativeMuRVObjectScheme S W :=
  ⟨⟨⟨l, m + 2, C.outputTags, C.outputTags_definable⟩, C.outputLabels,
    C.outputLabels_definable, bound⟩, C.outputWeights, C.outputWeights_definable⟩

private theorem oldTag_append (p : SortedAssignment Z W) (w : SortedAssignment Z (R (m + 2))) :
    C.oldTag (appendAssignments p w) = appendAssignments p (rvTupleAssignment (w .rv ∘ Fin.castAdd 2)) := by
  funext s i
  rcases i with i | i
  · rfl
  · cases s
    · exact i.elim
    · rfl

/-- The output carrier test agrees with the local elementary blowup carrier. -/
theorem outputTags_at (annular : Bool) (p : SortedAssignment Z W) (v : C.valid annular p)
    (t : Aperture (C.center.realize p v.2.1))
    (ht : ∀ x : (C.center.realize p v.2.1).carrier,
      appendAssignments (appendAssignments p (rvTupleAssignment x.val))
        (rvTupleAssignment (fun _ : Fin 1 => t.point x)) ∈ C.aperture)
    (w : SortedAssignment Z (R (m + 2))) :
    appendAssignments p w ∈ C.outputTags ↔ w .rv ∈ blowupCarrier (C.center.realize p v.2.1) t := by
  let u := rvTupleAssignment (X := Z) (w .rv ∘ Fin.castAdd 2)
  let U := C.center.realize p v.2.1
  have a : RelativeApertureValid C.center.labels.data.tags C.aperture annular p := v.2.2.2.2.1
  change (∃ τ : SortedAssignment Z (R 1), appendAssignments (C.oldTag (appendAssignments p w)) τ ∈
      C.aperture ∧ (w .rv (Fin.natAdd m 0), w .rv (Fin.natAdd m 1)) ∈ multiplierSet O (τ .rv 0)) ↔ _
  rw [C.oldTag_append]
  constructor
  · rintro ⟨τ, hτ, hmul⟩
    let x : U.carrier := ⟨u .rv, (a.1 u).2 ⟨τ, hτ⟩⟩
    have eq := a.2.1 u _ _ hτ (ht x)
    have he : τ .rv 0 = t.point x := congrFun (congrFun eq .rv) 0
    refine ⟨x, rfl, ?_⟩
    change (w .rv (Fin.natAdd m 0), w .rv (Fin.natAdd m 1)) ∈ multiplierSet O (t.point x)
    exact (congrArg (fun z => (w .rv (Fin.natAdd m 0), w .rv (Fin.natAdd m 1)) ∈
      multiplierSet O z) he).mp hmul
  · rintro ⟨x, hx, hmul⟩
    refine ⟨rvTupleAssignment (fun _ : Fin 1 => t.point x), ?_, hmul⟩
    exact (congrArg (fun a : Fin m → RV0 O =>
      appendAssignments (appendAssignments p (rvTupleAssignment a))
        (rvTupleAssignment (fun _ : Fin 1 => t.point x)) ∈ C.aperture) hx).mp (ht x)

/-- On a blowup point the output label formula evaluates to the updated label. -/
theorem outputLabels_at (annular : Bool) (p : SortedAssignment Z W) (v : C.valid annular p)
    (t : Aperture (C.center.realize p v.2.1))
    (ht : ∀ x : (C.center.realize p v.2.1).carrier,
      appendAssignments (appendAssignments p (rvTupleAssignment x.val))
        (rvTupleAssignment (fun _ : Fin 1 => t.point x)) ∈ C.aperture)
    (w : blowupCarrier (C.center.realize p v.2.1) t) (u : SortedAssignment Z (R l)) :
    appendAssignments (appendAssignments p (rvTupleAssignment w.val)) u ∈ C.outputLabels ↔
      let U := C.center.realize p v.2.1
      let x := blowupBase U t w
      let j := Fin.cast C.hom.left_degree.symm C.slot
      u .rv = Function.update (U.label x) j (w.val (Fin.natAdd m 0) * U.label x j) := by
  let U := C.center.realize p v.2.1
  let x := blowupBase U t w
  let j := Fin.cast C.hom.left_degree.symm C.slot
  have hb : appendAssignments p (rvTupleAssignment w.val) ∈ C.outputTags :=
    (C.outputTags_at annular p v t ht _).mpr w.property
  change (appendAssignments p (rvTupleAssignment w.val) ∈ C.outputTags ∧
    ∃ q : SortedAssignment Z (R l), appendAssignments (C.oldTag (appendAssignments p (rvTupleAssignment w.val))) q ∈
      C.center.labels.graph ∧ u .rv = Function.update (q .rv) j
        (w.val (Fin.natAdd m 0) * q .rv j)) ↔ _
  have hx : C.oldTag (appendAssignments p (rvTupleAssignment w.val)) =
      appendAssignments p (rvTupleAssignment x.val) :=
    (C.oldTag_append p (rvTupleAssignment w.val)).trans
      (congrArg (fun a : Fin m → RV0 O => appendAssignments p (rvTupleAssignment a))
        (blowupBase_val U t w).symm)
  rw [hx]
  constructor
  · rintro ⟨_, q, hq, he⟩
    obtain ⟨_, hl⟩ := (C.center.realize_labelRelation p v.2.1 _ _).mp hq
    exact he.trans (congrArg (fun a => Function.update a j (w.val (Fin.natAdd m 0) * a j)) hl).symm
  · intro he
    refine ⟨hb, rvTupleAssignment (U.label x), ?_, he⟩
    exact (C.center.realize_labelRelation p v.2.1 _ _).mpr ⟨x.property, rfl⟩

/-- On a blowup point the output form formula reads the original form. -/
theorem outputWeights_at (annular : Bool) (p : SortedAssignment Z W) (v : C.valid annular p)
    (t : Aperture (C.center.realize p v.2.1))
    (ht : ∀ x : (C.center.realize p v.2.1).carrier,
      appendAssignments (appendAssignments p (rvTupleAssignment x.val))
        (rvTupleAssignment (fun _ : Fin 1 => t.point x)) ∈ C.aperture)
    (w : blowupCarrier (C.center.realize p v.2.1) t) (u : SortedAssignment Z (R 1)) :
    appendAssignments (appendAssignments p (rvTupleAssignment w.val)) u ∈ C.outputWeights ↔
      u .rv 0 = (C.center.realize p v.2.1).form (blowupBase (C.center.realize p v.2.1) t w) := by
  let U := C.center.realize p v.2.1
  let x := blowupBase U t w
  have hb : appendAssignments p (rvTupleAssignment w.val) ∈ C.outputTags :=
    (C.outputTags_at annular p v t ht _).mpr w.property
  change (appendAssignments p (rvTupleAssignment w.val) ∈ C.outputTags ∧
    appendAssignments (C.oldTag (appendAssignments p (rvTupleAssignment w.val))) u ∈ C.center.weights) ↔
      u .rv 0 = U.form x
  have hx : C.oldTag (appendAssignments p (rvTupleAssignment w.val)) =
      appendAssignments p (rvTupleAssignment x.val) :=
    (C.oldTag_append p (rvTupleAssignment w.val)).trans
      (congrArg (fun a : Fin m → RV0 O => appendAssignments p (rvTupleAssignment a))
        (blowupBase_val U t w).symm)
  rw [hx]
  have hw := C.center.realize_form_graph p v.2.1 x
  constructor
  · rintro ⟨_, hu⟩
    exact congrFun (congrFun (v.2.1.2.2.1 _ _ _ hu hw) .rv) 0
  · intro he
    have eq : u = rvTupleAssignment (fun _ : Fin 1 => U.form x) := by
      funext s i
      cases s
      · exact i.elim
      · exact (congrArg (u .rv) (Fin.fin_one_eq_zero i)).trans he
    exact ⟨hb, eq.symm ▸ hw⟩

/-- At each valid center, saturation bounds the fibers of the changed row. -/
theorem exists_output_valid (annular : Bool) (p : SortedAssignment Z W) (v : C.valid annular p)
    (sat : let S' := (M₀).termGenerated (namedTuple S p)
      RealizesFinitelySatisfiableTypes M₀ (WithBase S'.carrier (R (k + 1)))
        (BaseAssignments S'.carrier (R (k + 1)))) :
    ∃ b, (C.output b).valid p := by
  obtain ⟨center, hom, slot, bound, ap, hap⟩ := C
  have hd := hom.left_degree
  obtain ⟨⟨⟨degree, arity, tags, htags⟩, graph, hgraph, b⟩, weights, hweights⟩ := center
  change degree = k + 1 at hd
  subst degree
  let A' : RelativeMuRVObjectScheme S W :=
    ⟨⟨⟨k + 1, arity, tags, htags⟩, graph, hgraph, b⟩, weights, hweights⟩
  let C' : RelativeMuRVCenterScheme A k := ⟨A', hom, slot, bound, ap, hap⟩
  change C'.valid annular p at v
  let U := A'.realize p v.2.1
  have hj : FiniteDelete U slot :=
    finiteDelete_of_relativeLabelBound p U slot (A'.realize_labelRelation p v.2.1) v.2.2.2.1
  obtain ⟨t, ht, _⟩ := A'.exists_aperture p v.2.1 annular hap v.2.2.2.2.1
  let B := elementaryBlowup U slot hj t
  obtain ⟨c, hc⟩ := rvObject_uniform_label_bound B.toRVObject sat
  have hD (w : SortedAssignment Z (R (arity + 2))) :
      appendAssignments p w ∈ C'.outputTags ↔ w .rv ∈ B.carrier := C'.outputTags_at annular p v t ht w
  have eta {n : ℕ} (w : SortedAssignment Z (R n)) : rvTupleAssignment (w .rv) = w := by
    funext s i
    cases s
    · exact i.elim
    · rfl
  have hG (w : SortedAssignment Z (R (arity + 2))) (u : SortedAssignment Z (R (k + 1))) :
      appendAssignments (appendAssignments p w) u ∈ C'.outputLabels ↔
        RVObject.LabelRelation B.toRVObject w u := by
    constructor
    · intro hu
      have hw : w .rv ∈ B.carrier := (hD w).1 hu.1
      let x : B.carrier := ⟨w .rv, hw⟩
      have h := C'.outputLabels_at annular p v t ht x u
      have e := congrArg (fun a => appendAssignments (appendAssignments p a) u ∈ C'.outputLabels) (eta w)
      exact ⟨hw, (h.mp (e.mpr hu)).symm⟩
    · rintro ⟨hw, hu⟩
      let x : B.carrier := ⟨w .rv, hw⟩
      have h := C'.outputLabels_at annular p v t ht x u
      have e := congrArg (fun a => appendAssignments (appendAssignments p a) u ∈ C'.outputLabels) (eta w)
      exact e.mp (h.mpr hu.symm)
  have hF (w : SortedAssignment Z (R (arity + 2))) (u : SortedAssignment Z (R 1)) :
      appendAssignments (appendAssignments p w) u ∈ C'.outputWeights ↔
        ∃ x : B.carrier, x.val = w .rv ∧ u .rv 0 = B.form x := by
    constructor
    · intro hu
      let x : B.carrier := ⟨w .rv, (hD w).1 hu.1⟩
      have h := C'.outputWeights_at annular p v t ht x u
      have e := congrArg (fun a => appendAssignments (appendAssignments p a) u ∈ C'.outputWeights) (eta w)
      exact ⟨x, rfl, h.mp (e.mpr hu)⟩
    · rintro ⟨x, hx, hu⟩
      have h := C'.outputWeights_at annular p v t ht x u
      have e := congrArg (fun a => appendAssignments (appendAssignments p a) u ∈ C'.outputWeights)
        ((congrArg (rvTupleAssignment (X := Z)) hx).trans (eta w))
      exact e.mp (h.mpr hu)
  refine ⟨c, relativeRVWitness_of_labelRelation p B.toRVObject hD hG _ rfl c hc, ?_, ?_, ?_⟩
  · intro w
    constructor
    · intro hw
      let x : B.carrier := ⟨w .rv, (hD w).mp hw⟩
      exact ⟨rvTupleAssignment (fun _ : Fin 1 => B.form x), (hF _ _).mpr ⟨x, rfl, rfl⟩⟩
    · rintro ⟨u, hu⟩
      obtain ⟨x, e, -⟩ := (hF _ _).mp hu
      exact (hD w).mpr (e ▸ x.property)
  · intro w u u' hu hu'
    obtain ⟨x, hx, he⟩ := (hF _ _).mp hu
    obtain ⟨x', hx', he'⟩ := (hF _ _).mp hu'
    have equ : x = x' := Subtype.ext (hx.trans hx'.symm)
    subst x'
    funext s i
    cases s
    · exact i.elim
    · rw [Fin.fin_one_eq_zero i, he, he']
  · intro w u hu
    obtain ⟨x, _, h⟩ := (hF w u).mp hu
    exact h.symm ▸ B.form_ne_zero x

/-- The glued output row represents the actual elementary blowup of the glued center. -/
theorem glued_output {h d : ℕ} {I : MuRVIndex S h d}
    {B : RelativeMuRVObjectScheme S (R h)} (C' : RelativeMuRVCenterScheme B k) (bound : ℕ)
    (I₀ : RVAlgebraInputs S) (G : GluedMuRVObject I C'.center) (H : GluedMuRVObject I (C'.output bound))
    (annular : Bool) (v : ∀ p ∈ I.labels, C'.valid annular (rvTupleAssignment p))
    (vb : ∀ p ∈ I.labels, (C'.output bound).valid (rvTupleAssignment p)) :
    let U : MuRVObject M₀ S (d + (k + 1)) := (congrArg (d + ·) C'.hom.left_degree) ▸ G.obj
    let V' : MuRVObject M₀ S (d + (k + 1)) := (congrArg (d + ·) C'.hom.left_degree) ▸ H.obj
    ∃ t : Aperture U, (∀ x, ApertureValueValid O annular (t.point x)) ∧
      ∃ hj : FiniteDelete (d := d + k) U (Fin.natAdd d C'.slot),
        (elementaryBlowup U (Fin.natAdd d C'.slot) hj t).Isomorphic V' := by
  obtain ⟨center, hom, slot, del, ap, hap⟩ := C'
  have hd := hom.left_degree
  obtain ⟨⟨⟨degree, arity, tags, htags⟩, graph, hgraph, b⟩, weights, hweights⟩ := center
  change degree = k + 1 at hd
  subst degree
  let A' : RelativeMuRVObjectScheme S (R h) :=
    ⟨⟨⟨k + 1, arity, tags, htags⟩, graph, hgraph, b⟩, weights, hweights⟩
  let C' : RelativeMuRVCenterScheme B k := ⟨A', hom, slot, del, ap, hap⟩
  change (∀ p ∈ I.labels, C'.valid annular (rvTupleAssignment p)) at v
  let va (p : Fin h → RV0 O) (hp : p ∈ I.labels) := (v p hp).2.1
  obtain ⟨t, ht, hval⟩ := G.exists_aperture hap annular (fun p hp => (v p hp).2.2.2.2.1)
  have hj := G.finiteDelete rfl slot
    (fun p hp w => ((v p hp).2.2.2.1).finite_fiber w)
  choose s hs _ using fun p hp =>
    A'.exists_aperture (rvTupleAssignment p) (va p hp) annular hap (v p hp).2.2.2.2.1
  have hsame (p : Fin h → RV0 O) (hp : p ∈ I.labels)
      (x : (A'.realize (rvTupleAssignment p) (va p hp)).carrier) :
      t.point (G.point p x.val hp x.property) = (s p hp).point x := by
    let y := G.point p x.val hp x.property
    have hm := ht y
    rw [show G.index y = p from G.index_point .., show G.tail y = x.val from G.tail_point ..] at hm
    have e := (v p hp).2.2.2.2.1.2.1 _ _ _ hm (hs p hp x)
    exact congrFun (congrFun e .rv) 0
  refine ⟨t, hval, hj, G.elementary_isomorphic I₀ H va vb rfl rfl rfl slot hj t s hsame ?_ ?_⟩
  · intro p hp w
    exact C'.outputTags_at annular (rvTupleAssignment p) (v p hp) (s p hp) (hs p hp)
      (rvTupleAssignment w)
  · intro p hp w z hz
    let P' := rvTupleAssignment (X := Z) p
    let U' := A'.realize P' (va p hp)
    let V' := (C'.output bound).realize P' (vb p hp)
    let y := blowupBase U' (s p hp) w
    have hz' : z.val = w.val := hz
    change V'.label z = Function.update (U'.label y) slot
      (w.val (Fin.natAdd arity 0) * U'.label y slot) ∧ V'.form z = U'.form y
    have hl := ((C'.output bound).realize_labelRelation P' (vb p hp)
      (rvTupleAssignment z.val) (rvTupleAssignment (V'.label z))).mpr ⟨z.property, rfl⟩
    have hw := (C'.output bound).realize_form_graph P' (vb p hp) z
    refine ⟨(C'.outputLabels_at annular P' (v p hp) (s p hp) (hs p hp) w
      (rvTupleAssignment (V'.label z))).mp ?_,
      (C'.outputWeights_at annular P' (v p hp) (s p hp) (hs p hp) w
        (rvTupleAssignment (fun _ : Fin 1 => V'.form z))).mp ?_⟩
    · exact (congrArg (fun a : Fin (arity + 2) → RV0 O =>
        appendAssignments (appendAssignments P' (rvTupleAssignment a))
          (rvTupleAssignment (V'.label z)) ∈ C'.outputLabels) hz').mp hl
    · exact (congrArg (fun a : Fin (arity + 2) → RV0 O =>
        appendAssignments (appendAssignments P' (rvTupleAssignment a))
          (rvTupleAssignment (fun _ : Fin 1 => V'.form z)) ∈ C'.outputWeights) hz').mp hw

/-- The elementary output rows agree with their descended versions at a prepared label. -/
theorem output_descend_fibers {Q : TCsort → Type} [Finite (W .vf)] [Finite (W .rv)]
    {H : SortedAssignment Z W → SortedAssignment Z Q → Prop}
    (hH : DefinableRelation M₀ S.carrier H)
    {p : SortedAssignment Z W} {q : SortedAssignment Z Q} (hp : H p q)
    (same : ∀ p', H p' q → RelativeRVTest.Agree C.tests p p') :
    (∀ w, appendAssignments q w ∈ (C.descend hH).outputTags ↔ appendAssignments p w ∈ C.outputTags) ∧
    (∀ w u, appendAssignments (appendAssignments q w) u ∈ (C.descend hH).outputLabels ↔
      appendAssignments (appendAssignments p w) u ∈ C.outputLabels) ∧
    (∀ w u, appendAssignments (appendAssignments q w) u ∈ (C.descend hH).outputWeights ↔
      appendAssignments (appendAssignments p w) u ∈ C.outputWeights) := by
  have ap p' hp' := RelativeRVTest.same_ofGraph C.aperture_definable
    (same p' hp' (RelativeRVTest.ofGraph C.aperture_definable) (by simp [tests]))
  have lb p' hp' := RelativeRVTest.same_ofGraph C.center.labels.definable
    (same p' hp' (RelativeRVTest.ofGraph C.center.labels.definable)
      (by simp [tests, RelativeMuRVObjectScheme.tests]))
  have wt p' hp' := RelativeRVTest.same_ofGraph C.center.weights_definable
    (same p' hp' (RelativeRVTest.ofGraph C.center.weights_definable)
      (by simp [tests, RelativeMuRVObjectScheme.tests]))
  have tags (w : SortedAssignment Z (R (m + 2))) :
      appendAssignments q w ∈ (C.descend hH).outputTags ↔ appendAssignments p w ∈ C.outputTags := by
    change (∃ r : SortedAssignment Z (R 1),
      appendAssignments ((C.descend hH).oldTag (appendAssignments q w)) r ∈ descendRelationScheme H C.aperture ∧
        (w .rv (Fin.natAdd m 0), w .rv (Fin.natAdd m 1)) ∈ multiplierSet O (r .rv 0)) ↔
      ∃ r : SortedAssignment Z (R 1), appendAssignments (C.oldTag (appendAssignments p w)) r ∈ C.aperture ∧
        (w .rv (Fin.natAdd m 0), w .rv (Fin.natAdd m 1)) ∈ multiplierSet O (r .rv 0)
    rw [(C.descend hH).oldTag_append q w, C.oldTag_append p w]
    exact exists_congr fun r => and_congr_left fun _ => descendRelationScheme_at hp ap _ r
  refine ⟨tags, ?_, ?_⟩
  · intro w u
    let j : Fin l := Fin.cast C.hom.left_degree.symm C.slot
    change (appendAssignments q w ∈ (C.descend hH).outputTags ∧
      ∃ a : SortedAssignment Z (R l), appendAssignments ((C.descend hH).oldTag (appendAssignments q w)) a ∈
        descendRelationScheme H C.center.labels.graph ∧
        u .rv = Function.update (a .rv) j (w .rv (Fin.natAdd m 0) * a .rv j)) ↔
      (appendAssignments p w ∈ C.outputTags ∧
      ∃ a : SortedAssignment Z (R l), appendAssignments (C.oldTag (appendAssignments p w)) a ∈
        C.center.labels.graph ∧ u .rv = Function.update (a .rv) j (w .rv (Fin.natAdd m 0) * a .rv j))
    rw [(C.descend hH).oldTag_append q w, C.oldTag_append p w]
    exact and_congr (tags w) (exists_congr fun a => and_congr_left fun _ =>
      descendRelationScheme_at hp lb _ a)
  · intro w u
    change (appendAssignments q w ∈ (C.descend hH).outputTags ∧
      appendAssignments ((C.descend hH).oldTag (appendAssignments q w)) u ∈
        descendRelationScheme H C.center.weights) ↔
      (appendAssignments p w ∈ C.outputTags ∧
      appendAssignments (C.oldTag (appendAssignments p w)) u ∈ C.center.weights)
    rw [(C.descend hH).oldTag_append q w, C.oldTag_append p w]
    exact and_congr (tags w) (descendRelationScheme_at hp wt _ u)

/-- A preparation preserving the center tests preserves validity of the elementary output. -/
theorem output_descend_valid {Q : TCsort → Type} [Finite (W .vf)] [Finite (W .rv)]
    {H : SortedAssignment Z W → SortedAssignment Z Q → Prop}
    (hH : DefinableRelation M₀ S.carrier H)
    {p : SortedAssignment Z W} {q : SortedAssignment Z Q} (hp : H p q)
    (same : ∀ p', H p' q → RelativeRVTest.Agree C.tests p p') {b : ℕ}
    (v : (C.output b).valid p) : ((C.descend hH).output b).valid q := by
  obtain ⟨hD, hG, hF⟩ := C.output_descend_fibers hH hp same
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro w
    exact (hD w).trans ((v.1.1 w).trans (exists_congr fun u => (hG w u).symm))
  · exact fun w u u' hu hu' => v.1.2.1 w u u' ((hG w u).mp hu) ((hG w u').mp hu')
  · exact fun w u hu => v.1.2.2.1 w u ((hG w u).mp hu)
  · exact fun u a h => v.1.2.2.2 u a fun i => (hG _ _).mp (h i)
  · intro w
    exact (hD w).trans ((v.2.1 w).trans (exists_congr fun u => (hF w u).symm))
  · exact fun w u u' hu hu' => v.2.2.1 w u u' ((hF w u).mp hu) ((hF w u').mp hu')
  · exact fun w u hu => v.2.2.2 w u ((hF w u).mp hu)

end RelativeMuRVCenterScheme

end

/-! ### Whole relative measured blowup paths and finite definable selection of their tests -/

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

/-- A whole step names the loci, the elementary centers, and the resulting object's rows. -/
structure RelativeMuRVPathStepScheme (A : RelativeMuRVObjectScheme S W) (k : ℕ) where
  data : RelativeMuRVBlowupDataScheme A k
  outputBound : Fin data.count → ℕ

namespace RelativeMuRVPathStepScheme

variable {A : RelativeMuRVObjectScheme S W} {k : ℕ} (D : RelativeMuRVPathStepScheme A k)

@[expose] def summand : Fin (D.data.count + 1) → RelativeMuRVObjectScheme S W :=
  Fin.cons (A.restrict (D.data.cuts_definable 0)) fun i => (D.data.center i).output (D.outputBound i)

theorem summand_degree (i : Fin (D.data.count + 1)) : (D.summand i).labels.data.degree = k + 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact D.data.degree
  · exact (D.data.center j).hom.left_degree

@[expose] def summandBound : ℕ := Finset.univ.sup fun i => (D.summand i).labels.bound

@[expose] def result : RelativeMuRVObjectScheme S W :=
  RelativeMuRVTagSum.scheme D.summand D.summand_degree ((D.data.count + 1) * D.summandBound)

@[expose] def valid (annular : Bool) (p : SortedAssignment Z W) : Prop :=
  D.data.valid annular p ∧ ∀ i, ((D.data.center i).output (D.outputBound i)).valid p

theorem valid_definable (annular : Bool) {T : OrderedFieldTerms L}
    (hT : InterpretsOrderedFieldTerms (A := K) T) :
    SortedDefinableOver M₀ S.carrier {p | D.valid annular p} := by
  convert (D.data.valid_definable annular hT).inter (SortedDefinableOver.iInter fun i =>
    ((D.data.center i).output (D.outputBound i)).valid_definable) using 1
  ext p
  simp only [valid, mem_ofPred_eq, mem_inter_iff, mem_iInter]

theorem result_valid {annular : Bool} {p : SortedAssignment Z W} (v : D.valid annular p) :
    D.result.valid p := by
  have hv (i : Fin (D.data.count + 1)) : (D.summand i).valid p := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact A.restrict_valid (D.data.cuts_definable 0) v.1.1
    · exact v.2 j
  exact RelativeMuRVTagSum.scheme_valid D.summand D.summand_degree p hv
    (fun i => Finset.le_sup (f := fun i => (D.summand i).labels.bound) (Finset.mem_univ i))

@[expose] def tests : List (RelativeRVTest M₀ S W) :=
  A.tests ++ D.result.tests ++
    (List.ofFn fun i => RelativeRVTest.ofSet (D.data.cuts_definable i)) ++
    (List.ofFn fun i => (D.data.center i).tests ++
      ((D.data.center i).output (D.outputBound i)).tests).flatten


/-- Extract a valid step scheme from actual blowup data at one parameter. -/
theorem exists_of_actual (annular : Bool) (p : SortedAssignment Z W) (hA : A.valid p)
    (degree : A.labels.data.degree = k + 1)
    (I : RVAlgebraInputs ((M₀).termGenerated (namedTuple S p)))
    (sat : ∀ d, let T := (M₀).termGenerated (namedTuple S p)
      RealizesFinitelySatisfiableTypes M₀ (WithBase T.carrier (RVVariables (Fin d)))
        (BaseAssignments T.carrier (RVVariables (Fin d))))
    (B : BlowupData (degree ▸ A.realize p hA))
    (hOrd : annular = false → B.IsOrdinary) (hAnn : annular = true → B.IsAnnular) :
    ∃ D : RelativeMuRVPathStepScheme A k, D.valid annular p ∧ D.data.count = B.n := by
  obtain ⟨D, v, hD⟩ := RelativeMuRVBlowupDataScheme.exists_of_actual annular p hA degree I sat B hOrd hAnn
  have h (i : Fin D.count) := (D.center i).exists_output_valid annular p (v.2.2 i)
    (sat (k + 1))
  choose bound hb using h
  exact ⟨⟨D, bound⟩, ⟨v, hb⟩, hD⟩

end RelativeMuRVPathStepScheme

/-- A finite sequence of named measured blowups followed by a named isomorphism. -/
inductive RelativeMuRVPathScheme (k : ℕ) :
    RelativeMuRVObjectScheme S W → RelativeMuRVObjectScheme S W → Type u
  | iso {A B} (f : RelativeMuRVIsomorphismScheme A B (k + 1)) : RelativeMuRVPathScheme k A B
  | cons {A B} (D : RelativeMuRVPathStepScheme A k)
      (tail : RelativeMuRVPathScheme k D.result B) : RelativeMuRVPathScheme k A B

namespace RelativeMuRVPathScheme

variable {A B : RelativeMuRVObjectScheme S W} {k : ℕ}

@[expose] def valid (D : RelativeMuRVPathScheme k A B) (annular : Bool) (p : SortedAssignment Z W) : Prop := by
  induction D with
  | @iso A B f => exact A.valid p ∧ B.valid p ∧ f.valid p
  | cons step _ ih => exact step.valid annular p ∧ ih

theorem valid_definable (D : RelativeMuRVPathScheme k A B) (annular : Bool)
    {T : OrderedFieldTerms L} (hT : InterpretsOrderedFieldTerms (A := K) T) :
    SortedDefinableOver M₀ S.carrier {p | D.valid annular p} := by
  induction D with
  | @iso A B f => exact A.valid_definable.inter (B.valid_definable.inter (f.valid_definable hT))
  | cons step _ ih => exact (step.valid_definable annular hT).inter ih

@[expose] def tests (D : RelativeMuRVPathScheme k A B) : List (RelativeRVTest M₀ S W) := by
  induction D with
  | @iso A B f => exact A.tests ++ B.tests ++ f.tests
  | cons step _ ih => exact step.tests ++ ih

end RelativeMuRVPathScheme

/-- The two paths of a common measured blowup. -/
structure RelativeMuRVCommonPathScheme (A B : RelativeMuRVObjectScheme S W) (k : ℕ) where
  target : RelativeMuRVObjectScheme S W
  left : RelativeMuRVPathScheme k A target
  right : RelativeMuRVPathScheme k B target

namespace RelativeMuRVCommonPathScheme

variable {A B : RelativeMuRVObjectScheme S W} {k : ℕ}

@[expose] def valid (D : RelativeMuRVCommonPathScheme A B k) (annular : Bool) (p : SortedAssignment Z W) : Prop :=
  D.left.valid annular p ∧ D.right.valid annular p

theorem valid_definable (D : RelativeMuRVCommonPathScheme A B k) (annular : Bool)
    {T : OrderedFieldTerms L} (hT : InterpretsOrderedFieldTerms (A := K) T) :
    SortedDefinableOver M₀ S.carrier {p | D.valid annular p} :=
  (D.left.valid_definable annular hT).inter (D.right.valid_definable annular hT)

@[expose] def tests (D : RelativeMuRVCommonPathScheme A B k) : List (RelativeRVTest M₀ S W) :=
  D.left.tests ++ D.right.tests

/-- Choose finitely many whole measured paths on a disjoint definable partition. -/
theorem uniform (annular : Bool) {T : OrderedFieldTerms L} (hT : InterpretsOrderedFieldTerms (A := K) T)
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier W) (BaseAssignments S.carrier W))
    (D : Set (SortedAssignment Z W)) (hD : SortedDefinableOver M₀ S.carrier D)
    (cover : ∀ p ∈ D, ∃ F : RelativeMuRVCommonPathScheme A B k, F.valid annular p) :
    ∃ (C : Finset (RelativeMuRVCommonPathScheme A B k)) (pieces : {i // i ∈ C} → Set (SortedAssignment Z W)),
      (∀ i, SortedDefinableOver M₀ S.carrier (pieces i)) ∧
      (∀ i p, p ∈ pieces i → i.val.valid annular p) ∧
      Pairwise (fun i j => Disjoint (pieces i) (pieces j)) ∧ (⋃ i, pieces i) = D :=
  finite_definable_partition_of_cover sat D hD (fun F : RelativeMuRVCommonPathScheme A B k => {p | F.valid annular p})
    (fun F => F.valid_definable annular hT) cover

end RelativeMuRVCommonPathScheme

end

/-! ### Exact realization of named outputs and naming of finite measured blowup paths -/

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
local notation "Tₚ[" p "]" => SortedStructure.termGenerated M₀ (namedTuple S p)

local notation "Satₚ[" p ", " d "]" => RealizesFinitelySatisfiableTypes M₀
  (WithBase (SortedSubstructure.carrier Tₚ[p]) (R d))
  (BaseAssignments (SortedSubstructure.carrier Tₚ[p]) (R d))


namespace RelativeMuRVCenterScheme

variable {A : RelativeMuRVObjectScheme S W} {k : ℕ}

/-- Retain the actual aperture when naming a center, so its named output realizes the
same elementary blowup. -/
private theorem exists_of_actual_output (annular : Bool) (p : SortedAssignment Z W)
    (hA : A.valid p) (degree : A.labels.data.degree = k + 1)
    (I : RVRegularityInputs Tₚ[p]) (sat : ∀ d, let T := Tₚ[p]
      RealizesFinitelySatisfiableTypes M₀ (WithBase T.carrier (R d))
        (BaseAssignments T.carrier (R d)))
    (U : MuRVObject M₀ Tₚ[p] (k + 1)) (f : U.Hom (degree ▸ A.realize p hA))
    (j : Fin (k + 1)) (hj : FiniteDelete U j)
    (t : Aperture U) (hv : ∀ x, ApertureValueValid O annular (t.point x))
    (hb : annular = true → U.IsDoublyBounded) :
    ∃ (C : RelativeMuRVCenterScheme A k) (_v : C.valid annular p),
      ∀ b (vb : (C.output b).valid p),
        (C.hom.left_degree ▸ (C.output b).realize p vb) = elementaryBlowup U j hj t := by
  obtain ⟨B, hB, hd, he⟩ := relative_muRVObject_scheme_of_actual_eq p U (sat (k + 1))
  subst U
  obtain ⟨⟨⟨degreeB, arity, tags, htags⟩, graph, hgraph, bound⟩, weights, hweights⟩ := B
  change degreeB = k + 1 at hd
  subst degreeB
  let B : RelativeMuRVObjectScheme S W :=
    ⟨⟨⟨k + 1, arity, tags, htags⟩, graph, hgraph, bound⟩, weights, hweights⟩
  let U : MuRVObject M₀ Tₚ[p] (k + 1) := B.realize p hB
  change U.Hom (degree ▸ A.realize p hA) at f
  change Aperture U at t
  have memD (a : SortedAssignment Z (R arity)) :
      appendAssignments p a ∈ tags ↔ a .rv ∈ U.carrier := by
    change appendAssignments p a ∈ tags ↔ appendAssignments p (rvTupleAssignment (a .rv)) ∈ tags
    rw [rvTuple_eta a]
  have memG := B.realize_labelRelation p hB
  obtain ⟨F, hF⟩ := RelativeMuRVIsomorphismScheme.exists_of_hom p hB hA rfl degree I f
  obtain ⟨_, c, _, hc⟩ := relative_elementary_bounds_of_named_object p (baseRVZero S) rfl
    U.toRVObject j hj memD memG sat
  obtain ⟨G, hG, hvalid, matchG⟩ := relativeAperture_of_actual p U t memD annular hv
  let C : RelativeMuRVCenterScheme A k := ⟨B, F, j, c, G, hG⟩
  have v : C.valid annular p := ⟨hA, hB, hF, hc, hvalid,
    fun ha => (relativeLabelDoublyBounded_iff p U memG).mpr (hb ha)⟩
  have graph_t (x : U.carrier) :
      appendAssignments (appendAssignments p (rvTupleAssignment x.val))
        (rvTupleAssignment (fun _ : Fin 1 => t.point x)) ∈ C.aperture :=
    (matchG _ _).mpr ⟨x, rfl, rfl⟩
  refine ⟨C, v, fun b vb => ?_⟩
  let V := (C.output b).realize p vb
  let Y := elementaryBlowup U j hj t
  change V = Y
  have hm (w : Fin (arity + 2) → RV0 O) :
      w ∈ V.carrier ↔ w ∈ Y.carrier :=
    C.outputTags_at annular p v t graph_t (rvTupleAssignment w)
  refine muRVObject_eq_of_data (U := Y) (V := V) rfl (by ext w; exact hm w) ?_
  intro x
  let y : Y.carrier := ⟨x.val, (hm _).mp x.property⟩
  change V.label x = Y.label y ∧ V.form x = Y.form y
  have hl := ((C.output b).realize_labelRelation p vb
    (rvTupleAssignment x.val) (rvTupleAssignment (V.label x))).2 ⟨x.property, rfl⟩
  have hw := (C.output b).realize_form_graph p vb x
  exact ⟨(C.outputLabels_at annular p v t graph_t y _).mp hl,
    (C.outputWeights_at annular p v t graph_t y (rvTupleAssignment (fun _ : Fin 1 => V.form x))).mp hw⟩

end RelativeMuRVCenterScheme

namespace RelativeMuRVTagSum

variable {n k : ℕ} (A : Fin n → RelativeMuRVObjectScheme S W)

private theorem arity_regrade {a b : ℕ} (e : a = b)
    (p : SortedAssignment Z W) (U : MuRVObject M₀ Tₚ[p] a) :
    (e ▸ U : MuRVObject M₀ Tₚ[p] b).arity = U.arity := by
  cases e
  rfl

private theorem regrade_rows {a b : ℕ} (e : a = b)
    (p : SortedAssignment Z W) (U : MuRVObject M₀ Tₚ[p] a) :
    let V : MuRVObject M₀ Tₚ[p] b := e ▸ U
    let back (x : Fin V.arity → RV0 O) := x ∘ Fin.cast (arity_regrade e p U).symm
    (∀ x, x ∈ V.carrier ↔ back x ∈ U.carrier) ∧
    ∀ (x : V.carrier) (y : U.carrier), y.val = back x.val →
      U.label y = V.label x ∘ Fin.cast e ∧ U.form y = V.form x := by
  cases e
  refine ⟨fun _ => Iff.rfl, fun x y h => ?_⟩
  have ex : y = x := Subtype.ext h
  subst y
  exact ⟨rfl, rfl⟩

/-- Interpreting the tagged rows commutes with forming the tagged sum of the fibers. -/
private theorem realize_eq (d : ∀ i, (A i).labels.data.degree = k)
    (p : SortedAssignment Z W) (v : ∀ i, (A i).valid p)
    {bound : ℕ} (vSum : (scheme A d bound).valid p) :
    (scheme A d bound).realize p vSum =
      tagSum (fun i => (d i ▸ (A i).realize p (v i) : MuRVObject M₀ Tₚ[p] k)) := by
  let U (i : Fin n) : MuRVObject M₀ Tₚ[p] k := d i ▸ (A i).realize p (v i)
  let V := (scheme A d bound).realize p vSum
  let e (i : Fin n) : (U i).arity = (A i).labels.data.arity := arity_regrade (d i) p _
  have em : maxArity A = tagSum.maxArity U := by
    unfold maxArity tagSum.maxArity
    exact congrArg (Finset.univ.sup) (funext fun i => (e i).symm)
  let es : V.arity = (tagSum U).arity := congrArg (· + n) em
  let castRow (x : Fin V.arity → RV0 O) := x ∘ Fin.cast es.symm
  have coord (i : Fin n) (x : Fin V.arity → RV0 O) :
      castRow x ∘ tagSum.baseCoord U i ∘ Fin.cast (e i).symm = x ∘ baseCoord A i := by
    funext j
    exact congrArg x (Fin.ext rfl)
  have hpad (i : Fin n) (x : Fin V.arity → RV0 O) :
      x ∈ padding A i ↔
        (∀ j : Fin (tagSum.maxArity U), (U i).arity ≤ j.val →
          castRow x (Fin.castAdd n j) = 0) ∧
        ∀ j : Fin n, castRow x (Fin.natAdd (tagSum.maxArity U) j) = tagSum.tagValue i j := by
    have hleft (j : Fin (maxArity A)) :
        castRow x (Fin.castAdd n (Fin.cast em j)) = x (Fin.castAdd n j) :=
      congrArg x (Fin.ext rfl)
    have hright (j : Fin n) :
        castRow x (Fin.natAdd (tagSum.maxArity U) j) = x (Fin.natAdd (maxArity A) j) :=
      congrArg x (Fin.ext (congrArg (· + j.val) em.symm))
    change ((∀ j : Fin (maxArity A), (A i).labels.data.arity ≤ j.val → _) ∧ _) ↔ _
    refine and_congr ?_ (forall_congr' fun j => (congrArg (· = tagSum.tagValue i j) (hright j)).symm.to_iff)
    constructor
    · intro hp j hj
      have q := hp (Fin.cast em.symm j) ((e i) ▸ hj)
      exact (congrArg x (Fin.ext rfl) : castRow x (Fin.castAdd n j) =
        x (Fin.castAdd n (Fin.cast em.symm j))).trans q
    · intro hp j hj
      exact (hleft j).symm.trans (hp (Fin.cast em j) ((e i).symm ▸ hj))
  have piece (i : Fin n) (x : Fin V.arity → RV0 O) :
      castRow x ∈ tagSum.pieceSet U i ↔ x ∈ padding A i ∧
        appendAssignments p (rvTupleAssignment (x ∘ baseCoord A i)) ∈ (A i).labels.data.tags := by
    have rows := (regrade_rows (d i) p ((A i).realize p (v i))).1
      (castRow x ∘ tagSum.baseCoord U i)
    change castRow x ∘ tagSum.baseCoord U i ∈ (U i).carrier ∧ _ ↔ _
    refine and_comm.trans (and_congr (hpad i x).symm ?_)
    exact rows.trans (Iff.of_eq (congrArg (fun y =>
      appendAssignments p (rvTupleAssignment y) ∈ (A i).labels.data.tags) (coord i x)))
  have hm (x : Fin V.arity → RV0 O) : x ∈ V.carrier ↔ castRow x ∈ (tagSum U).carrier := by
    change appendAssignments p (rvTupleAssignment x) ∈ tags A ↔
      castRow x ∈ ⋃ i, tagSum.pieceSet U i
    exact (mem_tags_iff A p (rvTupleAssignment x)).trans
      (Iff.trans (exists_congr fun i => (piece i x).symm) mem_iUnion.symm)
  refine muRVObject_eq_of_data (U := tagSum U) (V := V) es (by ext x; exact hm x) ?_
  intro x
  let y : (tagSum U).carrier := ⟨castRow x.val, (hm _).mp x.property⟩
  change V.label x = (tagSum U).label y ∧ V.form x = (tagSum U).form y
  obtain ⟨i, hi⟩ := mem_iUnion.mp y.property
  let a := tagSum.pieceBase U i ⟨y.val, hi⟩
  let b : ((A i).realize p (v i)).carrier :=
    ⟨x.val ∘ baseCoord A i, ((piece i x.val).mp hi).2⟩
  have rows := (regrade_rows (d i) p ((A i).realize p (v i))).2 a b (coord i x.val).symm
  rw [tagSum.label_of_mem U i y hi, tagSum.form_of_mem U i y hi]
  have hg := ((scheme A d bound).realize_labelRelation p vSum
    (rvTupleAssignment x.val) (rvTupleAssignment (V.label x))).2 ⟨x.property, rfl⟩
  obtain ⟨j, hj, hg⟩ := (mem_labels_iff A d p _ _).mp hg
  have ej : j = i := padding_unique A hj ((piece i x.val).mp hi).1
  subst j
  have hl := ((A i).realize_labelRelation p (v i)
    (rvTupleAssignment b.val) (rvTupleAssignment (V.label x ∘ Fin.cast (d i)))).mp hg
  have hf := (scheme A d bound).realize_form_graph p vSum x
  obtain ⟨j, hj, hf⟩ := (mem_forms_iff A p _ _).mp hf
  have ej : j = i := padding_unique A hj ((piece i x.val).mp hi).1
  subst j
  refine ⟨funext fun j => ?_, ?_⟩
  · have q := congrFun (hl.2.symm.trans rows.1) (Fin.cast (d i).symm j)
    let e := d i
    change V.label x (Fin.cast e (Fin.cast e.symm j)) =
      (U i).label a (Fin.cast e (Fin.cast e.symm j)) at q
    rwa [show Fin.cast e (Fin.cast e.symm j) = j from Fin.ext rfl] at q
  · have eq := (v i).2.2.1 _ _ _ hf ((A i).realize_form_graph p (v i) b)
    exact (congrFun (congrFun eq .rv) 0).trans rows.2

end RelativeMuRVTagSum

namespace RelativeMuRVObjectScheme

/-- Restriction by a row naming an actual locus realizes the actual restriction. -/
private theorem restrict_realize_eq (A : RelativeMuRVObjectScheme S W)
    {D : Set (SortedAssignment Z (SumVariables W (R A.labels.data.arity)))}
    (hD : SortedDefinableOver M₀ S.carrier D)
    (p : SortedAssignment Z W) (v : A.valid p)
    {locus : Set (Fin A.labels.data.arity → RV0 O)}
    (hl : isRVSet M₀ Tₚ[p] locus) (hs : locus ⊆ (A.realize p v).carrier)
    (matchLocus : ∀ a, appendAssignments p (rvTupleAssignment a) ∈ D ↔ a ∈ locus) :
    (A.restrict hD).realize p (A.restrict_valid hD v) = (A.realize p v).restrict locus hl hs := by
  let U := A.realize p v
  let B := A.restrict hD
  let vB := A.restrict_valid hD v
  let V := B.realize p vB
  let Y := U.restrict locus hl hs
  have hm (a : Fin A.labels.data.arity → RV0 O) : a ∈ V.carrier ↔ a ∈ Y.carrier :=
    ⟨fun h => (matchLocus _).mp h.2, fun h => ⟨hs h, (matchLocus _).mpr h⟩⟩
  refine muRVObject_eq_of_data (U := Y) (V := V) rfl (by ext a; exact hm a) ?_
  intro x
  let y : Y.carrier := ⟨x.val, (hm _).mp x.property⟩
  let z : U.carrier := ⟨x.val, hs y.property⟩
  change V.label x = U.label z ∧ V.form x = U.form z
  have hg := (B.realize_labelRelation p vB
    (rvTupleAssignment x.val) (rvTupleAssignment (V.label x))).mpr ⟨x.property, rfl⟩
  have hf := (B.realize_form_graph p vB x).1
  refine ⟨((A.realize_labelRelation p v _ _).mp hg.1).2.symm, ?_⟩
  exact congrFun (congrFun (v.2.2.1 _ _ _ hf (A.realize_form_graph p v z)) .rv) 0

end RelativeMuRVObjectScheme

namespace RelativeMuRVPathStepScheme

variable {A : RelativeMuRVObjectScheme S W} {k : ℕ}

/-- Name a measured blowup step with its exact result as the realized output. -/
theorem exists_of_actual_eq (annular : Bool) (p : SortedAssignment Z W) (hA : A.valid p)
    (degree : A.labels.data.degree = k + 1)
    (I : RVAlgebraInputs ((M₀).termGenerated (namedTuple S p)))
    (sat : ∀ d, let T := (M₀).termGenerated (namedTuple S p)
      RealizesFinitelySatisfiableTypes M₀ (WithBase T.carrier (R d))
        (BaseAssignments T.carrier (R d)))
    (B : BlowupData (degree ▸ A.realize p hA))
    (hOrd : annular = false → B.IsOrdinary) (hAnn : annular = true → B.IsAnnular) :
    ∃ (D : RelativeMuRVPathStepScheme A k) (v : D.valid annular p),
        D.result.realize p (D.result_valid v) = B.result := by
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
  have centers (i : Fin B.n) :
      ∃ (C : RelativeMuRVCenterScheme (A.restrict (hcuts i.succ)) k)
        (_v : C.valid annular p), ∀ b (vb : (C.output b).valid p),
          (C.hom.left_degree ▸ (C.output b).realize p vb) =
            elementaryBlowup (B.source i) (B.coord i) (B.finiteDelete i) (B.aperture i) := by
    let hAv := A.restrict_valid (hcuts i.succ) hA
    have he := A.restrict_realize_eq (hcuts i.succ) p hA (B.definable i) (B.subset i)
      (fun a => matching i.succ (rvTupleAssignment a))
    have f : (B.source i).Hom ((A.restrict (hcuts i.succ)).realize p hAv) :=
      he.symm ▸ B.hom i
    have hv (x : (B.source i).carrier) : ApertureValueValid O annular ((B.aperture i).point x) := by
      cases annular
      · exact hOrd rfl i x
      · exact ⟨(hAnn rfl i).1 x, (B.aperture i).nonneg x⟩
    exact RelativeMuRVCenterScheme.exists_of_actual_output annular p hAv rfl I.toRVRegularityInputs
      sat (B.source i) f (B.coord i) (B.finiteDelete i) (B.aperture i) hv (fun ha => (hAnn ha i).2)
  choose F hF hOut using centers
  let D : RelativeMuRVBlowupDataScheme A k := ⟨rfl, B.n, cuts, hcuts, F⟩
  have h (i : Fin B.n) := (F i).exists_output_valid annular p (hF i) (sat (k + 1))
  choose bound hb using h
  let step : RelativeMuRVPathStepScheme A k := ⟨D, bound⟩
  have v : step.valid annular p := ⟨⟨hA, partition, hF⟩, hb⟩
  have summandValid (i : Fin (B.n + 1)) : (step.summand i).valid p := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact A.restrict_valid (hcuts 0) hA
    · exact hb j
  refine ⟨step, v, (RelativeMuRVTagSum.realize_eq step.summand step.summand_degree
    p summandValid (step.result_valid v)).trans ?_⟩
  unfold BlowupData.result
  apply congrArg tagSum
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact A.restrict_realize_eq (hcuts 0) p hA B.isRVSet_compl sdiff_subset
      (fun a => matching 0 (rvTupleAssignment a))
  · exact hOut j (bound j) (hb j)

end RelativeMuRVPathStepScheme

namespace RelativeMuRVPathScheme

variable {A B : RelativeMuRVObjectScheme S W} {k : ℕ}

private theorem of_steps (p : SortedAssignment Z W) (I : RVAlgebraInputs Tₚ[p])
    (sat : ∀ d, Satₚ[p, d]) (hA : A.valid p) (hB : B.valid p)
    (dA : A.labels.data.degree = k + 1) (dB : B.labels.data.degree = k + 1)
    {n : ℕ} {Y : MuRVObject M₀ Tₚ[p] (k + 1)}
    (h : IsBlowupOfLength n (dA ▸ A.realize p hA) Y)
    (f : Y.Isomorphic (dB ▸ B.realize p hB)) :
    ∃ F : RelativeMuRVPathScheme k A B, F.valid false p := by
  induction n generalizing A with
  | zero =>
      have e : (dA ▸ A.realize p hA) = Y := h
      obtain ⟨F, hF⟩ := RelativeMuRVIsomorphismScheme.exists_of_hom p hA hB dA dB
        I.toRVRegularityInputs (e.symm ▸ f.some)
      exact ⟨.iso F, hA, hB, hF⟩
  | succ n ih =>
      obtain ⟨X, ⟨D, hD, rfl⟩, hpath⟩ := h
      obtain ⟨step, v, e⟩ := RelativeMuRVPathStepScheme.exists_of_actual_eq false p hA dA I sat D
        (fun _ => hD) (by simp)
      obtain ⟨tail, hv⟩ := ih (step.result_valid v) rfl (e.symm ▸ hpath)
      exact ⟨.cons step tail, v, hv⟩

private theorem of_dbSteps (p : SortedAssignment Z W) (I : RVAlgebraInputs Tₚ[p])
    (sat : ∀ d, Satₚ[p, d]) (hA : A.valid p) (hB : B.valid p)
    (dA : A.labels.data.degree = k + 1) (dB : B.labels.data.degree = k + 1)
    (bA : (dA ▸ A.realize p hA : MuRVObject M₀ Tₚ[p] (k + 1)).IsDoublyBounded)
    {n : ℕ} {Y : {U : MuRVObject M₀ Tₚ[p] (k + 1) // U.IsDoublyBounded}}
    (h : IsDbBlowupOfLength n ⟨dA ▸ A.realize p hA, bA⟩ Y)
    (f : Y.1.Isomorphic (dB ▸ B.realize p hB)) :
    ∃ F : RelativeMuRVPathScheme k A B, F.valid true p := by
  induction n generalizing A with
  | zero =>
      have e : (dA ▸ A.realize p hA) = Y.val := congrArg Subtype.val h
      obtain ⟨F, hF⟩ := RelativeMuRVIsomorphismScheme.exists_of_hom p hA hB dA dB
        I.toRVRegularityInputs (e.symm ▸ f.some)
      exact ⟨.iso F, hA, hB, hF⟩
  | succ n ih =>
      obtain ⟨X, ⟨D, hD, eqX⟩, hpath⟩ := h
      obtain ⟨step, v, e⟩ := RelativeMuRVPathStepScheme.exists_of_actual_eq true p hA dA I sat D
        (by simp) (fun _ => hD)
      have eX : step.result.realize p (step.result_valid v) = X.val := e.trans eqX.symm
      have bStep : (step.result.realize p (step.result_valid v)).IsDoublyBounded := eX.symm ▸ X.property
      have eSub : (⟨_, bStep⟩ : {U : MuRVObject M₀ Tₚ[p] (k + 1) // U.IsDoublyBounded}) = X :=
        Subtype.ext eX
      obtain ⟨tail, hv⟩ := ih (step.result_valid v) rfl bStep (eSub.symm ▸ hpath)
      exact ⟨.cons step tail, v, hv⟩

end RelativeMuRVPathScheme

namespace RelativeMuRVCommonPathScheme

variable {A B : RelativeMuRVObjectScheme S W} {k : ℕ}

/-- Every witness for a common ordinary blowup over the named base gives two valid paths. -/
theorem exists_of_isp (p : SortedAssignment Z W) (I : RVAlgebraInputs Tₚ[p])
    (sat : ∀ d, Satₚ[p, d]) (hA : A.valid p) (hB : B.valid p)
    (dA : A.labels.data.degree = k + 1) (dB : B.labels.data.degree = k + 1)
    (h : Isp (dA ▸ A.realize p hA) (dB ▸ B.realize p hB)) :
    ∃ F : RelativeMuRVCommonPathScheme A B k, F.valid false p := by
  obtain ⟨X, Y, n, m, hx, hy, f⟩ := h
  obtain ⟨C, hC, dC, eC⟩ := relative_muRVObject_scheme_of_actual_eq p Y (sat (k + 1))
  have leftIso : X.Isomorphic (dC ▸ C.realize p hC) := eC.symm ▸ f
  have rightIso : Y.Isomorphic (dC ▸ C.realize p hC) :=
    eC.symm ▸ MuRVObject.isomorphic_refl I.laws I.sat Y
  obtain ⟨left, hL⟩ := RelativeMuRVPathScheme.of_steps p I sat hA hC dA dC hx leftIso
  obtain ⟨right, hR⟩ := RelativeMuRVPathScheme.of_steps p I sat hB hC dB dC hy rightIso
  exact ⟨⟨C, left, right⟩, hL, hR⟩

/-- Every witness for a common annular blowup over the named base gives two valid paths. -/
theorem exists_of_ispDb (p : SortedAssignment Z W) (I : RVAlgebraInputs Tₚ[p])
    (sat : ∀ d, Satₚ[p, d]) (hA : A.valid p) (hB : B.valid p)
    (dA : A.labels.data.degree = k + 1) (dB : B.labels.data.degree = k + 1)
    (bA : (dA ▸ A.realize p hA : MuRVObject M₀ Tₚ[p] (k + 1)).IsDoublyBounded)
    (bB : (dB ▸ B.realize p hB : MuRVObject M₀ Tₚ[p] (k + 1)).IsDoublyBounded)
    (h : IspDb ⟨dA ▸ A.realize p hA, bA⟩ ⟨dB ▸ B.realize p hB, bB⟩) :
    ∃ F : RelativeMuRVCommonPathScheme A B k, F.valid true p := by
  obtain ⟨X, Y, n, m, hx, hy, f⟩ := h
  obtain ⟨C, hC, dC, eC⟩ := relative_muRVObject_scheme_of_actual_eq p Y.val (sat (k + 1))
  have leftIso : X.val.Isomorphic (dC ▸ C.realize p hC) := eC.symm ▸ f
  have rightIso : Y.val.Isomorphic (dC ▸ C.realize p hC) :=
    eC.symm ▸ MuRVObject.isomorphic_refl I.laws I.sat Y.val
  obtain ⟨left, hL⟩ := RelativeMuRVPathScheme.of_dbSteps p I sat hA hC dA dC bA hx leftIso
  obtain ⟨right, hR⟩ := RelativeMuRVPathScheme.of_dbSteps p I sat hB hC dB dC bB hy rightIso
  exact ⟨⟨C, left, right⟩, hL, hR⟩

end RelativeMuRVCommonPathScheme

end

end IntegrationTCVF.Section5

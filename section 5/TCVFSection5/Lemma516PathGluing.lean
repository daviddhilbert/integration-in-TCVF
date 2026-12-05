module

public import TCVFSection5.Lemma516ObjectsAndApertures
import all TCVFSection5.BlowupCongruence
import Section5.RelativeGluedDeletion
public import TCVFSection5.Lemma516PathSchemes
import TCVFSection3.ZeroPatterns
import all TCVFSection5.RVMorphismAlgebra
public import TCVFSection5.Lemma516WeightsAndJacobians
import all TCVFSection5.Lemma516PathSchemes

/-!
# Measured blowups and isomorphisms over RV indices

Realizes named blowup data over a fixed RV index, glues measured isomorphisms,
and identifies the gluing of a tagged sum with the sum of its glued rows.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

/-! ### Realization of measured blowup data over a retained RV index -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "RV" => RV0 O
local notation "R" n => RVVariables (Fin n)

/-- An index for gluing measured RV rows in the canonical structure. -/
abbrev MuRVIndex (S : SortedSubstructure M₀) (h d : ℕ) :=
  RelativeRVIndex (X := Z) M₀ S h d

/-- The realization and its carrier, label and volume form specifications. -/
structure GluedMuRVObject {h d : ℕ} (I : MuRVIndex S h d)
    (A : RelativeMuRVObjectScheme S (R h)) where
  obj : MuRVObject M₀ S (d + A.labels.data.degree)
  arity_eq : obj.arity = h + A.labels.data.arity
  carrier_iff : ∀ x, x ∘ Fin.cast arity_eq ∈ obj.carrier ↔ x ∈ gluedRVTags I.labels A.labels.data.tags
  label_mem : ∀ x : obj.carrier,
    RVObject.labelGraphTuple (x.val ∘ Fin.cast arity_eq.symm) (obj.label x) ∈
      gluedRVGraph I.select I.labels A.labels.graph
  form_mem : ∀ x : obj.carrier, let a := x.val ∘ Fin.cast arity_eq.symm
    appendAssignments (appendAssignments (rvTupleAssignment (a ∘ rvHead))
      (rvTupleAssignment (a ∘ rvTail))) (rvTupleAssignment (fun _ : Fin 1 => obj.form x)) ∈ A.weights

namespace GluedMuRVObject

variable {h d : ℕ} {I : MuRVIndex S h d} {A : RelativeMuRVObjectScheme S (R h)}

/-- Choose a glued realization of a scheme valid over the index. -/
@[expose] def ofValid (v : ∀ p ∈ I.labels, A.valid (rvTupleAssignment p)) :
    GluedMuRVObject (S := S) I A := by
  let ex := RelativeMuRVObjectScheme.exists_glued_muRVObject (S := S) I A v
  exact ⟨ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.1,
    ex.choose_spec.choose_spec.2.1, ex.choose_spec.choose_spec.2.2⟩

variable (G : GluedMuRVObject I A)

@[expose] def flat (x : G.obj.carrier) : Fin (h + A.labels.data.arity) → RV :=
  x.val ∘ Fin.cast (G.arity_eq).symm

@[expose] def index (x : G.obj.carrier) : Fin h → RV :=
  fun j => flat G x (rvHead (b := A.labels.data.arity) j)

@[expose] def tail (x : G.obj.carrier) : Fin A.labels.data.arity → RV :=
  fun j => flat G x (rvTail (a := h) j)

theorem flat_mem (x : G.obj.carrier) : G.flat x ∈ gluedRVTags I.labels A.labels.data.tags := by
  apply (G.carrier_iff _).mp
  convert x.property using 1
  funext j
  exact congrArg x.val (Fin.ext rfl)

theorem index_mem (x : G.obj.carrier) : G.index x ∈ I.labels := (G.flat_mem x).1

theorem tail_mem (x : G.obj.carrier) :
    appendAssignments (rvTupleAssignment (G.index x)) (rvTupleAssignment (G.tail x)) ∈
      A.labels.data.tags := (G.flat_mem x).2

theorem label_index (x : G.obj.carrier) : G.obj.label x ∘ rvHead (b := A.labels.data.degree) = G.index x ∘ I.select :=
  (G.label_mem x).2.1

theorem label_tail_mem (x : G.obj.carrier) :
    appendAssignments (appendAssignments (rvTupleAssignment (G.index x))
      (rvTupleAssignment (G.tail x))) (rvTupleAssignment (G.obj.label x ∘ rvTail (a := d))) ∈ A.labels.graph :=
  (G.label_mem x).2.2

/-- A valid pair of index and fiber tags gives a point of the glued realization. -/
@[expose] def point (p : Fin h → RV) (x : Fin A.labels.data.arity → RV)
    (hp : p ∈ I.labels)
    (hx : appendAssignments (rvTupleAssignment p) (rvTupleAssignment x) ∈ A.labels.data.tags) :
    G.obj.carrier :=
  ⟨concatRV (X := Z) p x ∘ Fin.cast G.arity_eq, (G.carrier_iff _).mpr (by
    simpa only [gluedRVTags, mem_ofPred_eq, concatRV_head, concatRV_tail] using And.intro hp hx)⟩

theorem flat_point (p : Fin h → RV) (x : Fin A.labels.data.arity → RV)
    (hp : p ∈ I.labels)
    (hx : appendAssignments (rvTupleAssignment p) (rvTupleAssignment x) ∈ A.labels.data.tags) :
    G.flat (G.point p x hp hx) = concatRV (X := Z) p x := by
  funext j
  exact congrArg (concatRV (X := Z) p x) (Fin.ext rfl)

@[simp] theorem index_point (p : Fin h → RV) (x : Fin A.labels.data.arity → RV)
    (hp : p ∈ I.labels)
    (hx : appendAssignments (rvTupleAssignment p) (rvTupleAssignment x) ∈ A.labels.data.tags) :
    G.index (G.point p x hp hx) = p := by
  change G.flat (G.point p x hp hx) ∘ rvHead (b := A.labels.data.arity) = p
  exact (congrArg (· ∘ rvHead (b := A.labels.data.arity)) (G.flat_point p x hp hx)).trans
    (concatRV_head (X := Z) p x)

@[simp] theorem tail_point (p : Fin h → RV) (x : Fin A.labels.data.arity → RV)
    (hp : p ∈ I.labels)
    (hx : appendAssignments (rvTupleAssignment p) (rvTupleAssignment x) ∈ A.labels.data.tags) :
    G.tail (G.point p x hp hx) = x := by
  change G.flat (G.point p x hp hx) ∘ rvTail (a := h) = x
  exact (congrArg (· ∘ rvTail (a := h)) (G.flat_point p x hp hx)).trans
    (concatRV_tail (X := Z) p x)

theorem flat_injective : Function.Injective G.flat := by
  intro x y eq
  apply Subtype.ext
  funext j
  exact congrFun eq (Fin.cast G.arity_eq j)

theorem point_injective {x y : G.obj.carrier} (hp : G.index x = G.index y)
    (hx : G.tail x = G.tail y) : x = y := by
  apply G.flat_injective
  calc
    G.flat x = concatRV (X := Z) (G.index x) (G.tail x) :=
      (concatRV_split (X := Z) (G.flat x)).symm
    _ = concatRV (X := Z) (G.index y) (G.tail y) := congrArg₂ (concatRV (X := Z)) hp hx
    _ = G.flat y := concatRV_split (X := Z) (G.flat y)

/-- The point of the realized scheme in the fiber indexed by a glued point. -/
@[expose] def fiberPoint (v : ∀ p ∈ I.labels, A.valid (rvTupleAssignment p)) (x : G.obj.carrier) :
    (A.realize (rvTupleAssignment (G.index x)) (v _ (G.index_mem x))).carrier :=
  ⟨G.tail x, G.tail_mem x⟩

theorem label_fiber (v : ∀ p ∈ I.labels, A.valid (rvTupleAssignment p)) (x : G.obj.carrier) :
    G.obj.label x ∘ rvTail (a := d) =
      (A.realize (rvTupleAssignment (G.index x)) (v _ (G.index_mem x))).label (G.fiberPoint v x) := by
  let p : SortedAssignment Z (R h) := rvTupleAssignment (G.index x)
  let w := (v _ (G.index_mem x)).1
  have he := w.2.1 _ _ _ (G.label_tail_mem x)
    (relativeTagLabel_in_graph (M := M₀) p w (G.fiberPoint v x))
  exact congrFun he .rv

theorem form_fiber (v : ∀ p ∈ I.labels, A.valid (rvTupleAssignment p)) (x : G.obj.carrier) :
    G.obj.form x =
      (A.realize (rvTupleAssignment (G.index x)) (v _ (G.index_mem x))).form (G.fiberPoint v x) := by
  let p : SortedAssignment Z (R h) := rvTupleAssignment (G.index x)
  let w := v _ (G.index_mem x)
  have he := w.2.2.1 _ _ _ (G.form_mem x) (A.realize_form_graph p w (G.fiberPoint v x))
  exact congrFun (congrFun he .rv) 0

theorem label_at_point (p : Fin h → RV) (hp : p ∈ I.labels) (v : A.valid (rvTupleAssignment p))
    (x : (A.realize (rvTupleAssignment p) v).carrier) :
    G.obj.label (G.point p x.val hp x.property) ∘ rvTail (a := d) =
      (A.realize (rvTupleAssignment p) v).label x := by
  have hm := G.label_tail_mem (G.point p x.val hp x.property)
  rw [G.index_point p x.val hp x.property, G.tail_point p x.val hp x.property] at hm
  exact congrFun (v.1.2.1 _ _ _ hm
    (relativeTagLabel_in_graph (M := M₀) (rvTupleAssignment p) v.1 x)) .rv

theorem form_at_point (p : Fin h → RV) (hp : p ∈ I.labels) (v : A.valid (rvTupleAssignment p))
    (x : (A.realize (rvTupleAssignment p) v).carrier) :
    G.obj.form (G.point p x.val hp x.property) = (A.realize (rvTupleAssignment p) v).form x := by
  let z := G.point p x.val hp x.property
  have hm := G.form_mem z
  change appendAssignments (appendAssignments (rvTupleAssignment (G.index z))
    (rvTupleAssignment (G.tail z))) (rvTupleAssignment fun _ : Fin 1 => G.obj.form z) ∈ A.weights at hm
  rw [show G.index z = p from G.index_point .., show G.tail z = x.val from G.tail_point ..] at hm
  exact congrFun (congrFun (v.2.2.1 _ _ _ hm (A.realize_form_graph _ v x)) .rv) 0

/-- Local finite deletion remains finite after retaining the index labels. -/
theorem finiteDelete {k : ℕ} (ed : A.labels.data.degree = k + 1)
    (j : Fin (k + 1)) (B : ∀ p ∈ I.labels, ∀ w : SortedAssignment Z (R k),
      {u | appendAssignments (appendAssignments (rvTupleAssignment p) u) w ∈
        relativeDeleteLabelGraph j (cast (congrArg (fun k' =>
          Set (SortedAssignment Z
            (SumVariables (SumVariables (R h) (R A.labels.data.arity)) (R k')))) ed)
          A.labels.graph)}.Finite) :
    FiniteDelete (d := d + k)
      ((congrArg (d + ·) ed) ▸ G.obj) (Fin.natAdd d j) := by
  obtain ⟨⟨⟨degree, arity, tags, htags⟩, graph, hgraph, bound⟩, weights, hweights⟩ := A
  change degree = k + 1 at ed
  subst degree
  exact gluedRV_finite_deletion j I.select I.finite B G.obj.toRVObject G.arity_eq G.label_mem

/-- A valid relative aperture graph defines an aperture on the glued center. -/
theorem exists_aperture
    {F : Set (SortedAssignment Z (SumVariables (SumVariables (R h) (R A.labels.data.arity)) (R 1)))}
    (hF : SortedDefinableOver M₀ S.carrier F) (annular : Bool)
    (v : ∀ p ∈ I.labels, RelativeApertureValid A.labels.data.tags F annular (rvTupleAssignment p)) :
    ∃ t : Aperture G.obj,
      (∀ x : G.obj.carrier, appendAssignments (appendAssignments (rvTupleAssignment (G.index x))
        (rvTupleAssignment (G.tail x))) (rvTupleAssignment (fun _ : Fin 1 => t.point x)) ∈ F) ∧
      ∀ x, ApertureValueValid O annular (t.point x) := by
  let p (x : G.obj.carrier) : SortedAssignment Z (R h) := rvTupleAssignment (G.index x)
  let a (x : G.obj.carrier) : SortedAssignment Z (R A.labels.data.arity) :=
    rvTupleAssignment (G.tail x)
  let witness (x : G.obj.carrier) := ((v _ (G.index_mem x)).1 (a x)).1 (G.tail_mem x)
  let w (x : G.obj.carrier) := (witness x).choose
  have hw (x : G.obj.carrier) : appendAssignments (appendAssignments (p x) (a x)) (w x) ∈ F :=
    (witness x).choose_spec
  let t (x : G.obj.carrier) := w x .rv 0
  have ht (x : G.obj.carrier) : ApertureValueValid O annular (t x) :=
    (v _ (G.index_mem x)).2.2 _ _ (hw x)
  have hw' (x : G.obj.carrier) : appendAssignments (appendAssignments (p x) (a x))
      (rvTupleAssignment (fun _ : Fin 1 => t x)) ∈ F := by
    convert hw x using 2
    funext s i
    cases s with
    | vf => exact i.elim
    | rv => exact congrArg (w x .rv) (Fin.fin_one_eq_zero i).symm
  let sel : Fin 0 → Fin h := Fin.elim0
  let ρ : ∀ s, RVVariables (Fin (h + A.labels.data.arity) ⊕ Fin 1) s →
      RVVariables (Fin G.obj.arity ⊕ Fin 1) s
    | .vf => id
    | .rv => Sum.map (Fin.cast G.arity_eq.symm) id
  have hG := (gluedRVGraph_definable sel I.definable hF).pullback_relabel ρ
  have hgraph : SortedDefinableOver M₀ S.carrier (rvGraph (X := Z)
      (fun x : G.obj.carrier => fun _ : Fin 1 => t x)) := by
    convert hG using 1
    ext q
    let x := q .rv ∘ Sum.inl
    let y := q .rv ∘ Sum.inr
    change (∃ z : G.obj.carrier, z.val = x ∧ (fun _ : Fin 1 => t z) = y) ↔
      (x ∘ Fin.cast G.arity_eq.symm ∘ rvHead) ∈ I.labels ∧
      y ∘ rvHead (a := 0) (b := 1) = x ∘ Fin.cast G.arity_eq.symm ∘ rvHead ∘ sel ∧
      appendAssignments (appendAssignments (rvTupleAssignment (x ∘ Fin.cast G.arity_eq.symm ∘ rvHead))
        (rvTupleAssignment (x ∘ Fin.cast G.arity_eq.symm ∘ rvTail))) (rvTupleAssignment (y ∘ rvTail)) ∈ F
    have he : (rvTail (a := 0) (b := 1) : Fin 1 → Fin (0 + 1)) = id :=
      funext fun i => (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero i).symm
    rw [he, Function.comp_id]
    constructor
    · rintro ⟨z, hz, hy⟩
      rw [← hz, ← hy]
      exact ⟨G.index_mem z, funext fun i => i.elim0, hw' z⟩
    · rintro ⟨hp, _, hm⟩
      have ha := ((v _ hp).1 _).2 ⟨rvTupleAssignment y, hm⟩
      have hx := (G.carrier_iff (x ∘ Fin.cast G.arity_eq.symm)).mpr ⟨hp, ha⟩
      have hc : x ∈ G.obj.carrier := by
        convert hx using 1
        funext j
        exact congrArg x (Fin.ext rfl)
      let z : G.obj.carrier := ⟨x, hc⟩
      have eq := (v _ hp).2.1 _ _ _ (hw z) hm
      refine ⟨z, rfl, funext fun i => (congrFun (congrFun eq .rv) 0).trans ?_⟩
      exact congrArg y (Fin.fin_one_eq_zero i).symm
  refine ⟨⟨t, hgraph, ?_⟩, hw', ht⟩
  intro x
  cases annular with
  | false =>
    have hz : t x = 0 := ht x
    rw [hz, map_zero]
    exact zero_le_one
  | true => exact (ht x).2

@[expose] def castAperture {k l : ℕ} (e : k = l) {U : MuRVObject M₀ S k} (t : Aperture U) :
    Aperture (e ▸ U) := by
  subst l
  exact t

/-- Gluing commutes with an elementary blowup in a fiber coordinate. The local
output rows use the original tags followed by the multiplier and its tag. -/
theorem elementary_isomorphic (I₀ : RVAlgebraInputs S) {k : ℕ}
    {B : RelativeMuRVObjectScheme S (R h)} (H : GluedMuRVObject I B)
    (va : ∀ p ∈ I.labels, A.valid (rvTupleAssignment p))
    (vb : ∀ p ∈ I.labels, B.valid (rvTupleAssignment p))
    (da : A.labels.data.degree = k + 1) (db : B.labels.data.degree = k + 1)
    (ab : B.labels.data.arity = A.labels.data.arity + 2)
    (j : Fin (k + 1))
    (hj : FiniteDelete (d := d + k) ((congrArg (d + ·) da) ▸ G.obj) (Fin.natAdd d j))
    (t : Aperture G.obj)
    (s : ∀ p hp, Aperture (A.realize (rvTupleAssignment p) (va p hp)))
    (ht : ∀ p hp (x : (A.realize (rvTupleAssignment p) (va p hp)).carrier),
      t.point (G.point p x.val hp x.property) = (s p hp).point x)
    (hcar : ∀ p hp (w : Fin (A.labels.data.arity + 2) → RV),
      w ∘ Fin.cast ab ∈ (B.realize (rvTupleAssignment p) (vb p hp)).carrier ↔
        w ∈ blowupCarrier (A.realize (rvTupleAssignment p) (va p hp)) (s p hp))
    (hread : ∀ p hp (w : blowupCarrier (A.realize (rvTupleAssignment p) (va p hp)) (s p hp))
      (z : (B.realize (rvTupleAssignment p) (vb p hp)).carrier), z.val = w.val ∘ Fin.cast ab →
      let U := A.realize (rvTupleAssignment p) (va p hp)
      let V := B.realize (rvTupleAssignment p) (vb p hp)
      let x := blowupBase U (s p hp) w
      V.label z ∘ Fin.cast db.symm =
        Function.update (U.label x ∘ Fin.cast da.symm) j
          (w.val (Fin.natAdd A.labels.data.arity 0) * U.label x (Fin.cast da.symm j)) ∧
      V.form z = U.form x) :
    (elementaryBlowup (d := d + k) ((congrArg (d + ·) da) ▸ G.obj) (Fin.natAdd d j) hj
      (castAperture (congrArg (d + ·) da) t)).Isomorphic
      ((congrArg (d + ·) db) ▸ H.obj) := by
  obtain ⟨⟨⟨ak, a, atags, hatags⟩, agraph, hagraph, abnd⟩, aw, haw⟩ := A
  obtain ⟨⟨⟨bk, b, btags, hbtags⟩, bgraph, hbgraph, bbnd⟩, bw, hbw⟩ := B
  change ak = k + 1 at da
  change bk = k + 1 at db
  change b = a + 2 at ab
  subst ak bk b
  let U := G.obj
  let V := H.obj
  let W := elementaryBlowup (d := d + k) U (Fin.natAdd d j) hj t
  have ar : V.arity = W.arity := H.arity_eq.trans ((congrArg (· + 2) G.arity_eq).trans
    (Nat.add_assoc h a 2)).symm
  let base (w : Fin W.arity → RV) : Fin U.arity → RV := w ∘ Fin.castAdd 2
  let head (w : Fin W.arity → RV) : Fin h → RV := base w ∘ Fin.cast G.arity_eq.symm ∘ rvHead
  let tail (w : Fin W.arity → RV) : Fin a → RV := base w ∘ Fin.cast G.arity_eq.symm ∘ rvTail
  let row (w : Fin W.arity → RV) : Fin (a + 2) → RV :=
    Fin.append (tail w) ![w (Fin.natAdd U.arity 0), w (Fin.natAdd U.arity 1)]
  let A' (p : Fin h → RV) (hp : p ∈ I.labels) := RelativeMuRVObjectScheme.realize _ (rvTupleAssignment p) (va p hp)
  let B' (p : Fin h → RV) (hp : p ∈ I.labels) := RelativeMuRVObjectScheme.realize _ (rvTupleAssignment p) (vb p hp)
  have hrow (w : Fin W.arity → RV) :
      (w ∘ Fin.cast ar ∘ Fin.cast H.arity_eq.symm) ∘ rvTail = row w := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [show row w (Fin.castAdd 2 i) = tail w i from Fin.append_left _ _ _]
      exact congrArg w (Fin.ext rfl)
    · rw [show row w (Fin.natAdd a i) =
          (![w (Fin.natAdd U.arity 0), w (Fin.natAdd U.arity 1)] : Fin 2 → RV) i from
          Fin.append_right _ _ _]
      refine Fin.cases ?_ (fun q => ?_) i
      · apply congrArg w
        apply Fin.ext
        change h + (a + 0) = U.arity + 0
        rw [G.arity_eq, Nat.add_assoc]
      · rw [Fin.fin_one_eq_zero q]
        apply congrArg w
        apply Fin.ext
        change h + (a + 1) = U.arity + 1
        rw [G.arity_eq, Nat.add_assoc]
  have hhead (w : Fin W.arity → RV) :
      (w ∘ Fin.cast ar ∘ Fin.cast H.arity_eq.symm) ∘ rvHead = head w :=
    funext fun i => congrArg w (Fin.ext rfl)
  have hbase (w : Fin W.arity → RV) (hp : head w ∈ I.labels) (x : (A' (head w) hp).carrier)
      (hx : x.val = tail w) : (G.point (head w) x.val hp x.property).val = base w := by
    change concatRV (X := Z) (head w) x.val ∘ Fin.cast G.arity_eq = base w
    rw [hx]
    have he := concatRV_split (X := Z) (a := h) (b := a) (base w ∘ Fin.cast G.arity_eq.symm)
    change concatRV (X := Z) (head w) (tail w) = _ at he
    exact (congrArg (· ∘ Fin.cast G.arity_eq) he).trans
      (funext fun i => congrArg (base w) (Fin.ext rfl))
  have hlocal (w : Fin W.arity → RV) :
      w ∈ W.carrier ↔ ∃ hp : head w ∈ I.labels,
        row w ∈ blowupCarrier (A' (head w) hp) (s (head w) hp) := by
    constructor
    · intro hw
      let x := blowupBase U t ⟨w, hw⟩
      have hx : x.val = base w := blowupBase_val U t ⟨w, hw⟩
      have hi : G.index x = head w := congrArg (fun u : Fin U.arity → RV =>
        u ∘ Fin.cast G.arity_eq.symm ∘ rvHead) hx
      have hu : G.tail x = tail w := congrArg (fun u : Fin U.arity → RV =>
        u ∘ Fin.cast G.arity_eq.symm ∘ rvTail) hx
      have hp : head w ∈ I.labels := hi ▸ G.index_mem x
      have htx : appendAssignments (rvTupleAssignment (head w)) (rvTupleAssignment (tail w)) ∈ atags :=
        hi ▸ hu ▸ G.tail_mem x
      let z : (A' (head w) hp).carrier := ⟨tail w, htx⟩
      have hz : G.point (head w) z.val hp z.property = x := Subtype.ext ((hbase w hp z rfl).trans hx.symm)
      refine ⟨hp, z, funext fun i => (Fin.append_left _ _ i).symm, ?_⟩
      rw [← ht, hz]
      change (row w (Fin.natAdd a 0), row w (Fin.natAdd a 1)) ∈ multiplierSet O (t.point x)
      simp only [row, Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hw.choose_spec.2
    · rintro ⟨hp, x, hx, hs⟩
      have he : x.val = tail w := hx.trans (funext fun i => Fin.append_left _ _ i)
      refine ⟨G.point (head w) x.val hp x.property, hbase w hp x he, ?_⟩
      rw [ht]
      change (row w (Fin.natAdd a 0), row w (Fin.natAdd a 1)) ∈
        multiplierSet O ((s (head w) hp).point x) at hs
      simpa only [row, Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one] using hs
  have hm (w : Fin W.arity → RV) : w ∈ W.carrier ↔ w ∘ finCongr ar ∈ V.carrier := by
    have hc : (w ∘ Fin.cast ar ∘ Fin.cast H.arity_eq.symm) ∘ Fin.cast H.arity_eq =
        w ∘ finCongr ar := funext fun i => congrArg w (Fin.ext rfl)
    rw [← hc, H.carrier_iff, hlocal]
    change (_ ↔ (w ∘ Fin.cast ar ∘ Fin.cast H.arity_eq.symm) ∘ rvHead ∈ I.labels ∧
      appendAssignments (rvTupleAssignment ((w ∘ Fin.cast ar ∘ Fin.cast H.arity_eq.symm) ∘ rvHead))
        (rvTupleAssignment ((w ∘ Fin.cast ar ∘ Fin.cast H.arity_eq.symm) ∘ rvTail)) ∈ btags)
    rw [hhead, hrow]
    exact ⟨fun ⟨hp, hw⟩ => ⟨hp, (hcar _ hp _).mpr hw⟩,
      fun ⟨hp, hw⟩ => ⟨hp, (hcar _ hp _).mp hw⟩⟩
  have eq (w : W.carrier) :
      let z : V.carrier := ⟨w.val ∘ finCongr ar, (hm _).mp w.property⟩
      V.label z = W.label w ∧ V.form z = W.form w := by
    let z : V.carrier := ⟨w.val ∘ finCongr ar, (hm _).mp w.property⟩
    let x := blowupBase U t w
    have hx : x.val = base w.val := blowupBase_val U t w
    obtain ⟨hp, hw⟩ := (hlocal w.val).mp w.property
    let wr : blowupCarrier (A' (head w.val) hp) (s (head w.val) hp) := ⟨row w.val, hw⟩
    let xr := blowupBase (A' (head w.val) hp) (s (head w.val) hp) wr
    have her : xr.val = tail w.val := (blowupBase_val _ _ wr).trans
      (funext fun i => Fin.append_left _ _ i)
    have hxr : G.point (head w.val) xr.val hp xr.property = x :=
      Subtype.ext ((hbase w.val hp xr her).trans hx.symm)
    have hzi : H.index z = head w.val := hhead w.val
    have hzt : H.tail z = row w.val := hrow w.val
    have hxi : G.index x = head w.val := congrArg (fun u : Fin U.arity → RV =>
      u ∘ Fin.cast G.arity_eq.symm ∘ rvHead) hx
    have srcLabel : U.label x ∘ rvTail (a := d) = (A' (head w.val) hp).label xr :=
      hxr ▸ G.label_at_point (head w.val) hp (va _ hp) xr
    have srcForm : U.form x = (A' (head w.val) hp).form xr :=
      hxr ▸ G.form_at_point (head w.val) hp (va _ hp) xr
    let zr : (B' (head w.val) hp).carrier := ⟨row w.val, (hcar _ hp _).mpr hw⟩
    have hzr : H.point (head w.val) zr.val hp zr.property = z :=
      H.point_injective ((H.index_point ..).trans hzi.symm) ((H.tail_point ..).trans hzt.symm)
    have dstLabel : V.label z ∘ rvTail (a := d) = (B' (head w.val) hp).label zr :=
      hzr ▸ H.label_at_point (head w.val) hp (vb _ hp) zr
    have dstForm : V.form z = (B' (head w.val) hp).form zr :=
      hzr ▸ H.form_at_point (head w.val) hp (vb _ hp) zr
    have hr := hread (head w.val) hp wr zr rfl
    change (B' (head w.val) hp).label zr = Function.update ((A' (head w.val) hp).label xr) j
      (row w.val (Fin.natAdd a 0) * (A' (head w.val) hp).label xr j) ∧
        (B' (head w.val) hp).form zr = (A' (head w.val) hp).form xr at hr
    have hU : U.label x = combine (head w.val ∘ I.select) (U.label x ∘ rvTail (a := d)) := by
      have he := G.label_index x
      rw [hxi] at he
      exact (combine_split _).symm.trans (congrArg (fun f => combine f _) he)
    have hV : V.label z = combine (head w.val ∘ I.select) (V.label z ∘ rvTail (a := d)) := by
      have he := H.label_index z
      rw [hzi] at he
      exact (combine_split _).symm.trans (congrArg (fun f => combine f _) he)
    have hl := (elementaryBlowup_retains_labels (U := U) hj t w hU).1
    refine ⟨?_, dstForm.trans (hr.2.trans srcForm.symm)⟩
    change V.label z = (elementaryBlowup U (Fin.natAdd d j) hj t).label w
    rw [hV, hl, dstLabel, hr.1, srcLabel]
    simp only [row, Fin.append_right, Matrix.cons_val_zero]
  refine MuRVObject.isomorphic_of_reindex I₀.laws I₀.sat W V (finCongr ar) hm 1
    (fun w => (eq w).1) (fun w => ?_)
  rw [residueRV_sign_one, mul_one (M := RV)]
  exact (eq w).2.symm

end GluedMuRVObject

/-- A blowup step between isomorphism classes. -/
@[expose] def MuRVClassStep (k : ℕ) (a b : (muRV M₀ S).LevelPlus k) : Prop :=
  ∃ U V, (muRV M₀ S).lpcls U = a ∧ (muRV M₀ S).lpcls V = b ∧ BlowupStep U V

/-- An annular blowup step between isomorphism classes. -/
@[expose] def MuRVDbClassStep (k : ℕ) (a b : (muRVdb M₀ S).LevelPlus k) : Prop :=
  ∃ U V, (muRVdb M₀ S).lpcls U = a ∧ (muRVdb M₀ S).lpcls V = b ∧ DbBlowupStep U V

/-- A family of glued centers can be blown up simultaneously, retaining the complementary row. -/
theorem glued_blowupClassStep (I : RVAlgebraInputs S) {d n : ℕ}
    (rest : MuRVObject M₀ S (d + 1)) (A : Fin n → MuRVObject M₀ S (d + 1))
    (j : Fin n → Fin (d + 1)) (hj : ∀ i, FiniteDelete (A i) (j i))
    (t : ∀ i, Aperture (A i)) (ht : ∀ i x, (t i).point x = 0) :
    MuRVClassStep (d + 1)
      ((muRV M₀ S).lpcls rest + ∑ i, (muRV M₀ S).lpcls (A i))
      ((muRV M₀ S).lpcls rest + ∑ i, (muRV M₀ S).lpcls (elementaryBlowup (A i) (j i) (hj i) (t i))) := by
  let D := BlowupData.ofFamily I rest A j hj t
  refine ⟨tagSum (Fin.cons rest A), D.result, ?_, ?_, ⟨D, ht, rfl⟩⟩
  · rw [lpcls_tagSum I, Fin.sum_univ_succ]
    rfl
  · rw [D.result_lpcls I, GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S)
      (BlowupData.remaining_ofFamily I rest A j hj t)]
    rfl

/-- Annular centers with bounded sources and outputs yield an annular class step. -/
theorem glued_blowupDbClassStep (I : RVAlgebraInputs S) {d n : ℕ}
    (rest : (muRVdb M₀ S).Obj (d + 1)) (A : Fin n → (muRVdb M₀ S).Obj (d + 1))
    (j : Fin n → Fin (d + 1)) (hj : ∀ i, FiniteDelete (A i).1 (j i))
    (t : ∀ i, Aperture (A i).1) (ht : ∀ i, (t i).IsAnnular)
    (hb : ∀ i, (elementaryBlowup (A i).1 (j i) (hj i) (t i)).IsDoublyBounded) :
    MuRVDbClassStep (d + 1)
      ((muRVdb M₀ S).lpcls rest + ∑ i, (muRVdb M₀ S).lpcls (A i))
      ((muRVdb M₀ S).lpcls rest + ∑ i,
        (muRVdb M₀ S).lpcls ⟨elementaryBlowup (A i).1 (j i) (hj i) (t i), hb i⟩) := by
  let F : Fin (n + 1) → (muRVdb M₀ S).Obj (d + 1) := Fin.cons rest A
  let U := tagSum (Fin.cons rest.1 fun i => (A i).1)
  have hF : (fun i => (F i).1) = Fin.cons rest.1 (fun i => (A i).1) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hU : U.IsDoublyBounded := by
    exact Eq.mp (congrArg (fun f : Fin (n + 1) → MuRVObject M₀ S (d + 1) =>
      (tagSum f).IsDoublyBounded) hF) (tagSum_isDoublyBounded (fun i => (F i).2))
  let X : (muRVdb M₀ S).Obj (d + 1) := ⟨U, hU⟩
  let D : BlowupData X.1 := BlowupData.ofFamily I rest.1 (fun i => (A i).1) j hj t
  have hD : D.IsAnnular := fun i => ⟨ht i, (A i).2⟩
  have hY : D.result.IsDoublyBounded := by
    apply tagSum_isDoublyBounded
    exact Fin.cases (D.remainingDb (U := X)).2 hb
  let Y : (muRVdb M₀ S).Obj (d + 1) := ⟨D.result, hY⟩
  refine ⟨X, Y, ?_, ?_, ⟨D, hD, rfl⟩⟩
  · have e : X = ⟨tagSum (fun i => (F i).1), tagSum_isDoublyBounded (fun i => (F i).2)⟩ :=
      Subtype.ext (congrArg tagSum hF).symm
    rw [e, lpcls_tagSum_db I F, Fin.sum_univ_succ]
    rfl
  · have hr : (muRVdb M₀ S).Iso (D.remainingDb (U := X)) rest :=
      BlowupData.remaining_ofFamily I rest.1 (fun i => (A i).1) j hj t
    rw [D.result_lpcls_db I (V := Y) rfl, GradedScissors.lpcls_eq_of_iso hr]
    rfl

/-- Common class paths give common measured blowups. -/
theorem isp_of_glued_class_paths (I : RVAlgebraInputs S) {k : ℕ} {U V : MuRVObject M₀ S k}
    (h : CommonBlowup (MuRVClassStep k) ((muRV M₀ S).lpcls U) ((muRV M₀ S).lpcls V)) :
    Isp U V :=
  (isp_iff_common I U V).mpr h

/-- Common annular class paths give common doubly bounded measured blowups. -/
theorem ispDb_of_glued_class_paths (I : RVAlgebraInputs S) {k : ℕ} {U V : (muRVdb M₀ S).Obj k}
    (h : CommonBlowup (MuRVDbClassStep k) ((muRVdb M₀ S).lpcls U) ((muRVdb M₀ S).lpcls V)) :
    IspDb U V :=
  (ispDb_iff_common I U V).mpr h

end

/-! ### Tagged sums of measured rows over a retained RV index -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "RV" => RV0 O
local notation "R" n => RVVariables (Fin n)

namespace GluedMuRVObject

variable {h d : ℕ} {I : MuRVIndex S h d} {A : RelativeMuRVObjectScheme S (R h)}
  (G : GluedMuRVObject I A)

@[expose] def locus (D : Set (SortedAssignment Z (SumVariables (R h) (R A.labels.data.arity)))) :
    Set (Fin G.obj.arity → RV) :=
  G.obj.carrier ∩ (fun x => x ∘ Fin.cast G.arity_eq.symm) ⁻¹' gluedRVTags I.labels D

theorem locus_definable {D : Set (SortedAssignment Z (SumVariables (R h) (R A.labels.data.arity)))}
    (hD : SortedDefinableOver M₀ S.carrier D) : isRVSet M₀ S (G.locus D) :=
  G.obj.definable.inter (isRVSet_precomp (Fin.cast G.arity_eq.symm) (gluedRVTags_definable I.definable hD))

/-- Restriction commutes with gluing a named locus over the retained index. -/
@[expose] def restrict {D : Set (SortedAssignment Z (SumVariables (R h) (R A.labels.data.arity)))}
    (hD : SortedDefinableOver M₀ S.carrier D) : GluedMuRVObject I (A.restrict hD) where
  obj := G.obj.restrict (G.locus D) (G.locus_definable hD) inter_subset_left
  arity_eq := G.arity_eq
  carrier_iff x := by
    have eq : (x ∘ Fin.cast G.arity_eq) ∘ Fin.cast G.arity_eq.symm = x :=
      funext fun i => congrArg x (Fin.ext rfl)
    change (x ∘ Fin.cast G.arity_eq ∈ G.obj.carrier ∧
      (x ∘ Fin.cast G.arity_eq) ∘ Fin.cast G.arity_eq.symm ∈ gluedRVTags I.labels D) ↔
      x ∈ gluedRVTags I.labels (A.labels.data.tags ∩ D)
    rw [eq]
    refine (and_congr (G.carrier_iff x) Iff.rfl).trans ?_
    exact ⟨fun ⟨⟨hp, hA⟩, _, hCut⟩ => ⟨hp, hA, hCut⟩,
      fun ⟨hp, hA, hCut⟩ => ⟨⟨hp, hA⟩, hp, hCut⟩⟩
  label_mem x := by
    let y : G.obj.carrier := ⟨x.val, x.property.1⟩
    exact ⟨(G.label_mem y).1, (G.label_mem y).2.1, (G.label_mem y).2.2, x.property.2.2⟩
  form_mem x := by
    let y : G.obj.carrier := ⟨x.val, x.property.1⟩
    exact ⟨G.form_mem y, x.property.2.2⟩

end GluedMuRVObject

private theorem regraded_glue_spec {h d k : ℕ} {I : MuRVIndex S h d}
    {A : RelativeMuRVObjectScheme S (R h)} (G : GluedMuRVObject I A)
    (e : A.labels.data.degree = k) :
    let U : MuRVObject M₀ S (d + k) := (congrArg (d + ·) e) ▸ G.obj
    ∃ a : U.arity = h + A.labels.data.arity,
      (∀ x, x ∘ Fin.cast a ∈ U.carrier ↔ x ∈ gluedRVTags I.labels A.labels.data.tags) ∧
      (∀ x : U.carrier, let w := x.val ∘ Fin.cast a.symm
        U.label x ∘ rvHead (b := k) = (w ∘ rvHead) ∘ I.select ∧
        appendAssignments (appendAssignments (rvTupleAssignment (w ∘ rvHead))
          (rvTupleAssignment (w ∘ rvTail))) (rvTupleAssignment (U.label x ∘ rvTail ∘ Fin.cast e))
          ∈ A.labels.graph) ∧
      ∀ x : U.carrier, let w := x.val ∘ Fin.cast a.symm
        appendAssignments (appendAssignments (rvTupleAssignment (w ∘ rvHead))
          (rvTupleAssignment (w ∘ rvTail))) (rvTupleAssignment (fun _ : Fin 1 => U.form x)) ∈ A.weights := by
  subst k
  exact ⟨G.arity_eq, G.carrier_iff, fun x => ⟨G.label_index x, G.label_tail_mem x⟩, G.form_mem⟩

namespace RelativeMuRVTagSum

variable {h d k n : ℕ} (A : Fin n → RelativeMuRVObjectScheme S (R h))
  (degs : ∀ i, (A i).labels.data.degree = k)

private theorem exists_pad (i : Fin n) (a : Fin (A i).labels.data.arity → RV) :
    ∃ r ∈ padding A i, r ∘ baseCoord A i = a := by
  let f (j : Fin (maxArity A)) : RV := if hj : j.val < (A i).labels.data.arity then a ⟨j, hj⟩ else 0
  let r := Fin.append f (tagSum.tagValue i)
  refine ⟨r, ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    simp only [r, Fin.append_left, f, dite_eq_right (not_lt_of_ge hj)]
  · intro j
    simp only [r, Fin.append_right]
  · funext j
    simp only [r, baseCoord, Function.comp_apply, Fin.append_left, f]
    exact dite_eq_left j.isLt

/-- Gluing the named tagged sum gives the tagged sum of the glued measured summands. -/
theorem glued_isomorphic_tagSum (alg : RVAlgebraInputs S) {I : MuRVIndex S h d} {bound : ℕ}
    (H : GluedMuRVObject I (scheme A degs bound)) (G : ∀ i, GluedMuRVObject I (A i))
    (v : ∀ i p, p ∈ I.labels → (A i).valid (rvTupleAssignment p)) :
    H.obj.Isomorphic (tagSum (fun i => (congrArg (d + ·) (degs i)) ▸ (G i).obj)) := by
  let U := H.obj
  let F (i : Fin n) : MuRVObject M₀ S (d + k) := (congrArg (d + ·) (degs i)) ▸ (G i).obj
  let e (i : Fin n) := (regraded_glue_spec (G i) (degs i)).choose
  have hdata (i : Fin n) := (regraded_glue_spec (G i) (degs i)).choose_spec
  let Q (i : Fin n) : Set (Fin U.arity → RV) :=
    U.carrier ∩ {x | x ∘ Fin.cast H.arity_eq.symm ∘ rvTail ∈ padding A i}
  have qdef (i : Fin n) : isRVSet M₀ S (Q i) :=
    U.definable.inter (isRVSet_precomp (Fin.cast H.arity_eq.symm ∘ rvTail) (padding_definable A i))
  have qdisj : Pairwise fun i j => Disjoint (Q i) (Q j) :=
    fun _ _ hn => disjoint_left.mpr fun _ hx hy => hn (padding_unique A hx.2 hy.2)
  have htag (x : U.carrier) :
      ∃ i, H.tail x ∈ padding A i ∧
        appendAssignments (rvTupleAssignment (H.index x))
          (rvTupleAssignment (H.tail x ∘ baseCoord A i)) ∈ (A i).labels.data.tags :=
    (mem_tags_iff A _ _).mp (H.tail_mem x)
  have qcover : ⋃ i, Q i = U.carrier := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨i, hi, _⟩ := htag ⟨x, hx⟩
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  apply isomorphic_tagSum_of_partition alg U F Q qdef qdisj qcover
  intro i
  let U' := U.restrict (Q i) (qdef i) (qcover ▸ subset_iUnion Q i)
  let c : Fin (h + (A i).labels.data.arity) → Fin (h + (maxArity A + n)) :=
    Fin.addCases (rvHead (b := maxArity A + n)) (rvTail (a := h) ∘ baseCoord A i)
  let proj : Fin (F i).arity → Fin U.arity :=
    Fin.cast H.arity_eq.symm ∘ c ∘ Fin.cast (e i)
  let g (x : U'.carrier) : U.carrier := ⟨x.val, x.property.1⟩
  have gpad (x : U'.carrier) : H.tail (g x) ∈ padding A i := x.property.2
  have coord (x : U'.carrier) : x.val ∘ Fin.cast H.arity_eq.symm ∘ c =
      concatRV (X := Z) (H.index (g x)) (H.tail (g x) ∘ baseCoord A i) := by
    funext j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · have he : c (Fin.castAdd (A i).labels.data.arity a) = rvHead (b := maxArity A + n) a :=
        Fin.addCases_left a
      change x.val (Fin.cast H.arity_eq.symm (c (Fin.castAdd (A i).labels.data.arity a))) = _
      rw [he]
      exact (congrFun (concatRV_head (X := Z) (H.index (g x)) (H.tail (g x) ∘ baseCoord A i)) a).symm
    · have he : c (Fin.natAdd h a) = rvTail (a := h) (baseCoord A i a) :=
        Fin.addCases_right a
      change x.val (Fin.cast H.arity_eq.symm (c (Fin.natAdd h a))) = _
      rw [he]
      exact (congrFun (concatRV_tail (X := Z) (H.index (g x)) (H.tail (g x) ∘ baseCoord A i)) a).symm
  have proj_mem (x : U'.carrier) : x.val ∘ proj ∈ (F i).carrier := by
    obtain ⟨j, hj, h⟩ := htag (g x)
    have he : j = i := padding_unique A hj (gpad x)
    subst j
    have hm : x.val ∘ Fin.cast H.arity_eq.symm ∘ c ∈ gluedRVTags I.labels (A i).labels.data.tags := by
      rw [coord x]
      refine ⟨?_, ?_⟩
      · exact (concatRV_head (X := Z) (H.index (g x)) (H.tail (g x) ∘ baseCoord A i)).symm ▸
          H.index_mem (g x)
      · have hh := concatRV_head (X := Z) (H.index (g x)) (H.tail (g x) ∘ baseCoord A i)
        have ht := concatRV_tail (X := Z) (H.index (g x)) (H.tail (g x) ∘ baseCoord A i)
        exact hh.symm ▸ ht.symm ▸ h
    exact ((hdata i).1 _).mpr hm
  let f (x : U'.carrier) : (F i).carrier := ⟨x.val ∘ proj, proj_mem x⟩
  have flat_f (x : U'.carrier) : (f x).val ∘ Fin.cast (e i).symm =
      concatRV (X := Z) (H.index (g x)) (H.tail (g x) ∘ baseCoord A i) := by
    exact (funext fun j => congrArg x.val (Fin.ext rfl) :
      (f x).val ∘ Fin.cast (e i).symm = x.val ∘ Fin.cast H.arity_eq.symm ∘ c).trans (coord x)
  have inj : Function.Injective f := by
    intro x y he
    have eflat := (flat_f x).symm.trans ((congrArg (fun z : (F i).carrier => z.val ∘ Fin.cast
      (e i).symm) he).trans (flat_f y))
    have ehead : H.index (g x) = H.index (g y) := by
      simpa only [concatRV_head] using congrArg (fun z => z ∘ rvHead (b := (A i).labels.data.arity)) eflat
    have etail : H.tail (g x) ∘ baseCoord A i = H.tail (g y) ∘ baseCoord A i := by
      simpa only [concatRV_tail] using congrArg (fun z => z ∘ rvTail (a := h)) eflat
    have ee := H.point_injective ehead (baseCoord_injective_on_padding A i (gpad x) (gpad y) etail)
    exact Subtype.ext (congrArg (fun z : U.carrier => z.val) ee)
  have surj : Function.Surjective f := by
    intro y
    let w := y.val ∘ Fin.cast (e i).symm
    have hmem : w ∈ gluedRVTags I.labels (A i).labels.data.tags := ((hdata i).1 w).mp (by
      convert y.property using 1
      funext j
      exact congrArg y.val (Fin.ext rfl))
    let p : Fin h → RV := w ∘ rvHead
    let a : Fin (A i).labels.data.arity → RV := w ∘ rvTail
    obtain ⟨r, hr, ha⟩ := exists_pad A i a
    have htag' : appendAssignments (rvTupleAssignment p) (rvTupleAssignment r) ∈
        (scheme A degs bound).labels.data.tags :=
      (mem_tags_iff A _ _).mpr ⟨i, hr, ha.symm ▸ hmem.2⟩
    let z := H.point p r hmem.1 htag'
    let x : U'.carrier := ⟨z.val, z.property, by
      change H.tail z ∈ padding A i
      exact (H.tail_point p r hmem.1 htag').symm ▸ hr⟩
    have gx : g x = z := rfl
    have hx := flat_f x
    rw [gx, H.index_point p r hmem.1 htag', H.tail_point p r hmem.1 htag'] at hx
    have he := hx.trans ((congrArg (concatRV (X := Z) p) ha).trans (concatRV_split (X := Z) w))
    refine ⟨x, Subtype.ext (funext fun j => ?_)⟩
    exact congrFun he (Fin.cast (e i) j)
  let E : U'.carrier ≃ (F i).carrier := Equiv.ofBijective f ⟨inj, surj⟩
  have hgraph := rvGraph_comp_coords (fun x : U'.carrier => x.val)
    (definable_identity_label M₀ S U'.definable) proj
  refine rvHom_of_perm alg.laws alg.sat U' (F i) E hgraph 1 (fun x => ?_) (fun x => ?_)
  · change (F i).label (f x) = U.label (g x)
    have hd := (hdata i).2.1 (f x)
    have hl := H.label_tail_mem (g x)
    obtain ⟨j, hp, hl⟩ := (mem_labels_iff A degs _ _ _).mp hl
    have eq : j = i := padding_unique A hp (gpad x)
    subst j
    have h₁ : (F i).label (f x) ∘ rvHead (b := k) =
        U.label (g x) ∘ rvHead (b := k) := by
      have hh := hd.1
      rw [flat_f, concatRV_head] at hh
      exact hh.trans (H.label_index (g x)).symm
    have h₂ : (F i).label (f x) ∘ rvTail (a := d) =
        U.label (g x) ∘ rvTail (a := d) := by
      have hg := hd.2
      rw [flat_f, concatRV_head, concatRV_tail] at hg
      have he := (v i _ (H.index_mem (g x))).1.2.1 _ _ _ hg hl
      funext j
      exact congrFun (congrFun he .rv) (Fin.cast (degs i).symm j)
    exact (concatRV_split (X := Z) _).symm.trans
      ((congrArg₂ (concatRV (X := Z)) h₁ h₂).trans (concatRV_split (X := Z) _))
  · rw [residueRV_sign_one, mul_one (M := RV)]
    change U.form (g x) = (F i).form (f x)
    have hw := (hdata i).2.2 (f x)
    dsimp only at hw
    rw [flat_f, concatRV_head, concatRV_tail] at hw
    have hf := H.form_mem (g x)
    obtain ⟨j, hp, hf⟩ := (mem_forms_iff A _ _ _).mp hf
    have eq : j = i := padding_unique A hp (gpad x)
    subst j
    have he := (v i _ (H.index_mem (g x))).2.2.1 _ _ _ hf hw
    exact congrFun (congrFun he .rv) 0

end RelativeMuRVTagSum

end

/-! ### The underlying equivalence of a measured isomorphism glued over retained indices -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set Topology
open scoped IntegrationTCVF.Section3

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "RV" => RV0 O
local notation "R" n => RVVariables (Fin n)

namespace RelativeMuRVIsomorphismScheme

variable {h d k : ℕ} {J : MuRVIndex S h d} {A B : RelativeMuRVObjectScheme S (R h)}

/-- A bijection of each named fiber gives a definable equivalence that preserves the full index. -/
theorem exists_gluedEquiv (F : RelativeMuRVIsomorphismScheme A B k)
    (G : GluedMuRVObject J A) (H : GluedMuRVObject J B)
    (vF : ∀ p ∈ J.labels, F.valid (rvTupleAssignment p))
    (vA : ∀ p ∈ J.labels, A.valid (rvTupleAssignment p))
    (vB : ∀ p ∈ J.labels, B.valid (rvTupleAssignment p)) :
    ∃ e : G.obj.carrier ≃ H.obj.carrier,
      SortedDefinableOver M₀ S.carrier
        (rvGraph (X := Z) fun x : G.obj.carrier => (e x).val) ∧
      ∀ x y, e x = y ↔ H.index y = G.index x ∧
        appendAssignments (appendAssignments (rvTupleAssignment (G.index x))
          (rvTupleAssignment (G.tail x))) (rvTupleAssignment (H.tail y)) ∈ F.graph := by
  let E (p : Fin h → RV) (hp : p ∈ J.labels) :=
    F.fiberEquiv (rvTupleAssignment p) (vF p hp) (vA p hp) (vB p hp)
  let f (x : G.obj.carrier) : H.obj.carrier :=
    let p := G.index x
    let hp := G.index_mem x
    let y := E p hp (G.fiberPoint vA x)
    H.point p y.val hp y.property
  have key (x : G.obj.carrier) (y : H.obj.carrier) :
      f x = y ↔ H.index y = G.index x ∧
        appendAssignments (appendAssignments (rvTupleAssignment (G.index x))
          (rvTupleAssignment (G.tail x))) (rvTupleAssignment (H.tail y)) ∈ F.graph := by
    let p := G.index x
    let hp := G.index_mem x
    let z := E p hp (G.fiberPoint vA x)
    have hi : H.index (f x) = p := H.index_point _ _ _ _
    have hz : H.tail (f x) = z.val := H.tail_point _ _ _ _
    have hmatch := F.fiberEquiv_graph (rvTupleAssignment p) (vF p hp) (vA p hp) (vB p hp)
      (G.fiberPoint vA x) (H.tail y)
    change _ ↔ H.index y = p ∧ _
    exact ⟨fun eq => ⟨eq ▸ hi, hmatch.mpr (hz.symm.trans (congrArg H.tail eq))⟩,
      fun ⟨hq, hg⟩ => H.point_injective (hi.trans hq.symm) (hz.trans (hmatch.mp hg))⟩
  have hinj : Function.Injective f := by
    intro x x' he
    obtain ⟨hi, hgraph⟩ := (key x (f x')).mp he
    obtain ⟨hi', hgraph'⟩ := (key x' (f x')).mp rfl
    have hp : G.index x = G.index x' := hi.symm.trans hi'
    apply G.point_injective hp
    rw [hp] at hgraph
    exact congrFun ((vF _ (G.index_mem x')).2.1.2.2.2 _ _ _ hgraph hgraph') .rv
  have hsurj : Function.Surjective f := by
    intro y
    let p := H.index y
    let hp := H.index_mem y
    let b : SortedAssignment Z (R B.labels.data.arity) := rvTupleAssignment (H.tail y)
    obtain ⟨a, ha⟩ := ((vF p hp).2.1.2.1 b).mp (H.tail_mem y)
    have hA' := ((vF p hp).2.1.1 a).mpr ⟨b, ha⟩
    rw [← rvTuple_eta a] at hA' ha
    refine ⟨G.point p (a .rv) hp hA', (key _ _).mpr ?_⟩
    rw [G.index_point, G.tail_point]
    exact ⟨rfl, ha⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨e, ?_, key⟩
  let ren : ∀ s, RVVariables (Fin (h + A.labels.data.arity) ⊕ Fin (h + B.labels.data.arity)) s →
      RVVariables (Fin G.obj.arity ⊕ Fin H.obj.arity) s
    | .vf => id
    | .rv => Sum.map (Fin.cast G.arity_eq.symm) (Fin.cast H.arity_eq.symm)
  convert (gluedRVGraph_definable (id : Fin h → Fin h) J.definable F.graph_definable).pullback_relabel
    ren using 1
  ext q
  let x := q .rv ∘ Sum.inl
  let y := q .rv ∘ Sum.inr
  let xx := x ∘ Fin.cast G.arity_eq.symm
  let yy := y ∘ Fin.cast H.arity_eq.symm
  change (∃ a : G.obj.carrier, a.val = x ∧ (e a).val = y) ↔
    (xx ∘ rvHead) ∈ J.labels ∧ (yy ∘ rvHead) = (xx ∘ rvHead) ∘ id ∧
    appendAssignments (appendAssignments (rvTupleAssignment (xx ∘ rvHead))
      (rvTupleAssignment (xx ∘ rvTail))) (rvTupleAssignment (yy ∘ rvTail)) ∈ F.graph
  constructor
  · rintro ⟨a, ha, hb⟩
    have ha' : x = a.val := ha.symm
    have hb' : y = (e a).val := hb.symm
    obtain ⟨hi, hgraph⟩ := (key a (e a)).mp rfl
    dsimp only [xx, yy]
    rw [ha', hb']
    exact ⟨G.index_mem a, hi, hgraph⟩
  · rintro ⟨hi, he, hg⟩
    let p := xx ∘ rvHead (b := A.labels.data.arity)
    let a := xx ∘ rvTail (a := h)
    let b := yy ∘ rvTail (a := h)
    have hb : appendAssignments (rvTupleAssignment p) (rvTupleAssignment b) ∈ B.labels.data.tags :=
      ((vF p hi).2.1.2.1 (rvTupleAssignment b)).mpr ⟨rvTupleAssignment a, hg⟩
    have ha : appendAssignments (rvTupleAssignment p) (rvTupleAssignment a) ∈ A.labels.data.tags :=
      ((vF p hi).2.1.1 (rvTupleAssignment a)).mpr ⟨rvTupleAssignment b, hg⟩
    let x' := G.point p a hi ha
    let y' := H.point p b hi hb
    have hxy : e x' = y' := (key _ _).mpr (by
      rw [G.index_point, H.index_point, G.tail_point, H.tail_point]
      exact ⟨rfl, hg⟩)
    refine ⟨x', ?_, ?_⟩
    · change concatRV (X := Z) p a ∘ Fin.cast G.arity_eq = x
      rw [concatRV_split]
      funext i
      exact congrArg x (Fin.ext rfl)
    · rw [hxy]
      change concatRV (X := Z) p b ∘ Fin.cast H.arity_eq = y
      rw [← show yy ∘ rvHead (b := B.labels.data.arity) = p from he, concatRV_split]
      funext i
      exact congrArg y (Fin.ext rfl)

/-- Glue a measured isomorphism scheme when the retained labels distinguish its indices. -/
theorem glued_isomorphic (F : RelativeMuRVIsomorphismScheme A B k)
    (I : RVAlgebraInputs S) (G : GluedMuRVObject J A) (H : GluedMuRVObject J B)
    (inj : Set.InjOn (fun t => t ∘ J.select) J.labels)
    (vF : ∀ p ∈ J.labels, F.valid (rvTupleAssignment p))
    (vA : ∀ p ∈ J.labels, A.valid (rvTupleAssignment p))
    (vB : ∀ p ∈ J.labels, B.valid (rvTupleAssignment p))
    (small : ∀ p (hp : p ∈ J.labels), let X := A.realize (rvTupleAssignment p) (vA p hp)
      interior {a | ∃ x : X.carrier, appendRVAssignment (rvTupleAssignment p)
        (x.val ∘ Fin.cast F.source_arity) ∈ F.weight.exceptional ∧ X.label x = a} = ∅) :
    ((congrArg (d + ·) F.left_degree) ▸ G.obj).Isomorphic
      ((congrArg (d + ·) F.right_degree) ▸ H.obj) := by
  obtain ⟨⟨⟨aDegree, aArity, aTags, defATags⟩, aLabel, defALabel, aBound⟩, aForm, defAForm⟩ := A
  obtain ⟨⟨⟨bDegree, bArity, bTags, defBTags⟩, bLabel, defBLabel, bBound⟩, bForm, defBForm⟩ := B
  have ha : aDegree = k := F.left_degree
  have hb : bDegree = k := F.right_degree
  subst aDegree bDegree
  let A : RelativeMuRVObjectScheme S (R h) :=
    ⟨⟨⟨k, aArity, aTags, defATags⟩, aLabel, defALabel, aBound⟩, aForm, defAForm⟩
  let B : RelativeMuRVObjectScheme S (R h) :=
    ⟨⟨⟨k, bArity, bTags, defBTags⟩, bLabel, defBLabel, bBound⟩, bForm, defBForm⟩
  change G.obj.Isomorphic H.obj
  obtain ⟨e, he, eval⟩ := F.exists_gluedEquiv G H vF vA vB
  let t (x : G.obj.carrier) := G.index x ∘ J.select
  let u (x : G.obj.carrier) : Fin k → RV := G.obj.label x ∘ rvTail (a := d)
  let v (x : G.obj.carrier) : Fin k → RV := H.obj.label (e x) ∘ rvTail (a := d)
  have keep (x : G.obj.carrier) : H.index (e x) = G.index x := ((eval x (e x)).mp rfl).1
  have hu (x : G.obj.carrier) : G.obj.label x = combine (t x) (u x) :=
    (combine_split _).symm.trans (congrArg (fun q => combine q (u x)) (G.label_index x))
  have hv (x : G.obj.carrier) : H.obj.label (e x) = combine (t x) (v x) :=
    (combine_split _).symm.trans (congrArg (fun q => combine q (v x))
      ((H.label_index (e x)).trans (congrArg (· ∘ J.select) (keep x))))
  have shape (x : G.obj.carrier) (w : Fin F.weight.arity → RV)
      (hw : appendRVAssignment (rvTupleAssignment (G.index x)) w ∈ F.weight.graph)
      (hleft : w ∘ F.source = G.tail x) (hright : w ∘ F.target = H.tail (e x)) :
      u x = w ∘ F.weight.leftLabel ∧ v x = w ∘ F.weight.rightLabel ∧
      G.obj.form x = w F.weight.leftForm ∧ H.obj.form (e x) = w F.weight.rightForm := by
    obtain ⟨l, r, wl, wr⟩ := (vF _ (G.index_mem x)).2.2 _ hw
    change appendAssignments (appendAssignments (rvTupleAssignment (G.index x))
      (rvTupleAssignment (w ∘ F.source))) (rvTupleAssignment (w ∘ F.weight.leftLabel)) ∈ aLabel at l
    change appendAssignments (appendAssignments (rvTupleAssignment (G.index x))
      (rvTupleAssignment (w ∘ F.target))) (rvTupleAssignment (w ∘ F.weight.rightLabel)) ∈ bLabel at r
    rw [hleft] at l wl
    rw [hright, ← keep x] at r wr
    let al := vA _ (G.index_mem x)
    let bl := vB _ (H.index_mem (e x))
    exact ⟨congrFun (al.1.2.1 _ _ _ (G.label_tail_mem x) l) .rv,
      congrFun (bl.1.2.1 _ _ _ (H.label_tail_mem (e x)) r) .rv,
      congrFun (congrFun (al.2.2.1 _ _ _ (G.form_mem x) wl) .rv) 0,
      congrFun (congrFun (bl.2.2.1 _ _ _ (H.form_mem (e x)) wr) .rv) 0⟩
  have rows (x : G.obj.carrier) : ∃ w, appendRVAssignment (rvTupleAssignment (G.index x)) w ∈
      F.weight.graph ∧ w ∘ F.source = G.tail x ∧ w ∘ F.target = H.tail (e x) :=
    (F.mem_graph_iff ..).mp ((eval x (e x)).mp rfl).2
  have atIndex (p : Fin h → RV) (hp : p ∈ J.labels) (z : (Fin k → RV) × (Fin k → RV)) :
      z ∈ F.weight.correspondence (rvTupleAssignment p) ↔
        ∃ x : G.obj.carrier, G.index x = p ∧ (u x, v x) = z := by
    constructor
    · rintro ⟨w, hw, h₁, h₂⟩
      let a := w ∘ F.source
      let b := w ∘ F.target
      have hg := (F.mem_graph_iff (rvTupleAssignment p) (rvTupleAssignment a) (rvTupleAssignment b)).mpr
        ⟨w, hw, rfl, rfl⟩
      have ham := ((vF p hp).2.1.1 (rvTupleAssignment a)).mpr ⟨rvTupleAssignment b, hg⟩
      have hbm := ((vF p hp).2.1.2.1 (rvTupleAssignment b)).mpr ⟨rvTupleAssignment a, hg⟩
      let x := G.point p a hp ham
      let y := H.point p b hp hbm
      have hxy : e x = y := (eval _ _).mpr (by
        rw [G.index_point, H.index_point, G.tail_point, H.tail_point]
        exact ⟨rfl, hg⟩)
      have wx : appendRVAssignment (rvTupleAssignment (G.index x)) w ∈ F.weight.graph :=
        (congrArg (fun q => appendRVAssignment (rvTupleAssignment q) w ∈ F.weight.graph)
          (G.index_point p a hp ham)).mpr hw
      have wy : w ∘ F.target = H.tail (e x) :=
        (H.tail_point p b hp hbm).symm.trans (congrArg H.tail hxy.symm)
      have hs := shape x w wx (G.tail_point p a hp ham).symm wy
      exact ⟨x, G.index_point .., Prod.ext (hs.1.trans h₁.symm) (hs.2.1.trans h₂.symm)⟩
    · rintro ⟨x, rfl, rfl⟩
      obtain ⟨w, hw, hl, hr⟩ := rows x
      have hs := shape x w hw hl hr
      exact ⟨w, hw, hs.1, hs.2.1⟩
  let C (a : Fin d → RV) := {z | ∃ p ∈ J.labels, p ∘ J.select = a ∧
    z ∈ F.weight.correspondence (rvTupleAssignment p)}
  have hC (a : Fin d → RV) (b c : Fin k → RV) :
      (b, c) ∈ C a ↔ (combine a b, combine a c) ∈ rvCorrespondence G.obj.toRVObject H.obj.toRVObject e := by
    constructor
    · rintro ⟨p, hp, hpa, hz⟩
      obtain ⟨x, hx, hbc⟩ := (atIndex p hp _).mp hz
      have ht : t x = a := (congrArg (· ∘ J.select) hx).trans hpa
      exact ⟨x, Prod.ext ((hu x).trans (congrArg₂ combine ht (congrArg Prod.fst hbc)))
        ((hv x).trans (congrArg₂ combine ht (congrArg Prod.snd hbc)))⟩
    · rintro ⟨x, hx⟩
      have hl := (hu x).symm.trans (congrArg Prod.fst hx)
      have hr := (hv x).symm.trans (congrArg Prod.snd hx)
      have ht : t x = a := by
        simpa only [combine_comp_inl] using
          congrArg (fun z => z ∘ finSumFinEquiv ∘ Sum.inl) hl
      have hb : u x = b := by
        simpa only [combine_comp_inr] using
          congrArg (fun z => z ∘ finSumFinEquiv ∘ Sum.inr) hl
      have hc : v x = c := by
        simpa only [combine_comp_inr] using
          congrArg (fun z => z ∘ finSumFinEquiv ∘ Sum.inr) hr
      exact ⟨G.index x, G.index_mem x, ht, (atIndex _ (G.index_mem x) _).mpr
        ⟨x, rfl, Prod.ext hb hc⟩⟩
  let base := Fin.cast G.arity_eq.symm
  let exc := {x : Fin G.obj.arity → RV |
    appendRVAssignment (rvTupleAssignment (x ∘ base ∘ rvHead (b := aArity)))
      (x ∘ base ∘ rvTail (a := h) ∘ Fin.cast F.source_arity) ∈ F.weight.exceptional}
  let ren : ∀ s, AddRVBlock (R h) F.weight.sourceArity s → (R G.obj.arity) s
    | .vf => PEmpty.elim
    | .rv => Sum.elim (base ∘ rvHead (b := aArity))
        (base ∘ rvTail (a := h) ∘ Fin.cast F.source_arity)
  have defExc : isRVSet M₀ S exc := by
    unfold isRVSet
    convert F.weight.exceptional_definable.pullback_relabel ren using 1
    ext q
    have eq : (fun s => q s ∘ ren s) = appendRVAssignment
        (rvTupleAssignment (q .rv ∘ base ∘ rvHead (b := aArity)))
        (q .rv ∘ base ∘ rvTail (a := h) ∘ Fin.cast F.source_arity) := by
      funext s i
      cases s with
      | vf => exact i.elim
      | rv => cases i <;> rfl
    change _ ↔ (fun s => q s ∘ ren s) ∈ F.weight.exceptional
    rw [eq]
    rfl
  have smallEx (a : Fin d → RV) : interior
      {b | ∃ x : G.obj.carrier, x.val ∈ exc ∧ G.obj.label x = combine a b} = ∅ := by
    by_cases has : ∃ p ∈ J.labels, p ∘ J.select = a
    · obtain ⟨p, hp, hpa⟩ := has
      apply eq_empty_iff_forall_notMem.mpr
      intro b hm
      have incl : {b | ∃ x : G.obj.carrier, x.val ∈ exc ∧ G.obj.label x = combine a b} ⊆
          {b | ∃ x : (A.realize (rvTupleAssignment p) (vA p hp)).carrier,
            appendRVAssignment (rvTupleAssignment p) (x.val ∘ Fin.cast F.source_arity) ∈
              F.weight.exceptional ∧ (A.realize (rvTupleAssignment p) (vA p hp)).label x = b} := by
        rintro b ⟨x, hx, hl⟩
        have hset := (hu x).symm.trans hl
        have ht : t x = a := by
          simpa only [combine_comp_inl] using
            congrArg (fun z => z ∘ finSumFinEquiv ∘ Sum.inl) hset
        have hux : u x = b := by
          simpa only [combine_comp_inr] using
            congrArg (fun z => z ∘ finSumFinEquiv ∘ Sum.inr) hset
        have hidx : G.index x = p := inj (G.index_mem x) hp (ht.trans hpa.symm)
        have hrow := G.label_fiber vA x
        have hx' : appendRVAssignment (rvTupleAssignment (G.index x))
            (G.tail x ∘ Fin.cast F.source_arity) ∈ F.weight.exceptional := hx
        have fiber : ∃ y : (A.realize (rvTupleAssignment (G.index x)) (vA _ (G.index_mem x))).carrier,
            appendRVAssignment (rvTupleAssignment (G.index x)) (y.val ∘ Fin.cast F.source_arity) ∈
              F.weight.exceptional ∧ (A.realize (rvTupleAssignment (G.index x)) (vA _ (G.index_mem x))).label y = b :=
          ⟨G.fiberPoint vA x, hx', hrow.symm.trans hux⟩
        let prop (q : Fin h → RV) (hq : q ∈ J.labels) := ∃ y :
            (A.realize (rvTupleAssignment q) (vA q hq)).carrier,
            appendRVAssignment (rvTupleAssignment q) (y.val ∘ Fin.cast F.source_arity) ∈
              F.weight.exceptional ∧ (A.realize (rvTupleAssignment q) (vA q hq)).label y = b
        exact (show ∀ q (hq : q ∈ J.labels), G.index x = q → prop q hq from
          fun q hq he => by subst q; exact fiber) p hp hidx
      have hb := interior_mono incl hm
      rw [small p hp] at hb
      exact hb
    · have eq : {b | ∃ x : G.obj.carrier, x.val ∈ exc ∧ G.obj.label x = combine a b} = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro _ ⟨x, _, hl⟩
        have ht : t x = a := by
          simpa only [combine_comp_inl] using
            congrArg (fun z => z ∘ finSumFinEquiv ∘ Sum.inl) ((hu x).symm.trans hl)
        exact has ⟨G.index x, G.index_mem x, ht⟩
      rw [eq, interior_empty]
  suffices ∃ f : G.obj.Hom H.obj, f.toEquiv = e from ⟨this.choose⟩
  refine exists_glued_rvHom_of_volume_tests I e he t u v hu hv C hC exc defExc smallEx ?_ ?_
  · intro x hx
    obtain ⟨w, hw, hl, hr⟩ := rows x
    obtain ⟨eu, ev, ef, eg⟩ := shape x w hw hl hr
    have hsource : w ∘ F.weight.source = G.tail x ∘ Fin.cast F.source_arity := by
      rw [← hl]
      funext i
      exact congrArg (w ∘ F.weight.source) (Fin.ext rfl)
    have hx' : appendRVAssignment (rvTupleAssignment (G.index x)) (w ∘ F.weight.source) ∉
        F.weight.exceptional := by
      rw [hsource]
      exact hx
    obtain ⟨r, hj, hform⟩ := ((vF _ (G.index_mem x)).1.2 w hw).2 hx'
    have hCorr : C (t x) = F.weight.correspondence (rvTupleAssignment (G.index x)) := by
      ext z
      constructor
      · rintro ⟨p, hp, ht, hz⟩
        have e' : p = G.index x := inj hp (G.index_mem x) ht
        exact e' ▸ hz
      · exact fun hz => ⟨G.index x, G.index_mem x, rfl, hz⟩
    exact ⟨r, by rwa [hCorr, eu, ev], by simpa only [eu, ev, ef, eg, Function.comp_apply] using hform⟩
  · intro x
    obtain ⟨w, hw, hl, hr⟩ := rows x
    obtain ⟨eu, ev, ef, eg⟩ := shape x w hw hl hr
    simpa only [eu, ev, ef, eg] using ((vF _ (G.index_mem x)).1.2 w hw).1

end RelativeMuRVIsomorphismScheme

end

end IntegrationTCVF.Section5

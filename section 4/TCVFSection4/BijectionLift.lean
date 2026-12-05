module

public import TCVFSection4.LiftJacobian

/-! Definable field lifts of RV bijections and field completions of RV graphs. -/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open IntegrationTCVF.Section3 GeneralizedEuler.Section2 GeneralizedEuler.Section3
  GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

open scoped IntegrationTCVF.Section3

@[instance_reducible]
local instance blRVOrder : LinearOrder (RV0 O) := rvLinearOrder O hO.out

local instance blRVOrderTopology : OrderTopology (RV0 O) := ⟨rfl⟩

/-- The fixed-base hypotheses for field lifting and projected field choice, with the field
terms supplied by `PreparationInputs`. -/
structure LiftInputs (S : SortedSubstructure M₀) : Prop where
  /-- Field saturation for `definable_field_lift_by_dimension` and
  `definable_projected_field_completion`. -/
  satVF : ∀ n, RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (MixedVariables n Empty))
    (BaseAssignments S.carrier (MixedVariables n Empty))
  /-- RV saturation for `definable_field_lift_by_dimension`. -/
  satRV : ∀ n, RealizesFinitelySatisfiableTypes M₀
    (WithBase S.carrier (RVVariables (Fin n))) (BaseAssignments S.carrier (RVVariables (Fin n)))
  /-- Elementarity after adjoining a field tuple for `definable_field_lift_by_dimension` and
  `definable_projected_field_completion`. -/
  elem : ∀ n (a : fieldAssignment n (CanonicalSort O)),
    let C := (M₀).termGenerated (namedFieldAssignment S a)
    ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → C.carrier s),
      φ.realize C.structureOn v ↔ φ.realize M₀ (fun s i => (v s i).val)
  /-- Elementarity of the base for `definable_field_lift_by_dimension`. -/
  elemBase : ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → S.carrier s),
    φ.realize S.structureOn v ↔ φ.realize M₀ (fun s => Subtype.val ∘ v s)
  /-- Generation by field elements for `definable_field_lift_by_dimension`. -/
  generated : S.structureOn.IsVFGenerated
  /-- Unary RV tameness for `definable_field_lift_by_dimension`. -/
  tame : ∀ C : Set (RV0 O),
    SortedDefinableOver M₀ S.carrier {x : labelAssignment 1 (CanonicalSort O) | x .rv 0 ∈ C} →
    FiniteConvexUnion C
  /-- The dimension bound for unions in `definable_field_lift_by_dimension`. -/
  dimUnion : ∀ n (A B : Set (labelAssignment n (CanonicalSort O))),
    SortedDefinableOver M₀ S.carrier A → SortedDefinableOver M₀ S.carrier B →
    labelProjectionDimension (A ∪ B) ≤
      max (labelProjectionDimension A) (labelProjectionDimension B)
  /-- Dimension transport along definable bijections for `definable_field_lift_by_dimension`. -/
  dimTransport : ∀ n {U V : Set (labelAssignment n (CanonicalSort O))} (e : U ≃ V),
    DefinableRelation M₀ S.carrier (fun a b => ∃ ha : a ∈ U, (e ⟨a, ha⟩).val = b) →
    ∀ C, SortedDefinableOver M₀ S.carrier C →
      labelProjectionDimension (GeneralizedEuler.Section5.rvPreimage e C) ≤
        labelProjectionDimension C
  /-- Pointwise coordinate bases for `definable_field_lift_by_dimension`. -/
  pointwiseBasis : ∀ n d, d ≤ n → ∀ A : Set (labelAssignment n (CanonicalSort O)),
    SortedDefinableOver M₀ S.carrier A → labelProjectionDimension A ≤ (d : WithBot ℕ) →
    ∀ x ∈ A, ∃ (p : Fin d ↪ Fin n) (B : Set (labelAssignment n (CanonicalSort O))),
      SortedDefinableOver M₀ S.carrier B ∧ x ∈ projectionUnique p B
  /-- The RV-boundary dimension estimate for `definable_field_lift_by_dimension`. -/
  boundary : ∀ n (A : Set (Fin n → K)),
    BlockDefinable M₀ (fun s (a : S.carrier s) => a.val) .vf A →
    projectionDimensionWithBot (rvBoundary (fun a => (M₀).rvMap ∘ a) A) < (n : WithBot ℕ)

/-- Saturation of fixed-base RV tuples realizes descending families of definable RV sets. -/
theorem LiftInputs.rvCountableSaturation {S : SortedSubstructure M₀} (Lin : LiftInputs S) :
    RVCountableSaturation S :=
  fun {_} => GeneralizedEuler.Section5.realizes_descending_rv_family S (Lin.satRV _)

/-- A definable relation between field assignments is a mixed predicate with no RV coordinates. -/
theorem mixedPred_of_fieldRelation {S : SortedSubstructure M₀} {n m : ℕ}
    {Rel : fieldAssignment n (CanonicalSort O) → fieldAssignment m (CanonicalSort O) → Prop}
    (h : DefinableRelation M₀ S.carrier Rel) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin m) (R := Empty)
      (fun v _ => Rel (fieldTupleAssignment (v ∘ Sum.inl))
        (fieldTupleAssignment (v ∘ Sum.inr))) := by
  let ρ : ∀ s, SumVariables (MixedVariables n Empty) (MixedVariables m Empty) s →
      VRVars (Fin n ⊕ Fin m) Empty s
    | .vf => id
    | .rv => Sum.elim id id
  have h' := SortedDefinableOver.pullback_relabel h ρ
  unfold MixedPred
  convert h' using 1
  ext x
  change Rel _ _ ↔ Rel _ _
  apply Iff.of_eq
  congr 1 <;> exact fieldAssignment_ext fun _ => rfl

/-- The canonical structure applies `rv` coordinatewise to a field assignment. -/
private theorem fieldLead_rv {k : ℕ} (a : fieldAssignment k (CanonicalSort O)) :
    fieldLead M₀ a .rv = rv O ∘ a .vf :=
  funext fun i => canonicalStructure_rvMap O hO.out P (a .vf i)

/-- The field tuples whose leading terms lie in a definable label set are definable. -/
private theorem mixedPred_rv_preimage {S : SortedSubstructure M₀} {k : ℕ}
    {A : Set (Fin k → RV0 O)} (hA : isRVSet M₀ S A) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty)
      (fun v _ => rv O ∘ v ∈ A) := by
  have h := definable_fieldLead_preimage hA
  unfold MixedPred
  convert h using 1
  ext v
  change _ ↔ fieldLead M₀ v .rv ∈ A
  rw [fieldLead_rv]
  rfl

/-- Taking the `RV` coordinates identifies a set of label assignments with its tuple set. -/
private def labelTupleEquiv {k : ℕ} (U : Set (Fin k → RV0 O)) :
    {a : labelAssignment k (CanonicalSort O) | a .rv ∈ U} ≃ U where
  toFun a := ⟨a.val .rv, a.property⟩
  invFun u := ⟨rvTupleAssignment u.val, u.property⟩
  left_inv a := Subtype.ext (by
    funext s i
    cases s
    · exact i.elim
    · rfl)
  right_inv _ := rfl

/-- The graph of a tuple equivalence defines its graph on sorted label assignments. -/
private theorem labelTupleEquiv_relation {S : SortedSubstructure M₀} {k : ℕ}
    {U V : Set (Fin k → RV0 O)} (e : U ≃ V)
    (he : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U => (e x).val)) :
    DefinableRelation M₀ S.carrier (fun (a b : labelAssignment k (CanonicalSort O)) =>
      ∃ ha : a .rv ∈ U,
        ((labelTupleEquiv U).trans (e.trans (labelTupleEquiv V).symm) ⟨a, ha⟩).val = b) := by
  apply DefinableRelation.congr (GeneralizedEuler.Section5.ObjectLift.relation_of_rvGraph he)
  intro a b
  constructor
  · rintro ⟨x, hx, hb⟩
    have ha : a .rv ∈ U := hx ▸ x.property
    refine ⟨ha, ?_⟩
    funext s i
    cases s with
    | vf => exact i.elim
    | rv =>
      change (e ⟨a .rv, _⟩).val i = b .rv i
      rw [show (⟨a .rv, ha⟩ : U) = x from Subtype.ext hx.symm, hb]
  · rintro ⟨ha, hb⟩
    exact ⟨⟨a .rv, ha⟩, rfl, congrFun hb .rv⟩

/-- Taking the field coordinates identifies the lift with the field tuples over its label set. -/
private def fieldLiftTupleEquiv {k : ℕ} (U : Set (Fin k → RV0 O)) :
    fieldLiftDomain M₀ {a : labelAssignment k (CanonicalSort O) | a .rv ∈ U} ≃
      {a : Fin k → K | rv O ∘ a ∈ U} where
  toFun a := ⟨a.val .vf, by
    change rv O ∘ a.val .vf ∈ U
    rw [← fieldLead_rv (L := L) (P := P)]
    exact a.property⟩
  invFun a := ⟨fieldTupleAssignment a.val, by
    change fieldLead M₀ (fieldTupleAssignment a.val) .rv ∈ U
    rw [fieldLead_rv]
    exact a.property⟩
  left_inv _ := Subtype.ext (fieldAssignment_ext fun _ => rfl)
  right_inv _ := rfl

/-- An RV bijection lifts to a definable field map inducing a bijection on the field lifts. -/
theorem exists_definable_lift {S : SortedSubstructure M₀} (Lin : LiftInputs S)
    (minusOne : ∃ t : L.Term Empty, t.realize (Empty.elim : Empty → K) = -1)
    (fieldTerms : ∃ F : FieldTerms (convexLanguage L),
      letI := convexStructure O L; InterpretsFieldTerms (K := K) F) {k : ℕ}
    {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (hVnz : ∀ v ∈ V, ∀ i, v i ≠ 0) (e : U ≃ V)
    (he : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U => (e x).val)) :
    ∃ g : (Fin k → K) → Fin k → K,
      MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
        (fun v _ => v ∘ Sum.inr = g (v ∘ Sum.inl)) ∧
      (∀ (a : Fin k → K) (h : rv O ∘ a ∈ U), rv O ∘ g a = (e ⟨rv O ∘ a, h⟩).val) ∧
      Set.BijOn g {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V} := by
  classical
  let U' : Set (labelAssignment k (CanonicalSort O)) := {a | a .rv ∈ U}
  let V' : Set (labelAssignment k (CanonicalSort O)) := {a | a .rv ∈ V}
  let e' : U' ≃ V' := (labelTupleEquiv U).trans (e.trans (labelTupleEquiv V).symm)
  have he' := labelTupleEquiv_relation e he
  let _ : DenselyOrdered (RV0 O) := rv_denselyOrdered O hO.out
  obtain ⟨minusOne, hm⟩ := minusOne
  obtain ⟨F, hF⟩ := fieldTerms
  obtain ⟨lift, hlabel, hgraph⟩ := definable_field_lift_by_dimension O hO.out P S
    Lin.satVF Lin.satRV Lin.elem Lin.elemBase Lin.generated F minusOne hm hF Lin.tame
    Lin.dimUnion Lin.dimTransport Lin.pointwiseBasis Lin.boundary k k U' V' e' hU hV he'
    (fun a ha => hUnz (a .rv) ha) (fun b hb => hVnz (b .rv) hb)
    (labelProjectionDimension_le_arity U')
  let f := (fieldLiftTupleEquiv (L := L) (P := P) U).symm.trans
    (lift.trans (fieldLiftTupleEquiv (L := L) (P := P) V))
  let g (a : Fin k → K) : Fin k → K := if ha : rv O ∘ a ∈ U then (f ⟨a, ha⟩).val else a
  have hg (a : Fin k → K) (ha : rv O ∘ a ∈ U) : g a = (f ⟨a, ha⟩).val := dite_eq_left ha
  have hpartial := mixedPred_of_fieldRelation hgraph
  have hdom := (mixedPred_rv_preimage hU).comap (I' := Fin k ⊕ Fin k) Sum.inl (id : Empty → Empty)
  have hid : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = v ∘ Sum.inl) :=
    (MixedPred.iInter fun i => MixedPred.eq_vf (Sum.inr i) (Sum.inl i)).congr
      fun _ _ => funext_iff.symm
  refine ⟨g, (hpartial.or (hdom.not.and hid)).congr ?_, ?_, ?_⟩
  · intro v t
    by_cases ha : rv O ∘ (v ∘ Sum.inl) ∈ U
    · rw [hg _ ha]
      simp only [ha, not_true_eq_false, false_and, or_false]
      exact ⟨fun ⟨_, h⟩ => (congrFun h .vf).symm,
        fun h => ⟨((fieldLiftTupleEquiv U).symm ⟨_, ha⟩).property,
          fieldAssignment_ext fun i => (congrFun h i).symm⟩⟩
    · have hn : fieldTupleAssignment (v ∘ Sum.inl) ∉ fieldLiftDomain M₀ U' :=
        fun h => ha (fieldLiftTupleEquiv U ⟨_, h⟩).property
      simp [g, ha, hn]
  · intro a ha
    rw [hg a ha]
    let x := (fieldLiftTupleEquiv (L := L) (P := P) U).symm ⟨a, ha⟩
    have hx : labelTupleEquiv U (liftedLabel U' x) = ⟨rv O ∘ a, ha⟩ :=
      Subtype.ext (fieldLead_rv x.val)
    have hl := congrArg (fun z : V' => (labelTupleEquiv V z).val) (hlabel x)
    change fieldLead M₀ (lift x).val .rv = (e (labelTupleEquiv U (liftedLabel U' x))).val at hl
    rw [hx] at hl
    exact (fieldLead_rv (lift x).val).symm.trans hl
  · refine ⟨fun a ha => hg a ha ▸ (f ⟨a, ha⟩).property, ?_, ?_⟩
    · intro a ha b hb hab
      rw [hg a ha, hg b hb] at hab
      exact congrArg Subtype.val (f.injective (Subtype.ext hab))
    · intro b hb
      obtain ⟨a, hh⟩ := f.surjective ⟨b, hb⟩
      exact ⟨a.val, a.property, (hg a.val a.property).trans (congrArg Subtype.val hh)⟩

/-- A definable RV function has a definable field completion on its lifted domain,
extended by zero (the first paper's definable completions). -/
theorem exists_definable_completion {S : SortedSubstructure M₀} (Lin : LiftInputs S) {d m : ℕ}
    {A : Set (Fin d → RV0 O)} (hA : isRVSet M₀ S A) (h : (Fin d → RV0 O) → Fin m → RV0 O)
    (hh : isRVSet M₀ S {w : Fin d ⊕ Fin m → RV0 O |
      w ∘ Sum.inl ∈ A ∧ w ∘ Sum.inr = h (w ∘ Sum.inl)}) :
    ∃ rep : (Fin d → K) → Fin m → K,
      MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin m) (R := Empty)
        (fun v _ => v ∘ Sum.inr = rep (v ∘ Sum.inl)) ∧
      ∀ a : Fin d → K, rv O ∘ a ∈ A → rv O ∘ rep a = h (rv O ∘ a) := by
  classical
  let q : Fin d ⊕ Fin m ≃ Fin (d + m) := finSumFinEquiv
  let p : Fin d ↪ Fin (d + m) := ⟨q ∘ Sum.inl, q.injective.comp Sum.inl_injective⟩
  let U : Set (labelAssignment (d + m) (CanonicalSort O)) :=
    {x | x .rv ∘ p ∈ A ∧ x .rv ∘ q ∘ Sum.inr = h (x .rv ∘ p)}
  let ρ : ∀ s, RVVariables (Fin d ⊕ Fin m) s → RVVariables (Fin (d + m)) s
    | .vf => PEmpty.elim
    | .rv => q
  have hU : SortedDefinableOver M₀ S.carrier U := hh.pullback_relabel ρ
  have surj : Function.Surjective (M₀).rvMap := by
    intro t
    obtain ⟨a, ha⟩ := rv_surjective O t
    exact ⟨a, (canonicalStructure_rvMap O hO.out P a).trans ha⟩
  obtain ⟨f, hf, hfDef⟩ := definable_projected_field_completion
    (S := S) p surj (Lin.satVF d) (Lin.elem d) hU
  let D := fieldLiftDomain M₀ (projectLabels p '' U)
  have hD (a : Fin d → K) : fieldTupleAssignment a ∈ D ↔ rv O ∘ a ∈ A := by
    change fieldLead M₀ (fieldTupleAssignment a) ∈ projectLabels p '' U ↔ _
    constructor
    · rintro ⟨x, hx, he⟩
      have hEq : x .rv ∘ p = rv O ∘ a :=
        (congrFun he .rv).trans (fieldLead_rv (fieldTupleAssignment a))
      exact hEq ▸ hx.1
    · intro ha
      let x := rvTupleAssignment (X := CanonicalSort O)
        (Sum.elim (rv O ∘ a) (h (rv O ∘ a)) ∘ q.symm)
      have hleft : x .rv ∘ p = rv O ∘ a := by
        funext i
        exact congrArg (Sum.elim (rv O ∘ a) (h (rv O ∘ a))) (q.symm_apply_apply (.inl i))
      have hright : x .rv ∘ q ∘ Sum.inr = h (rv O ∘ a) := by
        funext j
        exact congrArg (Sum.elim (rv O ∘ a) (h (rv O ∘ a))) (q.symm_apply_apply (.inr j))
      refine ⟨x, ?_, ?_⟩
      · change x .rv ∘ p ∈ A ∧ x .rv ∘ q ∘ Sum.inr = h (x .rv ∘ p)
        rw [hleft, hright]
        exact ⟨ha, rfl⟩
      · funext s i
        cases s with
        | vf => exact i.elim
        | rv => exact congrFun (hleft.trans (fieldLead_rv (fieldTupleAssignment a)).symm) i
  let right := q ∘ (Sum.inr : Fin m → Fin d ⊕ Fin m)
  let rep (a : Fin d → K) : Fin m → K :=
    if ha : fieldTupleAssignment a ∈ D then (f ⟨_, ha⟩).val .vf ∘ right else 0
  have hrep {a : Fin d → K} (ha : fieldTupleAssignment a ∈ D) :
      rep a = (f ⟨_, ha⟩).val .vf ∘ right := dite_eq_left ha
  have hGraph : MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin m) (R := Empty)
      (fun v _ => fieldTupleAssignment (v ∘ Sum.inl) ∈ D ∧
        v ∘ Sum.inr = rep (v ∘ Sum.inl)) := by
    refine (mixedPred_of_fieldRelation (hfDef.comp (projectFields_definable right))).congr
      fun v _ => ?_
    constructor
    · rintro ⟨b, ⟨ha, rfl⟩, hb⟩
      exact ⟨ha, (congrFun hb .vf).symm.trans (hrep ha).symm⟩
    · rintro ⟨ha, hb⟩
      refine ⟨_, ⟨ha, rfl⟩, fieldAssignment_ext fun j => ?_⟩
      exact (congrFun (hb.trans (hrep ha)) j).symm
  have hOn := ((mixedPred_rv_preimage hA).comap
    (I' := Fin d ⊕ Fin m) Sum.inl id).congr (fun v _ => (hD (v ∘ Sum.inl)).symm)
  have hZero : MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin m) (R := Empty)
      (fun v _ => v ∘ Sum.inr = 0) :=
    (MixedPred.iInter (S := S) (R := Empty)
      (Q := fun (j : Fin m) (v : Fin d ⊕ Fin m → K) _ => v (Sum.inr j) = 0)
      (fun j => field_eq_zero_definable O hO.out P S
        (V := VRVars (Fin d ⊕ Fin m) Empty) (Sum.inr j))).congr
      (fun _ _ => ⟨funext, congrFun⟩)
  refine ⟨rep, (hGraph.or (hOn.not.and hZero)).congr (fun v _ => ?_), fun a ha => ?_⟩
  · by_cases ha : fieldTupleAssignment (v ∘ Sum.inl) ∈ D
    · simp only [ha, true_and, not_true_eq_false, false_and, or_false]
    · simp only [ha, false_and, not_false_eq_true, true_and, false_or, rep, dite_eq_right ha]
  · have hfa := (hD a).mpr ha
    let b := (f ⟨_, hfa⟩).val
    have hb : fieldLead M₀ b ∈ U := (f ⟨_, hfa⟩).property
    have hkeep : fieldLead M₀ b .rv ∘ p = rv O ∘ a := by
      have he := congrArg (fieldLead M₀) (hf ⟨_, hfa⟩)
      rw [projectFields_fieldLead] at he
      exact (congrFun he .rv).trans (fieldLead_rv (fieldTupleAssignment a))
    have hlast := hb.2
    rw [hkeep] at hlast
    rw [hrep hfa]
    exact (congrArg (fun v => v ∘ right) (fieldLead_rv b)).symm.trans hlast

end IntegrationTCVF.Section4

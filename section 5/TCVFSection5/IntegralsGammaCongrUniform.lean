module

import all TCVFSection5.IntegralsGammaCongrRows

/-!
Uniform comparison of proper contraction pairs from their signed RV fibers.
A shared RV history assembles the row witnesses into proper charts with a common
carrier and equal signed forms.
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
local notation "sv" => signedValue O hO.out

attribute [local instance] instPreorderTopologyGamma

variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n : ℕ}

local notation "MP" => MixedPred (J := L) (O := O) (P := P)

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)

local notation "Base" => baseAt (L := L) (O := O) (P := P)
local notation "Pair" => ContractionPair (L := L) (O := O) (P := P)
local notation "Rows" j => RelativeMuRVObjectScheme S (RVVariables (Fin j))
local notation "RvBase" q => rvBase S q

private abbrev ContractionPair.properTopFiberDb {m k : ℕ} (Q : Pair S n m k)
    (hQ : IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form)
    (a : Fin n → K) : (muRVdb M₀ (Base S a)).Obj k :=
  ⟨Q.fiberComponent a k, Q.proper_fiberComponent_doublyBounded a hQ k⟩

private theorem proper_field_projection {r : ℕ}
    (W : Set ((Fin n → K) × (Fin r → RV0 O))) (hW : IsProperInvariant O W) :
    IsProperInvariant O {x : (Fin n → K) × (Fin 0 → RV0 O) | x.1 ∈ Prod.fst '' W} := by
  obtain ⟨γ, hγ, hrad⟩ := hW.radius
  refine ⟨?_, ?_, γ, hγ, fun t => (isInvariant_const_iff hγ).mpr ?_⟩
  · have he : Prod.fst '' {x : (Fin n → K) × (Fin 0 → RV0 O) | x.1 ∈ Prod.fst '' W} =
        Prod.fst '' W := by
      ext a
      exact ⟨fun ⟨x, hx, he⟩ => he ▸ hx, fun ha => ⟨(a, Fin.elim0), ha, rfl⟩⟩
    exact he.symm ▸ hW.bounded
  · exact (isDoublyBoundedRV_iff _).mpr ⟨1, one_ne_zero, fun _ _ i => i.elim0⟩
  · rintro a ⟨⟨b, v⟩, hb, rfl⟩ c hc
    exact ⟨(c, v), (isInvariant_const_iff hγ).mp (hrad v) b hb hc, rfl⟩

include H cov in
private theorem ContractionPair.exists_shared_proper_history {k r s : ℕ}
    (Q : Pair S n r k) (V : Pair S n s k)
    (hQ : IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form)
    (hV : IsProperInvariantPair (L := L) (P := P) V.carrier V.form) :
    let C := Prod.fst '' Q.graphFamily.carrier ∪ Prod.fst '' V.graphFamily.carrier
    ∃ (j : ℕ) (label : (Fin n → K) → Fin j → RV0 O),
      MP S (fun v t => v ∈ C ∧ label v = t) ∧
      IsProperInvariant O {p | p.1 ∈ C ∧ label p.1 = p.2} ∧
      ∀ a ∈ C, ∀ b ∈ C, label a = label b →
        (∀ t, (a,t) ∈ Q.graphFamily.carrier ↔ (b,t) ∈ Q.graphFamily.carrier) ∧
        (∀ t, (a,t) ∈ V.graphFamily.carrier ↔ (b,t) ∈ V.graphFamily.carrier) := by
  classical
  dsimp only
  let size : Bool → ℕ := fun i => if i then s + 1 else r + 1
  let W : ∀ i : Bool, Set ((Fin n → K) × (Fin (size i) → RV0 O))
    | false => Q.graphFamily.carrier
    | true => V.graphFamily.carrier
  let C := ⋃ i, Prod.fst '' W i
  have hCeq : C = Prod.fst '' Q.graphFamily.carrier ∪ Prod.fst '' V.graphFamily.carrier := by
    ext a
    simp only [C, Set.mem_iUnion, Bool.exists_bool, Set.mem_union]
    rfl
  have hW : ∀ i, MP S (fun v t => (v,t) ∈ W i)
    | false => MixedPred.of_set Q.graph
    | true => MixedPred.of_set V.graph
  have hWp : ∀ i, IsProperInvariant O (W i)
    | false => hQ.isProperInvariant_formGraph cov
    | true => hV.isProperInvariant_formGraph cov
  have hproj (i : Bool) : MP S (R := Fin 0) (fun a _ => a ∈ Prod.fst '' W i) := by
    refine (DefFnRep.mixedExistsRV ((hW i).comap id
      (Sum.inr : Fin (size i) → Fin 0 ⊕ Fin (size i)))).congr fun _ _ => ?_
    exact ⟨fun ⟨t, ht⟩ => ⟨(_, t), ht, rfl⟩, fun ⟨⟨_, t⟩, ht, rfl⟩ => ⟨t, ht⟩⟩
  have hC : MP S (R := Fin 0) (fun a _ => a ∈ C) := by
    rw [hCeq]
    exact (hproj false).or (hproj true)
  have hCp : IsProperInvariant O {x : (Fin n → K) × (Fin 0 → RV0 O) | x.1 ∈ C} := by
    have he : {x : (Fin n → K) × (Fin 0 → RV0 O) | x.1 ∈ C} =
        ⋃ i, {x | x.1 ∈ Prod.fst '' W i} := by ext x; simp [C]
    rw [he]
    exact properInvariant_iUnion (fun i => proper_field_projection (W i) (hWp i))
  obtain ⟨j, label, hg, hi, he⟩ := exists_proper_rv_history cov H.prep H.lift.baseVFPoints hC hCp W hW
    (fun i x hx => mem_iUnion.mpr ⟨i, mem_image_of_mem _ hx⟩) (fun i => (hWp i).radius)
  rw [← hCeq]
  exact ⟨j, label, hg, hi, fun a ha b hb hab =>
    ⟨he a ha b hb hab false, he a ha b hb hab true⟩⟩

local notation "Pr" => IsProperInvariantPair (L := L) (P := P)
local notation "RVV" j => RVVariables (Fin j)
local notation "Z" => CanonicalSort O

private theorem rvDef_congr {I : Type} {A B : Set (I → RV0 O)}
    (hA : isRVSet M₀ S A) (e : ∀ x, x ∈ A ↔ x ∈ B) : isRVSet M₀ S B := by
  rwa [show B = A from Set.ext fun x => (e x).symm]

private theorem rvDef_iff {I : Type} {A B : (I → RV0 O) → Prop}
    (hA : isRVSet M₀ S {x | A x}) (hB : isRVSet M₀ S {x | B x}) :
    isRVSet M₀ S {x | A x ↔ B x} :=
  rvDef_congr (isRVSet_inter (isRVSet_imp hA hB) (isRVSet_imp hB hA))
    (fun _ => Iff.intro (fun h => ⟨h.1, h.2⟩) (fun h => ⟨h.mp, h.mpr⟩))

private theorem rvDef_iUnion {I : Type} {J : Type*} [Finite J]
    {D : J → Set (I → RV0 O)} (h : ∀ j, isRVSet M₀ S (D j)) : isRVSet M₀ S (⋃ j, D j) := by
  let U (j : J) := {p : SortedAssignment Z (RVVariables I) | p .rv ∈ D j}
  have hu (j : J) : SortedDefinableOver M₀ S.carrier (U j) := h j
  have e : {p : SortedAssignment Z (RVVariables I) | p .rv ∈ ⋃ j, D j} = ⋃ j, U j := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, U]
  change SortedDefinableOver M₀ S.carrier {p : SortedAssignment Z (RVVariables I) | p .rv ∈ ⋃ j, D j}
  rw [e]
  exact SortedDefinableOver.iUnion hu

private def rvAssignment {I : Type} (t : I → RV0 O) : SortedAssignment Z (RVVariables I)
  | .vf => PEmpty.elim
  | .rv => t

private theorem rvDef_of_sorted {I : Type}
    {D : Set (SortedAssignment Z (RVVariables I))} (h : SortedDefinableOver M₀ S.carrier D) :
    isRVSet M₀ S {t : I → RV0 O | rvAssignment t ∈ D} := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ, fun p => ?_⟩
  have he : rvAssignment (p .rv) = p := by
    funext s i
    cases s
    · exact i.elim
    · rfl
  change rvAssignment (p .rv) ∈ D ↔ _
  rw [he]
  exact hφ p

/-- A relative measured object with its arity and degree fixed in the type. -/
private structure SizedRow (S : SortedSubstructure M₀) (j m k : ℕ) where
  tags : Set (SortedAssignment Z (SumVariables (RVV j) (RVV m)))
  tagsDef : SortedDefinableOver M₀ S.carrier tags
  labels : Set (SortedAssignment Z (SumVariables (SumVariables (RVV j) (RVV m)) (RVV k)))
  labelsDef : SortedDefinableOver M₀ S.carrier labels
  bound : ℕ
  weights : Set (SortedAssignment Z (SumVariables (SumVariables (RVV j) (RVV m)) (RVV 1)))
  weightsDef : SortedDefinableOver M₀ S.carrier weights

private abbrev SizedRow.scheme {j m k : ℕ} (R : SizedRow S j m k) : Rows j :=
  ⟨⟨⟨k, m, R.tags, R.tagsDef⟩, R.labels, R.labelsDef, R.bound⟩, R.weights, R.weightsDef⟩

private abbrev SizedRow.carrier {j m k : ℕ} (R : SizedRow S j m k) (q : Fin j → RV0 O) :
    Set (Fin m → RV0 O) :=
  {t | appendAssignments (rvTupleAssignment q) (rvTupleAssignment t) ∈ R.tags}

private def SizedRow.labelRel {j m k : ℕ} (R : SizedRow S j m k) (q : Fin j → RV0 O)
    (t : Fin m → RV0 O) (u : Fin k → RV0 O) : Prop :=
  appendAssignments (appendAssignments (rvTupleAssignment q) (rvTupleAssignment t))
    (rvTupleAssignment u) ∈ R.labels

private def SizedRow.formRel {j m k : ℕ} (R : SizedRow S j m k) (q : Fin j → RV0 O)
    (t : Fin m → RV0 O) (w : RV0 O) : Prop :=
  appendAssignments (appendAssignments (rvTupleAssignment q) (rvTupleAssignment t))
    (rvTupleAssignment (fun _ : Fin 1 => w)) ∈ R.weights

private abbrev SizedRow.obj {j m k : ℕ} (R : SizedRow S j m k) (q : Fin j → RV0 O)
    (h : R.scheme.valid (rvTupleAssignment q)) := R.scheme.realize (rvTupleAssignment q) h

private theorem SizedRow.formRel_iff {j m k : ℕ} (R : SizedRow S j m k) (q : Fin j → RV0 O)
    (h : R.scheme.valid (rvTupleAssignment q)) (t : Fin m → RV0 O) (w : RV0 O) :
    R.formRel q t w ↔ ∃ ht : t ∈ R.carrier q, (R.obj q h).form ⟨t, ht⟩ = w := by
  constructor
  · intro hw
    let ht : t ∈ R.carrier q := (h.2.1 _).mpr ⟨_, hw⟩
    exact ⟨ht, congrFun (congrFun (h.2.2.1 _ _ _
      (R.scheme.realize_form_graph _ h ⟨t, ht⟩) hw) .rv) 0⟩
  · rintro ⟨ht, rfl⟩
    exact R.scheme.realize_form_graph _ h ⟨t, ht⟩

private theorem SizedRow.tags_definable {j m k : ℕ} (R : SizedRow S j m k) :
    isRVSet M₀ S {v : Fin j ⊕ Fin m → RV0 O | v ∘ Sum.inr ∈ R.carrier (v ∘ Sum.inl)} := by
  let ρ : ∀ s, SumVariables (RVV j) (RVV m) s → RVVariables (Fin j ⊕ Fin m) s
    | .vf => Sum.elim PEmpty.elim PEmpty.elim
    | .rv => id
  refine rvDef_congr (rvDef_of_sorted (R.tagsDef.pullback_relabel ρ)) fun t => ?_
  have h : (fun s => rvAssignment t s ∘ ρ s) =
      appendAssignments (rvTupleAssignment (t ∘ Sum.inl)) (rvTupleAssignment (t ∘ Sum.inr)) := by
    funext s i
    cases s
    · rcases i with i | i <;> exact i.elim
    · rcases i with i | i <;> rfl
  simp only [mem_ofPred_eq, h]

private theorem SizedRow.labels_definable {j m k : ℕ} (R : SizedRow S j m k) :
    isRVSet M₀ S {v : (Fin j ⊕ Fin m) ⊕ Fin k → RV0 O |
      R.labelRel (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr) (v ∘ Sum.inr)} := by
  let ρ : ∀ s, SumVariables (SumVariables (RVV j) (RVV m)) (RVV k) s →
      RVVariables ((Fin j ⊕ Fin m) ⊕ Fin k) s
    | .vf => Sum.elim (Sum.elim PEmpty.elim PEmpty.elim) PEmpty.elim
    | .rv => id
  refine rvDef_congr (rvDef_of_sorted (R.labelsDef.pullback_relabel ρ)) fun t => ?_
  have h : (fun s => rvAssignment t s ∘ ρ s) =
      appendAssignments (appendAssignments (rvTupleAssignment (t ∘ Sum.inl ∘ Sum.inl))
        (rvTupleAssignment (t ∘ Sum.inl ∘ Sum.inr))) (rvTupleAssignment (t ∘ Sum.inr)) := by
    funext s i
    cases s
    · rcases i with (i | i) | i <;> exact i.elim
    · rcases i with (i | i) | i <;> rfl
  simp only [mem_ofPred_eq, SizedRow.labelRel, h]

private theorem SizedRow.weights_definable {j m k : ℕ} (R : SizedRow S j m k) :
    isRVSet M₀ S {v : (Fin j ⊕ Fin m) ⊕ Fin 1 → RV0 O |
      R.formRel (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr) (v (.inr 0))} := by
  let ρ : ∀ s, SumVariables (SumVariables (RVV j) (RVV m)) (RVV 1) s →
      RVVariables ((Fin j ⊕ Fin m) ⊕ Fin 1) s
    | .vf => Sum.elim (Sum.elim PEmpty.elim PEmpty.elim) PEmpty.elim
    | .rv => id
  refine rvDef_congr (rvDef_of_sorted (R.weightsDef.pullback_relabel ρ)) fun v => ?_
  have h : (fun s => rvAssignment v s ∘ ρ s) =
      appendAssignments (appendAssignments (rvTupleAssignment (v ∘ Sum.inl ∘ Sum.inl))
        (rvTupleAssignment (v ∘ Sum.inl ∘ Sum.inr))) (rvTupleAssignment (v ∘ Sum.inr)) := by
    funext s i
    cases s
    · rcases i with (i | i) | i <;> exact i.elim
    · rcases i with (i | i) | i <;> rfl
  have he : (fun _ : Fin 1 => v (.inr 0)) = v ∘ Sum.inr :=
    funext fun i => congrArg (fun a => v (.inr a)) (Fin.fin_one_eq_zero i).symm
  simp only [Set.mem_ofPred_eq, SizedRow.formRel, he, h]

private theorem exists_sizedRow {j k m : ℕ} (q : Fin j → RV0 O)
    (U : MuRVObject M₀ (RvBase q) k) (hm : U.arity = m)
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase (RvBase q).carrier (RVV k))
      (BaseAssignments (RvBase q).carrier (RVV k))) :
    ∃ (R : SizedRow S j m k) (v : R.scheme.valid (rvTupleAssignment q)), R.obj q v = U := by
  obtain ⟨A, v, hd, e⟩ := relative_muRVObject_scheme_of_actual_eq (rvTupleAssignment q) U sat
  have ha := (RelativeMuRVTagSum.arity_regrade hd (rvTupleAssignment q)
    (A.realize (rvTupleAssignment q) v)).symm.trans
    ((congrArg (fun W : MuRVObject M₀ (RvBase q) k => W.arity) e).trans hm)
  obtain ⟨⟨⟨d, arity, tags, htags⟩, labels, hlabels, bound⟩, weights, hweights⟩ := A
  change d = k at hd
  change arity = m at ha
  subst d arity
  exact ⟨⟨tags, htags, labels, hlabels, bound, weights, hweights⟩, v, e⟩

private def SizedRow.CoordinateLabels {j m k : ℕ} (R : SizedRow S j m k)
    (sel : Fin k → Fin m) (q : Fin j → RV0 O) : Prop :=
  ∀ t u, R.labelRel q t u → u = t ∘ sel

private theorem SizedRow.coordinateLabels_definable {j m k : ℕ} (R : SizedRow S j m k)
    (sel : Fin k → Fin m) : isRVSet M₀ S {q | R.CoordinateLabels sel q} :=
  isRVSet_forall_two (isRVSet_forall_two (isRVSet_imp R.labels_definable
    (rvDef_congr (isRVSet_iInter fun i : Fin k =>
      isRVSet_eq (S := S) (Sum.inr i : (Fin j ⊕ Fin m) ⊕ Fin k) (.inl (.inr (sel i))))
      (fun _ => ⟨fun h => funext fun i => mem_iInter.mp h i, fun h => mem_iInter.mpr (congrFun h)⟩))))

private theorem SizedRow.coordinateLabels_iff {j m k : ℕ} (R : SizedRow S j m k)
    (sel : Fin k → Fin m) (q : Fin j → RV0 O) (v : R.scheme.valid (rvTupleAssignment q)) :
    R.CoordinateLabels sel q ↔ ∀ t : (R.obj q v).carrier, (R.obj q v).label t = t.val ∘ sel := by
  constructor
  · intro h x
    exact h x.val _ ((R.scheme.realize_labelRelation _ v _ _).mpr ⟨x.property, rfl⟩)
  · intro h t u hu
    obtain ⟨ht, e⟩ := (R.scheme.realize_labelRelation _ v (rvTupleAssignment t) (rvTupleAssignment u)).mp hu
    exact e.symm.trans (h ⟨t, ht⟩)

private theorem topFiber_carrier {m k : ℕ} (Q : Pair S n m k) (a : Fin n → K) :
    (Q.fiberComponent a k).carrier = {t | (a, t) ∈ Q.graphFamily.carrier} :=
  (Q.fiberLe a).degreeSet_self_of_ne_zero (Q.fiberLe_labels_ne_zero a)

private theorem topFiber_form {m k : ℕ} (Q : Pair S n m k) (a : Fin n → K)
    (x : (Q.fiberComponent a k).carrier) : (Q.fiberComponent a k).form x = x.val (Fin.last m) := rfl

private theorem named_topFiber_eq {j m k : ℕ} (Q : Pair S n m k) (a : Fin n → K)
    (q : Fin j → RV0 O) (R : SizedRow S j (m + 1) k)
    (v : R.scheme.valid (rvTupleAssignment q))
    (inc : ∀ s, (RvBase q).carrier s ⊆ (Base S a).carrier s)
    (hc : R.carrier q = {t | (a, t) ∈ Q.graphFamily.carrier})
    (hl : R.CoordinateLabels (Fin.castLE (Nat.le.step Q.head.le)) q)
    (hf : ∀ t w, R.formRel q t w → w = t (Fin.last m)) :
    baseChangeObj inc (R.obj q v) = Q.fiberComponent a k := by
  refine muRVObject_eq_of_data (V := baseChangeObj inc (R.obj q v))
    (U := Q.fiberComponent a k) rfl ?_ ?_
  · change R.carrier q = _
    rw [hc, topFiber_carrier]
    ext t
    rfl
  · intro x
    change (R.obj q v).label x = _ ∧ (R.obj q v).form x = _
    constructor
    · rw [Q.topFiber_label, (R.coordinateLabels_iff _ q v).mp hl x]
      funext i
      exact congrArg x.val (Fin.ext rfl)
    · rw [topFiber_form]
      exact hf _ _ ((R.formRel_iff q v _ _).mpr ⟨x.property, rfl⟩)

private def SizedRow.CoordinateForm {j m k : ℕ} (R : SizedRow S j m k)
    (idx : Fin m) (q : Fin j → RV0 O) :=
  ∀ t w, R.formRel q t w → w = t idx

private theorem SizedRow.coordinateForm_definable {j m k : ℕ} (R : SizedRow S j m k)
    (idx : Fin m) : isRVSet M₀ S {q | R.CoordinateForm idx q} := by
  have hd : isRVSet M₀ S {q | ∀ (t : Fin m → RV0 O) (w : Fin 1 → RV0 O),
      R.formRel q t (w 0) → w 0 = t idx} := by
    apply isRVSet_forall_two
    apply isRVSet_forall_two
    exact isRVSet_imp R.weights_definable
      (isRVSet_eq (S := S) (Sum.inr (0 : Fin 1) : (Fin j ⊕ Fin m) ⊕ Fin 1) (.inl (.inr idx)))
  exact rvDef_congr hd fun q => ⟨fun h t w => h t (fun _ => w), fun h t w => h t (w 0)⟩

private def SizedRow.SameSigned {j m k : ℕ} (X Y : SizedRow S j m k) (q : Fin j → RV0 O) :=
  ∀ t u v, X.formRel q t u → Y.formRel q t v → sv u = sv v

private theorem SizedRow.sameSigned_definable {j m k : ℕ} (X Y : SizedRow S j m k) :
    isRVSet M₀ S {q | X.SameSigned Y q} := by
  let ρ : (Fin j ⊕ Fin m) ⊕ Fin 1 → ((Fin j ⊕ Fin m) ⊕ Fin 1) ⊕ Fin 1 :=
    Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  have hd : isRVSet M₀ S {q | ∀ (t : Fin m → RV0 O) (u v : Fin 1 → RV0 O),
      X.formRel q t (u 0) → Y.formRel q t (v 0) → sv (u 0) = sv (v 0)} := by
    apply isRVSet_forall_two
    apply isRVSet_forall_two
    apply isRVSet_forall_two
    exact isRVSet_imp (isRVSet_precomp Sum.inl X.weights_definable)
      (isRVSet_imp (isRVSet_precomp ρ Y.weights_definable)
        (isRVSet_signedValue_eq (S := S) (.inl (.inr 0) : ((Fin j ⊕ Fin m) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)))
  exact rvDef_congr hd fun q =>
    ⟨fun h t u v => h t (fun _ => u) (fun _ => v), fun h t u v => h t (u 0) (v 0)⟩

private def SizedRow.Bound {j m k : ℕ} (X : SizedRow S j m k) (q : Fin j → RV0 O)
    (w : Fin 3 → RV0 O) : Prop :=
  w 0 ≠ 0 ∧ w 2 = 1 ∧ w 0 * w 1 = w 2 ∧
    ∀ t ∈ X.carrier q, ∀ i, unsignedValue O (w 0) ≤ unsignedValue O (t i) ∧
      unsignedValue O (t i) ≤ unsignedValue O (w 1)

private theorem SizedRow.bound_definable {j m k : ℕ} (X : SizedRow S j m k) :
    isRVSet M₀ S {v : Fin j ⊕ Fin 3 → RV0 O | X.Bound (v ∘ Sum.inl) (v ∘ Sum.inr)} := by
  let I := (Fin j ⊕ Fin 3) ⊕ Fin m
  let lo : I := .inl (.inr 0)
  let hi : I := .inl (.inr 1)
  have hb : isRVSet M₀ S {v : I → RV0 O |
      ∀ i, unsignedValue O (v lo) ≤ unsignedValue O (v (.inr i)) ∧
        unsignedValue O (v (.inr i)) ≤ unsignedValue O (v hi)} :=
    rvDef_congr (isRVSet_iInter fun i : Fin m =>
      isRVSet_inter (isRVSet_compl (isRVSet_unsignedValue_lt (.inr i) lo))
        (isRVSet_compl (isRVSet_unsignedValue_lt hi (.inr i)))) (fun v => by
        simp only [mem_iInter, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt])
  have hall : isRVSet M₀ S {v : Fin j ⊕ Fin 3 → RV0 O | ∀ t ∈ X.carrier (v ∘ Sum.inl),
      ∀ i, unsignedValue O (v (.inr 0)) ≤ unsignedValue O (t i) ∧
        unsignedValue O (t i) ≤ unsignedValue O (v (.inr 1))} := by
    apply isRVSet_forall_two
    exact isRVSet_imp
      (isRVSet_precomp (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) X.tags_definable) hb
  exact isRVSet_inter (isRVSet_compl (isRVSet_eq_param (.inr 0 : Fin j ⊕ Fin 3) 0 zero_mem_base))
    (isRVSet_inter (isRVSet_eq_param (.inr 2 : Fin j ⊕ Fin 3) 1 one_mem_base)
      (isRVSet_inter (rvDef_congr (isRVSet_mul (.inr 0 : Fin j ⊕ Fin 3) (.inr 1) (.inr 2))
        (fun _ => eq_comm)) hall))

private theorem SizedRow.exists_bound_graph {j m k : ℕ} (X : SizedRow S j m k)
    (Ia : ∀ {d : ℕ} (a : Fin d → K), ContractionComparisonInputs (baseAt S a))
    (q : Fin j → RV0 O) (hb : IsDoublyBoundedRV O (X.carrier q)) :
    ∃ B : Set (Fin j ⊕ Fin 3 → RV0 O), isRVSet M₀ S B ∧
      (∃! w, Sum.elim q w ∈ B) ∧
      ∀ z w, Sum.elim z w ∈ B → X.Bound z w := by
  have base : S.adjoinRV (range q) = RvBase q :=
    sortedSubstructure_eq_of_carriers (S.adjoinRV_range q)
  have hn : ∃ w, X.Bound q w := by
    obtain ⟨δ, hδ, h⟩ := (isDoublyBoundedRV_iff _).mp hb
    obtain ⟨b, eq⟩ := unsignedValue_surjective O δ
    have hb : b ≠ 0 := fun he => hδ (eq.symm.trans (he ▸ map_zero (unsignedValue O)))
    refine ⟨![b, b⁻¹, 1], hb, rfl, by simpa using mul_inv_cancel₀ (G₀ := RV0 O) hb, fun t ht i => ?_⟩
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, unsignedValue_inv, eq] using h t ht i
  have hD : isRVSet M₀ (S.adjoinRV (range q)) {w | X.Bound q w} := by
    rw [base]
    let ρ : ∀ s, RVVariables (Fin j ⊕ Fin 3) s → SumVariables (RVV j) (RVV 3) s
      | .vf => PEmpty.elim
      | .rv => id
    have h := definable_scheme_at_fiber (rvTupleAssignment (X := Z) q) _
      (X.bound_definable.pullback_relabel ρ)
    exact h
  obtain ⟨w, hw, dw⟩ := exists_definable_rv_point_adjoinRV Ia q hD hn
  rw [base] at dw
  obtain ⟨F, hF, eqF⟩ := definable_fiber_as_scheme (rvTupleAssignment (X := Z) q)
    (fun t : SortedAssignment Z (RVV 3) => t .rv = w) dw
  let ρ : ∀ s, SumVariables (RVV j) (RVV 3) s → RVVariables (Fin j ⊕ Fin 3) s
    | .vf => Sum.elim PEmpty.elim PEmpty.elim
    | .rv => id
  let B : Set (Fin j ⊕ Fin 3 → RV0 O) :=
    {u | appendAssignments (rvTupleAssignment (u ∘ Sum.inl))
      (rvTupleAssignment (u ∘ Sum.inr)) ∈ F ∧ X.Bound (u ∘ Sum.inl) (u ∘ Sum.inr)}
  have hcode (u : Fin j ⊕ Fin 3 → RV0 O) : (fun s => rvAssignment u s ∘ ρ s) =
      appendAssignments (rvTupleAssignment (u ∘ Sum.inl)) (rvTupleAssignment (u ∘ Sum.inr)) := by
    funext s i
    cases s
    · rcases i with i | i <;> exact i.elim
    · rcases i with i | i <;> rfl
  have db : isRVSet M₀ S B := isRVSet_inter
    (rvDef_congr (rvDef_of_sorted (hF.pullback_relabel ρ)) fun u => by
      change (fun s => rvAssignment u s ∘ ρ s) ∈ F ↔ _
      rw [hcode]
      rfl)
    X.bound_definable
  refine ⟨B, db, ⟨w, ⟨(eqF _).mpr rfl, hw⟩, ?_⟩, fun _ _ h => h.2⟩
  intro w' hw'
  exact (eqF _).mp hw'.1

private theorem rvDef_unique {j m : ℕ} {B : Set (Fin j ⊕ Fin m → RV0 O)}
    (hB : isRVSet M₀ S B) : isRVSet M₀ S {q | ∃! w, Sum.elim q w ∈ B} := by
  let I := (Fin j ⊕ Fin m) ⊕ Fin m
  let ρ : Fin j ⊕ Fin m → I := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  have hEq : isRVSet M₀ S {t : I → RV0 O | t ∘ Sum.inl ∘ Sum.inr = t ∘ Sum.inr} :=
    rvDef_congr (isRVSet_iInter fun i : Fin m => isRVSet_eq (S := S) (.inl (.inr i) : I) (.inr i))
      (fun _ => ⟨fun h => funext fun i => mem_iInter.mp h i, fun h => mem_iInter.mpr (congrFun h)⟩)
  have h : isRVSet M₀ S {q | ∃ w : Fin m → RV0 O, Sum.elim q w ∈ B ∧
      ∀ w' : Fin m → RV0 O, Sum.elim q w' ∈ B → w = w'} := by
    apply isRVSet_exists_two
    refine isRVSet_inter (rvDef_congr hB fun v => ?_) ?_
    · have he : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext i; cases i <;> rfl
      change v ∈ B ↔ Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) ∈ B
      rw [he]
    · apply isRVSet_forall_two
      refine isRVSet_imp (rvDef_congr (isRVSet_precomp ρ hB) fun v => ?_) hEq
      have he : v ∘ ρ = Sum.elim (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inr) := by
        funext i
        cases i <;> rfl
      change v ∘ ρ ∈ B ↔ Sum.elim (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inr) ∈ B
      rw [he]
  exact rvDef_congr h fun q =>
    ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, fun w' hw' => (h w' hw').symm⟩,
      fun ⟨w, hw, h⟩ => ⟨w, hw, fun w' hw' => (h w' hw').symm⟩⟩

private def historyRows {j m : ℕ} (C : Set (Fin n → K)) (label : (Fin n → K) → Fin j → RV0 O)
    (U : Set ((Fin n → K) × (Fin m → RV0 O))) (q : Fin j → RV0 O) :=
  {t | ∃ a ∈ C, label a = q ∧ (a, t) ∈ U}

private theorem historyRows_definable {j m : ℕ} {C : Set (Fin n → K)}
    {label : (Fin n → K) → Fin j → RV0 O} {U : Set ((Fin n → K) × (Fin m → RV0 O))}
    (hl : MP S (fun a q => a ∈ C ∧ label a = q)) (hu : MP S (fun a t => (a, t) ∈ U)) :
    isRVSet M₀ S {v : Fin j ⊕ Fin m → RV0 O | v ∘ Sum.inr ∈ historyRows C label U (v ∘ Sum.inl)} := by
  apply IntegrationTCVF.Section4.isRVSet_of_mixedPred
  let ren : Fin n → Empty ⊕ Fin n := Sum.inr
  refine (((hl.comap ren Sum.inl).and (hu.comap ren Sum.inr)).exists_vf).congr fun _ _ => ?_
  exact ⟨fun ⟨a, ⟨ha, he⟩, ht⟩ => ⟨a, ha, he, ht⟩, fun ⟨a, ha, he, ht⟩ => ⟨a, ⟨ha, he⟩, ht⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem historyRows_at {j m : ℕ} {C : Set (Fin n → K)}
    {label : (Fin n → K) → Fin j → RV0 O} {U : Set ((Fin n → K) × (Fin m → RV0 O))}
    (h : ∀ a ∈ C, ∀ b ∈ C, label a = label b → ∀ t, (a, t) ∈ U ↔ (b, t) ∈ U)
    {a : Fin n → K} (ha : a ∈ C) {q : Fin j → RV0 O} (he : label a = q) :
    historyRows C label U q = {t | (a, t) ∈ U} := by
  ext t
  exact ⟨fun ⟨b, hb, e, ht⟩ => (h b hb a ha (e.trans he.symm) t).mp ht,
    fun ht => ⟨a, ha, he, ht⟩⟩

private theorem SizedRow.carrier_eq_definable {j m k : ℕ} (R : SizedRow S j m k)
    (C : (Fin j → RV0 O) → Set (Fin m → RV0 O))
    (hC : isRVSet M₀ S {v : Fin j ⊕ Fin m → RV0 O | v ∘ Sum.inr ∈ C (v ∘ Sum.inl)}) :
    isRVSet M₀ S {q | R.carrier q = C q} :=
  rvDef_congr (isRVSet_forall_two (rvDef_iff R.tags_definable hC))
    (fun _ => ⟨Set.ext, fun e _ => e ▸ Iff.rfl⟩)

private structure BridgePiece (S : SortedSubstructure M₀) (j r s k : ℕ)
    (Q : Pair S n r k) (V : Pair S n s k)
    (C : Set (Fin n → K)) (label : (Fin n → K) → Fin j → RV0 O) where
  domain : Set (Fin j → RV0 O)
  definable : isRVSet M₀ S domain
  left : SizedRow S j (r + 1) k
  right : SizedRow S j (s + 1) k
  X : SizedRow S j (k + 1) k
  Y : SizedRow S j (k + 1) k
  boundGraph : Set (Fin j ⊕ Fin 3 → RV0 O)
  boundDef : isRVSet M₀ S boundGraph
  boundValid : ∀ q w, Sum.elim q w ∈ boundGraph → X.Bound q w
  compares : ∀ q ∈ domain, RowCmp left.scheme X.scheme rfl rfl q ∧
    RowCmp right.scheme Y.scheme rfl rfl q
  leftMatches : ∀ q ∈ domain, left.carrier q = historyRows C label Q.graphFamily.carrier q ∧
    left.CoordinateLabels (Fin.castLE (Nat.le.step Q.head.le)) q ∧ left.CoordinateForm (Fin.last r) q
  rightMatches : ∀ q ∈ domain, right.carrier q = historyRows C label V.graphFamily.carrier q ∧
    right.CoordinateLabels (Fin.castLE (Nat.le.step V.head.le)) q ∧ right.CoordinateForm (Fin.last s) q
  middleMatches : ∀ q ∈ domain, X.carrier q = Y.carrier q ∧ X.CoordinateLabels Fin.castSucc q ∧
    Y.CoordinateLabels Fin.castSucc q ∧ X.SameSigned Y q ∧ ∃! w, Sum.elim q w ∈ boundGraph

private theorem object_eq_rows {T : SortedSubstructure M₀} {m k : ℕ}
    {U V : MuRVObject M₀ T k} (e : U = V) (hU : U.arity = m) (hV : V.arity = m) :
    (∀ t : Fin m → RV0 O, t ∘ Fin.cast hU ∈ U.carrier ↔ t ∘ Fin.cast hV ∈ V.carrier) ∧
    ∀ (t : Fin m → RV0 O) (hu : t ∘ Fin.cast hU ∈ U.carrier) (hv : t ∘ Fin.cast hV ∈ V.carrier),
      U.label ⟨t ∘ Fin.cast hU, hu⟩ = V.label ⟨t ∘ Fin.cast hV, hv⟩ ∧
      U.form ⟨t ∘ Fin.cast hU, hu⟩ = V.form ⟨t ∘ Fin.cast hV, hv⟩ := by
  subst V
  exact ⟨fun _ => Iff.rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩

private theorem exists_bridgePiece {j k r s : ℕ} (I : ContractionComparisonInputs S)
    (Ia : ∀ {d : ℕ} (a : Fin d → K), ContractionComparisonInputs (baseAt S a))
    (Q : Pair S n r k) (V : Pair S n s k) (hQ : Pr Q.carrier Q.form) (hV : Pr V.carrier V.form)
    {C : Set (Fin n → K)} {label : (Fin n → K) → Fin j → RV0 O}
    (hlabel : MP S (fun a q => a ∈ C ∧ label a = q))
    (hconst : ∀ a ∈ C, ∀ b ∈ C, label a = label b →
      (∀ t, (a,t) ∈ Q.graphFamily.carrier ↔ (b,t) ∈ Q.graphFamily.carrier) ∧
      (∀ t, (a,t) ∈ V.graphFamily.carrier ↔ (b,t) ∈ V.graphFamily.carrier))
    {q : Fin j → RV0 O} (a : Fin n → K) (ha : a ∈ C) (he : label a = q)
    (inc : ∀ s, (RvBase q).carrier s ⊆ (Base S a).carrier s)
    (down : RVDefinitionsDescend (RvBase q) (Base S a))
    (hb : RVBridge (Q.properTopFiberDb hQ a) (V.properTopFiberDb hV a)) :
    ∃ F : BridgePiece S j r s k Q V C label, q ∈ F.domain := by
  have base : S.adjoinRV (range q) = RvBase q :=
    sortedSubstructure_eq_of_carriers (S.adjoinRV_range q)
  let alg : RVAlgebraInputs (RvBase q) := base ▸ rvAlgebraInputs_adjoinRV I Ia q
  have sat : RealizesFinitelySatisfiableTypes M₀ (WithBase (RvBase q).carrier (RVV k))
      (BaseAssignments (RvBase q).carrier (RVV k)) := base ▸ saturation_adjoinRV Ia q k
  let desc (U : (muRVdb M₀ (Base S a)).Obj k) :
      (muRVdb M₀ (RvBase q)).Obj k := ⟨descendObj down U.1, U.2⟩
  have dcmp {U V : (muRVdb M₀ (Base S a)).Obj k} (h : IspDb U V) : IspDb (desc U) (desc V) := by
    apply ispDb_of_rvDefinitionsDescend inc down
    exact h
  obtain ⟨X, Y, e, cx, cy⟩ := hb
  have eg : (desc X).1.toGamma = (desc Y).1.toGamma := by
    obtain ⟨⟨RX, fx, hfx, gfx⟩, bx⟩ := X
    obtain ⟨⟨RY, fy, hfy, gfy⟩, by'⟩ := Y
    have hre := congrArg MuGammaRVObject.toRVObject e
    change RX = RY at hre
    subst RY
    have hf := (MuGammaRVObject.mk.inj e).2
    have hf' : (desc ⟨⟨RX, fx, hfx, gfx⟩, bx⟩).1.toGamma.form =
        (desc ⟨⟨RX, fy, hfy, gfy⟩, by'⟩).1.toGamma.form := eq_of_heq hf
    exact (MuGammaRVObject.mk.injEq ..).mpr ⟨rfl, heq_of_eq hf'⟩
  obtain ⟨X', Y', ax, ay, hc, lx, ly, hs, hb, hx, hy⟩ :=
    recode_rvBridge alg (U := desc (Q.properTopFiberDb hQ a)) (V := desc (V.properTopFiberDb hV a))
      ⟨desc X, desc Y, eg, dcmp cx, dcmp cy⟩
  obtain ⟨A, av, ae⟩ := exists_sizedRow q (desc (Q.properTopFiberDb hQ a)).1 rfl sat
  obtain ⟨B, bv, be⟩ := exists_sizedRow q (desc (V.properTopFiberDb hV a)).1 rfl sat
  obtain ⟨R, rv, re⟩ := exists_sizedRow q X'.1 ax sat
  obtain ⟨T, tv, te⟩ := exists_sizedRow q Y'.1 ay sat
  have hx' : RowCmp A.scheme R.scheme rfl rfl q := by
    have ba : (A.obj q av).IsDoublyBounded := ae.symm ▸ (desc (Q.properTopFiberDb hQ a)).2
    have br : (R.obj q rv).IsDoublyBounded := re.symm ▸ X'.2
    refine ⟨av, rv, ba, br, ?_⟩
    change IspDb ⟨A.obj q av, _⟩ ⟨R.obj q rv, _⟩
    have e₁ : (⟨A.obj q av, ba⟩ : (muRVdb M₀ (RvBase q)).Obj k) = desc (Q.properTopFiberDb hQ a) :=
      Subtype.ext ae
    have e₂ : (⟨R.obj q rv, br⟩ : (muRVdb M₀ (RvBase q)).Obj k) = X' := Subtype.ext re
    exact e₁.symm ▸ e₂.symm ▸ hx
  have hy' : RowCmp B.scheme T.scheme rfl rfl q := by
    have bb : (B.obj q bv).IsDoublyBounded := be.symm ▸ (desc (V.properTopFiberDb hV a)).2
    have bt : (T.obj q tv).IsDoublyBounded := te.symm ▸ Y'.2
    refine ⟨bv, tv, bb, bt, ?_⟩
    change IspDb ⟨B.obj q bv, _⟩ ⟨T.obj q tv, _⟩
    have e₁ : (⟨B.obj q bv, bb⟩ : (muRVdb M₀ (RvBase q)).Obj k) = desc (V.properTopFiberDb hV a) :=
      Subtype.ext be
    have e₂ : (⟨T.obj q tv, bt⟩ : (muRVdb M₀ (RvBase q)).Obj k) = Y' := Subtype.ext te
    exact e₁.symm ▸ e₂.symm ▸ hy
  obtain ⟨D, hd, hqD, dc⟩ := rowCmp_definable_piece I Ia A.scheme R.scheme rfl rfl q hx'
  obtain ⟨E, he', hqE, ec⟩ := rowCmp_definable_piece I Ia B.scheme T.scheme rfl rfl q hy'
  have endpoint {m : ℕ} (W : Pair S n m k) (hw : Pr W.carrier W.form)
      (F : SizedRow S j (m + 1) k) (v : F.scheme.valid (rvTupleAssignment q))
      (e : F.obj q v = (desc (W.properTopFiberDb hw a)).1)
      (hf : ∀ x ∈ C, ∀ y ∈ C, label x = label y →
        ∀ t, (x,t) ∈ W.graphFamily.carrier ↔ (y,t) ∈ W.graphFamily.carrier) :
      F.carrier q = historyRows C label W.graphFamily.carrier q ∧
        F.CoordinateLabels (Fin.castLE (Nat.le.step W.head.le)) q ∧ F.CoordinateForm (Fin.last m) q := by
    have e' : baseChangeObj inc (F.obj q v) = W.fiberComponent a k := by
      rw [e]
      change baseChangeObj inc (descendObj down (W.fiberComponent a k)) = _
      cases W.fiberComponent a k
      rfl
    have rows := object_eq_rows e' (m := m + 1) rfl rfl
    refine ⟨?_, (F.coordinateLabels_iff _ q v).mpr ?_, ?_⟩
    · rw [historyRows_at hf ha he]
      ext t
      exact (rows.1 t).trans (Iff.of_eq (congrArg (t ∈ ·) (topFiber_carrier W a)))
    · intro x
      have hx := (rows.1 x.val).mp x.property
      exact ((rows.2 x.val x.property hx).1).trans (W.topFiber_label a ⟨x.val, hx⟩)
    · intro t w ht
      obtain ⟨ht, eq⟩ := (F.formRel_iff q v t w).mp ht
      have hw := (rows.1 t).mp ht
      exact eq.symm.trans (((rows.2 t ht hw).2).trans (topFiber_form W a ⟨t, hw⟩))
  have left := endpoint Q hQ A av ae (fun a ha b hb e => (hconst a ha b hb e).1)
  have right := endpoint V hV B bv be (fun a ha b hb e => (hconst a ha b hb e).2)
  have mid : R.carrier q = T.carrier q ∧ R.CoordinateLabels Fin.castSucc q ∧
      T.CoordinateLabels Fin.castSucc q ∧ R.SameSigned T q ∧ IsDoublyBoundedRV O (R.carrier q) := by
    obtain ⟨x, bx⟩ := X'
    obtain ⟨y, by'⟩ := Y'
    change R.obj q rv = x at re
    change T.obj q tv = y at te
    subst x y
    change (∀ t, t ∘ Fin.cast ax ∈ R.carrier q ↔ t ∘ Fin.cast ay ∈ T.carrier q) at hc
    refine ⟨Set.ext hc, (R.coordinateLabels_iff _ q rv).mpr (fun x => lx x.val x.property),
      (T.coordinateLabels_iff _ q tv).mpr (fun x => ly x.val x.property), ?_, hb⟩
    intro t u v hu hv
    obtain ⟨hu', eu⟩ := (R.formRel_iff q rv t u).mp hu
    obtain ⟨hv', ev⟩ := (T.formRel_iff q tv t v).mp hv
    exact (congrArg sv eu.symm).trans ((hs t hu' hv').trans (congrArg sv ev))
  obtain ⟨G, dg, hg, admissible⟩ := R.exists_bound_graph Ia q mid.2.2.2.2
  let leftGood (z) := A.carrier z = historyRows C label Q.graphFamily.carrier z ∧
    A.CoordinateLabels (Fin.castLE (Nat.le.step Q.head.le)) z ∧ A.CoordinateForm (Fin.last r) z
  let rightGood (z) := B.carrier z = historyRows C label V.graphFamily.carrier z ∧
    B.CoordinateLabels (Fin.castLE (Nat.le.step V.head.le)) z ∧ B.CoordinateForm (Fin.last s) z
  let middleGood (z) := R.carrier z = T.carrier z ∧ R.CoordinateLabels Fin.castSucc z ∧
    T.CoordinateLabels Fin.castSucc z ∧ R.SameSigned T z ∧ ∃! w, Sum.elim z w ∈ G
  have dl : isRVSet M₀ S {z | leftGood z} :=
    isRVSet_inter (A.carrier_eq_definable _ (historyRows_definable hlabel (MixedPred.of_set Q.graph)))
      (isRVSet_inter (A.coordinateLabels_definable _) (A.coordinateForm_definable _))
  have dr : isRVSet M₀ S {z | rightGood z} :=
    isRVSet_inter (B.carrier_eq_definable _ (historyRows_definable hlabel (MixedPred.of_set V.graph)))
      (isRVSet_inter (B.coordinateLabels_definable _) (B.coordinateForm_definable _))
  have dm : isRVSet M₀ S {z | middleGood z} :=
    isRVSet_inter (R.carrier_eq_definable _ T.tags_definable)
      (isRVSet_inter (R.coordinateLabels_definable _) (isRVSet_inter (T.coordinateLabels_definable _)
        (isRVSet_inter (R.sameSigned_definable T) (rvDef_unique dg))))
  exact ⟨⟨D ∩ E ∩ ({z | leftGood z} ∩ ({z | rightGood z} ∩ {z | middleGood z})),
    isRVSet_inter (isRVSet_inter hd he') (isRVSet_inter dl (isRVSet_inter dr dm)),
    A, B, R, T, G, dg, admissible, fun z hz => ⟨dc z hz.1.1, ec z hz.1.2⟩,
    fun _ hz => hz.2.1, fun _ hz => hz.2.2.1, fun _ hz => hz.2.2.2⟩,
    ⟨⟨hqD, hqE⟩, left, right, mid.1, mid.2.1, mid.2.2.1, mid.2.2.2.1, hg⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem mem_formGraph_image {m : ℕ}
    (A : Set ((Fin n → K) × (Fin m → RV0 O))) (w : (Fin n → K) × (Fin m → RV0 O) → RV0 O)
    (a : Fin n → K) (t : Fin (m + 1) → RV0 O) :
    (a, t) ∈ formGraph w '' A ↔ (a, Fin.init t) ∈ A ∧ t (Fin.last m) = w (a, Fin.init t) := by
  constructor
  · rintro ⟨⟨b, u⟩, hu, e⟩
    have ha : b = a := congrArg Prod.fst e
    have ht : Fin.snoc u (w (b,u)) = t := congrArg Prod.snd e
    rw [← ht, Fin.init_snoc, Fin.snoc_last, ← ha]
    exact ⟨hu, rfl⟩
  · rintro ⟨ht, e⟩
    refine ⟨(a, Fin.init t), ht, Prod.ext rfl ?_⟩
    change Fin.snoc (Fin.init t) (w (a, Fin.init t)) = t
    rw [← e]
    exact Fin.snoc_init_self t

private def pairOfFormGraph {m k : ℕ} (A : Set ((Fin n → K) × (Fin m → RV0 O)))
    (w : (Fin n → K) × (Fin m → RV0 O) → RV0 O)
    (hd : MP S (fun a t => (a,t) ∈ A)) (head : HeadStart A k)
    (h0 : ∀ p ∈ A, w p ≠ 0)
    (hw : MP S (fun a (t : Fin m ⊕ Fin 1 → RV0 O) =>
      (a, t ∘ Sum.inl) ∈ A ∧ t (.inr 0) = w (a, t ∘ Sum.inl))) : Pair S n m k where
  carrier := A
  definable := hd
  head := head
  form := w
  nonzero := h0
  graph := by
    have h := hw.comap id (Sum.elim Fin.castSucc (fun _ => Fin.last m))
    exact h.congr fun a t => (mem_formGraph_image A w a t).symm

private theorem pullback_history {j : ℕ} {m : Type} {C : Set (Fin n → K)}
    {label : (Fin n → K) → Fin j → RV0 O}
    (h : MP S (fun a q => a ∈ C ∧ label a = q))
    {U : Set (Fin j ⊕ m → RV0 O)} (hU : isRVSet M₀ S U) :
    MP S (fun a (t : m → RV0 O) => a ∈ C ∧ Sum.elim (label a) t ∈ U) := by
  have hg := h.comap id (Sum.inr : Fin j → m ⊕ Fin j)
  have hu := DefFnRep.mixedOfRV (I := Fin n) (isRVSet_precomp (Sum.elim Sum.inr Sum.inl) hU)
  refine (DefFnRep.mixedExistsRV (hg.and hu)).congr fun a t => ?_
  change (∃ q, (a ∈ C ∧ label a = q) ∧ Sum.elim t q ∘ Sum.elim Sum.inr Sum.inl ∈ U) ↔ _
  have eq (q : Fin j → RV0 O) : Sum.elim t q ∘ Sum.elim Sum.inr Sum.inl = Sum.elim q t := by
    funext i
    cases i <;> rfl
  simp only [eq]
  exact ⟨fun ⟨q, ⟨ha, he⟩, ht⟩ => ⟨ha, he.symm ▸ ht⟩, fun ⟨ha, ht⟩ => ⟨_, ⟨ha, rfl⟩, ht⟩⟩

private theorem history_base_inclusion {j : ℕ} {C : Set (Fin n → K)}
    {label : (Fin n → K) → Fin j → RV0 O} (h : MP S (fun a q => a ∈ C ∧ label a = q))
    (a : Fin n → K) (ha : a ∈ C) (Ha : IntegrationBaseInputs (Base S a)) :
    ∀ s, (RvBase (label a)).carrier s ⊆ (Base S a).carrier s := by
  have base : S.adjoinRV (range (label a)) = RvBase (label a) :=
    sortedSubstructure_eq_of_carriers (S.adjoinRV_range (label a))
  rw [← base]
  apply SortedSubstructure.adjoinRV_le (le_baseAt a)
  have hsingle : isRVSet M₀ (Base S a) ({label a} : Set (Fin j → RV0 O)) := by
    let ρ : ∀ s, VRVars (Fin n) (Fin j) s →
      SumVariables (MixedVariables n Empty) (RVV j) s
      | .vf => Sum.inl
      | .rv => Sum.inr
    obtain ⟨φ, hφ⟩ := definable_scheme_at_fiber (fieldTupleAssignment (X := Z) a) _
      (h.pullback_relabel ρ)
    refine ⟨φ, fun q => ?_⟩
    refine (Iff.trans ?_ (hφ q))
    change q .rv = label a ↔ a ∈ C ∧ label a = q .rv
    exact ⟨fun e => ⟨ha, e.symm⟩, fun e => e.2.symm⟩
  rintro _ ⟨i, rfl⟩
  exact rv_tuple_mem_of_definable_singleton Ha.lift.elemBase _ hsingle i

private theorem topFiber_iso_of_row {j k : ℕ} (X : Pair S n (k + 1) k)
    (a : Fin n → K) (q : Fin j → RV0 O) (R : SizedRow S j (k + 1) k)
    (v : R.scheme.valid (rvTupleAssignment q))
    (I : RVAlgebraInputs (Base S a)) (inc : ∀ s, (RvBase q).carrier s ⊆ (Base S a).carrier s)
    (hc : R.carrier q = {t | (a,t) ∈ X.carrier})
    (hl : R.CoordinateLabels Fin.castSucc q)
    (hf : ∀ t (ht : t ∈ R.carrier q), R.formRel q t (X.form (a,t))) :
    (baseChangeObj inc (R.obj q v)).Isomorphic (X.fiberComponent a k) := by
  let U := X.fiberComponent a k
  let V := baseChangeObj inc (R.obj q v)
  have hm (t : Fin (k + 1 + 1) → RV0 O) :
      t ∈ U.carrier ↔ Fin.init t ∈ V.carrier ∧ t (Fin.last (k + 1)) = X.form (a, Fin.init t) := by
    change t ∈ (X.fiberComponent a k).carrier ↔ _
    rw [topFiber_carrier]
    exact (mem_formGraph_image X.carrier X.form a t).trans (by rw [show V.carrier = R.carrier q from rfl, hc]; rfl)
  let e : U.carrier ≃ V.carrier :=
    { toFun := fun t => ⟨Fin.init t.val, ((hm _).mp t.property).1⟩
      invFun := fun t => ⟨Fin.snoc t.val (X.form (a,t.val)),
        (hm _).mpr (by
          let u : Fin (k + 1) → RV0 O := t.val
          let z : Fin (k + 1 + 1) → RV0 O := Fin.snoc u (X.form (a,u))
          change Fin.init z ∈ R.carrier q ∧ z (Fin.last (k + 1)) = X.form (a, Fin.init z)
          have he : Fin.init z = u := Fin.init_snoc _ _
          have he' : z (Fin.last (k + 1)) = X.form (a,u) := Fin.snoc_last _ _
          rw [he, he']
          exact ⟨t.property, rfl⟩)⟩
      left_inv := fun t => Subtype.ext (by
        change Fin.snoc (Fin.init t.val) (X.form (a, Fin.init t.val)) = t.val
        rw [← ((hm _).mp t.property).2]
        exact Fin.snoc_init_self _)
      right_inv := fun t => by
        apply Subtype.ext
        let u : Fin (k + 1) → RV0 O := t.val
        change Fin.init (Fin.snoc (α := fun _ => RV0 O) u (X.form (a,u))) = u
        exact Fin.init_snoc _ _ }
  apply MuRVObject.isomorphic_symm' I
  refine isomorphic_of_diamond_recoding I.laws I.sat e ?_ ?_ ?_
  · exact rvGraph_comp_coords (fun t : U.carrier => t.val)
      (definable_identity_label M₀ (Base S a) U.definable) Fin.castSucc
  · intro t
    change (R.obj q v).label (e t) = (X.fiberComponent a k).label t
    rw [X.topFiber_label, (R.coordinateLabels_iff _ q v).mp hl (e t)]
    funext i
    exact congrArg t.val (Fin.ext rfl)
  · intro t
    change (R.obj q v).form (e t) = (X.fiberComponent a k).form t
    exact (((R.formRel_iff q v _ _).mp (hf (e t).val (e t).property)).choose_spec).trans
      (((hm _).mp t.property).2.symm.trans (topFiber_form X a t).symm)

private theorem valueBound_of_graph {j : ℕ} (I : CovarianceInputs (L := L) O P H.rv.terms)
    {D : Set (Fin j → RV0 O)} {G : Set (Fin j ⊕ Fin 3 → RV0 O)}
    (hd : isRVSet M₀ S D) (hD : IsDoublyBoundedRV O D)
    (hg : isRVSet M₀ S G) (hG : ∀ q ∈ D, ∃! w, Sum.elim q w ∈ G)
    (hn : ∀ q ∈ D, ∀ w, Sum.elim q w ∈ G → w 0 ≠ 0) :
    ∃ δ : O.ValueGroup, δ ≠ 0 ∧
      ∀ q ∈ D, ∀ w, Sum.elim q w ∈ G → δ ≤ unsignedValue O (w 0) := by
  classical
  let g (q : Fin j → RV0 O) := if hq : q ∈ D then unsignedValue O ((hG q hq).choose 0) else 1
  have eq (q) (hq : q ∈ D) (w) (hw : Sum.elim q w ∈ G) : g q = unsignedValue O (w 0) := by
    change (if h : q ∈ D then unsignedValue O ((hG q h).choose 0) else 1) = _
    rw [dite_eq_left hq, (hG q hq).choose_spec.2 w hw]
  have dg : ValueGraphDefinable (L := L) O P D g := by
    let ρ : Fin j ⊕ Fin 3 → Fin (j + 1) ⊕ Fin 3 := Sum.map Fin.castSucc id
    have h : isRVSet M₀ S {v : Fin (j + 1) → RV0 O | ∃ w : Fin 3 → RV0 O,
        Fin.init v ∈ D ∧ Sum.elim (Fin.init v) w ∈ G ∧
          unsignedValue O (v (Fin.last j)) = unsignedValue O (w 0)} := by
      apply isRVSet_exists_two
      refine isRVSet_inter (isRVSet_precomp (Sum.inl ∘ Fin.castSucc) hd) (isRVSet_inter ?_ ?_)
      · refine rvDef_congr (isRVSet_precomp ρ hg) fun v => ?_
        have he : v ∘ ρ = Sum.elim (Fin.init (v ∘ Sum.inl)) (v ∘ Sum.inr) := by
          funext i
          cases i <;> rfl
        change v ∘ ρ ∈ G ↔ Sum.elim (Fin.init (v ∘ Sum.inl)) (v ∘ Sum.inr) ∈ G
        rw [he]
      · exact isRVSet_unsignedValue_eq (S := S) (Sum.inl (Fin.last j)) (Sum.inr 0)
    obtain ⟨φ, hφ⟩ := h
    apply SortedDefinableOver.mono (A := S.carrier) (B := fun _ => univ) ?_ (fun _ => subset_univ _)
    refine ⟨φ, fun v => ?_⟩
    refine Iff.trans ?_ (hφ v)
    change (Fin.init (v .rv) ∈ D ∧ unsignedValue O (v .rv (Fin.last j)) = g (Fin.init (v .rv))) ↔
      ∃ w, Fin.init (v .rv) ∈ D ∧ Sum.elim (Fin.init (v .rv)) w ∈ G ∧
        unsignedValue O (v .rv (Fin.last j)) = unsignedValue O (w 0)
    exact ⟨fun ⟨hv, he⟩ => ⟨(hG _ hv).choose, hv, (hG _ hv).choose_spec.1,
      he.trans (eq _ hv _ (hG _ hv).choose_spec.1)⟩,
      fun ⟨w, hv, hw, he⟩ => ⟨hv, he.trans (eq _ hv _ hw).symm⟩⟩
  have h := I.value_bound D g hD (fun q hq => by
    rw [eq _ hq _ (hG q hq).choose_spec.1]
    exact unsignedValue_ne_zero O (hn q hq _ (hG q hq).choose_spec.1)) dg
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun q hq w hw => (eq q hq w hw) ▸ (h _ ⟨q, hq, rfl⟩ ()).1⟩

include H fibers cov in
private theorem uniform_rvBridge {k r s : ℕ}
    (Q : Pair S n r k) (V : Pair S n s k)
    (hQ : Pr Q.carrier Q.form) (hV : Pr V.carrier V.form)
    (hb : ∀ a, RVBridge (Q.properTopFiberDb hQ a) (V.properTopFiberDb hV a)) :
    ∃ (X Y : Pair S n (k + 1) k) (hX : Pr X.carrier X.form) (hY : Pr Y.carrier Y.form),
      X.carrier = Y.carrier ∧ (∀ p ∈ X.carrier, p.2 (Fin.last k) ≠ 0) ∧
      (∀ p ∈ X.carrier, sv (X.form p) = sv (Y.form p)) ∧
      (∀ a, IspDb (Q.properTopFiberDb hQ a) (X.properTopFiberDb hX a)) ∧
      (∀ a, IspDb (V.properTopFiberDb hV a) (Y.properTopFiberDb hY a)) := by
  classical
  let C := Prod.fst '' Q.graphFamily.carrier ∪ Prod.fst '' V.graphFamily.carrier
  obtain ⟨j, label, hlabel, hp, hconst⟩ := Q.exists_shared_proper_history H cov V hQ hV
  let I := H.toComparisonInputs cov
  let Ia {d : ℕ} (a : Fin d → K) := (fibers a).toComparisonInputs cov
  let D := label '' C
  have dD : isRVSet M₀ S D := by
    apply IntegrationTCVF.Section4.isRVSet_of_mixedPred
    exact ((hlabel.comap (Sum.inr : Fin n → Empty ⊕ Fin n) id).exists_vf).congr
      (fun _ _ => Iff.rfl)
  have dbD : IsDoublyBoundedRV O D := isDoublyBoundedRV_mono hp.doublyBounded
    (by rintro _ ⟨a, ha, rfl⟩; exact ⟨(a, label a), ⟨ha, rfl⟩, rfl⟩)
  let F := BridgePiece S j r s k Q V C label
  have cover (q : Fin j → RV0 O) (hq : q ∈ D) : ∃ f : F, q ∈ f.domain := by
    obtain ⟨a, ha, he, inc, down⟩ := exists_named_point_of_rv_history fibers cov hlabel hq
    have base : S.adjoinRV (range q) = RvBase q :=
      sortedSubstructure_eq_of_carriers (S.adjoinRV_range q)
    rw [base] at inc down
    exact exists_bridgePiece I (@Ia) Q V hQ hV hlabel hconst a ha he inc down (hb a)
  obtain ⟨J, parts, dparts, inside, disj, union⟩ := finite_definable_partition_of_cover
    (H.lift.satRV j) {p | p .rv ∈ D} dD
    (fun f : F => {p | p .rv ∈ f.domain}) (fun f => f.definable) (fun p hp => cover (p .rv) hp)
  let Idx := {i // i ∈ J}
  let piece (i : Idx) : Set (Fin j → RV0 O) := {q | rvTupleAssignment q ∈ parts i}
  have dpiece (i : Idx) : isRVSet M₀ S (piece i) := rvDef_of_sorted (dparts i)
  have pin (i : Idx) {q : Fin j → RV0 O} (hq : q ∈ piece i) : q ∈ i.val.domain :=
    inside i hq
  have pcover (q : Fin j → RV0 O) (hq : q ∈ D) : ∃ i, q ∈ piece i := by
    have hq' : rvTupleAssignment (X := Z) q ∈ {p : SortedAssignment Z (RVV j) | p .rv ∈ D} := hq
    have hq'' : rvTupleAssignment (X := Z) q ∈ ⋃ i, parts i := union.symm ▸ hq'
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq''
    exact ⟨i, hi⟩
  have psub (i : Idx) (q : Fin j → RV0 O) (hq : q ∈ piece i) : q ∈ D := by
    have h : rvTupleAssignment (X := Z) q ∈ ⋃ i, parts i := mem_iUnion.mpr ⟨i, hq⟩
    have h' : rvTupleAssignment (X := Z) q ∈ {p : SortedAssignment Z (RVV j) | p .rv ∈ D} :=
      union ▸ h
    exact h'
  have puniq {i l : Idx} {q : Fin j → RV0 O} (hi : q ∈ piece i) (hl : q ∈ piece l) : i = l :=
    by_contra fun h => Set.disjoint_left.mp (disj h) hi hl
  let select (a : Fin n → K) (ha : a ∈ C) := (pcover (label a) (mem_image_of_mem _ ha)).choose
  have selected (a : Fin n → K) (ha : a ∈ C) : label a ∈ piece (select a ha) :=
    (pcover (label a) (mem_image_of_mem _ ha)).choose_spec
  let row (i : Idx) : Bool → SizedRow S j (k + 1) k
    | false => i.val.X
    | true => i.val.Y
  have both (i : Idx) (q : Fin j → RV0 O) (hq : q ∈ piece i) (b : Bool) :
      (row i b).carrier q = i.val.X.carrier q := by
    cases b
    · rfl
    · exact (i.val.middleMatches q (pin i hq)).1.symm
  let A : Set ((Fin n → K) × (Fin (k + 1) → RV0 O)) :=
    {p | ∃ ha : p.1 ∈ C, p.2 ∈ (select p.1 ha).val.X.carrier (label p.1)}
  have hA : MP S (fun a t => (a,t) ∈ A) := by
    let Arel (i : Idx) : Set (Fin j ⊕ Fin (k + 1) → RV0 O) :=
      {z | z ∘ Sum.inl ∈ piece i ∧ z ∘ Sum.inr ∈ i.val.X.carrier (z ∘ Sum.inl)}
    have drel (i : Idx) : isRVSet M₀ S (Arel i) :=
      isRVSet_inter (isRVSet_precomp Sum.inl (dpiece i)) i.val.X.tags_definable
    have d : isRVSet M₀ S {z : Fin j ⊕ Fin (k + 1) → RV0 O | ∃ i : Idx, z ∈ Arel i} :=
      rvDef_congr (rvDef_iUnion drel) (fun z => mem_iUnion (x := z))
    refine (pullback_history hlabel d).congr fun a t => ?_
    change (a ∈ C ∧ ∃ i : Idx, label a ∈ piece i ∧ t ∈ i.val.X.carrier (label a)) ↔ _
    constructor
    · rintro ⟨ha, i, hi, ht⟩
      exact ⟨ha, puniq hi (selected a ha) ▸ ht⟩
    · rintro ⟨ha, ht⟩
      exact ⟨ha, select a ha, selected a ha, ht⟩
  have cmpRow (i : Idx) (q : Fin j → RV0 O) (hq : q ∈ piece i) (b : Bool) :
      ∃ v : (row i b).scheme.valid (rvTupleAssignment q), True := by
    have h := i.val.compares q (pin i hq)
    cases b
    · obtain ⟨_, v, _⟩ := h.1
      exact ⟨v, trivial⟩
    · obtain ⟨_, v, _⟩ := h.2
      exact ⟨v, trivial⟩
  let valid (i : Idx) (q : Fin j → RV0 O) (hq : q ∈ piece i) (b : Bool) := (cmpRow i q hq b).choose
  have coord (i : Idx) (q : Fin j → RV0 O) (hq : q ∈ piece i) (b : Bool) :
      (row i b).CoordinateLabels Fin.castSucc q := by
    cases b
    · exact (i.val.middleMatches q (pin i hq)).2.1
    · exact (i.val.middleMatches q (pin i hq)).2.2.1
  let G : Set (Fin j ⊕ Fin 3 → RV0 O) :=
    ⋃ i : Idx, {z | z ∘ Sum.inl ∈ piece i ∧ z ∈ i.val.boundGraph}
  have dG : isRVSet M₀ S G := by
    unfold G
    apply rvDef_iUnion
    intro i
    exact isRVSet_inter (isRVSet_precomp Sum.inl (dpiece i)) i.val.boundDef
  have hg (i : Idx) (q : Fin j → RV0 O) (hq : q ∈ piece i) (t : Fin 3 → RV0 O) :
      Sum.elim q t ∈ G ↔ Sum.elim q t ∈ i.val.boundGraph := by
    rw [mem_iUnion]
    constructor
    · rintro ⟨l, hl, ht⟩
      exact puniq hl hq ▸ ht
    · exact fun ht => ⟨i, hq, ht⟩
  obtain ⟨δ, hδ, hd⟩ := valueBound_of_graph H cov dD dbD dG (fun q hq => by
      obtain ⟨i, hi⟩ := pcover q hq
      exact existsUnique_congr (hg i q hi) |>.mpr (i.val.middleMatches q (pin i hi)).2.2.2.2)
    (fun q hq w hw => by
      obtain ⟨i, hi⟩ := pcover q hq
      exact (i.val.boundValid q w ((hg i q hi w).mp hw)).1)
  have bound (p : (Fin n → K) × (Fin (k + 1) → RV0 O)) (ha : p ∈ A) (i : Fin (k + 1)) :
      δ ≤ unsignedValue O (p.2 i) ∧ unsignedValue O (p.2 i) ≤ δ⁻¹ := by
    obtain ⟨ha, ht⟩ := ha
    let f := select p.1 ha
    have hi := selected p.1 ha
    let hw := (f.val.middleMatches _ (pin f hi)).2.2.2.2.exists
    have hb := f.val.boundValid _ hw.choose hw.choose_spec
    have lo := hd _ (psub f _ hi) _ ((hg f _ hi _).mpr hw.choose_spec)
    have hmul := hb.2.2.1.trans hb.2.1
    have hinv : hw.choose 1 = (hw.choose 0)⁻¹ := by
      calc hw.choose 1 = (hw.choose 0)⁻¹ * (hw.choose 0 * hw.choose 1) := by
              rw [← mul_assoc (G := RV0 O), inv_mul_cancel₀ (G₀ := RV0 O) hb.1, one_mul (M := RV0 O)]
           _ = (hw.choose 0)⁻¹ := by rw [hmul, mul_one (M := RV0 O)]
    have hu := hb.2.2.2 p.2 ht i
    rw [hinv, unsignedValue_inv] at hu
    exact ⟨lo.trans hu.1, hu.2.trans ((inv_le_inv₀ (zero_lt_iff.mpr (unsignedValue_ne_zero O hb.1))
      (zero_lt_iff.mpr hδ)).mpr lo)⟩
  obtain ⟨γ, hγ, hrad⟩ := hp.radius
  have same (a : Fin n → K) (ha : a ∈ C) (b : Fin n → K) (hb : b ∈ openPolydisc O a γ) :
      b ∈ C ∧ label b = label a :=
    (isInvariant_const_iff hγ).mp (hrad (label a)) a ⟨ha, rfl⟩ hb
  have hproper : IsProperInvariant O A := by
    refine ⟨?_, (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, ?_⟩, γ, hγ, ?_⟩
    · obtain ⟨ε, hε, hb⟩ := (isBoundedVF_iff _).mp hp.bounded
      refine (isBoundedVF_iff _).mpr ⟨ε, hε, ?_⟩
      rintro a ⟨p, ⟨ha, ht⟩, rfl⟩
      exact hb p.1 ⟨(p.1, label p.1), ⟨ha, rfl⟩, rfl⟩
    · rintro t ⟨p, hp, rfl⟩ i
      exact bound p hp i
    · intro t
      apply (isInvariant_const_iff hγ).mpr
      rintro a ⟨ha, ht⟩ b hb
      obtain ⟨hc, he⟩ := same a ha b hb
      have hb' : label a ∈ piece (select b hc) := he ▸ selected b hc
      have hi := puniq hb' (selected a ha)
      exact ⟨hc, by simpa only [he, hi] using ht⟩
  have hcarrier (b : Bool) (a : Fin n → K) (ha : a ∈ C) :
      (row (select a ha) b).carrier (label a) = {t | (a,t) ∈ A} :=
    (both _ _ (selected a ha) b).trans (Set.ext fun _ => ⟨fun ht => ⟨ha, ht⟩, fun ⟨_, ht⟩ => ht⟩)
  have hmem (b : Bool) (a : Fin n → K) (ha : a ∈ C) (t : Fin (k + 1) → RV0 O) :
      t ∈ (row (select a ha) b).carrier (label a) ↔ (a,t) ∈ A :=
    Iff.of_eq (congrArg (t ∈ ·) (hcarrier b a ha))
  let w (b : Bool) (p : (Fin n → K) × (Fin (k + 1) → RV0 O)) : RV0 O :=
    if hp : p ∈ A then
      ((row (select p.1 hp.choose) b).obj (label p.1) (valid _ _ (selected p.1 hp.choose) b)).form
        ⟨p.2, (hmem b p.1 hp.choose p.2).mpr hp⟩
    else 0
  have w_eq (b : Bool) (a : Fin n → K) (ha : a ∈ C) (t : Fin (k + 1) → RV0 O)
      (ht : t ∈ (row (select a ha) b).carrier (label a)) :
      w b (a,t) = ((row (select a ha) b).obj (label a) (valid _ _ (selected a ha) b)).form ⟨t, ht⟩ := by
    have h : (a,t) ∈ A := (hmem b a ha t).mp ht
    exact dite_eq_left h
  have h0 (b : Bool) (p) (hp : p ∈ A) : w b p ≠ 0 := by
    rcases p with ⟨a,t⟩
    let ha := hp.choose
    rw [w_eq b a ha t ((hmem b a ha t).mpr hp)]
    exact MuRVObject.form_ne_zero _ _
  have w_rel (b : Bool) (a : Fin n → K) (ha : a ∈ C) (t : Fin (k + 1) → RV0 O)
      (ht : (a,t) ∈ A) : (row (select a ha) b).formRel (label a) t (w b (a,t)) :=
    ((row (select a ha) b).formRel_iff _ (valid _ _ (selected a ha) b) _ _).mpr
      ⟨(hmem b a ha t).mpr ht, (w_eq b a ha t ((hmem b a ha t).mpr ht)).symm⟩
  have hG (b : Bool) : MP S (fun a (t : Fin (k + 1) ⊕ Fin 1 → RV0 O) =>
      (a, t ∘ Sum.inl) ∈ A ∧ t (.inr 0) = w b (a, t ∘ Sum.inl)) := by
    let ρ : (Fin j ⊕ Fin (k + 1)) ⊕ Fin 1 → Fin j ⊕ (Fin (k + 1) ⊕ Fin 1) :=
      Sum.elim (Sum.map id Sum.inl) (Sum.inr ∘ Sum.inr)
    let Frel (i : Idx) : Set ((Fin j ⊕ Fin (k + 1)) ⊕ Fin 1 → RV0 O) :=
      {z | z ∘ Sum.inl ∘ Sum.inl ∈ piece i ∧
        (row i b).formRel (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inl ∘ Sum.inr) (z (.inr 0))}
    have dfrel (i : Idx) : isRVSet M₀ S (Frel i) :=
      isRVSet_inter (isRVSet_precomp (Sum.inl ∘ Sum.inl) (dpiece i)) (row i b).weights_definable
    have d : isRVSet M₀ S {z : (Fin j ⊕ Fin (k + 1)) ⊕ Fin 1 → RV0 O | ∃ i : Idx, z ∈ Frel i} :=
      rvDef_congr (rvDef_iUnion dfrel) (fun z => mem_iUnion (x := z))
    refine (pullback_history hlabel (isRVSet_precomp ρ d)).congr fun a t => ?_
    change (a ∈ C ∧ ∃ i : Idx, label a ∈ piece i ∧
      (row i b).formRel (label a) (t ∘ Sum.inl) (t (.inr 0))) ↔ _
    constructor
    · rintro ⟨ha, i, hi, ht⟩
      obtain ⟨hm, he⟩ := ((row (select a ha) b).formRel_iff _ (valid _ _ (selected a ha) b) _ _).mp
        (puniq hi (selected a ha) ▸ ht)
      exact ⟨(hmem b a ha _).mp hm, he.symm.trans (w_eq b a ha _ hm).symm⟩
    · rintro ⟨ht, he⟩
      let ha := ht.choose
      have hm := (hmem b a ha _).mpr ht
      exact ⟨ha, select a ha, selected a ha,
        ((row (select a ha) b).formRel_iff _ (valid _ _ (selected a ha) b) _ _).mpr
          ⟨hm, (w_eq b a ha _ hm).symm.trans he.symm⟩⟩
  have hloc (b : Bool) : ∀ p ∈ A, ∀ a ∈ openPolydisc O p.1 γ,
      (a,p.2) ∈ A → w b (a,p.2) = w b p := by
    rintro ⟨p,t⟩ hp a ha ht
    let hc := hp.choose
    let hd := ht.choose
    have he := (same p hc a ha).2
    have hi : select a hd = select p hc := puniq (he ▸ selected a hd) (selected p hc)
    have rel := w_rel b a hd t ht
    rw [he, hi] at rel
    obtain ⟨hm, eq⟩ := ((row (select p hc) b).formRel_iff _ (valid _ _ (selected p hc) b) _ _).mp rel
    exact eq.symm.trans (w_eq b p hc t hm).symm
  have head : HeadStart A k := by
    refine ⟨Nat.le_succ _, fun p hp i => ?_, fun a t => ?_⟩
    · intro hz
      have hh := (bound p hp (Fin.castLE (Nat.le_succ k) i)).1
      rw [hz, map_zero] at hh
      exact hδ (le_zero_iff.mp hh)
    · by_cases ha : a ∈ C
      · let R := row (select a ha) false
        let U := R.obj (label a) (valid _ _ (selected a ha) false)
        have hl := (R.coordinateLabels_iff _ _ (valid _ _ (selected a ha) false)).mp
          (coord _ _ (selected a ha) false)
        refine ((U.finiteFibers t).image Subtype.val).subset ?_
        rintro u ⟨hu, he⟩
        let hU : u ∈ U.carrier := (hmem false a ha u).mpr hu
        refine ⟨⟨u, hU⟩, ?_, rfl⟩
        exact (hl ⟨u, hU⟩).trans he
      · exact Set.finite_empty.subset fun _ hx => (ha hx.1.choose).elim
  let X (b : Bool) := pairOfFormGraph A (w b) hA head (h0 b) (hG b)
  have hX (b : Bool) : Pr (X b).carrier (X b).form :=
    properInvariantPair_of_form_const cov hA hproper (w b) (h0 b) (hG b) ⟨γ, hγ, hloc b⟩
  have cmp {m : ℕ} (b : Bool) (W : Pair S n m k) (hW : Pr W.carrier W.form)
      (hOff : ∀ a ∉ C, (W.fiberComponent a k).carrier = ∅)
      (R : Idx → SizedRow S j (m + 1) k)
      (hr : ∀ a (ha : a ∈ C), let q := label a
        let i := select a ha
        RowCmp (R i).scheme (row i b).scheme rfl rfl q ∧
        (R i).carrier q = {t | (a,t) ∈ W.graphFamily.carrier} ∧
        (R i).CoordinateLabels (Fin.castLE (Nat.le.step W.head.le)) q ∧
        (R i).CoordinateForm (Fin.last m) q) :
      ∀ a, IspDb (W.properTopFiberDb hW a) ((X b).properTopFiberDb (hX b) a) := by
    intro a
    by_cases ha : a ∈ C
    · obtain ⟨⟨v, v', bw, bx, h⟩, hc, hl, hf⟩ := hr a ha
      let inc := history_base_inclusion hlabel a ha (fibers a)
      have h := ispDb_baseChange inc h
      have e := named_topFiber_eq W a (label a) (R (select a ha)) v inc hc hl hf
      let U := baseChangeObj inc ((row (select a ha) b).obj (label a) v')
      have h' : IspDb (W.properTopFiberDb hW a) ⟨U, bx⟩ := by
        have e' : (⟨baseChangeObj inc ((R (select a ha)).obj (label a) v), bw⟩ :
            (muRVdb M₀ (Base S a)).Obj k) = W.properTopFiberDb hW a := Subtype.ext e
        exact e' ▸ h
      have hIso := topFiber_iso_of_row (X b) a (label a) (row (select a ha) b) v'
        (fibers a).rv inc (hcarrier b a ha) (coord _ _ (selected a ha) b) (fun t ht =>
          ((row (select a ha) b).formRel_iff _ v' _ _).mpr ⟨ht, (w_eq b a ha t ht).symm⟩)
      exact (lemma524IspDb_equivalence (fibers a).rv k).trans h' ⟨_, _, 0, 0, rfl, rfl, hIso⟩
    · have he : ((X b).fiberComponent a k).carrier = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun t ht => ha ?_
        have hh := (Iff.of_eq (congrArg (t ∈ ·) (topFiber_carrier (X b) a))).mp ht
        exact ((mem_formGraph_image A (w b) a t).mp hh).1.choose
      exact ⟨_, _, 0, 0, rfl, rfl, isomorphic_of_empty (hOff a ha) he⟩
  refine ⟨X false, X true, hX false, hX true, rfl, ?_, ?_, ?_, ?_⟩
  · intro p hp hn
    have hh := (bound p hp (Fin.last k)).1
    rw [hn, map_zero] at hh
    exact hδ (le_zero_iff.mp hh)
  · rintro ⟨a,t⟩ hp
    let ha := hp.choose
    let i := select a ha
    exact (i.val.middleMatches _ (pin i (selected a ha))).2.2.2.1 _ _ _
      (w_rel false a ha t hp) (w_rel true a ha t hp)
  · refine cmp false Q hQ ?_ (fun i => i.val.left) ?_
    · intro a ha
      refine Set.eq_empty_of_forall_notMem fun t ht => ha (Or.inl ⟨(a,t), ?_, rfl⟩)
      exact (Iff.of_eq (congrArg (t ∈ ·) (topFiber_carrier Q a))).mp ht
    · intro a ha
      have h := (select a ha).val.leftMatches _ (pin _ (selected a ha))
      have e := historyRows_at (fun a ha b hb he => (hconst a ha b hb he).1) ha rfl
      exact ⟨((select a ha).val.compares _ (pin _ (selected a ha))).1, h.1.trans e, h.2⟩
  · refine cmp true V hV ?_ (fun i => i.val.right) ?_
    · intro a ha
      refine Set.eq_empty_of_forall_notMem fun t ht => ha (Or.inr ⟨(a,t), ?_, rfl⟩)
      exact (Iff.of_eq (congrArg (t ∈ ·) (topFiber_carrier V a))).mp ht
    · intro a ha
      have h := (select a ha).val.rightMatches _ (pin _ (selected a ha))
      have e := historyRows_at (fun a ha b hb he => (hconst a ha b hb he).2) ha rfl
      exact ⟨((select a ha).val.compares _ (pin _ (selected a ha))).2, h.1.trans e, h.2⟩

end IntegrationTCVF.Section5

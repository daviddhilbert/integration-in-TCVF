module

public import TCVFSection5.Lemma516Terminals
public import TCVFSection5.Lemma516WeightsAndJacobians
public import TCVFSection5.Lemma516ObjectsAndApertures
public import TCVFSection5.Lemma516Unary
public import Section5.RVPatternObjects
public import Section5.TerminalUnaryRows
import all TCVFSection5.StandardContractions
import all TCVFSection5.Lemma515
import all TCVFSection4.SpecialMorphisms
import all TCVFSection5.LiftBlowups

/-! The degree-one parts of terminal fibers above named head-start labels. -/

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
local notation "Fam" => RetainedFieldFamily M₀ S

variable {k r s : ℕ}

/-- Naming an RV tuple preserves the separation hypotheses for measured RV. -/
def RVAlgebraInputs.adjoinRV (I : RVAlgebraInputs S) (b : Fin k → RV0 O)
    (sat : RVCountableSaturation (S.adjoinRV (range b))) :
    RVAlgebraInputs (S.adjoinRV (range b)) where
  laws := I.laws
  sat := sat
  tsmooth := I.tsmooth
  section_ := I.section_
  rdi := I.rdi
  pure := I.pure
  terms := I.terms
  interpret := I.interpret
  separate := by
    intro J hJ D hD
    let Z := CanonicalSort O
    let p : SortedAssignment Z (RVVariables (Fin k)) := rvAssignment (X := Z) b
    have hbase : S.adjoinRV (range b) = (M₀).termGenerated (namedTuple S p) :=
      sortedSubstructure_eq_of_carriers (S.adjoinRV_range b)
    have hD' : isRVSet M₀ ((M₀).termGenerated (namedTuple S p)) D := hbase ▸ hD
    obtain ⟨A, hA, htest⟩ := definable_fiber_as_scheme p {q : SortedAssignment Z (RVVariables J) | q .rv ∈ D} hD'
    let ρ : ∀ s, SumVariables (RVVariables (Fin k)) (RVVariables J) s →
        RVVariables (Fin k ⊕ J) s
      | .vf => Sum.elim PEmpty.elim PEmpty.elim
      | .rv => id
    let B : Set (Fin k ⊕ J → RV0 O) := {q | (fun s => rvAssignment (X := Z) q s ∘ ρ s) ∈ A}
    have hB : isRVSet M₀ S B := by
      unfold isRVSet
      convert hA.pullback_relabel ρ using 1
      ext x
      have hx : rvAssignment (X := Z) (x .rv) = x := by
        funext s i
        cases s with
        | rv => rfl
        | vf => exact i.elim
      change ((fun s => rvAssignment (X := Z) (x .rv) s ∘ ρ s) ∈ A) ↔ _
      rw [hx]
      rfl
    have hb (q : J → RV0 O) : Sum.elim b q ∈ B ↔ q ∈ D := by
      have ha (s : TCsort) : rvAssignment (X := Z) (Sum.elim b q) s ∘ ρ s =
          appendAssignments p (rvAssignment (X := Z) q) s := by
        cases s with
        | rv => rfl
        | vf => funext i; exact Sum.elim (fun i => i.elim) (fun i => i.elim) i
      change (fun s => rvAssignment (X := Z) (Sum.elim b q) s ∘ ρ s) ∈ A ↔ q ∈ D
      rw [funext ha]
      exact htest (rvAssignment (X := Z) q)
    have hsep := I.separate B hB
    have hpre := hsep.preimage (Sum.elim (RVValueSection.valueCoordinate ∘ b))
      (Sum.elim (I.section_.residueCoordinate ∘ b)) (left' := fun _ => True)
      (right' := fun _ => True) (fun _ => trivial) (fun _ => trivial)
    convert hpre using 1
    ext w
    change (fun j => I.section_.join (w.1 j) (w.2 j)) ∈ D ↔
      (fun j => I.section_.join (Sum.elim (RVValueSection.valueCoordinate ∘ b) w.1 j)
        (Sum.elim (I.section_.residueCoordinate ∘ b) w.2 j)) ∈ B
    refine (hb _).symm.trans ?_
    have he : Sum.elim b (fun j => I.section_.join (w.1 j) (w.2 j)) =
        (fun j => I.section_.join (Sum.elim (RVValueSection.valueCoordinate ∘ b) w.1 j)
          (Sum.elim (I.section_.residueCoordinate ∘ b) w.2 j)) := by
      funext j
      cases j with
      | inl i => exact (I.section_.join_coordinates (b i)).symm
      | inr _ => rfl
    rw [he]

/-- Keep the terminal tags and read only the new leading term as a label. -/
@[expose] def unaryTerminalFiber (U : Fam 0 (k + 1)) (e : Fin r ≃ U.tags) (b : Fin k → RV0 O) (j : U.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) :
    MuRVObject M₀ (S.adjoinRV (range b)) 1 := by
  let T := S.adjoinRV (range b)
  let lead := U.terminalSelect e (Fin.last k)
  let old := U.terminalSelect e ∘ Fin.castSucc
  let D := {t ∈ U.terminalLabels e | t ∘ old = b ∧ t lead ≠ 0}
  have hOld : isRVSet M₀ T {t : Fin r → RV0 O | t ∘ old = b} := by
    convert (isRVSet_iInter (fun i : Fin k =>
      isRVSet_eq_param (S := T) (old i) (b i) (S.subset_adjoinRV_rv _ (mem_range_self i)))) using 1
    ext t
    simp only [mem_ofPred_eq, mem_iInter, funext_iff, Function.comp_apply]
  have hLead : isRVSet M₀ T {t : Fin r → RV0 O | t lead ≠ 0} :=
    (isRVSet_eq_param (S := T) lead 0 (baseRVZero T).property).compl
  have hD : isRVSet M₀ T D :=
    ((U.terminalLabels_definable e).mono (S.subset_adjoinRV _)).inter (hOld.inter hLead)
  have hFin (v : Fin 1 → RV0 O) :
      {t ∈ D | t ∘ (fun _ : Fin 1 => lead) = v}.Finite := by
    refine (U.terminalLabels_finite e (Fin.snoc b (v 0))).subset ?_
    rintro t ⟨⟨ht, he, _⟩, hv⟩
    refine ⟨ht, funext fun i => Fin.lastCases ?_ (fun i => ?_) i⟩
    · rw [Fin.snoc_last]
      exact congrFun hv 0
    · rw [Fin.snoc_castSucc]
      exact congrFun he i
  let W : RVObject M₀ T 1 := projectedRVObject D (fun _ => lead) hD (fun _ ht _ => ht.2.2) hFin
  exact
    { toRVObject := W
      form := fun t => t.val (e.symm j)
      form_ne_zero := fun t => nz (Fin.elim0, t.val ∘ e.symm) t.property.1
      form_graph := rvGraph_comp_coords (fun t : W.carrier => t.val)
        (definable_identity_label M₀ T W.definable) (fun _ : Fin 1 => e.symm j) }


local notation "RVVars" n => RVVariables (Fin n)

/-- Name the measured unary terminal fibers as one relative RV object scheme. -/
@[expose] def unaryTerminalFiberScheme (U : Fam 0 (k + 1)) (e : Fin r ≃ U.tags)
    (j : U.tags) (bound : ℕ) : RelativeMuRVObjectScheme S (RVVars k) where
  labels := RelativeRVObjectScheme.ofProjection (U.terminalNonzeroTags_definable e (baseRVZero S))
    (fun _ : Fin 1 => U.terminalNewLead e) bound
  weights := relativeProjectionGraph (U.terminalNonzeroTags e (baseRVZero S))
    (fun _ : Fin 1 => e.symm j)
  weights_definable := relativeProjectionGraph_definable
    (U.terminalNonzeroTags_definable e (baseRVZero S)) _

theorem unaryTerminalFiberScheme_exists_bound (U : Fam 0 (k + 1)) (e : Fin r ≃ U.tags)
    (j : U.tags) (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0)
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (SumVariables (RVVars k) (RVVars 1)))
      (BaseAssignments S.carrier (SumVariables (RVVars k) (RVVars 1)))) :
    ∃ b, ∀ p, (unaryTerminalFiberScheme U e j b).valid p := by
  obtain ⟨b, hb⟩ := U.terminalNonzeroProjection_valid e (baseRVZero S) sat
  refine ⟨b, fun p => ⟨hb p, ?_, ?_, ?_⟩⟩
  · intro t
    constructor
    · intro ht
      exact ⟨rvTupleAssignment (fun _ => t .rv (e.symm j)),
        (relativeProjectionGraph_iff ..).2 ⟨ht, rfl⟩⟩
    · rintro ⟨w, hw⟩
      exact ((relativeProjectionGraph_iff ..).1 hw).1
  · intro t w w' hw hw'
    have he := ((relativeProjectionGraph_iff ..).1 hw).2.trans
      ((relativeProjectionGraph_iff ..).1 hw').2.symm
    funext s l
    cases s with
    | vf => exact l.elim
    | rv => exact congrFun he l
  · intro t w hw
    obtain ⟨ht, he⟩ := (relativeProjectionGraph_iff ..).1 hw
    rw [he]
    exact nz _ ht.1.1

/-- The named realization presents the same measured object as the fixed-label fiber. -/
theorem unaryTerminalFiberScheme_isomorphic (U : Fam 0 (k + 1)) (e : Fin r ≃ U.tags)
    (j : U.tags) (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0)
    (bound : ℕ) (b : Fin k → RV0 O) (v : (unaryTerminalFiberScheme U e j bound).valid (rvTupleAssignment b))
    (I : RVAlgebraInputs ((M₀).termGenerated (namedTuple S (rvTupleAssignment b)))) :
    let hBase : ∀ s, (S.adjoinRV (range b)).carrier s ⊆
        ((M₀).termGenerated (namedTuple S (rvTupleAssignment b))).carrier s :=
      fun s => (S.adjoinRV_range b s).le
    ((unaryTerminalFiberScheme U e j bound).realize (rvTupleAssignment b) v).Isomorphic
      (baseChangeObj hBase (unaryTerminalFiber U e b j nz)) := by
  intro hBase
  let p := rvTupleAssignment (X := CanonicalSort O) b
  let F := unaryTerminalFiberScheme U e j bound
  let A := F.realize p v
  let B := baseChangeObj hBase (unaryTerminalFiber U e b j nz)
  have hmem (t : Fin r → RV0 O) : t ∈ A.carrier ↔ t ∈ B.carrier := by
    change ((t ∈ U.terminalLabels e ∧ t ∘ U.terminalOldHead e = b) ∧
      t (U.terminalNewLead e) ≠ (baseRVZero S).val) ↔
      t ∈ U.terminalLabels e ∧ t ∘ U.terminalOldHead e = b ∧ t (U.terminalNewLead e) ≠ 0
    exact and_assoc
  refine MuRVObject.isomorphic_of_reindex I.laws I.sat A B (Equiv.refl _) hmem 1 ?_ ?_
  · intro t
    have h := relativeTagLabel_in_graph (M := M₀) p v.1
      (⟨t.val, t.property⟩ : relativeTagSet p F.labels.data.tags)
    exact ((relativeProjectionGraph_iff ..).mp h).2.symm
  · intro t
    have h := ((relativeProjectionGraph_iff ..).mp (F.realize_form_graph p v t)).2
    rw [residueRV_sign_one]
    change A.form t = t.val (e.symm j) * (1 : RV0 O)
    exact (congrFun h 0).trans (mul_one (M := RV0 O) _).symm

/-- The unary lift reads the actual nonzero field coordinate of the prepared image. -/
theorem mem_lift_unaryTerminalFiber (U : Fam 0 (k + 1)) (e : Fin r ≃ U.tags) (b : Fin k → RV0 O) (j : U.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) (v : Fin 1 → K) (t : Fin r → RV0 O) :
    (v, t) ∈ fromSorted (MuRVObject.lift (unaryTerminalFiber U e b j nz)).carrier ↔
      (Fin.elim0, t ∘ e.symm) ∈ U.carrier ∧
      (t ∘ e.symm) ∘ U.select ∘ Fin.castSucc = b ∧
      t (e.symm (U.select (Fin.last k))) = rv O (v 0) ∧ v 0 ≠ 0 := by
  refine (MuRVObject.mem_lift_iff (unaryTerminalFiber U e b j nz) (mixedPoint v t)).trans ?_
  change (∃ _ : ((Fin.elim0, t ∘ e.symm) ∈ U.carrier ∧
      (t ∘ e.symm) ∘ U.select ∘ Fin.castSucc = b ∧
      t (e.symm (U.select (Fin.last k))) ≠ 0),
      (fun _ : Fin 1 => t (e.symm (U.select (Fin.last k)))) = rv O ∘ v) ↔ _
  constructor
  · rintro ⟨⟨ht, hb, hn⟩, hv⟩
    have hh : t (e.symm (U.select (Fin.last k))) = rv O (v 0) := congrFun hv 0
    exact ⟨ht, hb, hh, (map_ne_zero (rv O)).mp (hh ▸ hn)⟩
  · rintro ⟨ht, hb, he, hn⟩
    exact ⟨⟨ht, hb, he.symm ▸ (map_ne_zero (rv O)).mpr hn⟩,
      funext fun i => (Fin.eq_zero i).symm ▸ he⟩

/-- The unary lift retains the original volume form as a terminal coordinate. -/
theorem unaryTerminalFiber_formExt (U : Fam 0 (k + 1)) (e : Fin r ≃ U.tags)
    (b : Fin k → RV0 O) (j : U.tags) (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0)
    (v : Fin 1 → K) (t : Fin r → RV0 O)
    (h : (v, t) ∈ fromSorted (MuRVObject.lift (unaryTerminalFiber U e b j nz)).carrier) :
    MuVFObject.formExt (MuRVObject.lift (unaryTerminalFiber U e b j nz)) (v, t) =
      t (e.symm j) := by
  refine (MuVFObject.formExt_of_mem (MuRVObject.lift (unaryTerminalFiber U e b j nz)) h).trans ?_
  change (ObjectLift.tag (unaryTerminalFiber U e b j nz).toRVObject
    ⟨mixedPoint v t, h⟩).val (e.symm j) = t (e.symm j)
  exact congrFun (ObjectLift.tag_val (unaryTerminalFiber U e b j nz).toRVObject ⟨_, h⟩) _

/-- Proper terminal fibers inherit the same bounds as the terminal tags. -/
theorem unaryTerminalFiber_doublyBounded (U : Fam 0 (k + 1)) (e : Fin r ≃ U.tags)
    (b : Fin k → RV0 O) (j : U.tags) (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0)
    (hU : IsDoublyBoundedRV O (Prod.snd '' U.carrier)) :
    IsDoublyBoundedRV O (unaryTerminalFiber U e b j nz).carrier ∧
      (unaryTerminalFiber U e b j nz).IsDoublyBounded := by
  obtain ⟨δ, hδ, h⟩ := (isDoublyBoundedRV_iff _).mp hU
  let W := unaryTerminalFiber U e b j nz
  have bound (t : Fin r → RV0 O) (ht : t ∈ W.carrier) (i : Fin r) :
      δ ≤ unsignedValue O (t i) ∧ unsignedValue O (t i) ≤ δ⁻¹ := by
    have hmem : (Fin.elim0, t ∘ e.symm) ∈ U.carrier := ht.1
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      h (t ∘ e.symm) ⟨_, hmem, rfl⟩ (e i)
  refine ⟨(isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, bound⟩,
    ⟨Additive.ofMul (Units.mk0 δ hδ)⁻¹, fun x i => abs_le.mpr ?_⟩⟩
  have hb := bound x.val x.property (U.terminalSelect e (Fin.last k))
  change δ ≤ unsignedValue O (W.label x i) ∧ unsignedValue O (W.label x i) ≤ δ⁻¹ at hb
  constructor
  · rw [← ofMul_inv, inv_inv, Additive.ofMul_le]
    apply Units.val_le_val.mp
    rw [signedLabel_snd (W.nonzero x i), Units.val_mk0]
    exact hb.1
  · rw [Additive.ofMul_le]
    apply Units.val_le_val.mp
    rw [signedLabel_snd (W.nonzero x i), Units.val_inv_eq_inv_val, Units.val_mk0]
    exact hb.2

/-- The given head takes the old-label slice whose new lead is nonzero onto the
lift of its degree-one terminal fiber. -/
theorem ContractionHead.bijOn_lift_unaryTerminalFiber {kind : SpecialKind}
    {A : Fam 1 k} {U : Fam 0 (k + 1)} {f} (H : ContractionHead kind A U f)
    (a : Fin s ≃ A.tags) (e : Fin r ≃ U.tags) (b : Fin k → RV0 O)
    (j : U.tags) (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) :
    BijOn (numberedMap a e f)
      {p ∈ numberedFamily A a | (p.2 ∘ a.symm) ∘ A.select = b ∧
        (numberedMap a e f p).1 0 ≠ 0}
      (fromSorted (MuRVObject.lift (unaryTerminalFiber U e b j nz)).carrier) := by
  obtain ⟨old, keep, hsel⟩ := H.oldTags
  have retained (p : (Fin 1 → K) × (A.tags → RV0 O)) (hp : p ∈ A.carrier) :
      (f p).2 ∘ U.select ∘ Fin.castSucc = p.2 ∘ A.select := by
    funext i
    change (f p).2 (U.select (Fin.castSucc i)) = p.2 (A.select i)
    rw [hsel]
    exact congrFun (keep p hp) (A.select i)
  have mem (p : (Fin 1 → K) × (A.tags → RV0 O)) (hp : p ∈ A.carrier) :
      (Fin.elim0, (f p).2) ∈ U.carrier ∧
        rv O ((f p).1 0) = (f p).2 (U.select (Fin.last k)) := by
    have h := mem_image_of_mem f hp
    rw [H.lift_image] at h
    exact ⟨(Subsingleton.elim ((f p).1 ∘ Fin.succ) Fin.elim0) ▸ h.1, h.2⟩
  have untagA (t : A.tags → RV0 O) : (t ∘ a) ∘ a.symm = t :=
    funext fun i => congrArg t (a.apply_symm_apply i)
  have untagU (t : U.tags → RV0 O) : (t ∘ e) ∘ e.symm = t :=
    funext fun i => congrArg t (e.apply_symm_apply i)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨v, t⟩ ⟨hp, hOld, hn⟩
    let p := (v, t ∘ a.symm)
    have hm := mem p hp
    apply (mem_lift_unaryTerminalFiber U e b j nz _ _).mpr
    change (Fin.elim0, ((f p).2 ∘ e) ∘ e.symm) ∈ U.carrier ∧
      (((f p).2 ∘ e) ∘ e.symm) ∘ U.select ∘ Fin.castSucc = b ∧
      ((f p).2 ∘ e) (e.symm (U.select (Fin.last k))) = rv O ((f p).1 0) ∧
      (f p).1 0 ≠ 0
    rw [untagU, retained p hp]
    exact ⟨hm.1, hOld, (congrFun (untagU (f p).2) _).trans hm.2.symm, hn⟩
  · rintro ⟨v, t⟩ ⟨hp, _, _⟩ ⟨w, u⟩ ⟨hq, _, _⟩ he
    have hnum : f (v, t ∘ a.symm) = f (w, u ∘ a.symm) := by
      exact Prod.ext (congrArg (fun z => z.1) he)
        ((untagU _).symm.trans ((congrArg (fun z => z.2 ∘ e.symm) he).trans (untagU _)))
    have h := H.image_contractHead.1 hp hq hnum
    exact Prod.ext (congrArg (fun z => z.1) h) (funext fun i => by
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun (congrArg Prod.snd h) (a i))
  · rintro ⟨v, t⟩ hy
    obtain ⟨ht, hb, hl, hn⟩ := (mem_lift_unaryTerminalFiber U e b j nz v t).mp hy
    let q := (v, t ∘ e.symm)
    have hq : q ∈ f '' A.carrier := by
      rw [H.lift_image]
      exact ⟨(Subsingleton.elim Fin.elim0 (v ∘ Fin.succ)) ▸ ht, hl.symm⟩
    obtain ⟨p, hp, hfp⟩ := hq
    have eq : numberedMap a e f (p.1, p.2 ∘ a) = (v, t) := by
      change ((f (p.1, (p.2 ∘ a) ∘ a.symm)).1, (f (p.1, (p.2 ∘ a) ∘ a.symm)).2 ∘ e) = _
      rw [untagA, Prod.eta, hfp]
      exact Prod.ext rfl (funext fun i => congrArg t (e.symm_apply_apply i))
    refine ⟨(p.1, p.2 ∘ a), ⟨?_, ?_, ?_⟩, eq⟩
    · change (p.1, (p.2 ∘ a) ∘ a.symm) ∈ A.carrier
      rwa [untagA, Prod.eta]
    · change ((p.2 ∘ a) ∘ a.symm) ∘ A.select = b
      rw [untagA, ← retained p hp, hfp]
      exact hb
    · rw [eq]
      exact hn

/-- With the retained form coordinate, the point map preserves the form identically. -/
theorem ContractionHead.unaryTerminalFiber_preserves_form {kind : SpecialKind}
    {A : Fam 1 k} {U : Fam 0 (k + 1)} {f} (H : ContractionHead kind A U f)
    (a : Fin s ≃ A.tags) (e : Fin r ≃ U.tags) (b : Fin k → RV0 O)
    (i : A.tags) (j : U.tags) (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0)
    (keep : ∀ p ∈ A.carrier, (f p).2 j = p.2 i)
    (p : (Fin 1 → K) × (Fin s → RV0 O)) (hp : p ∈ numberedFamily A a)
    (hb : (p.2 ∘ a.symm) ∘ A.select = b)
    (hn : (numberedMap a e f p).1 0 ≠ 0) :
    MuVFObject.formExt (MuRVObject.lift (unaryTerminalFiber U e b j nz))
      (numberedMap a e f p) = p.2 (a.symm i) := by
  have h := (H.bijOn_lift_unaryTerminalFiber a e b j nz).mapsTo ⟨hp, hb, hn⟩
  refine (unaryTerminalFiber_formExt U e b j nz _ _ h).trans ?_
  change (f (p.1, p.2 ∘ a.symm)).2 (e (e.symm j)) = p.2 (a.symm i)
  rw [e.apply_symm_apply]
  exact keep _ hp

/-- The restriction to the named old labels has a definable graph over that base. -/
theorem ContractionHead.graph_lift_unaryTerminalFiber {kind : SpecialKind}
    {A : Fam 1 k} {U : Fam 0 (k + 1)} {f} (H : ContractionHead kind A U f)
    (a : Fin s ≃ A.tags) (e : Fin r ≃ U.tags) (b : Fin k → RV0 O)
    (j : U.tags) (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) :
    MixedPred (S.adjoinRV (range b)) (GraphOn
      {p ∈ numberedFamily A a | (p.2 ∘ a.symm) ∘ A.select = b ∧
        (numberedMap a e f p).1 0 ≠ 0} (numberedMap a e f)) := by
  let T := S.adjoinRV (range b)
  let W := unaryTerminalFiber U e b j nz
  let g := numberedMap a e f
  let D := {p ∈ numberedFamily A a | (p.2 ∘ a.symm) ∘ A.select = b ∧ (g p).1 0 ≠ 0}
  let Y := fromSorted (MuRVObject.lift W).carrier
  have hGraph₀ : MixedPred S (GraphOn (numberedFamily A a) g) :=
    ((ContractionPair.head_graph H).comap id (Sum.map a.symm e.symm))
      |>.congr (fun v t => by
        change ((v ∘ Sum.inl, (t ∘ Sum.inl) ∘ a.symm) ∈ A.carrier ∧
          f (v ∘ Sum.inl, (t ∘ Sum.inl) ∘ a.symm) =
            (v ∘ Sum.inr, (t ∘ Sum.inr) ∘ e.symm)) ↔ _
        refine and_congr_right fun _ => ?_
        change _ ↔ (numberedMap a e f (v ∘ Sum.inl, t ∘ Sum.inl)) = _
        let p := f (v ∘ Sum.inl, (t ∘ Sum.inl) ∘ a.symm)
        change p = (v ∘ Sum.inr, (t ∘ Sum.inr) ∘ e.symm) ↔
          (p.1, p.2 ∘ e) = (v ∘ Sum.inr, t ∘ Sum.inr)
        constructor
        · rintro hp
          rw [hp]
          exact Prod.ext rfl (funext fun i => congrArg (t ∘ Sum.inr) (e.symm_apply_apply i))
        · intro hp
          exact Prod.ext (congrArg (fun z => z.1) hp) (funext fun i => by
            simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
              congrFun (congrArg Prod.snd hp) (e.symm i)))
  have hGraph : MixedPred T (GraphOn (numberedFamily A a) g) :=
    SortedDefinableOver.mono hGraph₀ (S.subset_adjoinRV _)
  have hOld : MixedPred T (fun (_ : Fin 1 ⊕ Fin 1 → K) (t : Fin s ⊕ Fin r → RV0 O) =>
      (t ∘ Sum.inl ∘ a.symm) ∘ A.select = b) := by
    refine (MixedPred.iInter fun i : Fin k =>
      mixedPred_rv_eq_param (S := T) (I := Fin 1 ⊕ Fin 1) (R := Fin s ⊕ Fin r)
        (.inl (a.symm (A.select i))) (b i) (S.subset_adjoinRV_rv _ (mem_range_self i))).congr ?_
    intro v t
    exact ⟨fun h => funext h, congrFun⟩
  have hY : MixedPred T (fun v t => (v, t) ∈ Y) :=
    mixedPred_of_sorted mem_fromSorted_iff (MuRVObject.lift W).definable
  refine ((hGraph.and hOld).and (hY.comap Sum.inr Sum.inr)).congr fun v t => ?_
  let x := (v ∘ Sum.inl, t ∘ Sum.inl)
  let y := (v ∘ Sum.inr, t ∘ Sum.inr)
  change (((x ∈ numberedFamily A a ∧ g x = y) ∧ (x.2 ∘ a.symm) ∘ A.select = b) ∧ y ∈ Y) ↔
    x ∈ D ∧ g x = y
  constructor
  · rintro ⟨⟨⟨hx, hxy⟩, hb⟩, hy⟩
    exact ⟨⟨hx, hb, by rw [hxy]; exact (mem_lift_unaryTerminalFiber U e b j nz _ _ |>.mp hy).2.2.2⟩,
      hxy⟩
  · rintro ⟨hx, hxy⟩
    exact ⟨⟨⟨hx.1, hxy⟩, hx.2.1⟩, hxy ▸ (H.bijOn_lift_unaryTerminalFiber a e b j nz).mapsTo hx⟩

/-- At a fixed old head-start label, only finitely many points have zero new lead. -/
theorem ContractionHead.finite_unary_head_zero {kind : SpecialKind}
    {A : Fam 1 k} {U : Fam 0 (k + 1)} {f} (H : ContractionHead kind A U f)
    (b : Fin k → RV0 O) :
    {p ∈ A.carrier | p.2 ∘ A.select = b ∧ (f p).1 0 = 0}.Finite := by
  let D := {p ∈ A.carrier | p.2 ∘ A.select = b ∧ (f p).1 0 = 0}
  let Z := {t | (Fin.elim0, t) ∈ U.carrier ∧ t ∘ U.select = Fin.snoc b 0}
  obtain ⟨old, keep, hsel⟩ := H.oldTags
  have hz : Z.Finite := U.finiteFibers Fin.elim0 (Fin.snoc b 0)
  have hmap : MapsTo (fun p => (f p).2) D Z := by
    rintro p ⟨hp, hb, hzero⟩
    have himg := mem_image_of_mem f hp
    rw [H.lift_image] at himg
    change (_, (f p).2) ∈ U.carrier ∧ rv O ((f p).1 0) = (f p).2 (U.select (Fin.last k)) at himg
    rw [hzero, map_zero] at himg
    refine ⟨(Subsingleton.elim ((f p).1 ∘ Fin.succ) Fin.elim0) ▸ himg.1, ?_⟩
    funext i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, Function.comp_apply] using himg.2.symm
    | cast i =>
      rw [Fin.snoc_castSucc]
      change (f p).2 (U.select (Fin.castSucc i)) = b i
      rw [hsel]
      exact (congrFun (keep p hp) (A.select i)).trans (congrFun hb i)
  have hinj : InjOn (fun p => (f p).2) D := by
    rintro p ⟨hp, _, hzero⟩ q ⟨hq, _, hzero'⟩ he
    apply H.image_contractHead.1 hp hq
    exact Prod.ext (funext fun i => by rw [Fin.eq_zero i, hzero, hzero']) he
  exact (hz.subset hmap.image_subset).of_finite_image hinj

/-- A fixed terminal tag selects the translate of its full leading-term fiber. -/
theorem ContractionHead.unary_tag_branch {kind : SpecialKind}
    {A : Fam 1 k} {U : Fam 0 (k + 1)} {f} (H : ContractionHead kind A U f)
    (p : (Fin 1 → K) × (A.tags → RV0 O)) (hp : p ∈ A.carrier) (x : Fin 1 → K) :
    (x, p.2) ∈ A.carrier ∧ (f (x, p.2)).2 = (f p).2 ↔
      rv O (x 0 - p.1 0 + (f p).1 0) = rv O ((f p).1 0) := by
  obtain ⟨old, keep, _⟩ := H.oldTags
  have Hmem (q : (Fin 1 → K) × (A.tags → RV0 O)) (hq : q ∈ A.carrier) :
      (Fin.elim0, (f q).2) ∈ U.carrier ∧
        rv O ((f q).1 0) = (f q).2 (U.select (Fin.last k)) := by
    have h := mem_image_of_mem f hq
    rw [H.lift_image] at h
    exact ⟨(Subsingleton.elim ((f q).1 ∘ Fin.succ) Fin.elim0) ▸ h.1, h.2⟩
  constructor
  · rintro ⟨hx, htag⟩
    have hd := H.head_sub_eq (x, p.2) hx p hp (Subsingleton.elim _ _) htag
    have he : x 0 - p.1 0 + (f p).1 0 = (f (x, p.2)).1 0 := by
      rw [← hd, sub_add_cancel]
    rw [he, (Hmem _ hx).2, htag, (Hmem p hp).2]
  · intro he
    let y : (Fin 1 → K) × (U.tags → RV0 O) :=
      (fun _ => x 0 - p.1 0 + (f p).1 0, (f p).2)
    have hy : y ∈ f '' A.carrier := by
      rw [H.lift_image]
      exact ⟨(Subsingleton.elim Fin.elim0 (y.1 ∘ Fin.succ)) ▸ (Hmem p hp).1,
        he.trans (Hmem p hp).2⟩
    obtain ⟨q, hq, hqy⟩ := hy
    have htag : (f q).2 = y.2 := congrArg Prod.snd hqy
    change (f q).2 = (f p).2 at htag
    have ht : q.2 = p.2 := (keep q hq).symm.trans ((congrArg (· ∘ old) htag).trans (keep p hp))
    have hd := H.head_sub_eq q hq p hp (Subsingleton.elim _ _) htag
    have hv := congrFun (congrArg Prod.fst hqy) 0
    change (f q).1 0 = x 0 - p.1 0 + (f p).1 0 at hv
    rw [hv, add_sub_cancel_right] at hd
    have eq : q = (x, p.2) := Prod.ext
      (funext fun i => by rw [Fin.eq_zero i]; exact sub_left_inj.mp hd.symm) ht
    exact ⟨eq ▸ hq, eq ▸ htag⟩

/-- Perturbations below the valuation of the new lead keep the terminal tags and change
the prepared field coordinate by the same increment. -/
theorem ContractionHead.unary_head_translation_at {kind : SpecialKind}
    {A : Fam 1 k} {U : Fam 0 (k + 1)} {f} (H : ContractionHead kind A U f)
    (p : (Fin 1 → K) × (A.tags → RV0 O)) (hp : p ∈ A.carrier)
    (hn : (f p).1 0 ≠ 0) (x : Fin 1 → K)
    (hnear : O.valuation (x 0 - p.1 0) < O.valuation ((f p).1 0)) :
    (x, p.2) ∈ A.carrier ∧
      f (x, p.2) = (fun _ => x 0 - p.1 0 + (f p).1 0, (f p).2) := by
  have he := (rv_eq_rv_iff_valuation O hn).mpr (show
    O.valuation (x 0 - p.1 0 + (f p).1 0 - (f p).1 0) < O.valuation ((f p).1 0) by
    simpa only [add_sub_cancel_right] using hnear)
  obtain ⟨hx, ht⟩ := (H.unary_tag_branch p hp x).mpr he
  have hd := H.head_sub_eq (x, p.2) hx p hp (Subsingleton.elim _ _) ht
  exact ⟨hx, Prod.ext (funext fun i => by
    rw [Fin.eq_zero i, ← hd, sub_add_cancel]) ht⟩

/-- The proper target has nonzero labels, including its new leading term. -/
theorem ContractionHead.proper_new_lead_ne_zero
    {A : Fam 1 k} {U : Fam 0 (k + 1)} {f} (H : ContractionHead .proper A U f)
    (p : (Fin 1 → K) × (A.tags → RV0 O)) (hp : p ∈ A.carrier) : (f p).1 0 ≠ 0 := by
  have he := mem_image_of_mem f hp
  rw [H.lift_image] at he
  have hj : rv O ((f p).1 0) = (f p).2 (U.select (Fin.last k)) := he.2
  have ht : (f p).2 ∈ Prod.snd '' U.carrier := ⟨_, he.1, rfl⟩
  cases H with
  | proper H =>
    obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedRV_iff _).mp H.targetProper.doublyBounded
    have hl := (hb _ ht (U.select (Fin.last k))).1
    intro hz
    rw [← hj, hz, map_zero, map_zero] at hl
    exact hδ (le_antisymm hl zero_le)

/-- Local comparison of two heads on the same formed source, before applying the unary kernel. -/
theorem ContractionHead.exists_unaryTerminalFiber_transition {kind : SpecialKind}
    {A : Fam 1 k} {U V : Fam 0 (k + 1)} {f g}
    (H : ContractionHead kind A U f) (J : ContractionHead kind A V g)
    (a : Fin s ≃ A.tags) (e : Fin r ≃ U.tags) {r' : ℕ} (e' : Fin r' ≃ V.tags)
    (b : Fin k → RV0 O) (i : A.tags) (j : U.tags) (j' : V.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) (nz' : ∀ p ∈ V.carrier, p.2 j' ≠ 0)
    (keep : ∀ p ∈ A.carrier, (f p).2 j = p.2 i)
    (keep' : ∀ p ∈ A.carrier, (g p).2 j' = p.2 i) :
    let X := MuRVObject.lift (unaryTerminalFiber U e b j nz)
    let Y := MuRVObject.lift (unaryTerminalFiber V e' b j' nz')
    ∃ (D : Set ((Fin 1 → K) × (Fin r → RV0 O)))
      (C : Set ((Fin 1 → K) × (Fin r' → RV0 O))) (h : ((Fin 1 → K) × (Fin r → RV0 O)) → ((Fin 1 → K) × (Fin r' → RV0 O))),
      BijOn h D C ∧
      D ⊆ fromSorted X.carrier ∧ C ⊆ fromSorted Y.carrier ∧
      (fromSorted X.carrier \ D).Finite ∧ (fromSorted Y.carrier \ C).Finite ∧
      MixedPred (S.adjoinRV (range b)) (GraphOn D h) ∧
      (kind = .proper → D = fromSorted X.carrier ∧ C = fromSorted Y.carrier) ∧
      ∀ p ∈ D, MuVFObject.formExt X p = MuVFObject.formExt Y (h p) ∧
        ∀ x : Fin 1 → K, O.valuation (x 0 - p.1 0) <
            min (O.valuation (p.1 0)) (O.valuation ((h p).1 0)) →
          (x, p.2) ∈ D ∧ h (x, p.2) = (fun _ => x 0 - p.1 0 + (h p).1 0, (h p).2) := by
  classical
  intro X Y
  let F := numberedMap a e f
  let G := numberedMap a e' g
  let D₀ := {p ∈ numberedFamily A a | (p.2 ∘ a.symm) ∘ A.select = b ∧ (F p).1 0 ≠ 0}
  let C₀ := {p ∈ numberedFamily A a | (p.2 ∘ a.symm) ∘ A.select = b ∧ (G p).1 0 ≠ 0}
  let W := D₀ ∩ C₀
  let D := F '' W
  let C := G '' W
  have hF : BijOn F D₀ (fromSorted X.carrier) := H.bijOn_lift_unaryTerminalFiber a e b j nz
  have hG : BijOn G C₀ (fromSorted Y.carrier) := J.bijOn_lift_unaryTerminalFiber a e' b j' nz'
  have hF' : BijOn F W D := ⟨mapsTo_image _ _, hF.injOn.mono inter_subset_left, surjOn_image _ _⟩
  have hG' : BijOn G W C := ⟨mapsTo_image _ _, hG.injOn.mono inter_subset_right, surjOn_image _ _⟩
  let h (x : (Fin 1 → K) × (Fin r → RV0 O)) :=
    if hx : x ∈ D then G (hF'.surjOn hx).choose else (0, 0)
  have eval (p : (Fin 1 → K) × (Fin s → RV0 O)) (hp : p ∈ W) : h (F p) = G p := by
    have hmem : F p ∈ D := hF'.mapsTo hp
    rw [show h (F p) = _ from dite_eq_left hmem]
    exact congrArg G (hF'.injOn (hF'.surjOn hmem).choose_spec.1 hp (hF'.surjOn hmem).choose_spec.2)
  have hj : BijOn h D C := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      rw [eval p hp]
      exact hG'.mapsTo hp
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
      rw [eval p hp, eval q hq] at he
      exact congrArg F (hG'.injOn hp hq he)
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨F p, hF'.mapsTo hp, eval p hp⟩
  have endFin {T : Type u} {L₀ R₀ : Set ((Fin 1 → K) × (Fin s → RV0 O))}
      {M : Set T} {q : ((Fin 1 → K) × (Fin s → RV0 O)) → T}
      (eq : BijOn q L₀ M) (fin : (L₀ \ R₀).Finite) :
      (M \ q '' (L₀ ∩ R₀)).Finite := by
    refine (fin.image q).subset ?_
    rintro y ⟨hy, hny⟩
    obtain ⟨p, hp, rfl⟩ := eq.surjOn hy
    exact ⟨p, ⟨hp, fun hR => hny ⟨p, ⟨hp, hR⟩, rfl⟩⟩, rfl⟩
  have lossD : (D₀ \ C₀).Finite := by
    let re (p : (Fin 1 → K) × (A.tags → RV0 O)) := (p.1, p.2 ∘ a)
    refine ((J.finite_unary_head_zero b).image re).subset ?_
    rintro ⟨v, t⟩ ⟨⟨hp, hb, _⟩, hnot⟩
    have hz : (g (v, t ∘ a.symm)).1 0 = 0 :=
      not_ne_iff.mp fun hn => hnot ⟨hp, hb, hn⟩
    exact ⟨(v, t ∘ a.symm), ⟨hp, hb, hz⟩, Prod.ext rfl
      (funext fun j => congrArg t (a.symm_apply_apply j))⟩
  have lossC : (C₀ \ D₀).Finite := by
    let re (p : (Fin 1 → K) × (A.tags → RV0 O)) := (p.1, p.2 ∘ a)
    refine ((H.finite_unary_head_zero b).image re).subset ?_
    rintro ⟨v, t⟩ ⟨⟨hp, hb, _⟩, hnot⟩
    have hz : (f (v, t ∘ a.symm)).1 0 = 0 :=
      not_ne_iff.mp fun hn => hnot ⟨hp, hb, hn⟩
    exact ⟨(v, t ∘ a.symm), ⟨hp, hb, hz⟩, Prod.ext rfl
      (funext fun j => congrArg t (a.symm_apply_apply j))⟩
  have hGraph : MixedPred (S.adjoinRV (range b)) (GraphOn D h) := by
    let vρ : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) ⊕ Fin 1 := Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)
    let vσ : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) ⊕ Fin 1 := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
    let tρ : Fin s ⊕ Fin r → (Fin r ⊕ Fin r') ⊕ Fin s := Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)
    let tσ : Fin s ⊕ Fin r' → (Fin r ⊕ Fin r') ⊕ Fin s := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
    have hf := (H.graph_lift_unaryTerminalFiber a e b j nz).comap vρ tρ
    have hg := (J.graph_lift_unaryTerminalFiber a e' b j' nz').comap vσ tσ
    refine ((hf.and hg).exists_mixed).congr fun v t => ?_
    let x := (v ∘ Sum.inl, t ∘ Sum.inl)
    let y := (v ∘ Sum.inr, t ∘ Sum.inr)
    change (∃ (u : Fin 1 → K) (z : Fin s → RV0 O),
      ((u, z) ∈ D₀ ∧ F (u, z) = x) ∧ ((u, z) ∈ C₀ ∧ G (u, z) = y)) ↔ x ∈ D ∧ h x = y
    constructor
    · rintro ⟨u, z, ⟨hD, hx⟩, ⟨hC, hy⟩⟩
      exact ⟨⟨(u, z), ⟨hD, hC⟩, hx⟩, (congrArg h hx).symm.trans ((eval (u, z) ⟨hD, hC⟩).trans hy)⟩
    · rintro ⟨⟨⟨u, z⟩, hw, he⟩, hh⟩
      exact ⟨u, z, ⟨hw.1, he⟩, ⟨hw.2, (eval _ hw).symm.trans ((congrArg h he).trans hh)⟩⟩
  refine ⟨D, C, h, hj, ?_, ?_, endFin hF lossD, ?_, hGraph, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hF.mapsTo hp.1
  · rintro _ ⟨p, hp, rfl⟩
    exact hG.mapsTo hp.2
  · change (fromSorted Y.carrier \ G '' (D₀ ∩ C₀)).Finite
    rw [inter_comm D₀ C₀]
    exact endFin hG lossC
  · intro proper
    subst kind
    have same : D₀ = C₀ := by
      ext p
      exact ⟨fun hp => ⟨hp.1, hp.2.1, J.proper_new_lead_ne_zero _ hp.1⟩,
        fun hp => ⟨hp.1, hp.2.1, H.proper_new_lead_ne_zero _ hp.1⟩⟩
    exact ⟨(congrArg (F '' ·) (by simp only [W, ← same, inter_self] : W = D₀)).trans hF.image_eq,
      (congrArg (G '' ·) (by simp only [W, same, inter_self] : W = C₀)).trans hG.image_eq⟩
  · rintro _ ⟨⟨v, t⟩, hp, rfl⟩
    rw [eval _ hp]
    have hForm := H.unaryTerminalFiber_preserves_form a e b i j nz keep (v, t) hp.1.1 hp.1.2.1 hp.1.2.2
    have hForm' := J.unaryTerminalFiber_preserves_form a e' b i j' nz' keep' (v, t) hp.2.1 hp.2.2.1 hp.2.2.2
    refine ⟨hForm.trans hForm'.symm, fun x hx => ?_⟩
    let p := (v, t ∘ a.symm)
    let u : Fin 1 → K := fun _ => x 0 - (f p).1 0 + v 0
    have diff : u 0 - v 0 = x 0 - (f p).1 0 := add_sub_cancel_right _ _
    have nearF : O.valuation (u 0 - p.1 0) < O.valuation ((f p).1 0) := by
      rw [show p.1 = v from rfl, diff]
      exact hx.trans_le (min_le_left _ _)
    have nearG : O.valuation (u 0 - p.1 0) < O.valuation ((g p).1 0) := by
      rw [show p.1 = v from rfl, diff]
      exact hx.trans_le (min_le_right _ _)
    obtain ⟨hs, hf⟩ := H.unary_head_translation_at p hp.1.1 hp.1.2.2 u nearF
    obtain ⟨_, hg⟩ := J.unary_head_translation_at p hp.2.1 hp.2.2.2 u nearG
    have hFx : F (u, t) = (x, (F (v, t)).2) := by
      change ((f (u, p.2)).1, (f (u, p.2)).2 ∘ e) = _
      rw [hf]
      exact Prod.ext (funext fun l => (congrArg (· + (f p).1 0) diff).trans
        ((sub_add_cancel _ _).trans (congrArg x (Fin.eq_zero l).symm))) rfl
    have hGx : G (u, t) = (fun _ => x 0 - (F (v, t)).1 0 + (G (v, t)).1 0, (G (v, t)).2) := by
      change ((g (u, p.2)).1, (g (u, p.2)).2 ∘ e') = _
      rw [hg]
      exact Prod.ext (funext fun _ => congrArg (· + (g p).1 0) diff) rfl
    have fw : (F (u, t)).1 0 ≠ 0 := by
      rw [hFx]
      exact fun he => (lt_irrefl (O.valuation ((f p).1 0))) (by
        have hx' := nearF
        change x 0 = 0 at he
        rw [show p.1 = v from rfl, diff, he, zero_sub, Valuation.map_neg] at hx'
        exact hx')
    have gw : (G (u, t)).1 0 ≠ 0 := by
      change (g (u, p.2)).1 0 ≠ 0
      rw [hg]
      intro he
      have he' : u 0 - p.1 0 = - (g p).1 0 := eq_neg_of_add_eq_zero_left he
      rw [he', Valuation.map_neg] at nearG
      exact (lt_irrefl _) nearG
    have hw : (u, t) ∈ W := ⟨⟨hs, hp.1.2.1, fw⟩, ⟨hs, hp.2.2.1, gw⟩⟩
    exact ⟨hFx ▸ hF'.mapsTo hw, hFx ▸ (eval _ hw).trans hGx⟩

attribute [local instance] Preorder.topology

omit hO in
private theorem unary_vfDimLT_of_finite {m : ℕ}
    {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin m)))}
    (hD : (fromSorted D).Finite) : VFDimLT D 1 := by
  refine vfDimLT_of_interior_fiber fun t => ?_
  let V := sortedFiber (mixedTuple '' D) t
  have hsub : V ⊆ (fun v : Fin 1 → K => (v, t)) ⁻¹' fromSorted D := by
    intro a ha
    exact (IntegrationTCVF.Section4.mem_mixedTuple_image_iff a t).mp ha
  have hv : V.Finite := (hD.preimage (fun _ _ _ _ he => congrArg Prod.fst he)).subset hsub
  let : OrderTopology K := ⟨rfl⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hOpen := isOpenMap_eval (X := fun _ : Fin 1 => K) 0 (interior V) isOpen_interior
  obtain ⟨a, b, hlt, hI⟩ := hOpen.exists_Ioo_subset (by exact ⟨x 0, x, hx, rfl⟩)
  exact (Ioo_infinite hlt) (((hv.subset interior_subset).image (Function.eval (0 : Fin 1))).subset hI)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem unary_mixed_ext {m : ℕ}
    {x y : SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin m))}
    (hv : x .vf = y .vf) (ht : x .rv = y .rv) : x = y := by
  funext s
  cases s with
  | vf => exact hv
  | rv => exact ht

/-- A definable unary bijection that is locally a translation on its tag fibers
defines a measured essential morphism if it misses only finitely many points. -/
theorem exists_unaryHom_of_translation {X Y : MuVFObject M₀ S 1}
    {D : Set ((Fin 1 → K) × (Fin X.rvArity → RV0 O))}
    {C : Set ((Fin 1 → K) × (Fin Y.rvArity → RV0 O))} {h}
    (hb : BijOn h D C) (hd : D ⊆ fromSorted X.carrier) (hc : C ⊆ fromSorted Y.carrier)
    (fd : (fromSorted X.carrier \ D).Finite) (fc : (fromSorted Y.carrier \ C).Finite)
    (defh : MixedPred S (GraphOn D h))
    (nontrivial : ∃ x : K, x ≠ 0 ∧ O.valuation x < 1)
    (nz : ∀ p ∈ D, p.1 0 ≠ 0 ∧ (h p).1 0 ≠ 0)
    (localTranslation : ∀ p ∈ D, MuVFObject.formExt X p = MuVFObject.formExt Y (h p) ∧
      ∀ x : Fin 1 → K, O.valuation (x 0 - p.1 0) <
        min (O.valuation (p.1 0)) (O.valuation ((h p).1 0)) →
        (x, p.2) ∈ D ∧ h (x, p.2) = (fun _ => x 0 - p.1 0 + (h p).1 0, (h p).2)) :
    X.Isomorphic Y := by
  let D' : Set (SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin X.rvArity))) :=
    {x | (x .vf, x .rv) ∈ D}
  let C' : Set (SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin Y.rvArity))) :=
    {x | (x .vf, x .rv) ∈ C}
  let f (x : D') : C' := ⟨mixedPoint (h (x.val .vf, x.val .rv)).1 (h (x.val .vf, x.val .rv)).2,
    hb.mapsTo x.property⟩
  have hdefD : SortedDefinableOver M₀ S.carrier D' := (mixedPred_graph_domain defh).to_set
  have hdefC : SortedDefinableOver M₀ S.carrier C' :=
    (mixedPred_image defh |>.congr fun v t => by rw [hb.image_eq]).to_set
  have hD : D' ⊆ X.carrier := fun x hx => (mem_fromSorted_iff x).mpr (hd hx)
  have hC : C' ⊆ Y.carrier := fun x hx => (mem_fromSorted_iff x).mpr (hc hx)
  let e : D' ≃ C' := Equiv.ofBijective f (by
    constructor
    · intro x y he
      have eq : h (x.val .vf, x.val .rv) = h (y.val .vf, y.val .rv) :=
        Prod.ext (congrArg (fun z : C' => z.val .vf) he) (congrArg (fun z : C' => z.val .rv) he)
      obtain ⟨hv, ht⟩ := Prod.mk.inj (hb.injOn x.property y.property eq)
      exact Subtype.ext (unary_mixed_ext hv ht)
    · intro y
      obtain ⟨⟨v, t⟩, hp, he⟩ := hb.surjOn y.property
      exact ⟨⟨mixedPoint v t, hp⟩,
        Subtype.ext (unary_mixed_ext (congrArg Prod.fst he) (congrArg Prod.snd he))⟩)
  let F : EssentialBijection (M := M₀) (S := S) 1 X.carrier Y.carrier :=
    { domain := D'
      range := C'
      domain_subset := hD
      range_subset := hC
      domain_definable := hdefD
      range_definable := hdefC
      domain_small := unary_vfDimLT_of_finite fd
      range_small := unary_vfDimLT_of_finite fc
      equiv := e
      definable := defh.to_relation.congr (by
        intro a b
        change ((a .vf, a .rv) ∈ D ∧ h (a .vf, a .rv) = (b .vf, b .rv)) ↔
          ∃ ha : a ∈ D', (e ⟨a, ha⟩).val = b
        exact ⟨fun ⟨ha, he⟩ => ⟨ha, unary_mixed_ext (congrArg Prod.fst he) (congrArg Prod.snd he)⟩,
          fun ⟨ha, he⟩ => ⟨ha, Prod.ext (congrFun he .vf) (congrFun he .rv)⟩⟩) }
  refine ⟨⟨F, ∅, sortedDefinableOver_empty, vfDimLT_empty 1, ?_⟩⟩
  intro x _
  let p := (x.val .vf, x.val .rv)
  let q := h p
  have hp : p ∈ D := x.property
  have hq := hb.mapsTo hp
  obtain ⟨c, hc₀, hcsmall⟩ := nontrivial
  let γ := min (O.valuation (p.1 0)) (O.valuation (q.1 0))
  have hγ : γ ≠ 0 := (lt_min
    (zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr (nz p hp).1))
    (zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr (nz p hp).2))).ne'
  let E := (fun a : Fin 1 → K => a 0) ⁻¹' openDisc O (p.1 0) γ
  let : OrderTopology K := ⟨rfl⟩
  have hE : IsOpen E := (isOpen_openDisc hO.out hc₀ hcsmall (p.1 0) hγ).preimage (continuous_apply (0 : Fin 1))
  let w (u : Fin 1 → K) : Fin 1 → K := fun _ => u 0 - p.1 0 + q.1 0
  refine ⟨1, ⟨E, w, hE, mem_openDisc_center O hγ (p.1 0), ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨hm, he⟩ := (localTranslation p hp).2 a ha
    exact ⟨hm, congrArg (fun z => z.2) he, congrArg (fun z => z.1) he⟩
  · refine ⟨1, fun i j => ?_, Matrix.det_one⟩
    rw [Fin.eq_zero i, Fin.eq_zero j]
    have hf : (fun r : K => w (Function.update (x.val .vf) 0 r) 0) =
        fun r => r + (q.1 0 - p.1 0) := by
      funext r
      change Function.update (x.val .vf) 0 r 0 - p.1 0 + q.1 0 = _
      rw [Function.update_self]
      ring
    rw [hf, Matrix.one_apply_eq]
    exact IntegrationTCVF.Section4.hasOrderDerivativeAt_add_const (p.1 0) (q.1 0 - p.1 0)
  · rw [map_one, mul_one (M := RV0 O)]
    have hx : MuVFObject.formExt X p = X.form ⟨x.val, hD hp⟩ :=
      (MuVFObject.formExt_of_mem X (hd hp)).trans
        (congrArg X.form (Subtype.ext (mixedPoint_eta x.val)))
    have hy : MuVFObject.formExt Y q = Y.form ⟨(F.equiv x).val, hC hq⟩ :=
      MuVFObject.formExt_of_mem Y (hc hq)
    exact hx.symm.trans ((localTranslation p hp).1.trans hy)

private theorem formExt_lift_baseChange {T : SortedSubstructure M₀}
    (hST : ∀ s, S.carrier s ⊆ T.carrier s) (U : MuRVObject M₀ S 1)
    (p : (Fin 1 → K) × (Fin U.arity → RV0 O)) (hp : p ∈ fromSorted (MuRVObject.lift U).carrier) :
    MuVFObject.formExt (MuRVObject.lift (baseChangeObj hST U)) p =
      MuVFObject.formExt (MuRVObject.lift U) p :=
  (unaryLift_formExt (baseChangeObj hST U) p hp).trans (unaryLift_formExt U p hp).symm

/-- Apply the pseudo unary kernel over the base of the fixed head-start slice. -/
theorem ContractionHead.isp_unaryTerminalFiber_same_source_baseChange
    {A : Fam 1 k} {U V : Fam 0 (k + 1)} {f g}
    (H : ContractionHead .pseudo A U f) (J : ContractionHead .pseudo A V g)
    (a : Fin s ≃ A.tags) (e : Fin r ≃ U.tags) {r' : ℕ} (e' : Fin r' ≃ V.tags)
    (b : Fin k → RV0 O) (i : A.tags) (j : U.tags) (j' : V.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) (nz' : ∀ p ∈ V.carrier, p.2 j' ≠ 0)
    (keep : ∀ p ∈ A.carrier, (f p).2 j = p.2 i)
    (keep' : ∀ p ∈ A.carrier, (g p).2 j' = p.2 i)
    {T : SortedSubstructure M₀} (hST : ∀ s, (S.adjoinRV (range b)).carrier s ⊆ T.carrier s)
    (I : ContractionComparisonInputs T) :
    Isp (baseChangeObj hST (unaryTerminalFiber U e b j nz))
      (baseChangeObj hST (unaryTerminalFiber V e' b j' nz')) := by
  obtain ⟨D, C, h, hb, hd, hc, fd, fc, hh, _, tr⟩ :=
    H.exists_unaryTerminalFiber_transition J a e e' b i j j' nz nz' keep keep'
  have hnz p (hp : p ∈ D) : p.1 0 ≠ 0 ∧ (h p).1 0 ≠ 0 :=
    ⟨(mem_lift_unaryTerminalFiber U e b j nz _ _ |>.mp (hd hp)).2.2.2,
      (mem_lift_unaryTerminalFiber V e' b j' nz' _ _ |>.mp (hc (hb.mapsTo hp))).2.2.2⟩
  let X := baseChangeObj hST (unaryTerminalFiber U e b j nz)
  let Y := baseChangeObj hST (unaryTerminalFiber V e' b j' nz')
  have graph : MixedPred T (GraphOn D h) := SortedDefinableOver.mono hh hST
  obtain ⟨F⟩ := exists_unaryHom_of_translation (X := MuRVObject.lift X) (Y := MuRVObject.lift Y)
    hb hd hc fd fc graph I.covariance.section2.nontrivial hnz (fun p hp =>
      ⟨(formExt_lift_baseChange hST _ p (hd hp)).trans
        ((tr p hp).1.trans (formExt_lift_baseChange hST _ (h p) (hc (hb.mapsTo hp))).symm),
      (tr p hp).2⟩)
  exact comparePseudoLifts I X Y
    (Nat.zero_lt_of_lt (e.symm j).isLt) (Nat.zero_lt_of_lt (e'.symm j').isLt) F

/-- On proper unary lifts, the locally translating isomorphism is a diamond step. -/
theorem exists_unaryDiamondStep_of_translation (I : ContractionComparisonInputs S)
    {X Y : MuVFObject M₀ S 1} (hX : IsProperInvariant O (fromSorted X.carrier))
    (hY : IsProperInvariant O (fromSorted Y.carrier))
    (dbX : IsDoublyBoundedVF O (Prod.fst '' fromSorted X.carrier))
    (dbY : IsDoublyBoundedVF O (Prod.fst '' fromSorted Y.carrier))
    {h : ((Fin 1 → K) × (Fin X.rvArity → RV0 O)) →
      ((Fin 1 → K) × (Fin Y.rvArity → RV0 O))}
    (hb : BijOn h (fromSorted X.carrier) (fromSorted Y.carrier))
    (defh : MixedPred S (GraphOn (fromSorted X.carrier) h))
    (localTranslation : ∀ p ∈ fromSorted X.carrier,
      MuVFObject.formExt X p = MuVFObject.formExt Y (h p) ∧
      ∀ x : Fin 1 → K, O.valuation (x 0 - p.1 0) <
        min (O.valuation (p.1 0)) (O.valuation ((h p).1 0)) →
        (x, p.2) ∈ fromSorted X.carrier ∧
          h (x, p.2) = (fun _ => x 0 - p.1 0 + (h p).1 0, (h p).2)) :
    Nonempty (DiamondStep X Y) := by
  classical
  let A := fromSorted X.carrier
  let B := fromSorted Y.carrier
  let f (p : (Fin 1 → K) × (Fin X.rvArity → RV0 O)) := if p ∈ A then h p else (0, 0)
  have heq : EqOn f h A := fun p hp => ite_eq_left hp
  have hbf := hb.congr heq.symm
  have hf : MixedPred S (GraphOn A f) :=
    defh.congr fun _ _ => and_congr_right fun hp => by rw [heq hp]
  have hmap : MapDefinable (L := L) (P := P) f := mapDefinable_extend_zero I.algebra defh
  obtain ⟨α, hα, hαb⟩ := (isDoublyBoundedVF_iff _).mp dbX
  obtain ⟨β, hβ, hβb⟩ := (isDoublyBoundedVF_iff _).mp dbY
  let γ := min α β
  have hγ : γ ≠ 0 := (lt_min (zero_lt_iff.mpr hα) (zero_lt_iff.mpr hβ)).ne'
  have shift (p : (Fin 1 → K) × (Fin X.rvArity → RV0 O)) (hp : p ∈ A) (x : Fin 1 → K)
      (hx : O.valuation (x 0 - p.1 0) < γ) :
      (x, p.2) ∈ A ∧ f (x, p.2) = (fun _ => x 0 - p.1 0 + (f p).1 0, (f p).2) := by
    have ha := (hαb p.1 (mem_image_of_mem Prod.fst hp) 0).1
    have hb := (hβb (h p).1 (mem_image_of_mem Prod.fst (hb.mapsTo hp)) 0).1
    obtain ⟨hx', hx''⟩ := (localTranslation p hp).2 x
      (hx.trans_le (le_min ((min_le_left α β).trans ha) ((min_le_right α β).trans hb)))
    exact ⟨hx', by rw [heq hp, heq hx', hx'']⟩
  have invD (s : Fin X.rvArity → RV0 O) (t : Fin Y.rvArity → RV0 O) :
      IsInvariant O (fun _ => γ) (fiberDom A f s t) := by
    refine (isInvariant_const_iff hγ).mpr fun a ha b hb => ?_
    obtain ⟨hm, he⟩ := shift (a, s) ha.1 b (hb 0)
    exact ⟨hm, (congrArg Prod.snd he).trans ha.2⟩
  have invR (s : Fin X.rvArity → RV0 O) (t : Fin Y.rvArity → RV0 O) :
      IsInvariant O (fun _ => γ) (fiberRan A f s t) := by
    refine (isInvariant_const_iff hγ).mpr ?_
    rintro _ ⟨a, ha, rfl⟩ b hb
    let u : Fin 1 → K := fun _ => b 0 - (f (a, s)).1 0 + a 0
    have hu : O.valuation (u 0 - a 0) < γ := by
      change O.valuation (b 0 - (f (a, s)).1 0 + a 0 - a 0) < γ
      simpa only [add_sub_cancel_right, fiberMap] using hb 0
    obtain ⟨hm, he⟩ := shift (a, s) ha.1 u hu
    exact ⟨u, ⟨hm, (congrArg Prod.snd he).trans ha.2⟩, by
      change (f (u, s)).1 = b
      rw [he]
      funext j
      rw [Fin.eq_zero j]
      change b 0 - (f (a, s)).1 0 + a 0 - a 0 + (f (a, s)).1 0 = b 0
      rw [add_sub_cancel_right, sub_add_cancel]⟩
  let : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc₀, hcsmall⟩ := I.covariance.section2.nontrivial
  have disc (a : Fin 1 → K) :
      IsOpen ((fun z : Fin 1 → K => z 0) ⁻¹' openDisc O (a 0) γ) :=
    (isOpen_openDisc hO.out hc₀ hcsmall (a 0) hγ).preimage (continuous_apply (0 : Fin 1))
  have hcD (s : Fin X.rvArity → RV0 O) (t : Fin Y.rvArity → RV0 O) :
      ContinuousOn (fiberMap f s) (fiberDom A f s t) := by
    intro a ha
    let w (b : Fin 1 → K) (_ : Fin 1) := b 0 - a 0 + (f (a, s)).1 0
    have wc : Continuous w := continuous_pi fun _ =>
      ((continuous_apply (0 : Fin 1)).sub continuous_const).add continuous_const
    refine (wc.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [(disc a).mem_nhds (mem_openDisc_center O hγ (a 0))] with b hb
    exact (congrArg Prod.fst (shift (a, s) ha.1 b hb).2).symm
  have hcov := isProperCovariant_of_continuous I.covariance
    (MixedPred.toTop (mixedPred_of_sorted mem_fromSorted_iff X.definable)) hmap
    hX hY hbf.image_eq hcD (fun s t => (invD s t).isOpen hO.out hc₀ hcsmall hγ)
    (fun s t => ⟨(invR s t).isClosed hO.out hc₀ hcsmall hγ, (invR s t).isOpen hO.out hc₀ hcsmall hγ⟩)
  refine ⟨⟨f, Or.inl ⟨0, fun _ _ j hj => (hj (Fin.eq_zero j)).elim⟩, hbf.injOn, hbf.image_eq,
    hf, hcD, hcov, ∅, sortedDefinableOver_empty, vfDimLT_empty 1, ?_⟩⟩
  intro x hx _ J hJ
  let p := (x .vf, x .rv)
  have hp : p ∈ A := (mem_fromSorted_iff x).mp hx
  have hOne := jacobian_eq_one_of_translation (disc (x .vf)) (mem_openDisc_center O hγ (x .vf 0))
    (fun _ => (f p).1 0 - x .vf 0) (fun b hb => by
      have eq := congrArg Prod.fst (shift p hp b hb).2
      refine eq.trans (funext fun j => ?_)
      rw [Fin.eq_zero j]
      change b 0 - x .vf 0 + (f p).1 0 = b 0 + ((f p).1 0 - x .vf 0)
      ring) hJ
  rw [hOne, map_one, mul_one (M := RV0 O), heq hp]
  exact (localTranslation p hp).1

/-- Apply the proper unary kernel over the base of the fixed head-start slice. -/
theorem ContractionHead.ispDb_unaryTerminalFiber_same_source_baseChange
    {A : Fam 1 k} {U V : Fam 0 (k + 1)} {f g}
    (H : ContractionHead .proper A U f) (J : ContractionHead .proper A V g)
    (a : Fin s ≃ A.tags) (e : Fin r ≃ U.tags) {r' : ℕ} (e' : Fin r' ≃ V.tags)
    (b : Fin k → RV0 O) (i : A.tags) (j : U.tags) (j' : V.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) (nz' : ∀ p ∈ V.carrier, p.2 j' ≠ 0)
    (keep : ∀ p ∈ A.carrier, (f p).2 j = p.2 i)
    (keep' : ∀ p ∈ A.carrier, (g p).2 j' = p.2 i)
    {T : SortedSubstructure M₀} (hST : ∀ s, (S.adjoinRV (range b)).carrier s ⊆ T.carrier s)
    (I : ContractionComparisonInputs T) :
    retainedRVComparison .proper (baseChangeObj hST (unaryTerminalFiber U e b j nz))
      (baseChangeObj hST (unaryTerminalFiber V e' b j' nz')) := by
  have hU : IsDoublyBoundedRV O (Prod.snd '' U.carrier) := by
    cases H with
    | proper H => exact H.targetProper.doublyBounded
  have hV : IsDoublyBoundedRV O (Prod.snd '' V.carrier) := by
    cases J with
    | proper J => exact J.targetProper.doublyBounded
  let X := baseChangeObj hST (unaryTerminalFiber U e b j nz)
  let Y := baseChangeObj hST (unaryTerminalFiber V e' b j' nz')
  obtain ⟨hcX, dbX⟩ := unaryTerminalFiber_doublyBounded U e b j nz hU
  obtain ⟨hcY, dbY⟩ := unaryTerminalFiber_doublyBounded V e' b j' nz' hV
  obtain ⟨hX, hvX⟩ := MuRVObject.isProperInvariant_lift X dbX hcX
  obtain ⟨hY, hvY⟩ := MuRVObject.isProperInvariant_lift Y dbY hcY
  obtain ⟨D, C, h, hb, _, _, _, _, hh, full, tr⟩ :=
    H.exists_unaryTerminalFiber_transition J a e e' b i j j' nz nz' keep keep'
  obtain ⟨hD, hC⟩ := full rfl
  subst D C
  have graph : MixedPred T (GraphOn (fromSorted (MuRVObject.lift X).carrier) h) :=
    SortedDefinableOver.mono hh hST
  obtain ⟨F⟩ := exists_unaryDiamondStep_of_translation I hX hY hvX hvY hb graph (fun p hp =>
    ⟨(formExt_lift_baseChange hST (unaryTerminalFiber U e b j nz) p hp).trans
      ((tr p hp).1.trans
        (formExt_lift_baseChange hST (unaryTerminalFiber V e' b j' nz') (h p) (hb.mapsTo hp)).symm),
    (tr p hp).2⟩)
  exact ⟨dbX, dbY, compareDiamondLifts I ⟨X, dbX⟩ ⟨Y, dbY⟩ hcX hcY F⟩

/-- The unary kernel can be applied over a larger base with the same RV sort.
The measured paths then descend to the base generated by the head-start labels. -/
theorem ContractionHead.compare_unaryTerminalFiber_sameRV {kind : SpecialKind}
    {A : Fam 1 k} {U V : Fam 0 (k + 1)} {f g}
    (H : ContractionHead kind A U f) (J : ContractionHead kind A V g)
    (a : Fin s ≃ A.tags) (e : Fin r ≃ U.tags) {r' : ℕ} (e' : Fin r' ≃ V.tags)
    (b : Fin k → RV0 O) (i : A.tags) (j : U.tags) (j' : V.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) (nz' : ∀ p ∈ V.carrier, p.2 j' ≠ 0)
    (keep : ∀ p ∈ A.carrier, (f p).2 j = p.2 i)
    (keep' : ∀ p ∈ A.carrier, (g p).2 j' = p.2 i)
    {T : SortedSubstructure M₀} (hST : ∀ s, (S.adjoinRV (range b)).carrier s ⊆ T.carrier s)
    (hRV : T.carrier .rv = (S.adjoinRV (range b)).carrier .rv)
    (qe : ∀ (I : Type) (φ : SortedFormula L E (FullRVVariables T I)),
      ∃ ψ : SortedFormula L E (FullRVVariables T I), ψ.IsQF ∧
        ∀ v, ψ.realize M₀ v ↔ φ.realize M₀ v)
    (I : ContractionComparisonInputs T) :
    retainedRVComparison kind (unaryTerminalFiber U e b j nz) (unaryTerminalFiber V e' b j' nz') := by
  cases kind with
  | pseudo =>
    exact isp_of_sameRV hST hRV qe
      (H.isp_unaryTerminalFiber_same_source_baseChange J a e e' b i j j' nz nz' keep keep' hST I)
  | proper =>
    obtain ⟨dbU, dbV, cmp⟩ :=
      H.ispDb_unaryTerminalFiber_same_source_baseChange J a e e' b i j j' nz nz' keep keep' hST I
    exact ⟨dbU, dbV, ispDb_of_sameRV hST hRV qe cmp⟩

end IntegrationTCVF.Section5

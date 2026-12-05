module

public import TCVFSection5.Corollary517FibersAndSlices
public import TCVFSection5.Lemma524SlicesAndTags
public import TCVFSection5.Lemma516FinalComparison
public import Section5.FieldPartitionLabels
import all Section5.TaggedStandardHeadDegree
import all Section5.StandardHeadDegree
import all TCVFSection5.Lemma516Bookends
import all TCVFSection5.Lemma516Terminals
import all TCVFSection5.BlowupCongruence

/-!
# Localization of pseudo contraction runs

Thin field loci contribute no top-degree terminal component. Pseudo contraction runs can
therefore be compared on the field locus where their fibers are isomorphic.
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
local notation "Fam" => RetainedFieldFamily M₀ S
attribute [local instance] Preorder.topology

variable {n k d r s : ℕ}

/-- Every terminal point whose newly selected RV labels are nonzero comes from a full-dimensional
field locus. -/
theorem ContractionRun.no_top_of_thin (I : ContractionComparisonInputs S)
    {A : Fam n k} {B : Fam 0 d} {f} (H : ContractionRun .pseudo A B f)
    {D : Set (Fin n → K)} (hA : Prod.fst '' A.carrier ⊆ D) (hD : interior D = ∅)
    {t : B.tags → RV0 O} (ht : (Fin.elim0, t) ∈ B.carrier) :
    ¬ (∀ i : Fin d, t (B.select i) ≠ 0) := by
  classical
  haveI corollary517ThinOrder : OrderTopology K := ⟨rfl⟩
  intro hTop
  let h := (pseudoRun_iff A B).mp ⟨f, H⟩
  have hRv : (M₀).rvMap = rv O := funext (canonicalStructure_rvMap O hO.out P)
  obtain ⟨F, -⟩ := taggedRunLiftIso h hRv
  letI corollary517ThinSourceTags : Finite A.tags := A.finiteTags
  letI corollary517ThinTargetTags : Finite B.tags := B.finiteTags
  have dF := F.target_definable A.definable
  obtain ⟨p, ep, X, ⟨eX⟩, dX, memX, _⟩ := reindexing_tag_iso A.definable
  obtain ⟨q, eq, Y, ⟨eY⟩, dY, memY, dimY⟩ := reindexing_tag_iso dF
  have hX : VFDimLT X n := by
    apply vfDimLT_of_interior_fiber
    intro s
    refine Set.eq_empty_of_subset_empty (hD ▸ interior_mono ?_)
    rintro x ⟨z, hz, he⟩
    have hp : (z .vf, z .rv ∘ ep.symm) ∈ A.carrier := (memX z).mp hz
    have hf : z .vf = x := congrArg Prod.fst he
    exact hf ▸ hA (mem_image_of_mem Prod.fst hp)
  have hY := I.vf.vfDimLT_of_equivalent dY dX
    (eY.symm.equivalent.trans (F.symm.equivalent.trans eX.equivalent)) hX
  have hall (x : Fin n → K) (hx : ∀ j : Fin n, rv O (x j) = t (B.select ⟨k + j.val, by
      have := h.selected_count
      omega⟩)) : mixedAssignment x t ∈ fullLift B h.selected_count.symm := by
    exact ⟨ht, fun j => (congrFun hRv (x j)).trans (hx j)⟩
  have hNe : (mixedTuple '' Y).Nonempty := by
    choose x hx using fun j : Fin n => rv_surjective O (t (B.select ⟨k + j.val, by
      have := h.selected_count
      omega⟩))
    let a := eY.equiv ⟨mixedAssignment x t, hall x hx⟩
    exact ⟨_, a.val, a.property, rfl⟩
  change vfDimensionWithBot (mixedTuple '' Y) < n at hY
  rw [vfDimensionWithBot, dimensionWithBot_of_nonempty hNe] at hY
  rw [← dimY] at hY
  obtain ⟨c, hc0, hc⟩ := I.covariance.section2.nontrivial
  have hs := support_dimension_of_fullLift B h.selected_count.symm t hall (ep := |c|)
    (abs_pos.mpr hc0) (by rwa [valuation_abs])
  have hCard : (Finset.univ.filter (fun j : Fin n =>
      t (B.select ⟨k + j.val, by have := h.selected_count; omega⟩) ≠ 0)).card = n := by
    rw [Finset.filter_true_of_mem (fun _ _ => hTop _), Finset.card_univ, Fintype.card_fin]
  exact (WithBot.coe_lt_coe.mp hY).not_ge (hCard.symm.le.trans hs)

/-- Restricting terminal tags preserves the top component when every top point passes the test. -/
theorem retainedTerminalComponent_restrict_iso (I : RVAlgebraInputs S) (B : Fam 0 d)
    (D : Set (B.tags → RV0 O)) (hD : isRVSet M₀ S D) (e : Fin r ≃ B.tags) (j : B.tags)
    (nz : ∀ p ∈ B.carrier, p.2 j ≠ 0)
    (keep : ∀ t, (Fin.elim0, t) ∈ B.carrier → (∀ i : Fin d, t (B.select i) ≠ 0) → t ∈ D) :
    (retainedTerminalComponent B e j nz).Isomorphic
      (retainedTerminalComponent (B.restrictTags D hD) e j (fun p hp => nz p hp.1)) := by
  let U := retainedTerminalLe B e
  let V := retainedTerminalLe (B.restrictTags D hD) e
  have hm (x : Fin r → RV0 O) : x ∈ U.degreeSet d ↔ x ∈ V.degreeSet d := by
    refine (mem_top_degree_iff U).trans (Iff.trans ?_ (mem_top_degree_iff V).symm)
    change (∃ _ : (Fin.elim0, x ∘ e.symm) ∈ B.carrier, ∀ i, x (e.symm (B.select i)) ≠ 0) ↔
      ∃ _ : (Fin.elim0, x ∘ e.symm) ∈ B.carrier ∧ x ∘ e.symm ∈ D,
        ∀ i, x (e.symm (B.select i)) ≠ 0
    exact ⟨fun ⟨h, ht⟩ => ⟨⟨h, keep _ h ht⟩, ht⟩, fun ⟨⟨h, _⟩, ht⟩ => ⟨h, ht⟩⟩
  refine MuRVObject.isomorphic_of_reindex I.laws I.sat _ _ (Equiv.refl _) hm 1 (fun x => ?_) (fun x => ?_)
  · let y : (V.component d).carrier := ⟨x.val, (hm _).mp x.property⟩
    exact (top_label_eq V y).trans (top_label_eq U x).symm
  · rw [residueRV_sign_one]
    exact (mul_one (x.val (e.symm j))).symm

/-- Two terminal form readings coincide when they keep the same initial tag. -/
theorem ContractionRun.terminalForm_iso {kind : SpecialKind} (I : RVAlgebraInputs S)
    {A : Fam n k} {B : Fam 0 d} {f} (run : ContractionRun kind A B f) (e : Fin r ≃ B.tags)
    (i : A.tags) (j j' : B.tags) (nz : ∀ p ∈ B.carrier, p.2 j ≠ 0)
    (nz' : ∀ p ∈ B.carrier, p.2 j' ≠ 0)
    (h : ∀ p ∈ A.carrier, (f p).2 j = p.2 i) (h' : ∀ p ∈ A.carrier, (f p).2 j' = p.2 i) :
    (retainedTerminalComponent B e j nz).Isomorphic (retainedTerminalComponent B e j' nz') := by
  refine MuRVObject.isomorphic_of_reindex I.laws I.sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
    (fun _ => rfl) (fun x => ?_)
  have hx : (Fin.elim0, x.val ∘ e.symm) ∈ B.carrier := x.property.1
  rw [← run.terminal_image] at hx
  obtain ⟨p, hp, he⟩ := hx
  have he' : (f p).2 = x.val ∘ e.symm := congrArg Prod.snd he
  rw [residueRV_sign_one]
  change x.val (e.symm j) = x.val (e.symm j') * 1
  exact (congrFun he' j).symm.trans ((h p hp).trans ((h' p hp).symm.trans
    ((congrFun he' j').trans (mul_one (M := RV0 O) (x.val (e.symm j'))).symm)))

namespace Corollary517

variable {D : Set (Fin n → K)}

private def flag (D : Set (Fin n → K)) (a : Fin n → K) : RV0 O := by
  classical
  exact if a ∈ D then 0 else 1

private def markedFamily (A : Fam n k)
    (dD : MixedPred S (I := Fin n) (R := Empty) (fun a _ => a ∈ D)) : Fam n k :=
  let good : Fin 1 → Set (SortedAssignment (CanonicalSort O) (MixedVariables n A.tags)) :=
    fun _ => {x | x .vf ∉ D}
  have hGood (i : Fin 1) : SortedDefinableOver M₀ S.carrier (good i) :=
    dD.not.comap id Empty.elim
  A.withRecordedLabels (fieldPartitionCode good) (fieldPartitionCode_graph good hGood)

private theorem markedFamily_mem (A : Fam n k)
    (dD : MixedPred S (I := Fin n) (R := Empty) (fun a _ => a ∈ D))
    (a : Fin n → K) (t : Fin 1 ⊕ A.tags → RV0 O) :
    (a, t) ∈ (markedFamily A dD).carrier ↔ (a, t ∘ Sum.inr) ∈ A.carrier ∧ t (.inl 0) = flag D a := by
  classical
  let G : Fin 1 → Set (SortedAssignment (CanonicalSort O) (MixedVariables n A.tags)) :=
    fun _ => {x | x .vf ∉ D}
  have h := A.recordedCarrier_mem (fieldPartitionCode G) (mixedAssignment a t)
  change (a, t) ∈ (markedFamily A dD).carrier ↔
    (a, t ∘ Sum.inr) ∈ A.carrier ∧ fieldPartitionCode G (A.recordedForget (mixedAssignment a t)) = t ∘ Sum.inl at h
  refine h.trans ?_
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    have h0 := congrFun h 0
    by_cases ha : a ∈ D <;> simpa [G, fieldPartitionCode, RetainedFieldFamily.recordedForget, mixedAssignment, flag, ha, eq_comm] using h0
  · intro h
    funext i
    rw [Fin.eq_zero i]
    by_cases ha : a ∈ D <;> simpa [G, fieldPartitionCode, RetainedFieldFamily.recordedForget, mixedAssignment, flag, ha, eq_comm] using h

private theorem markedFiber_iso (A : Fam n k)
    (dD : MixedPred S (I := Fin n) (R := Empty) (fun a _ => a ∈ D)) (a : Fin n → K)
    (I : RVAlgebraInputs (baseAt S a)) (e : Fin r ≃ A.tags) (e' : Fin s ≃ (markedFamily A dD).tags)
    (j : A.tags) (nz : ∀ p ∈ A.carrier, p.2 j ≠ 0) :
    let W := markedFamily A dD
    (retainedFiberComponent W a e' (.inr j) (fun p hp => nz (p.1, p.2 ∘ Sum.inr)
      ((markedFamily_mem A dD p.1 p.2).mp hp).1) k).Isomorphic
      (retainedFiberComponent A a e j nz k) := by
  let W := markedFamily A dD
  let nzW : ∀ p ∈ W.carrier, p.2 (.inr j) ≠ 0 := fun p hp =>
    nz (p.1, p.2 ∘ Sum.inr) ((markedFamily_mem A dD p.1 p.2).mp hp).1
  let U := retainedFiberComponent A a e j nz k
  let V := retainedFiberComponent W a e' (.inr j) nzW k
  let Q := retainedFiberLe A a e
  let R := retainedFiberLe W a e'
  let c (i : Fin r) : Fin s := e'.symm (.inr (e i))
  let inc (v : Fin r → RV0 O) : Fin s → RV0 O := Sum.elim (fun _ => flag D a) (v ∘ e.symm) ∘ e'
  have he (w : Fin s → RV0 O) : (w ∘ c) ∘ e.symm = (w ∘ e'.symm) ∘ Sum.inr := by
    funext i
    change w (e'.symm (.inr (e (e.symm i)))) = w (e'.symm (.inr i))
    rw [e.apply_symm_apply]
  have hi (v : Fin r → RV0 O) : inc v ∘ e'.symm = Sum.elim (fun _ => flag D a) (v ∘ e.symm) := by
    funext i
    exact congrArg (Sum.elim (fun _ : Fin 1 => flag D a) (v ∘ e.symm)) (e'.apply_symm_apply i)
  have forward (w : V.carrier) : w.val ∘ c ∈ U.carrier := by
    obtain ⟨hw, hn⟩ := (mem_top_degree_iff R).mp w.property
    apply (mem_top_degree_iff Q).mpr
    have h := (markedFamily_mem A dD a (w.val ∘ e'.symm)).mp hw
    refine ⟨(congrArg (fun t => (a, t) ∈ A.carrier) (he w.val).symm).mp h.1, fun i => ?_⟩
    change ((w.val ∘ c) ∘ e.symm) (A.select i) ≠ 0
    exact (congrFun (he w.val) (A.select i)).trans_ne (hn i)
  have backward (v : U.carrier) : inc v.val ∈ V.carrier := by
    obtain ⟨hv, hn⟩ := (mem_top_degree_iff Q).mp v.property
    apply (mem_top_degree_iff R).mpr
    refine ⟨(markedFamily_mem A dD a (inc v.val ∘ e'.symm)).mpr ?_, fun i => ?_⟩
    · exact ⟨(congrArg (fun t => (a, t ∘ Sum.inr) ∈ A.carrier) (hi v.val).symm).mp hv,
        congrFun (hi v.val) (.inl 0)⟩
    · exact ((congrFun (hi v.val) (.inr (A.select i))).trans_ne (hn i))
  let equiv : V.carrier ≃ U.carrier :=
    { toFun := fun w => ⟨w.val ∘ c, forward w⟩
      invFun := fun v => ⟨inc v.val, backward v⟩
      left_inv := fun w => Subtype.ext (by
        funext i
        obtain ⟨hw, _⟩ := (mem_top_degree_iff R).mp w.property
        have h := (markedFamily_mem A dD a (w.val ∘ e'.symm)).mp hw
        change Sum.elim (fun _ => flag D a) ((w.val ∘ c) ∘ e.symm) (e' i) = w.val i
        let π := e'.symm
        have heq (x : Fin 1 ⊕ A.tags) : Sum.elim (fun _ => flag D a) ((w.val ∘ π) ∘ Sum.inr) x = w.val (π x) := by
          cases x with
          | inl x => rw [Fin.eq_zero x]; exact h.2.symm
          | inr x => rfl
        exact (congrArg (fun z => Sum.elim (fun _ : Fin 1 => flag D a) z (e' i)) (he w.val)).trans
          ((heq (e' i)).trans (congrArg w.val (e'.symm_apply_apply i))))
      right_inv := fun v => Subtype.ext (by
        funext i
        change inc v.val (c i) = v.val i
        exact (congrFun (hi v.val) (.inr (e i))).trans (congrArg v.val (e.symm_apply_apply i))) }
  refine isomorphic_of_diamond_recoding I.laws I.sat equiv ?_ ?_ (fun x => congrFun (he x.val) j)
  · exact rvGraph_comp_coords (fun w : V.carrier => w.val)
      (definable_identity_label _ _ V.definable) c
  · intro x
    refine (top_label_eq Q (equiv x)).trans (Eq.trans ?_ (top_label_eq R x).symm)
    exact funext fun i => congrFun (he x.val) (A.select i)

private def goodTags (A : Fam n k) : Set ((Fin 1 ⊕ A.tags) → RV0 O) := {t | t (.inl 0) = 1}

private theorem goodTags_definable (A : Fam n k) : isRVSet M₀ S (goodTags A) :=
  isRVSet_eq_param (S := S) (Sum.inl (0 : Fin 1) : Fin 1 ⊕ A.tags) 1 one_mem_base

private def goodFamily (A : Fam n k)
    (dD : MixedPred S (I := Fin n) (R := Empty) (fun a _ => a ∈ D)) : Fam n k :=
  (markedFamily A dD).restrictTags (goodTags A) (goodTags_definable A)

private theorem goodFamily_mem (A : Fam n k)
    (dD : MixedPred S (I := Fin n) (R := Empty) (fun a _ => a ∈ D))
    (a : Fin n → K) (t : Fin 1 ⊕ A.tags → RV0 O) :
    (a, t) ∈ (goodFamily A dD).carrier ↔ a ∉ D ∧ (a, t ∘ Sum.inr) ∈ A.carrier ∧ t (.inl 0) = 1 := by
  classical
  change ((a, t) ∈ (markedFamily A dD).carrier ∧ t (.inl 0) = 1) ↔ _
  rw [markedFamily_mem]
  by_cases h : a ∈ D
  · simp only [flag, h, not_true_eq_false, false_and]
    refine ⟨?_, False.elim⟩
    rintro ⟨⟨_, h0⟩, h1⟩
    exact WithZero.coe_ne_zero (a := (1 : RV O)) (h1.symm.trans h0)
  · simp [flag, h]

private theorem goodFiber_iso (A : Fam n k)
    (dD : MixedPred S (I := Fin n) (R := Empty) (fun a _ => a ∈ D)) (a : Fin n → K) (ha : a ∉ D)
    (I : RVAlgebraInputs (baseAt S a)) (e : Fin r ≃ A.tags) (e' : Fin s ≃ (goodFamily A dD).tags)
    (j : A.tags) (nz : ∀ p ∈ A.carrier, p.2 j ≠ 0) :
    let W := goodFamily A dD
    (retainedFiberComponent W a e' (.inr j) (fun p hp => nz (p.1, p.2 ∘ Sum.inr)
      ((goodFamily_mem A dD p.1 p.2).mp hp).2.1) k).Isomorphic
      (retainedFiberComponent A a e j nz k) := by
  let M := markedFamily A dD
  let U := M.atFieldTuple (fieldTupleAssignment a)
  let nzM : ∀ p ∈ M.carrier, p.2 (.inr j) ≠ 0 := fun p hp =>
    nz (p.1, p.2 ∘ Sum.inr) ((markedFamily_mem A dD p.1 p.2).mp hp).1
  have h : (retainedTerminalComponent U e' (.inr j) (fun p hp => nzM (a, p.2) hp)).Isomorphic
      (retainedTerminalComponent (U.restrictTags (goodTags A) ((goodTags_definable A).mono (le_baseAt a)))
        e' (.inr j) (fun p hp => nzM (a, p.2) hp.1)) := by
    apply retainedTerminalComponent_restrict_iso I
    intro t ht _
    have h := ((markedFamily_mem A dD a t).mp ht).2
    change t (.inl 0) = 1
    simpa [flag, ha] using h
  exact MuRVObject.isomorphic_trans' I (MuRVObject.isomorphic_symm' I h)
    (markedFiber_iso A dD a I e e' j nz)

private theorem localizedRun {A : Fam n k} {X : Fam 0 d} {f} (C : ContractionRun .pseudo A X f)
    (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (dD : MixedPred S (I := Fin n) (R := Empty) (fun a _ => a ∈ D)) (thin : interior D = ∅)
    (j : A.tags) (jX : X.tags) (nz : ∀ p ∈ A.carrier, p.2 j ≠ 0) (nzX : ∀ p ∈ X.carrier, p.2 jX ≠ 0)
    (keep : ∀ p ∈ A.carrier, (f p).2 jX = p.2 j) (eX : Fin r ≃ X.tags) :
    ∃ (V : Fam 0 d) (g : PreparationPoint O (Fin n) (goodFamily A dD).tags →
        PreparationPoint O (Fin n) V.tags) (s : ℕ) (eV : Fin s ≃ V.tags) (jV : V.tags)
      (nzV : ∀ p ∈ V.carrier, p.2 jV ≠ 0),
      ContractionRun .pseudo (goodFamily A dD) V g ∧
      (∀ p ∈ (goodFamily A dD).carrier, (g p).2 jV = p.2 (.inr j)) ∧
      Isp (retainedTerminalComponent X eX jX nzX) (retainedTerminalComponent V eV jV nzV) := by
  let M := markedFamily A dD
  obtain ⟨output⟩ := tagged_standard_head_output_exists I.head M (Equiv.refl _)
  have hd : k + n = d := C.selected_count
  let W : Fam 0 d := hd ▸ output.terminal
  have liftR (d' : ℕ) (h' : k + n = d') :
      TaggedHeadContractionRun M (h' ▸ output.terminal : Fam 0 d') := by
    subst d'
    have h := output.run
    rw [RetainedFieldFamily.permuteVF_refl] at h
    exact h
  have hR : TaggedHeadContractionRun M W := liftR d hd
  obtain ⟨g, run⟩ := (pseudoRun_iff M W).mpr hR
  have enum (d' : ℕ) (h' : k + n = d') : Fin output.arity ≃ (h' ▸ output.terminal : Fam 0 d').tags := by
    subst d'
    exact output.tags
  let eW : Fin output.arity ≃ W.tags := enum d hd
  let nzM : ∀ p ∈ M.carrier, p.2 (.inr j) ≠ 0 := fun p hp =>
    nz (p.1, p.2 ∘ Sum.inr) ((markedFamily_mem A dD p.1 p.2).mp hp).1
  have common : retainedFieldwiseComparison .pseudo A M j (.inr j) nz nzM := by
    intro a p q e e'
    exact ⟨_, _, 0, 0, rfl, rfl, MuRVObject.isomorphic_symm' (Ia a).algebra
      (markedFiber_iso A dD a (Ia a).algebra e e' j nz)⟩
  have step : RetainedHeadComparison .pseudo S := retainedHeadComparison_pseudo_of_unary fun a =>
    unaryRetainedHeadComparison_pseudo (Ia a) (comparisonInputs_baseAt_append Ia a)
  obtain ⟨jX', jW, nzX', nzW, keepX', keepW, cmpW⟩ :=
    contractionRun_retainedFieldwiseComparison .pseudo step C run j (.inr j) nz nzM common
  have cmp := retainedTerminalComparison_of_fieldwise eX eW cmpW
  obtain ⟨old, hOld, cut⟩ := run.restrict_pseudo
  let T : Set (W.tags → RV0 O) := {t | t ∘ old ∈ goodTags A}
  let hT : isRVSet M₀ S T := isRVSet_precomp old (goodTags_definable A)
  let V := W.restrictTags T hT
  have hTest (t : W.tags → RV0 O) (ht : (Fin.elim0, t) ∈ W.carrier)
      (htop : ∀ i : Fin d, t (W.select i) ≠ 0) : t ∈ T := by
    by_contra hf
    let badRun := cut (goodTags A)ᶜ ((goodTags_definable A).compl)
    apply (badRun.no_top_of_thin I (D := D) ?_ thin (ht := ⟨ht, hf⟩)) htop
    classical
    rintro _ ⟨⟨a, x⟩, hx, rfl⟩
    by_contra ha
    exact hx.2 (by
      change x (.inl 0) = 1
      simpa [flag, ha] using (markedFamily_mem A dD a x).mp hx.1 |>.2)
  let nzV : ∀ p ∈ V.carrier, p.2 jW ≠ 0 := fun p hp => nzW p hp.1
  refine ⟨V, g, output.arity, eW, jW, nzV, cut (goodTags A) (goodTags_definable A),
    fun p hp => keepW p hp.1, ?_⟩
  exact corollary_5_7 I.algebra
    (GradedScissors.lpcls_eq_of_iso (C.terminalForm_iso I.algebra eX j jX' jX nzX' nzX keepX' keep))
    (GradedScissors.lpcls_eq_of_iso (retainedTerminalComponent_restrict_iso I.algebra W T hT eW jW nzW hTest)) cmp

private theorem cast_back {T T' : SortedSubstructure M₀} (he : T = T') {U V : MuRVObject M₀ T d}
    (h : retainedRVComparison .pseudo (he ▸ U) (he ▸ V)) : retainedRVComparison .pseudo U V := by
  subst T'
  exact h

/-- Pointwise comparisons over the complement of a definable thin field set suffice for pseudo
contraction runs in their common order. -/
theorem comparePseudoRuns_offThin (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    {A B : Fam n k} {U V : Fam 0 d} {f g}
    (C : ContractionRun .pseudo A U f) (H : ContractionRun .pseudo B V g)
    (dD : MixedPred S (I := Fin n) (R := Empty) (fun a _ => a ∈ D)) (thin : interior D = ∅)
    (i : A.tags) (j : B.tags) (iU : U.tags) (jV : V.tags)
    (nzA : ∀ p ∈ A.carrier, p.2 i ≠ 0) (nzB : ∀ p ∈ B.carrier, p.2 j ≠ 0)
    (nzU : ∀ p ∈ U.carrier, p.2 iU ≠ 0) (nzV : ∀ p ∈ V.carrier, p.2 jV ≠ 0)
    (keepA : ∀ p ∈ A.carrier, (f p).2 iU = p.2 i)
    (keepB : ∀ p ∈ B.carrier, (g p).2 jV = p.2 j)
    (cmp : ∀ a ∉ D, ∀ {p q : ℕ} (e : Fin p ≃ A.tags) (e' : Fin q ≃ B.tags),
      Isp (retainedFiberComponent A a e i nzA k) (retainedFiberComponent B a e' j nzB k)) :
    retainedFieldwiseComparison .pseudo U V iU jV nzU nzV := by
  intro a p q eU eV
  have ha : a = (Fin.elim0 : Fin 0 → K) := Subsingleton.elim _ _
  subst a
  have hBase : baseAt S (Fin.elim0 : Fin 0 → K) = S := generated_base_emptyField S (fieldTupleAssignment Fin.elim0)
  refine cast_back (T := baseAt S (Fin.elim0 : Fin 0 → K)) (T' := S)
    (U := retainedFiberComponent U Fin.elim0 eU iU nzU d)
    (V := retainedFiberComponent V Fin.elim0 eV jV nzV d) hBase ?_
  rw [retainedFiberComponent_zero, retainedFiberComponent_zero]
  obtain ⟨U', f', r', eU', iU', nzU', runA, keepA', left⟩ := localizedRun C I Ia dD thin i iU nzA nzU keepA eU
  obtain ⟨V', g', s', eV', jV', nzV', runB, keepB', right⟩ := localizedRun H I Ia dD thin j jV nzB nzV keepB eV
  let UA := goodFamily A dD
  let VB := goodFamily B dD
  let nzUA : ∀ p ∈ UA.carrier, p.2 (.inr i) ≠ 0 := fun p hp =>
    nzA (p.1, p.2 ∘ Sum.inr) ((goodFamily_mem A dD p.1 p.2).mp hp).2.1
  let nzVB : ∀ p ∈ VB.carrier, p.2 (.inr j) ≠ 0 := fun p hp =>
    nzB (p.1, p.2 ∘ Sum.inr) ((goodFamily_mem B dD p.1 p.2).mp hp).2.1
  have common : retainedFieldwiseComparison .pseudo UA VB (.inr i) (.inr j) nzUA nzVB := by
    intro b r s eA eB
    by_cases hb : b ∈ D
    · have empty (X : Fam n k) {r : ℕ} (e : Fin r ≃ (goodFamily X dD).tags)
          (w : (goodFamily X dD).tags) (nw : ∀ p ∈ (goodFamily X dD).carrier, p.2 w ≠ 0) :
          (retainedFiberComponent (goodFamily X dD) b e w nw k).carrier = ∅ := by
        refine eq_empty_of_forall_notMem fun t ht => ?_
        exact ((goodFamily_mem X dD b (t ∘ e.symm)).mp ht.1).1 hb
      exact ⟨_, _, 0, 0, rfl, rfl, isomorphic_of_empty (empty A eA _ nzUA) (empty B eB _ nzVB)⟩
    · letI corollary517SourceTagsA : Finite A.tags := A.finiteTags
      letI corollary517SourceTagsB : Finite B.tags := B.finiteTags
      obtain ⟨r₀, ⟨e⟩⟩ := Finite.exists_equiv_fin A.tags
      obtain ⟨s₀, ⟨e'⟩⟩ := Finite.exists_equiv_fin B.tags
      have isoA := goodFiber_iso A dD b hb (Ia b).algebra e.symm eA i nzA
      have isoB := goodFiber_iso B dD b hb (Ia b).algebra e'.symm eB j nzB
      exact corollary_5_7 (Ia b).algebra (GradedScissors.lpcls_eq_of_iso isoA).symm
        (GradedScissors.lpcls_eq_of_iso isoB).symm (cmp b hb e.symm e'.symm)
  have step : RetainedHeadComparison .pseudo S := retainedHeadComparison_pseudo_of_unary fun a =>
    unaryRetainedHeadComparison_pseudo (Ia a) (comparisonInputs_baseAt_append Ia a)
  obtain ⟨iU'', jV'', nzU'', nzV'', keepA'', keepB'', cmp'⟩ :=
    contractionRun_retainedFieldwiseComparison .pseudo step runA runB (.inr i) (.inr j) nzUA nzVB common
  have mid : Isp (retainedTerminalComponent U' eU' iU' nzU') (retainedTerminalComponent V' eV' jV' nzV') :=
    corollary_5_7 I.algebra
      (GradedScissors.lpcls_eq_of_iso (runA.terminalForm_iso I.algebra eU' _ _ _ nzU'' nzU' keepA'' keepA'))
      (GradedScissors.lpcls_eq_of_iso (runB.terminalForm_iso I.algebra eV' _ _ _ nzV'' nzV' keepB'' keepB'))
      (retainedTerminalComparison_of_fieldwise eU' eV' cmp')
  let R := isp_equivalence I.algebra d
  exact R.trans left (R.trans mid (R.symm right))

end Corollary517

end IntegrationTCVF.Section5

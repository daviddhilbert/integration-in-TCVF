module

public import TCVFSection5.MainTheoremsDiamondProducts
public import TCVFSection5.ContractionComparison
import Section5.DefinablePullbackLabels
import TCVFSection3.DegreeZeroCategories
import all TCVFSection4.FormGraph
import all TCVFSection4.DiamondCategories
import all TCVFSection4.DiamondComposition
import all TCVFSection4.GammaDiamond
import all TCVFSection4.DiamondPreparation
import all TCVFSection4.RelativelyUnaryChains
import all TCVFSection3.VFSemirings
import all TCVFSection5.MainTheoremsDiamondProducts

/-!
# RV decorations of signed forms

Signed VF isomorphisms lift to RV forms, and compatible RV decorations admit
a common refinement in the ordinary and proper categories.
-/

public section
noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

section Lifting

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

local notation "V◇" => muVFDiamondLevels O L P S
local notation "ΓV◇" => muGammaVFDiamondLevels O L P S
local notation "μRV" => muRV M₀ S
local notation "μRVdb" => muRVdb M₀ S

/-! ### Lifting signed VF isomorphisms -/

/-- A signed VF form factors through the RV labels of a preparation, even at points
with a zero field coordinate. -/
private theorem exists_exact_rv_form (I : MuVFInputs S) (prep : PreparationInputs S)
    (Γ : GammaLiftInputs S) {k : ℕ} (A : MuGammaVFObject M₀ S k) :
    ∃ w : A.carrier → RV0 O, (∀ a, w a ≠ 0) ∧
      (∀ a, signedLabel O hO.out (w a) = A.form a) ∧
      DefinableRelation M₀ S.carrier
        (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin A.rvArity)))
          (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
            ∃ h : a ∈ A.carrier, b .rv 0 = w ⟨a, h⟩) := by
  classical
  let G : PointTests O k (Fin A.rvArity) (Fin 1) := fun p =>
    ∃ hp : mixedPoint p.1.1 p.1.2 ∈ A.carrier,
      signedValue O hO.out (p.2 0) = (A.form ⟨_, hp⟩ : WithZero _)
  have hG : PointTestsDefinable M₀ S G :=
    A.form_graph.congr fun a b => by
      change _ ↔ ∃ hp : mixedPoint (a .vf) (a .rv) ∈ A.carrier,
        signedValue O hO.out (b .rv 0) =
          (A.form ⟨mixedPoint (a .vf) (a .rv), hp⟩ : WithZero _)
      rw [mixedPoint_eta]
  obtain ⟨Q, _, _, _⟩ := prep.prepare I.toVFDimensionInputs I.reg G hG
  let := Q.finiteTags
  let e := Finite.equivFin (Fin k ⊕ Q.tags)
  let U := MixedVariables k (Fin A.rvArity)
  let R := RVVariables (Fin (Nat.card (Fin k ⊕ Q.tags)))
  let label (a : SortedAssignment (CanonicalSort O) U) :=
    packPullbackLabel (Q.map (mixedTuple a)) ∘ e.symm
  have hlabel : DefinableRelation M₀ S.carrier
      (fun a (b : SortedAssignment (CanonicalSort O) R) => label a = b .rv) := by
    have h := DefinableRelation.comp Q.definable (packPullbackLabel_definable hO.out P S)
    have h' := h.pullback_relabel (W := SumVariables U R) (fun s => match s with
      | .vf => id
      | .rv => Sum.elim Sum.inl (Sum.inr ∘ e))
    unfold DefinableRelation
    convert h' using 1
    ext w
    let a : SortedAssignment (CanonicalSort O) U := fun s => w s ∘ Sum.inl
    let b := w .rv ∘ Sum.inr
    change label a = b ↔ ∃ c : SortedAssignment (CanonicalSort O) (MixedVariables k Q.tags),
      Q.map (mixedTuple a) = mixedTuple c ∧ packPullbackLabel (mixedTuple c) = b ∘ e
    symm
    constructor
    · rintro ⟨c, hc, he⟩
      rw [← hc] at he
      funext i
      simpa [label] using congrFun he (e.symm i)
    · intro he
      obtain ⟨c, hc⟩ := mixedTuple_surjective (Q.map (mixedTuple a))
      refine ⟨c, hc.symm, ?_⟩
      rw [hc]
      exact funext fun i => by simpa [label] using congrFun he (e i)
  have hconst (a b : A.carrier) (h : label a = label b) : A.form a = A.form b := by
    have hl : preparationLabel (Q.map (mixedTuple a.val)) =
        preparationLabel (Q.map (mixedTuple b.val)) := by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · simpa [label, packPullbackLabel, preparationLabel] using congrFun h (e (.inl i))
      · simpa [label, packPullbackLabel, preparationLabel] using congrFun h (e (.inr i))
    obtain ⟨s, hs⟩ := exists_signedValue_eq (A.form a)
    have ha : (mixedTuple a.val, fun _ => s) ∈ G := by
      change ∃ h : mixedPoint (a.val .vf) (a.val .rv) ∈ A.carrier,
        signedValue O hO.out s = (A.form ⟨mixedPoint (a.val .vf) (a.val .rv), h⟩ : WithZero _)
      rw [mixedPoint_eta]
      exact ⟨a.property, hs⟩
    have he := (Q.tests _ _ hl (fun _ => s)).mp ha
    change (∃ h : mixedPoint (b.val .vf) (b.val .rv) ∈ A.carrier,
      signedValue O hO.out s = (A.form ⟨mixedPoint (b.val .vf) (b.val .rv), h⟩ : WithZero _)) at he
    rw [mixedPoint_eta] at he
    apply WithZero.coe_injective
    exact hs.symm.trans he.choose_spec
  let D := label '' A.carrier
  let point (u : D) : A.carrier := ⟨u.property.choose, u.property.choose_spec.1⟩
  have hpoint (u : D) : label (point u) = u.val := u.property.choose_spec.2
  have hD : isRVSet M₀ S D := by
    unfold isRVSet
    convert hlabel.image A.definable using 1
    ext a
    exact ⟨fun ⟨b, hb, he⟩ => ⟨b, hb, he⟩, fun ⟨b, hb, he⟩ => ⟨b, hb, he⟩⟩
  let σ (u : D) := A.form (point u)
  have hσ : SortedDefinableOver M₀ S.carrier (gammaGraph σ) := by
    have h := hlabel.transport A.form_graph
    have hp := h.pullback_relabel
      (W := RVVariables (Fin (Nat.card (Fin k ⊕ Q.tags)) ⊕ Fin 1)) (fun s => match s with
      | .vf => Sum.elim PEmpty.elim PEmpty.elim
      | .rv => id)
    convert hp using 1
    ext w
    change (∃ u : D, u.val = w .rv ∘ Sum.inl ∧
      signedValue O hO.out (w .rv (.inr 0)) = (σ u : WithZero _)) ↔
      ∃ a, label a = w .rv ∘ Sum.inl ∧ ∃ hm : a ∈ A.carrier,
        signedValue O hO.out (w .rv (.inr 0)) = (A.form ⟨a, hm⟩ : WithZero _)
    constructor
    · rintro ⟨u, hu, he⟩
      exact ⟨(point u).val, (hpoint u).trans hu, (point u).property, he⟩
    · rintro ⟨a, ha, hm, he⟩
      let u : D := ⟨label a, a, hm, rfl⟩
      exact ⟨u, ha, he.trans (congrArg ((↑) : SignedValueGroup O → WithZero (SignedValueGroup O))
        (hconst ⟨a, hm⟩ (point u) (hpoint u).symm))⟩
  obtain ⟨ω, hω0, hω, hωdef⟩ := exists_rvForm_of_gammaForm Γ D σ hD hσ
  let tag (a : A.carrier) : D := ⟨label a.val, a.val, a.property, rfl⟩
  have hgraph : DefinableRelation M₀ S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin A.rvArity)))
        (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
          ∃ h : a ∈ A.carrier, b .rv 0 = ω (tag ⟨a, h⟩)) := by
    rw [IntegrationTCVF.Section3.DegreeZero.rvGraph_form_eq] at hωdef
    have h : DefinableRelation M₀ S.carrier
        (fun (a : SortedAssignment (CanonicalSort O) (RVVariables (Fin _)))
          (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
          ∃ ha : a .rv ∈ D, b .rv 0 = ω ⟨a .rv, ha⟩) := by
      exact hωdef.pullback_relabel (W := SumVariables R (RVVariables (Fin 1))) (fun s => match s with
        | .vf => PEmpty.elim
        | .rv => id)
    refine (((hlabel.inter_left A.definable).comp h).congr fun a b => ?_)
    constructor
    · rintro ⟨c, ⟨hc, ha⟩, hd, he⟩
      exact ⟨ha, he.trans (congrArg ω (Subtype.ext hc.symm))⟩
    · rintro ⟨ha, he⟩
      exact ⟨rvAssignment (label a), ⟨rfl, ha⟩, (tag ⟨a, ha⟩).property, he⟩
  refine ⟨fun a => ω (tag a), fun a => hω0 (tag a), fun a => ?_, hgraph⟩
  exact (hω (tag a)).trans (hconst (point (tag a)) a (hpoint (tag a)))

/-- Decorate the two ends of a signed VF isomorphism by compatible RV forms. -/
theorem exists_rvForm_iso_of_gammaVF_iso (rv : RVAlgebraInputs S) (I : MuVFInputs S)
    (prep : PreparationInputs S) (Γ : GammaLiftInputs S)
    {k : ℕ} (U : (muVF S).Obj k) {B : (muGammaVF S).Obj k}
    (h : (muGammaVF S).Iso (MuVFObject.toGamma U) B) :
    ∃ V : (muVF S).Obj k, MuVFObject.toGamma V = B ∧ (muVF S).Iso U V := by
  classical
  change MuVFObject M₀ S k at U
  change MuGammaVFObject M₀ S k at B
  change (MuVFObject.toGamma U).Isomorphic B at h
  obtain ⟨f⟩ := h
  let H : EssentialBijection (M := M₀) (S := S) k U.carrier B.carrier := f.toEssential
  obtain ⟨σ, hσ0, hσ, hσgraph⟩ := exists_exact_rv_form I prep Γ B
  obtain ⟨ω, hω0, hωgraph, N₁, hN₁, hsmall₁, hω⟩ :=
    IntegrationTCVF.Section4.exists_vfTransportedForm rv.interpret I U H
  obtain ⟨N₂, hN₂, hsmall₂, hΓ⟩ := f.generic
  obtain ⟨N₃, hN₃, hsmall₃, hreg⟩ := I.reg H
  let N := N₁ ∪ (N₂ ∪ N₃)
  have hN : SortedDefinableOver M₀ S.carrier N := hN₁.union (hN₂.union hN₃)
  have hsmall : VFDimLT N k :=
    I.toVFDimensionInputs.union hN₁ (hN₂.union hN₃) hsmall₁
      (I.toVFDimensionInputs.union hN₂ hN₃ hsmall₂ hsmall₃)
  let D := {y | ∃ hy : y ∈ H.range, (H.equiv.symm ⟨y, hy⟩).val ∉ N}
  have hD : SortedDefinableOver M₀ S.carrier D := by
    convert (H.symm.definable).preimage hN.compl using 1
    ext y
    exact ⟨fun ⟨hy, hx⟩ => ⟨(H.equiv.symm ⟨y, hy⟩).val, hx, hy, rfl⟩,
      fun ⟨x, hx, hy, he⟩ => ⟨hy, he.symm ▸ hx⟩⟩
  have hDsub : D ⊆ H.range := fun _ h => h.choose
  let τ (a : B.carrier) := if ha : a.val ∈ D then ω ⟨a.val, hDsub ha⟩ else σ a
  have hτ0 (a : B.carrier) : τ a ≠ 0 := by
    unfold τ
    split
    · exact hω0 _
    · exact hσ0 _
  have hτgraph : DefinableRelation M₀ S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin B.rvArity)))
        (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
          ∃ ha : a ∈ B.carrier, b .rv 0 = τ ⟨a, ha⟩) := by
    refine (((hωgraph.inter_left hD).union (hσgraph.inter_left hD.compl)).congr fun a b => ?_)
    constructor
    · rintro (⟨⟨ha, he⟩, hd⟩ | ⟨⟨ha, he⟩, hd⟩)
      · exact ⟨H.range_subset ha, by simpa [τ, hd] using he⟩
      · exact ⟨ha, by simpa [τ, show a ∉ D from hd] using he⟩
    · rintro ⟨ha, he⟩
      by_cases hd : a ∈ D
      · exact Or.inl ⟨⟨hDsub hd, by simpa [τ, hd] using he⟩, hd⟩
      · exact Or.inr ⟨⟨ha, by simpa [τ, hd] using he⟩, hd⟩
  let V : MuVFObject M₀ S k :=
    ⟨B.rvArity, B.carrier, B.definable, B.dimension, B.finiteFibers, τ, hτ0, hτgraph⟩
  have hτ (a : B.carrier) : signedLabel O hO.out (τ a) = B.form a := by
    by_cases ha : a.val ∈ D
    · let y : H.range := ⟨a.val, hDsub ha⟩
      let x := H.equiv.symm y
      have hx : x.val ∉ N := ha.choose_spec
      obtain ⟨J₁, hJ₁, e₁⟩ := hω x (fun hn => hx (Or.inl hn))
      obtain ⟨J₂, hJ₂, e₂⟩ := hΓ x (fun hn => hx (Or.inr (Or.inl hn)))
      obtain ⟨_, D', hD'⟩ := hreg x (fun hn => hx (Or.inr (Or.inr hn)))
      have hJ : J₁ = J₂ := (H.det_eq_of_regular hJ₁ hD').symm.trans
        (H.det_eq_of_regular hJ₂ hD')
      subst J₂
      have hy : H.equiv x = y := H.equiv.apply_symm_apply y
      change U.form ⟨x.val, H.domain_subset x.property⟩ =
        ω (H.equiv x) * GeneralizedEuler.Section2.rv O J₁ at e₁
      rw [hy] at e₁
      change (signedLabel O hO.out (U.form ⟨x.val, H.domain_subset x.property⟩) :
        WithZero (SignedValueGroup O)) =
        (B.form ⟨(H.equiv x).val, H.range_subset (H.equiv x).property⟩ :
          WithZero (SignedValueGroup O)) *
          signedValuation O hO.out J₁ at e₂
      rw [hy, signedValuation_eq_signedValue_rv, signedLabel_coe O hO.out (U.form_ne_zero _)] at e₂
      have hn : signedValue O hO.out (GeneralizedEuler.Section2.rv O J₁) ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at e₂
        exact (map_ne_zero _).mpr (U.form_ne_zero _) e₂
      apply WithZero.coe_injective
      rw [show τ a = ω y from dite_eq_left ha, signedLabel_coe O hO.out (hω0 y)]
      apply mul_right_cancel₀ hn
      rw [← map_mul, ← e₁, e₂]
    · simpa [τ, ha] using hσ a
  have hV : MuVFObject.toGamma V = B := by
    change MuGammaVFObject.mk B.rvArity B.carrier B.definable B.dimension B.finiteFibers
      (fun a => signedLabel O hO.out (τ a)) _ = B
    obtain ⟨r, C, hC, hd, hf, form, hg⟩ := B
    congr 1
    exact funext hτ
  refine ⟨V, hV, ⟨⟨H, N, hN, hsmall, fun x hx => ?_⟩⟩⟩
  obtain ⟨J, hJ, hωJ⟩ := hω x (fun hn => hx (Or.inl hn))
  have hgood : (H.equiv x).val ∈ D :=
    ⟨(H.equiv x).property, by
      change (H.equiv.symm (H.equiv x)).val ∉ N
      rw [H.equiv.symm_apply_apply]
      exact hx⟩
  refine ⟨J, hJ, ?_⟩
  change _ = τ ⟨(H.equiv x).val, H.range_subset (H.equiv x).property⟩ *
    GeneralizedEuler.Section2.rv O J
  rw [show τ ⟨(H.equiv x).val, H.range_subset (H.equiv x).property⟩ = ω (H.equiv x) from
    dite_eq_left hgood]
  exact hωJ

/-! ### Common RV labels for two decorations -/

/- One application of preparation makes both forms constant on the same polydiscs. -/
private theorem commonRVDecorationAtCarrier (rv : RVAlgebraInputs S) (I : MuVFInputs S)
    (prep : PreparationInputs S) {k r : ℕ}
    (D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))))
    (hD : SortedDefinableOver M₀ S.carrier D)
    (hdim : vfDimension (mixedTuple '' D) ≤ k)
    (hfinite : ∀ a, {t | (a, t) ∈ mixedTuple '' D}.Finite)
    (ω : Fin 2 → D → RV0 O) (hnz : ∀ i x, ω i x ≠ 0)
    (hω : ∀ i, DefinableRelation M₀ S.carrier
      (fun a (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
        ∃ h : a ∈ D, b .rv 0 = ω i ⟨a, h⟩))
    (hsigned : ∀ x, signedLabel O hO.out (ω 0 x) = signedLabel O hO.out (ω 1 x)) :
    let A (i : Fin 2) : MuVFObject M₀ S k := ⟨r, D, hD, hdim, hfinite, ω i, hnz i, hω i⟩
    ∃ U V : (μRV).Obj k, U.toGamma = V.toGamma ∧
      (muVF S).lpcls (MuRVObject.lift U) = (muVF S).lpcls (A 0) ∧
      (muVF S).lpcls (MuRVObject.lift V) = (muVF S).lpcls (A 1) := by
  classical
  intro A
  let G : PointTests O k (Fin r) (Fin 2) :=
    {q | q.1 ∈ fromSorted D ∧ ∀ i, q.2 i = MuVFObject.formExt (A i) q.1}
  have hG : PointTestsDefinable M₀ S G := by
    apply definableRelation_rv_of_mixedPred (Q := fun v t s => ((v, t), s) ∈ G)
    refine ((MixedPred.of_set hD |>.comap id Sum.inl).and (MixedPred.iInter
      fun i : Fin 2 => (MuVFObject.mixedPred_formExt (A i)).comap id
        (Sum.elim Sum.inl fun _ => Sum.inr i))).congr fun v t => ?_
    exact ⟨fun ⟨hd, hi⟩ => ⟨hd, fun i => (hi i).2⟩, fun ⟨hd, hi⟩ => ⟨hd, fun i => ⟨hd, hi i⟩⟩⟩
  obtain ⟨Q, _, huni, _⟩ := prep.prepare I.toVFDimensionInputs I.reg G hG
  have := Q.finiteTags
  let e := Finite.equivFin Q.tags
  let T := IntegrationTCVF.Section4.finConj (Equiv.refl (Fin r)) e Q.map
  let D' := {x ∈ D | ∀ j, (T (x .vf, x .rv)).1 j ≠ 0}
  let B := T '' fromSorted D'
  let σ (i : Fin 2) := MuVFObject.formExt (A i) ∘ Function.invFunOn T univ
  have hstable (i : Fin 2) p (hp : p ∈ fromSorted D) q
      (hl : preparationLabel (Q.map q) = preparationLabel (Q.map p)) :
      q ∈ fromSorted D ∧ MuVFObject.formExt (A i) q = MuVFObject.formExt (A i) p := by
    let t (j : Fin 2) := MuVFObject.formExt (A j) p
    have hpt : (p, t) ∈ G := ⟨hp, fun _ => rfl⟩
    have hqt := (Q.tests p q hl.symm t).mp hpt
    exact ⟨hqt.1, (hqt.2 i).symm⟩
  have hf a : {t | (a, t) ∈ fromSorted D}.Finite :=
    (hfinite a).subset fun t ht => ⟨_, ht, rfl⟩
  have hprep (i : Fin 2) := IntegrationTCVF.Section4.PreparedMap.formedPullback
    rv.interpret I Q huni e hD hf id
    (MuVFObject.formExt (A i)) (MuVFObject.mixedPred_formExt (A i)) (hstable i)
  obtain ⟨hD', hsmall, _, _, _, _, hΨ⟩ := hprep 0
  have hσT (i : Fin 2) (p) : σ i (T p) = MuVFObject.formExt (A i) p :=
    (hprep i).2.2.2.2.2.1 p
  have hB (i : Fin 2) : IsFormedPullback (L := L) (P := P) S B (σ i) := by
    obtain ⟨_, _, hB₁, hgraph, hconst, _, _⟩ := hprep i
    refine ⟨hB₁.definable, hB₁.pullback, hB₁.nonzero, hB₁.finite, hgraph, ?_, ?_⟩
    · rintro _ ⟨⟨v, t⟩, hp, rfl⟩
      rw [hσT, MuVFObject.formExt_of_mem (A i) hp.1]
      exact hnz i _
    · exact fun y hy z hz h₁ h₂ => hconst y hy z hz ((polydiscTuple_eq_iff y z).mpr ⟨h₁, h₂⟩)
  have hcls (i : Fin 2) :
      (muVF S).lpcls (MuRVObject.lift (hB i).object) = (muVF S).lpcls (A i) := by
    let A' := IntegrationTCVF.Section4.MuVFObject.restrict (A i) D' hD' (fun _ hx => hx.1)
    have himg : (regularize O ∘ T) '' fromSorted A'.carrier =
        fromSorted (MuRVObject.lift (hB i).object).carrier := by
      rw [(hB i).fromSorted_lift, image_comp]
      rfl
    apply Eq.symm
    apply GradedScissors.lpcls_eq_of_iso (C := muVF S)
    refine ⟨MuVFObject.Hom.comp I (MuVFObject.restrictHom I.reg (A i) D' hD'
      (fun _ hx => hx.1) hsmall)
      (hΨ.toHom (𝒜 := A') (ℬ := MuRVObject.lift (hB i).object)
        (f := regularize O ∘ T) himg fun x hx y hy hxy => ?_)⟩
    subst hxy
    have hx' : (x .vf, x .rv) ∈ fromSorted D' := by
      show mixedPoint (x .vf) (x .rv) ∈ D'
      rwa [mixedPoint_eta]
    have he := (hB i).lift_form (y := T (x .vf, x .rv)) ⟨_, hx', rfl⟩ hy
    rw [hσT, MuVFObject.formExt_eq (A i) x hx.1] at he
    exact he.symm
  refine ⟨(hB 0).object, (hB 1).object, ?_, hcls 0, hcls 1⟩
  apply (MuGammaRVObject.mk.injEq ..).mpr
  refine ⟨rfl, heq_of_eq (funext fun x => ?_)⟩
  change signedLabel O hO.out (σ 0 (Classical.choose x.property)) =
    signedLabel O hO.out (σ 1 (Classical.choose x.property))
  obtain ⟨p, hp, he⟩ := (Classical.choose_spec x.property).1
  rcases p with ⟨v, t⟩
  rw [← he, hσT, hσT, MuVFObject.formExt_of_mem (A 0) hp.1,
    MuVFObject.formExt_of_mem (A 1) hp.1]
  exact hsigned _

/-- Prepare two RV decorations of the same signed VF object on common RV labels. -/
theorem exists_common_rv_decoration (rv : RVAlgebraInputs S) (I : MuVFInputs S)
    (prep : PreparationInputs S)
    {k : ℕ} (A B : (muVF S).Obj k) (h : MuVFObject.toGamma A = MuVFObject.toGamma B) :
    ∃ U V : (μRV).Obj k, U.toGamma = V.toGamma ∧
      (muVF S).lpcls (MuRVObject.lift U) = (muVF S).lpcls A ∧
      (muVF S).lpcls (MuRVObject.lift V) = (muVF S).lpcls B := by
  rcases A with ⟨r, D, hD, hdim, hfinite, α, hα, hgα⟩
  rcases B with ⟨r', D', _, _, _, β, hβ, hgβ⟩
  have hr : r = r' := congrArg MuGammaVFObject.rvArity h
  subst r'
  obtain ⟨_, hc, hf⟩ := MuGammaVFObject.mk.inj h
  have hDD' : D = D' := eq_of_heq hc
  subst D'
  have hsigned (x : D) : signedLabel O hO.out (α x) = signedLabel O hO.out (β x) :=
    congrFun (eq_of_heq hf) x
  let ω : Fin 2 → D → RV0 O := Fin.cases α (fun _ => β)
  exact commonRVDecorationAtCarrier rv I prep D hD hdim hfinite ω
    (Fin.cases (motive := fun i => ∀ x, ω i x ≠ 0) hα (fun _ => hβ))
    (Fin.cases (motive := fun i => DefinableRelation M₀ S.carrier
      (fun a (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
        ∃ ha : a ∈ D, b .rv 0 = ω i ⟨a, ha⟩)) hgα (fun _ => hgβ)) hsigned

/-- Store an additional form in an RV coordinate and pull back the object's own form. -/
private def adjoinProperForm {k : ℕ} (A : MuVFObject M₀ S k)
    (ω : (Fin k → K) × (Fin A.rvArity → RV0 O) → RV0 O)
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A.carrier) (formGraph ω))) :
    MuVFObject M₀ S k where
  rvArity := A.rvArity + 1
  carrier := toSorted (formGraph ω '' fromSorted A.carrier)
  definable := (mixedPred_image hg).to_set
  dimension := ambient_vf_dimension_bound _
  finiteFibers b := by
    refine ((A.finiteFibers b).image fun t => Fin.snoc t (ω (b, t))).subset ?_
    rintro t ⟨x, ⟨y, hy, he⟩, hxt⟩
    have h := he.trans hxt
    obtain ⟨y₁, y₂⟩ := y
    have hb : y₁ = b := congrArg Prod.fst h
    subst y₁
    exact ⟨y₂, ⟨mixedPoint b y₂, hy, rfl⟩, congrArg Prod.snd h⟩
  form x := A.form ⟨mixedPoint (x.val .vf) (Fin.init (x.val .rv)), by
    obtain ⟨y, hy, he⟩ := x.property
    change formGraph ω y = (x.val .vf, x.val .rv) at he
    have h := congrArg dropLast he
    rw [dropLast_formGraph] at h
    change dropLast (x.val .vf, x.val .rv) ∈ fromSorted A.carrier
    exact h ▸ hy⟩
  form_ne_zero _ := A.form_ne_zero _
  form_graph := by
    refine (definableRelation_of_mixedPred_rv
      (Q := fun v t s => (v, t) ∈ formGraph ω '' fromSorted A.carrier ∧
        (v, Fin.init t) ∈ fromSorted A.carrier ∧ s = MuVFObject.formExt A (v, Fin.init t))
      (((mixedPred_image hg).comap id Sum.inl).and
        ((MuVFObject.mixedPred_formExt A).comap id
          (Sum.map Fin.castSucc id)))).congr ?_
    intro a b
    change (mixedTuple a ∈ formGraph ω '' fromSorted A.carrier ∧
      mixedPoint (a .vf) (Fin.init (a .rv)) ∈ A.carrier ∧
      b .rv 0 = MuVFObject.formExt A (a .vf, Fin.init (a .rv))) ↔ _
    constructor
    · rintro ⟨ha, hd, he⟩
      exact ⟨ha, he.trans (MuVFObject.formExt_of_mem A hd)⟩
    · rintro ⟨ha, he⟩
      obtain ⟨y, hy, hit⟩ := ha
      have hd := congrArg dropLast hit
      rw [dropLast_formGraph] at hd
      have hm : dropLast (a .vf, a .rv) ∈ fromSorted A.carrier := hd ▸ hy
      exact ⟨⟨y, hy, hit⟩, hm, he.trans (MuVFObject.formExt_of_mem A hm).symm⟩

private theorem formExt_adjoinProperForm {k : ℕ} (A : MuVFObject M₀ S k)
    {ω : (Fin k → K) × (Fin A.rvArity → RV0 O) → RV0 O}
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A.carrier) (formGraph ω)))
    {x} (hx : x ∈ fromSorted (adjoinProperForm A ω hg).carrier) :
    MuVFObject.formExt (adjoinProperForm A ω hg) x = MuVFObject.formExt A (dropLast x) := by
  obtain ⟨y, hy, he⟩ := hx
  have hd := congrArg dropLast he
  rw [dropLast_formGraph] at hd
  rw [MuVFObject.formExt_of_mem _ (show mixedPoint x.1 x.2 ∈ _ from ⟨y, hy, he⟩)]
  exact (MuVFObject.formExt_of_mem A (show mixedPoint (dropLast x).1 (dropLast x).2 ∈ _ from
    hd ▸ hy)).symm

private theorem adjoinProperForm_class {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) {k : ℕ} (A : V◇.Obj k)
    {ω : (Fin k → K) × (Fin A.1.rvArity → RV0 O) → RV0 O}
    (hω : IsProperInvariantPair (L := L) (P := P) (fromSorted A.1.carrier) ω)
    (hd : MixedPred (O := O) (J := L) (P := P) (topSubstructure (power := P))
      (fun (v : Fin k → K) (t : Fin A.1.rvArity ⊕ Fin 1 → RV0 O) =>
        t (Sum.inr 0) = ω (v, t ∘ Sum.inl)))
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A.1.carrier) (formGraph ω))) :
    ∃ hp : MuVFObject.IsProperInvariantObject (adjoinProperForm A.1 ω hg),
      V◇.lpcls A = V◇.lpcls ⟨adjoinProperForm A.1 ω hg, hp⟩ := by
  let B := adjoinProperForm A.1 ω hg
  have hBi : IsProperInvariant O (fromSorted B.carrier) :=
    hω.isProperInvariant_formGraph cov
  obtain ⟨γ, hγ, hconst⟩ := diamondForm_const cov A.2
  have hp : MuVFObject.IsProperInvariantObject B :=
    isProperInvariantObject_of_const cov B hBi ⟨γ, hγ, fun x hx b hb hb' => by
      rw [formExt_adjoinProperForm _ _ hx, formExt_adjoinProperForm _ _ hb']
      obtain ⟨y, hy, he⟩ := hx
      have h := congrArg dropLast he
      rw [dropLast_formGraph] at h
      exact hconst _ (h ▸ hy) _ hb⟩
  have hc := (hω.isProperCovariant_formGraph cov
    (MixedPred.toTop (mixedPred_of_sorted mem_fromSorted_iff A.1.definable)) hd).1
  refine ⟨hp, GradedScissors.lpcls_eq_of_iso (C := V◇)
    ⟨diamondStepOfFieldFixed (f := formGraph ω) (fun _ => rfl) (formGraph_injective _).injOn
      rfl hg hc (fun x hx => ?_)⟩⟩
  rw [formExt_adjoinProperForm _ _ (show formGraph ω x ∈ fromSorted B.carrier from ⟨x, hx, rfl⟩),
    dropLast_formGraph]

private theorem coordinatePullback {k r : ℕ}
    {D : Set ((Fin k → K) × (Fin r → RV0 O))}
    (hD : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ D))
    (hfin : ∀ a, {t | (a, t) ∈ D}.Finite) (hpb : rvHull O D = D)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' D))
    (j : Fin r) (hnz : ∀ x ∈ D, x.2 j ≠ 0) :
    IsFormedPullback (L := L) (P := P) S D (fun x => x.2 j) := by
  refine ⟨hD, ?_, ?_, hfin, (hD.comap id Sum.inl).and (MixedPred.eq_rv _ _), hnz,
    fun _ _ _ _ _ ht => congrFun ht j⟩
  · intro y hy y' hv' ht
    rw [← hpb]
    exact ⟨y, hy, Prod.ext hv'.symm ht.symm⟩
  · obtain ⟨δ, hδ, hv⟩ := (isDoublyBoundedVF_iff _).mp hdb
    intro y hy i hi
    have hb := (hv y.1 ⟨y, hy, rfl⟩ i).1
    rw [hi, map_zero] at hb
    exact hδ (le_antisymm hb zero_le)

private theorem commonProperPullback {k r : ℕ} (rv : RVAlgebraInputs S)
    (I : MuVFInputs S) (prep : PreparationInputs S) (lift : LiftInputs S)
    (cov : CovarianceInputs (L := L) O P rv.terms)
    {D : Set ((Fin k → K) × (Fin r → RV0 O))}
    (hD : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ D))
    (hDi : IsProperInvariant O D) (hfin : ∀ a, {t | (a, t) ∈ D}.Finite)
    (hpb : rvHull O D = D) (hdb : IsDoublyBoundedVF O (Prod.fst '' D))
    (j : Fin 2 → Fin r) (hnz : ∀ i x, x ∈ D → x.2 (j i) ≠ 0)
    (hsigned : ∀ x ∈ D, signedLabel O hO.out (x.2 (j 0)) = signedLabel O hO.out (x.2 (j 1))) :
    ∃ U : Fin 2 → (μRVdb).Obj k, (U 0).1.toGamma = (U 1).1.toGamma ∧ ∀ i,
      diamondLiftClass rv cov (U i) =
        V◇.lpcls ⟨prepFormedObject hD hfin (j i) (hnz i),
          prepFormedObject_proper cov hD hfin (j i) (hnz i) hDi⟩ := by
  let pb i := coordinatePullback hD hfin hpb hdb (j i) (hnz i)
  let U i := (pb i).object
  have hc (i : Fin 2) : IsDoublyBoundedRV O (U i).carrier := by
    obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedRV_iff _).mp (hDi.regularize hdb).doublyBounded
    exact (isDoublyBoundedRV_iff _).mpr
      ⟨δ, hδ, fun _ ⟨y, hy, he⟩ i => hb _ ⟨regularize O y, ⟨y, hy, rfl⟩, he⟩ i⟩
  have hU (i : Fin 2) : MuRVObject.IsDoublyBounded (U i) := by
    obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedRV_iff _).mp (hc i)
    refine ⟨Additive.ofMul (Units.mk0 δ hδ)⁻¹, fun x a => abs_le.mpr ?_⟩
    have ha := hb x.val x.property (Fin.castAdd r a)
    change δ ≤ unsignedValue O ((U i).label x a) ∧
      unsignedValue O ((U i).label x a) ≤ δ⁻¹ at ha
    constructor
    · rw [← ofMul_inv, inv_inv, Additive.ofMul_le]
      apply Units.val_le_val.mp
      rw [signedLabel_snd ((U i).nonzero x a), Units.val_mk0]
      exact ha.1
    · rw [Additive.ofMul_le]
      apply Units.val_le_val.mp
      rw [signedLabel_snd ((U i).nonzero x a), Units.val_inv_eq_inv_val, Units.val_mk0]
      exact ha.2
  refine ⟨fun i => ⟨U i, hU i⟩, ?_, fun i => ?_⟩
  · apply (MuGammaRVObject.mk.injEq ..).mpr
    refine ⟨rfl, heq_of_eq (funext fun x => ?_)⟩
    exact hsigned _ (Classical.choose_spec x.property).1
  · let A := prepFormedObject hD hfin (j i) (hnz i)
    let B := MuRVObject.lift (U i)
    have himg : regularize O '' fromSorted A.carrier = fromSorted B.carrier :=
      (pb i).fromSorted_lift.symm
    have hgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn D (regularize O)) :=
      (hD.comap Sum.inl Sum.inl).and mixedPred_regularize_graph
    have hform : ∀ x ∈ fromSorted A.carrier,
        MuVFObject.formExt A x = MuVFObject.formExt B (regularize O x) := by
      intro x hx
      have hy : regularize O x ∈ fromSorted B.carrier := himg.subset ⟨x, hx, rfl⟩
      exact (prepFormedObject_formExt hD hfin (j i) (hnz i) hx).trans
        (((MuVFObject.formExt_of_mem B hy).trans ((pb i).lift_form hx hy)).symm)
    let W : (μRVdb).Obj k := ⟨U i, hU i⟩
    change diamondLiftClass rv cov W = _
    rw [diamondLiftClass_eq rv cov I prep lift W (show IsDoublyBoundedRV O W.1.carrier from hc i)]
    exact (GradedScissors.lpcls_eq_of_iso (C := V◇)
      ⟨diamondStepOfFieldFixed (A := A) (B := B) (f := regularize O) (fun _ => rfl)
        regularize_injective.injOn himg hgraph (prepRegularize_covariant cov hD hDi hdb) hform⟩).symm

/-- Prepare the common carrier once and read the two forms at the retained coordinates. -/
private theorem commonProperCoordinateDecoration {k r : ℕ} (rv : RVAlgebraInputs S)
    (I : MuVFInputs S) (prep : PreparationInputs S) (lift : LiftInputs S)
    (cov : CovarianceInputs (L := L) O P rv.terms)
    {D : Set ((Fin k → K) × (Fin r → RV0 O))}
    (hD : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ D))
    (hDi : IsProperInvariant O D) (hfin : ∀ a, {t | (a, t) ∈ D}.Finite)
    (j : Fin 2 → Fin r) (hnz : ∀ i x, x ∈ D → x.2 (j i) ≠ 0)
    (hsigned : ∀ x ∈ D, signedLabel O hO.out (x.2 (j 0)) = signedLabel O hO.out (x.2 (j 1))) :
    ∃ U : Fin 2 → (μRVdb).Obj k, (U 0).1.toGamma = (U 1).1.toGamma ∧ ∀ i,
      diamondLiftClass rv cov (U i) =
        V◇.lpcls ⟨prepFormedObject hD hfin (j i) (hnz i),
          prepFormedObject_proper cov hD hfin (j i) (hnz i) hDi⟩ := by
  cases k with
  | zero =>
    have hpb : rvHull O D = D := by
      refine le_antisymm (fun x hx => ?_) (subset_rvHull O _)
      obtain ⟨y, hy, he⟩ := hx
      have ht : (polydiscRVMap O y).2 = (polydiscRVMap O x).2 := congrArg Prod.snd he
      exact (Prod.ext (Subsingleton.elim y.1 x.1) ht) ▸ hy
    have hdb : IsDoublyBoundedVF O (Prod.fst '' D) :=
      (isDoublyBoundedVF_iff _).mpr ⟨1, one_ne_zero, fun _ _ p => p.elim0⟩
    exact commonProperPullback rv I prep lift cov hD hDi hfin hpb hdb j hnz hsigned
  | succ n =>
    obtain ⟨_, f, _, hf, ht⟩ := exists_partition_preparation_map cov prep lift.baseVFPoints
      (fun _ : Unit => D) (fun _ => hD) (fun _ => hDi)
      (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
    obtain ⟨hpb, hdb, _⟩ := ht ()
    choose j' hC hi hfinite hnz' hkeep hcls using
      fun i : Fin 2 => prepProper_diamond cov prep (hf ()) hD hDi hfin (j i) (hnz i)
    have he : ∀ y ∈ f '' D,
        signedLabel O hO.out (y.2 (j' 0)) = signedLabel O hO.out (y.2 (j' 1)) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [hkeep 0 x hx, hkeep 1 x hx]
      exact hsigned x hx
    obtain ⟨U, hU, hEq⟩ :=
      commonProperPullback rv I prep lift cov (hC 0) (hi 0) (hfinite 0) hpb hdb j' hnz' he
    exact ⟨U, hU, fun i => (hEq i).trans (hcls i).symm⟩

private theorem commonProperDecorationAtCarrier {k r : ℕ} (rv : RVAlgebraInputs S)
    (I : MuVFInputs S) (prep : PreparationInputs S) (lift : LiftInputs S)
    (cov : CovarianceInputs (L := L) O P rv.terms)
    (C : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))))
    (hC : SortedDefinableOver M₀ S.carrier C)
    (hdim : vfDimension (mixedTuple '' C) ≤ k)
    (hfinite : ∀ a, {t | (a, t) ∈ mixedTuple '' C}.Finite)
    (ω : Fin 2 → C → RV0 O) (hnz : ∀ i x, ω i x ≠ 0)
    (hω : ∀ i, DefinableRelation M₀ S.carrier
      (fun a (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
        ∃ h : a ∈ C, b .rv 0 = ω i ⟨a, h⟩))
    (hsigned : ∀ x, signedLabel O hO.out (ω 0 x) = signedLabel O hO.out (ω 1 x)) :
    let A (i : Fin 2) : MuVFObject M₀ S k := ⟨r, C, hC, hdim, hfinite, ω i, hnz i, hω i⟩
    ∀ hp : ∀ i, MuVFObject.IsProperInvariantObject (A i),
    ∃ U V : (μRVdb).Obj k, U.1.toGamma = V.1.toGamma ∧
      diamondLiftClass rv cov U = V◇.lpcls ⟨A 0, hp 0⟩ ∧
      diamondLiftClass rv cov V = V◇.lpcls ⟨A 1, hp 1⟩ := by
  intro A hp
  let f : (Fin k → K) × (Fin r → RV0 O) → RV0 O := MuVFObject.formExt (A 0)
  let hg₁ := MuVFObject.mixedPred_graph_formGraph (A 0)
  let B i := adjoinProperForm (A i) f hg₁
  have hB (i : Fin 2) : ∃ hBi : MuVFObject.IsProperInvariantObject (B i),
      V◇.lpcls ⟨A i, hp i⟩ = V◇.lpcls ⟨B i, hBi⟩ :=
    adjoinProperForm_class cov ⟨A i, hp i⟩ (hp 0) (mixedPred_formExt_total (A 0)) hg₁
  choose hBi hBcls using hB
  let g : (Fin k → K) × (Fin (r + 1) → RV0 O) → RV0 O := MuVFObject.formExt (B 1)
  let hg₂ := MuVFObject.mixedPred_graph_formGraph (B 1)
  let E i := adjoinProperForm (B i) g hg₂
  have hE (i : Fin 2) : ∃ hEi : MuVFObject.IsProperInvariantObject (E i),
      V◇.lpcls ⟨B i, hBi i⟩ = V◇.lpcls ⟨E i, hEi⟩ :=
    adjoinProperForm_class cov ⟨B i, hBi i⟩ (hBi 1) (mixedPred_formExt_total (B 1)) hg₂
  choose hEi hEcls using hE
  let D := formGraph g '' (formGraph f '' fromSorted C)
  have hD : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ D) :=
    mixedPred_image hg₂
  have hproper : IsProperInvariant O D := (hEi 0).1
  have hfin := finiteTagFibers_fromSorted (E 0).finiteFibers
  let j (i : Fin 2) : Fin (r + 1 + 1) :=
    Fin.cases (Fin.last r).castSucc (fun _ => Fin.last (r + 1)) i
  have htag (x) (hx : x ∈ fromSorted C) (i : Fin 2) :
      (formGraph g (formGraph f x)).2 (j i) = MuVFObject.formExt (A i) x := by
    refine Fin.cases ?_ (fun i => ?_) i
    · change Fin.snoc (α := fun _ => RV0 O) (Fin.snoc x.2 (f x))
        (g (formGraph f x)) (Fin.last r).castSucc = f x
      exact (Fin.snoc_castSucc (α := fun _ => RV0 O) _ _ _).trans (Fin.snoc_last _ _)
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change Fin.snoc (α := fun _ => RV0 O) (formGraph f x).2 (g (formGraph f x))
        (Fin.last (r + 1)) = MuVFObject.formExt (A 1) x
      refine (Fin.snoc_last _ _).trans ?_
      exact (formExt_adjoinProperForm (A 1) hg₁
        (show formGraph f x ∈ fromSorted (B 1).carrier from ⟨x, hx, rfl⟩)).trans
        (congrArg (MuVFObject.formExt (A 1)) (dropLast_formGraph f x))
  have hDn (i : Fin 2) : ∀ x ∈ D, x.2 (j i) ≠ 0 := by
    rintro _ ⟨_, ⟨⟨v, t⟩, hx, rfl⟩, rfl⟩
    rw [htag _ hx, MuVFObject.formExt_of_mem (A i) hx]
    exact hnz i _
  have hDs : ∀ x ∈ D, signedLabel O hO.out (x.2 (j 0)) = signedLabel O hO.out (x.2 (j 1)) := by
    rintro _ ⟨_, ⟨⟨v, t⟩, hx, rfl⟩, rfl⟩
    rw [htag _ hx, htag _ hx, MuVFObject.formExt_of_mem (A 0) hx, MuVFObject.formExt_of_mem (A 1) hx]
    exact hsigned _
  obtain ⟨U, hU, hUcls⟩ :=
    commonProperCoordinateDecoration rv I prep lift cov hD hproper hfin j hDn hDs
  have hEq (i : Fin 2) : E i = prepFormedObject hD hfin (j i) (hDn i) := by
    apply (MuVFObject.mk.injEq ..).mpr
    refine ⟨rfl, HEq.rfl, heq_of_eq (funext fun x => ?_)⟩
    have hx : mixedTuple x.val ∈ D := x.property
    obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := hx
    have hform : MuVFObject.formExt (E i) (mixedTuple x.val) = x.val .rv (j i) := by
      have h₁ : formGraph f y ∈ fromSorted (B i).carrier := ⟨y, hy, rfl⟩
      have h₂ : formGraph g (formGraph f y) ∈ fromSorted (E i).carrier :=
        ⟨_, h₁, rfl⟩
      calc
        _ = MuVFObject.formExt (E i) (formGraph g (formGraph f y)) :=
          congrArg (MuVFObject.formExt (E i)) he.symm
        _ = MuVFObject.formExt (B i) (formGraph f y) :=
          (formExt_adjoinProperForm (B i) hg₂ h₂).trans
            (congrArg (MuVFObject.formExt (B i)) (dropLast_formGraph g (formGraph f y)))
        _ = MuVFObject.formExt (A i) y :=
          (formExt_adjoinProperForm (A i) hg₁ h₁).trans
            (congrArg (MuVFObject.formExt (A i)) (dropLast_formGraph f y))
        _ = (formGraph g (formGraph f y)).2 (j i) := (htag _ hy i).symm
        _ = _ := congrArg (fun z => z.2 (j i)) he
    exact (MuVFObject.formExt_eq (E i) x.val x.property).symm.trans hform
  have hout (i : Fin 2) : diamondLiftClass rv cov (U i) = V◇.lpcls ⟨A i, hp i⟩ := by
    have he : (⟨prepFormedObject hD hfin (j i) (hDn i),
      prepFormedObject_proper cov hD hfin (j i) (hDn i) hproper⟩ : V◇.Obj k) = ⟨E i, hEi i⟩ :=
      Subtype.ext (hEq i).symm
    refine (hUcls i).trans ((congrArg V◇.lpcls he).trans ?_)
    exact (hEcls i).symm.trans (hBcls i).symm
  exact ⟨U 0, U 1, hU, hout 0, hout 1⟩

/-- Prepare two proper RV decorations of the same signed VF object on common bounded labels. -/
theorem exists_common_rvdb_decoration (rv : RVAlgebraInputs S) (I : MuVFInputs S)
    (prep : PreparationInputs S) (lift : LiftInputs S)
    (cov : CovarianceInputs (L := L) O P rv.terms)
    {k : ℕ} (A B : V◇.Obj k) (h : diamondToGammaObj cov A = diamondToGammaObj cov B) :
    ∃ U V : (μRVdb).Obj k, U.1.toGamma = V.1.toGamma ∧
      diamondLiftClass rv cov U = V◇.lpcls A ∧ diamondLiftClass rv cov V = V◇.lpcls B := by
  obtain ⟨A, hpA⟩ := A
  obtain ⟨B, hpB⟩ := B
  have h := congrArg Subtype.val h
  change MuVFObject.toGamma A = MuVFObject.toGamma B at h
  obtain ⟨r, D, hD, hdim, hfin, a, ha, hga⟩ := A
  obtain ⟨s, C, _, _, _, b, hb, hgb⟩ := B
  have hrs := congrArg MuGammaVFObject.rvArity h
  change r = s at hrs
  subst s
  have ⟨_, hDC, hw⟩ := MuGammaVFObject.mk.inj h
  have hDC : D = C := eq_of_heq hDC
  subst C
  have hsigned (x : D) : signedLabel O hO.out (a x) = signedLabel O hO.out (b x) :=
    congrFun (eq_of_heq hw) x
  let ω : Fin 2 → D → RV0 O := Fin.cases a (fun _ => b)
  let hnz := Fin.cases (motive := fun i => ∀ x, ω i x ≠ 0) ha (fun _ => hb)
  let hω := Fin.cases (motive := fun i => DefinableRelation M₀ S.carrier
    (fun x (y : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
      ∃ h : x ∈ D, y .rv 0 = ω i ⟨x, h⟩)) hga (fun _ => hgb)
  let X (i : Fin 2) : MuVFObject M₀ S k := ⟨r, D, hD, hdim, hfin, ω i, hnz i, hω i⟩
  exact commonProperDecorationAtCarrier rv I prep lift cov D hD hdim hfin ω hnz hω hsigned
    (Fin.cases (motive := fun i => MuVFObject.IsProperInvariantObject (X i)) hpA (fun _ => hpB))

end Lifting

end IntegrationTCVF.Section5

module

public import TCVFSection5.PaperHeads
public import TCVFSection5.PaperContractionsCore
public import TCVFSection5.PaperSetting
import TCVFSection5.Lemma514Preparation
import TCVFSection5.PseudoLiftedChains
import TCVFSection4.SpecialRestriction

/-! From a certified pseudo head to its presentations on unary fibers. -/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I

/-- Enlarging the base and cutting down the source preserves the number of centripetal steps
in a pseudo special covariant bijection. -/
private theorem restrictPseudoSpecialOfLength {F : OrderedFieldTerms L}
    {S₀ S₁ : SortedSubstructure M₀} {n r q ℓ : ℕ}
    {A C : Set (Pt (n + 1) (Fin r))} {f : Pt (n + 1) (Fin r) → Pt (n + 1) (Fin q)}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (hT : IsSpecialCovariantOfLength S₀ .pseudo ℓ A f)
    (hbase : ∀ s, S₀.carrier s ⊆ S₁.carrier s) (hCA : C ⊆ A)
    (hC : MixedPred S₁ (fun v t => (v, t) ∈ C)) :
    IsSpecialCovariantOfLength S₁ .pseudo ℓ C f := by
  induction hT with
  | id _ _ => exact .id C trivial
  | regularize _ _ => exact .regularize C trivial
  | centripetal _ T hT hdef _ =>
    have hR := hT.restrictLocus hCA (fun u hu _ => by
      have hrad := hT.kind_spec.2 u hu
      simp only [hrad.1, hrad.2, ite_self]
      exact isInvariant_infty _) (by simp)
    let d : CentripetalDefinable S₁ T :=
      ⟨hdef.locus.mono hbase, hdef.focus.mono hbase, hdef.radiusOther.mono hbase,
        hdef.radiusFocus.mono hbase, hbase _ hdef.center, hbase _ hdef.liftPoint⟩
    exact .congr (.centripetal C _ hR (d.restrictLocus hC) trivial)
      Centripetal.restrictLocus_lift_eqOn
  | comp _ _ ihf ihg =>
    have hf := ihf hCA hC
    exact .comp hf (ihg (image_mono hCA)
      (mixedPred_image (IsSpecialCovariant.mixedPred_graph hF ⟨_, hf⟩ hC)))
  | congr _ he ih => exact .congr (ih hCA hC) (he.mono hCA)

variable {n k r : ℕ}

local notation "Fam" => RetainedFieldFamily M₀

private theorem centerBase_subset_paperMixedBase (S : SortedSubstructure M₀)
    {I : Type} (b : Fin n → K) (t : I → RV0 O) :
    ∀ s, ((M₀).termGenerated (centerAssignment O hO.out P S b)).carrier s ⊆
      (paperMixedBase S b t).carrier s := by
  apply termGenerated_carrier_subset_of_generators
  intro s j
  rcases j with j | j
  · cases s <;> exact ((M₀).termGeneratedAssignment (namedTuple S (mixedAssignment b t))
      _ (.inl j)).property
  cases s
  · exact ((M₀).termGeneratedAssignment (namedTuple S (mixedAssignment b t)) .vf (.inr j)).property
  · exact j.elim

private theorem paperFiberSource_subset_headFiber {S : SortedSubstructure M₀} (A : Fam S (n + 1) k)
    (e : Fin r ≃ A.tags) (b : Fin n → K) (t : A.tags → RV0 O) :
    paperFiberSource A e b t ⊆ headFiber (numberedFamily A e) b := by
  rintro p ⟨hpin, hmem⟩
  change (Fin.cons (p.1 0) b, p.2 ∘ e.symm) ∈ A.carrier
  simpa [hpin, Function.comp_def] using hmem

private theorem paperFiberSource_mixedPred {S : SortedSubstructure M₀} (A : Fam S (n + 1) k)
    (e : Fin r ≃ A.tags) (b : Fin n → K) (t : A.tags → RV0 O) :
    MixedPred (O := O) (J := L) (P := P) (paperMixedBase S b t)
      (fun v w => (v, w) ∈ paperFiberSource A e b t) := by
  let ρ : (s : TCsort) → MixedVariables (n + 1) A.tags s → MixedVariables (n + 1) (Fin r) s
    | .vf => id
    | .rv => e.symm
  have hA : MixedPred S (fun v w => (v, w) ∈ numberedFamily A e) :=
    MixedPred.of_set (A.definable.pullback_relabel ρ)
  have htail : MixedPred (O := O) (J := L) (P := P) (paperMixedBase S b t) (fun v w =>
      (v, w) ∈ headFiber (numberedFamily A e) b) :=
    (headFiber_mixedPred hA b).mono (centerBase_subset_paperMixedBase S b t)
  have hpin (i : Fin r) : t (e i) ∈ (paperMixedBase S b t).carrier .rv :=
    ((M₀).termGeneratedAssignment (namedTuple S (mixedAssignment b t)) .rv (.inr (e i))).property
  refine ((MixedPred.iInter fun i : Fin r =>
    mixedPred_rv_eq_param (I := Fin 1) i (t (e i)) (hpin i)).and htail).congr fun v w => ?_
  change (∀ i, w i = t (e i)) ∧ (Fin.cons (v 0) b, w ∘ e.symm) ∈ A.carrier ↔
    w = t ∘ e ∧ (Fin.cons (v 0) b, t) ∈ A.carrier
  rw [show (∀ i, w i = t (e i)) ↔ w = t ∘ e from ⟨funext, congrFun⟩]
  exact and_congr_right fun hw => by simp [hw, Function.comp_def]

private theorem paperRawLabels_isRVSet {S : SortedSubstructure M₀}
    {s : ℕ} {D : Set (Pt 1 (Fin s))}
    (hD : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ D)) :
    isRVSet M₀ S (paperRawLabels '' D) := by
  apply IntegrationTCVF.Section4.isRVSet_of_mixedPred
  refine ((Centripetal.mixedPred_mem_polydiscImage hD).comap id
    (Sum.map (fun _ : Fin 1 => ()) (id : Fin s → Fin s))).congr fun _ t => ?_
  constructor
  · rintro ⟨p, hp, he⟩
    refine ⟨p, hp, funext fun j => ?_⟩
    cases j with
    | inl i =>
      cases i
      exact congrFun (congrArg Prod.fst he) 0
    | inr j => exact congrFun (congrArg Prod.snd he) j
  · rintro ⟨p, hp, he⟩
    exact ⟨p, hp, Prod.ext (funext fun i => by
      rw [Fin.eq_zero i]
      exact congrFun he (Sum.inl ())) (funext fun j => congrFun he (Sum.inr j))⟩

private theorem PseudoContractionHead.specialOnPaperFibers {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {A : Fam S (n + 1) k}
    (H : PseudoContractionHead A) :
    ∀ b t, PaperPseudoFiberSpecial A H.src b t H.toTagged.liftPoint := by
  intro b t
  let D := paperFiberSource A H.src b t
  let G : Pt 1 (Fin H.srcArity) → Pt 1 (Fin H.dstArity) := fun p =>
    let q := numberedMap H.src H.dst H.toTagged.liftPoint (Fin.cons (p.1 0) b, p.2)
    (fun _ => q.1 0, q.2)
  obtain ⟨ℓ, hG⟩ : IsSpecialCovariant
      ((M₀).termGenerated (centerAssignment O hO.out P S b)) .pseudo
      (headFiber (numberedFamily A H.src) b) G := H.special b
  have hD := paperFiberSource_mixedPred A H.src b t
  have hR := restrictPseudoSpecialOfLength hF hG (centerBase_subset_paperMixedBase S b t)
    (paperFiberSource_subset_headFiber A H.src b t) hD
  let code (a : Unit ⊕ Fin H.dstArity → RV0 O) : H.toTagged.target.tags → RV0 O :=
    a ∘ Sum.inr ∘ H.dst.symm
  have hrecover (p : Pt 1 (Fin H.srcArity)) (hp : p ∈ D) :
      H.toTagged.liftPoint (Fin.cons (p.1 0) b, t) =
        (Fin.cons ((G p).1 0) b, code (paperRawLabels (G p))) := by
    have he : p.2 ∘ H.src.symm = t := by
      rw [show p.2 = t ∘ H.src from hp.1]
      exact funext fun i => congrArg t (H.src.apply_symm_apply i)
    unfold G numberedMap
    rw [he]
    apply Prod.ext
    · exact (Fin.cons_self_tail _).symm.trans
        (congrArg (Fin.cons _) (H.toTagged.liftPoint_tail (Fin.cons (p.1 0) b, t)))
    · exact funext fun i =>
        (congrArg (H.toTagged.liftPoint (Fin.cons (p.1 0) b, t)).2
          (H.dst.apply_symm_apply i)).symm
  have hlead (p : Pt 1 (Fin H.srcArity)) (hp : p ∈ D) :
      rv O ((G p).1 0) =
        code (paperRawLabels (G p)) (.inl (lastIndex H.toTagged.length)) := by
    have him := mem_image_of_mem H.toTagged.liftPoint hp.2
    rw [H.toTagged.liftPoint_image, hrecover p hp] at him
    exact him.2
  have hcode : InjOn code (paperRawLabels '' (G '' D)) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ he
    funext i
    cases i with
    | inl i => exact (hlead p hp).trans ((congrFun he _).trans (hlead q hq).symm)
    | inr j =>
      simpa only [code, Function.comp_apply, H.dst.symm_apply_apply, paperRawLabels,
        Sum.elim_inr] using congrFun he (H.dst j)
  obtain ⟨s, G', decode, hG', hdecode, hgraph, hagree⟩ :=
    pseudoSpecialOfLength_exists_paperLift hF hR hD
  refine ⟨s, G', ⟨ℓ, hG'⟩, code ∘ decode, hcode.comp hdecode ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact (hagree p hp).2 ▸ mem_image_of_mem paperRawLabels (mem_image_of_mem G hp)
  · let finiteTargetTags := H.toTagged.target.finiteTags
    let I := Unit ⊕ Fin s
    let R := I ⊕ H.toTagged.target.tags
    let W := paperRawLabels '' ((G' ∘ regularize O) '' D)
    let ρ : I ⊕ (Unit ⊕ Fin H.dstArity) → R ⊕ (Unit ⊕ Fin H.dstArity) :=
      Sum.map Sum.inl id
    have hd := IntegrationTCVF.Section4.mixedPred_of_isRVSet (I := Empty ⊕ Empty) hgraph ρ
    have he := MixedPred.iInter fun j : H.toTagged.target.tags =>
      MixedPred.eq_rv (O := O) (J := L) (P := P) (S := paperMixedBase S b t)
        (I := Empty ⊕ Empty) (R := R ⊕ (Unit ⊕ Fin H.dstArity))
        (Sum.inr (Sum.inr (H.dst.symm j))) (Sum.inl (.inr j))
    apply IntegrationTCVF.Section4.isRVSet_of_mixedPred (S := paperMixedBase S b t)
    refine ((hd.and he).exists_mixed (Y := Empty)).congr fun _ a => ?_
    change (∃ (_ : Empty → K) (v : Unit ⊕ Fin H.dstArity → RV0 O),
      ((a ∘ Sum.inl ∈ W ∧ decode (a ∘ Sum.inl) = v) ∧
        ∀ j, code v j = a (Sum.inr j))) ↔
        a ∘ Sum.inl ∈ W ∧ (code ∘ decode) (a ∘ Sum.inl) = a ∘ Sum.inr
    constructor
    · rintro ⟨_, _, ⟨hw, rfl⟩, hv⟩
      exact ⟨hw, funext hv⟩
    · exact fun ⟨hw, hv⟩ => ⟨Empty.elim, _, ⟨hw, rfl⟩, congrFun hv⟩
  · intro p hp
    have htags : decode (paperRawLabels (G' (regularize O p))) = paperRawLabels (G p) :=
      (hagree p hp).2
    simpa only [Function.comp_apply, (hagree p hp).1, htags] using hrecover p hp

end IntegrationTCVF.Section5

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section5 IntegrationTCVF.Section3 FirstOrder

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {T : L.Theory} [T.IsUniversal]
  {Tv : (convexLanguage L).Theory} {powerGraph : E → L.Formula (Fin 2)}

/-- A certified pseudo head restricts to a lifted pseudo chain after regularizing each pinned
fiber. The chain presents the same tagged lift and contracted target. -/
@[expose] def PseudoContractionHead.toPaperPseudoHead (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    let X := canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow
    ∀ {S : SortedSubstructure X}, M.IsPaperBase S →
      ∀ {n k : ℕ} {A : RetainedFieldFamily X S (n + 1) k},
        PseudoContractionHead A → PaperPseudoHead A := by
  letI instField := M.d.field
  letI instOrder := M.d.order
  letI instRing := M.d.orderedRing
  letI instStructure := M.d.languageStructure
  letI instResidueStructure := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro X S _hS n k A H
  exact {
    target := H.toTagged.target
    lift := H.toTagged.liftPoint
    old := ⟨Sum.inr, Sum.inr_injective⟩
    lead := .inl (lastIndex H.toTagged.length)
    fresh := by
      rintro ⟨i, hi⟩
      change Sum.inr i = Sum.inl (lastIndex H.toTagged.length) at hi
      cases hi
    oldSel := H.toTagged.target_select_castSucc
    newSel := H.toTagged.target_select_last
    keepTail p _ := H.toTagged.liftPoint_tail p
    keepOld p _ := H.toTagged.liftPoint_tags p
    graph := by
      let ρ : ∀ s, SumVariables (MixedVariables (n + 1) A.tags)
          (MixedVariables (n + 1) H.toTagged.target.tags) s →
            VRVars (Fin (n + 1) ⊕ Fin (n + 1)) (A.tags ⊕ H.toTagged.target.tags) s
        | .vf => id
        | .rv => id
      exact (A.definable.pullback_relabel (fun
        | .vf => Sum.inl | .rv => Sum.inl)).inter
        (H.toTagged.liftPoint_definable.pullback_relabel ρ)
    image := H.toTagged.liftPoint_image
    srcArity := H.srcArity
    src := H.src
    special b t _ := by exact PseudoContractionHead.specialOnPaperFibers M.d.orderedTerms H b t }

omit [IsStrictOrderedRing E] in
set_option linter.style.haveILetI false in
/-- Reading each certified head on its mixed fibers preserves the terminal family and the
actual composite of the run. -/
theorem PaperContractionRun.toPaperPseudoRun (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    let X := canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow
    ∀ {S : SortedSubstructure X}, M.IsPaperBase S →
      ∀ {n k d : ℕ} {A : RetainedFieldFamily X S n k} {B : RetainedFieldFamily X S 0 d}
        {f : PreparationPoint M.d.ring (Fin n) A.tags → PreparationPoint M.d.ring (Fin n) B.tags},
        PaperContractionRun A B f → PaperPseudoRun A B f := by
  letI instField := M.d.field
  letI instOrder := M.d.order
  letI instRing := M.d.orderedRing
  letI instStructure := M.d.languageStructure
  letI instResidueStructure := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro X S hS n k d A B f run
  induction run with
  | done A => exact .done A
  | next head _ ih => exact .next (PseudoContractionHead.toPaperPseudoHead M hS head) ih

/-- The certified standard contraction has the same lift, terminal family and numbering in
its fiberwise presentation. -/
@[expose] def PaperStandardContraction.toGeneral (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    let X := canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow
    ∀ {S : SortedSubstructure X}, M.IsPaperBase S →
      ∀ {n k : ℕ} {A : RetainedFieldFamily X S n k} {σ : Equiv.Perm (Fin n)},
        PaperStandardContraction A σ → PaperStandardContractionGeneral A σ := by
  letI instField := M.d.field
  letI instOrder := M.d.order
  letI instRing := M.d.orderedRing
  letI instStructure := M.d.languageStructure
  letI instResidueStructure := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro X S hS n k A σ C
  exact {
    headStart := C.val.headStart
    terminal := C.val.terminal
    lift := C.val.lift
    run := PaperContractionRun.toPaperPseudoRun M hS C.property.run
    arity := C.val.arity
    tags := C.val.tags }

private theorem muRVObject_eq_of_form {K' : Type*} [Field K'] {O : ValuationSubring K'}
    {L' : Language} {E' : Type*} {X : SortedStructure L' E' (CanonicalSort O)}
    {S : SortedSubstructure X} {d : ℕ} {U : GeneralizedEuler.Section4.RVObject X S d}
    {f g : U.carrier → RV0 O} {hf hg df dg} (h : f = g) :
    (⟨U, f, hf, df⟩ : IntegrationTCVF.Section3.MuRVObject X S d) = ⟨U, g, hg, dg⟩ := by
  cases h
  rfl

omit [IsStrictOrderedRing E] in
set_option linter.style.haveILetI false in
/-- The measured endpoint of a certified standard contraction is unchanged by its fiberwise
presentation. Both forms read the value on the original graph coordinate. -/
theorem ContractionPair.measuredGeneral_toGeneral (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    let X := canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow
    ∀ {S : SortedSubstructure X} (hS : M.IsPaperBase S) {n m k : ℕ} {σ : Equiv.Perm (Fin n)}
      (A : ContractionPair S n m k) (C : PaperStandardContraction A.graphFamily σ),
      A.measuredGeneral (PaperStandardContraction.toGeneral M hS C) =
        A.measured C.toStandardContraction := by
  letI instField := M.d.field
  letI instOrder := M.d.order
  letI instRing := M.d.orderedRing
  letI instStructure := M.d.languageStructure
  letI instResidueStructure := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro X S hS n m k σ A C
  apply muRVObject_eq_of_form
  funext t
  have ht : t.val ∈ C.toStandardContraction.terminalObject.carrier := t.property.1
  rw [← C.toStandardContraction.contract_image] at ht
  obtain ⟨p, hp, he⟩ := ht
  exact (A.measuredGeneral_form (PaperStandardContraction.toGeneral M hS C) p hp t he).trans
    (A.measured_form C.toStandardContraction p hp t he).symm

end IntegrationTCVF.Section5

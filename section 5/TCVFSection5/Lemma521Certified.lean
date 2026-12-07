module

public import TCVFSection5.Lemma521
public import TCVFSection5.PaperContractions
public import TCVFSection5.PaperIntegration
import all TCVFSection5.Lemma521Pseudo
import all TCVFSection5.PaperContractionsExistence
import all TCVFSection5.PaperContractionsPreparation
import all Section5.PreparationGraph
import all TCVFSection4.SimultaneousSpecial

/-! Two positioned pseudo heads with special covariant chains on their unary fibers. -/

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
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Z" => CanonicalSort O
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
local notation "U" => MixedVariables 1 Empty

variable {n k : ℕ}

private def headOfPreparation {A : Fam (n + 1) k} {I : Type}
    (center : (Fin n → K) → Option I → K) (cs : List I)
    (graph : SortedDefinableOver M₀ S.carrier
      {a : SortedAssignment Z (HistoryGraphVariables n cs.length) |
        (centerPreparation (O := O) (center (a .vf ∘ Sum.inr)) cs).map (a .vf (.inl 0)) =
          (a .vf (.inl 1), decodeHistory O _ (a .rv))})
    (stable : ∀ b x y t, (centerPreparation (O := O) (center b) cs).label x =
      (centerPreparation (O := O) (center b) cs).label y →
      ((x, b, t) ∈ A.verticalCarrier ↔ (y, b, t) ∈ A.verticalCarrier)) :
    HeadContractionData A :=
  let prep (b : Fin n → K) := centerPreparation (O := O) (center b) cs
  ⟨cs.length, prep, graph,
    vertical_history_graph_definable O hO.out P S (I := A.tags) (ℓ := cs.length) prep graph,
    stable, fun b => UnaryPreparation.finite_prepared_offsets (center b ∘ some) cs,
    fun b => lead_decode_history O (center b ∘ some) cs⟩

/-- Insert the collapse clauses into a prescribed center preparation and certify each unary lift. -/
private def markPrescribedHead {I : Type} [Finite I]
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (A : Fam (n + 1) k)
    (center : (Fin n → K) → Option I → K) (cs : List I)
    (graph : SortedDefinableOver M₀ S.carrier
      {a : SortedAssignment Z (HistoryGraphVariables n cs.length) |
        (centerPreparation (O := O) (center (a .vf ∘ Sum.inr)) cs).map (a .vf (.inl 0)) =
          (a .vf (.inl 1), decodeHistory O _ (a .rv))})
    (stable : ∀ b x y t, (centerPreparation (O := O) (center b) cs).label x =
      (centerPreparation (O := O) (center b) cs).label y →
      ((x, b, t) ∈ A.verticalCarrier ↔ (y, b, t) ∈ A.verticalCarrier))
    (hz : ∀ b, center b none = 0)
    (hcenter : ∀ b j, center b j ∈
      ((M₀).termGenerated (centerAssignment O hO.out P S b)).carrier .vf) :
    PseudoContractionHead A := by
  have constants := simultaneous_constants head.fieldTerms head.minusOne head.minusOne_realizes
    head.fieldTerms_realize (S := S)
  let H : TaggedHeadContractionData A := {
    length := markedLength cs
    preparation := fun a _ => markedPreparation (center a) cs
    mapGraph := markedPreparation_mapGraph center cs graph constants.2.1 constants.2.2.1 constants.2.2.2
    constant := fun b t x y e => stable b x y t (by
      have he := congrArg (readLeads cs) e
      simpa only [markedPreparation, readLeads_markLabels] using he)
    finiteOffsets := fun b => (UnaryPreparation.finite_prepared_offsets (center b ∘ some) cs).subset
      (fun _ ⟨_, h, he⟩ => ⟨readLeads cs h, he⟩)
    finalLead := fun b _ t => by
      change (centerPreparation (O := O) (center b) cs).lead
        (decodeHistory O _ (encodeHistory O _ (decodeHistory O _ t) ∘ leadIndex cs)) = _
      rw [encode_decode_history, lead_decode_history O (center b ∘ some) cs]
      exact congrArg t (leadIndex_last cs) }
  let r := Nat.card A.tags
  let src : Fin r ≃ A.tags := (@Finite.equivFin A.tags A.finiteTags).symm
  let dst := stageNumbering src cs
  refine ⟨H, r, _, src, dst, fun a => ?_⟩
  let rename : (s : TCsort) → MixedVariables (n + 1) A.tags s → MixedVariables (n + 1) (Fin r) s
    | .vf => id
    | .rv => src.symm
  have hA : MixedPred S (fun v t => (v, t) ∈ numberedFamily A src) :=
    MixedPred.of_set (A.definable.pullback_relabel rename)
  refine (stageComplete_special src head.fieldTerms head.minusOne head.minusOne_realizes
    head.fieldTerms_realize (center a) (hz a) (hcenter a) cs (headFiber_mixedPred hA a)).congr ?_
  intro p _
  simp only [stageComplete, numberedMap, TaggedHeadContractionData.liftPoint, Fin.cons_comp_succ,
    Fin.cons_zero, H, UnaryPreparation.map, markedPreparation, readLeads_markLabels]
  simp only [markLabels, encode_decode_history, dst]
  rfl

private theorem centerValues_mem {m : ℕ} (head : HeadPreparationHypotheses O hO.out P S)
    (terms : Fin m → SortedTerm L E (WithBase S.carrier (MixedVariables n Empty)) .vf)
    (b : Fin n → K) (j : Option (Fin m)) :
    centerValues O hO.out P S terms b j ∈
      ((M₀).termGenerated (centerAssignment O hO.out P S b)).carrier .vf := by
  cases j with
  | none =>
    exact (simultaneous_constants head.fieldTerms head.minusOne head.minusOne_realizes
      head.fieldTerms_realize (S := (M₀).termGenerated (centerAssignment O hO.out P S b))).1
  | some i => exact ⟨terms i, rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem markLabels_eq_decode {I : Type} (cs : List I)
    (h : PreparationLabels O (RV0 O) cs.length) (t : HistoryIndex (markedLength cs) → RV0 O) :
    markLabels cs h = decodeHistory O _ t ↔
      h = decodeHistory O _ (t ∘ leadIndex cs) ∧ hasClauses cs t := by
  rw [hasClauses_iff]
  constructor
  · intro hm
    have hr := congrArg (encodeHistory O (markedLength cs)) hm
    simp only [markLabels, encode_decode_history] at hr
    have hp := congrArg (· ∘ leadIndex cs) hr
    rw [markHistory_leads] at hp
    exact ⟨by rw [← hp, decode_encode_history], by rwa [← hp]⟩
  · rintro ⟨hl, ht⟩
    simp only [markLabels, hl, encode_decode_history, ht]

private theorem twoHeadCellFibers_of_positioning
    (head : HeadPreparationHypotheses O hO.out P S)
    {A : Fam (n + 2) k} (H : HeadContractionData A) (J : HeadContractionData H.target)
    (geom : ∀ (b : Fin n → K) (q : J.target.tags → RV0 O) (x₀ : K),
      (x₀, b, q ∘ Sum.inr) ∈ H.target.verticalCarrier →
      let D := (J.preparation b).label ⁻¹' {(J.preparation b).label x₀}
      let f (x : K) := H.recordedCenter (Fin.cons x b) (q ∘ Sum.inr)
      let t := q (.inr (.inl (lastIndex H.length)))
      (∃ u v, positionedCell O D f t ⊆ (rv O ⁻¹' {u}) ×ˢ (rv O ⁻¹' {v})) ∧
      ((∃ a, D = {a}) ∨ ∃ c r, r ≠ 0 ∧ D = openDisc O c r ∧
        ((∀ a ∈ D, ∀ b ∈ D, f a = f b) ∨ ∃ d s u, s ≠ 0 ∧
          f '' D = openDisc O d s ∧ RVAffineOn O D f u))) :
    TwoHeadCellFibers (A := A) (B := H.target) (D := J.target)
      H.toTagged.liftPoint J.toTagged.liftPoint := by
  intro q hq
  change q ∈ J.target.carrier at hq
  change Pt n J.target.tags at q
  obtain ⟨x₀, hx₀, hl₀⟩ := hq
  let r : H.target.tags → RV0 O := q.2 ∘ Sum.inr
  let old := r ∘ Sum.inr
  let T := J.preparation q.1
  let D := T.label ⁻¹' {T.label x₀}
  let f (x : K) := H.recordedCenter (Fin.cons x q.1) r
  let t := r (.inl (lastIndex H.length))
  let cell := positionedCell O D f t
  let B := ((M₀).termGenerated (centerAssignment O hO.out P S q.1)).adjoinRV (range q.2)
  have domain (x : K) : (x,q.1,q.2) ∈ J.recordedFamily.verticalCarrier ↔ x ∈ D := by
    have hist := recordedFamily_mem_headHistory J x q.1 q.2
    exact ⟨fun hx => (hist.1 hx).2.trans hl₀.symm, fun hx =>
      hist.2 ⟨(J.constant _ _ _ _ hx).2 hx₀, (show T.label x = T.label x₀ from hx).trans hl₀⟩⟩
  have positioned (z : K × K) :
      z ∈ cell ↔ (z.1,q.1,q.2) ∈ J.recordedFamily.verticalCarrier ∧
        (z.2,Fin.cons z.1 q.1,r) ∈ H.recordedFamily.verticalCarrier := by
    have position := H.recordedFamily_position (Fin.cons z.1 q.1) r z.2
    exact ⟨fun hz => ⟨(domain _).2 hz.1, position.2 ⟨(J.constant _ _ _ _ hz.1).2 hx₀,hz.2⟩⟩,
      fun hz => ⟨(domain _).1 hz.1, (position.1 hz.2).2⟩⟩
  let V := MixedVariables n J.target.tags
  let W := SumVariables V (MixedVariables 2 Empty)
  let first (s : TCsort) : MixedVariables (n + 2) H.recordedFamily.tags s → W s :=
    match s with
    | .vf => Fin.cases (.inr 1) (Fin.cases (.inr 0) Sum.inl)
    | .rv => Sum.inl ∘ Sum.inr
  let second (s : TCsort) : MixedVariables (n + 1) J.recordedFamily.tags s → W s :=
    match s with
    | .vf => Fin.cases (.inr 0) Sum.inl
    | .rv => Sum.inl
  let hC := (J.recordedFamily.definable.pullback_relabel second).inter
    (H.recordedFamily.definable.pullback_relabel first)
  let p := mixedAssignment q.1 q.2
  have inc := mixedFiberBase_le (S := S) q.1 q.2
  have setDef : SortedDefinableOver M₀ B.carrier
      {a : fieldAssignment 2 Z | (a .vf 0,a .vf 1) ∈ cell} := by
    apply definable_of_iff ((definable_scheme_at_fiber p _ hC).mono inc)
    intro a
    have fs : appendAssignments p a .vf ∘ first .vf = Fin.cons (a .vf 1) (Fin.cons (a .vf 0) q.1) :=
      funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
    have ss : appendAssignments p a .vf ∘ second .vf = Fin.cons (a .vf 0) q.1 :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    have hp := (positioned (a .vf 0,a .vf 1)).symm
    change ((appendAssignments p a .vf ∘ second .vf,q.2) ∈ J.recordedFamily.carrier ∧
      (appendAssignments p a .vf ∘ first .vf,r) ∈ H.recordedFamily.carrier) ↔ _
    rw [fs,ss]
    exact hp
  have graphDef : DefinableRelation M₀ B.carrier (fun (a c : fieldAssignment 1 Z) =>
      a .vf 0 ∈ D ∧ f (a .vf 0) = c .vf 0) := by
    let G := SumVariables V (SumVariables U U)
    let center (s : TCsort) : SumVariables (MixedVariables (n + 1) H.target.tags) U s → G s :=
      match s with
      | .vf => Sum.elim (Fin.cases (.inr (.inl 0)) Sum.inl) (Sum.inr ∘ Sum.inr)
      | .rv => Sum.elim (Sum.inl ∘ Sum.inr) Empty.elim
    let src (s : TCsort) : MixedVariables (n + 1) J.recordedFamily.tags s → G s :=
      match s with
      | .vf => Fin.cases (.inr (.inl 0)) Sum.inl
      | .rv => Sum.inl
    have gc := H.recordedCenter_graph O hO.out P S head.fieldTerms head.minusOne
      head.minusOne_realizes head.fieldTerms_realize
    unfold DefinableRelation at gc ⊢
    apply definable_of_iff ((definable_scheme_at_fiber p _
      ((J.recordedFamily.definable.pullback_relabel src).inter (gc.pullback_relabel center))).mono inc)
    intro a
    let x := a .vf (.inl 0)
    have h₁ : appendAssignments p a .vf ∘ src .vf = Fin.cons x q.1 :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    have h₂ : appendAssignments p a .vf ∘ center .vf ∘ Sum.inl = Fin.cons x q.1 :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    change ((appendAssignments p a .vf ∘ src .vf,q.2) ∈ J.recordedFamily.carrier ∧
      (appendAssignments p a .vf ∘ center .vf ∘ Sum.inl,r) ∈ H.target.carrier ∧
      H.recordedCenter (appendAssignments p a .vf ∘ center .vf ∘ Sum.inl) r = a .vf (.inr 0)) ↔ _
    rw [h₁,h₂]
    change ((x,q.1,q.2) ∈ J.recordedFamily.verticalCarrier ∧
      (x,q.1,r) ∈ H.target.verticalCarrier ∧ f x = a .vf (.inr 0)) ↔
      x ∈ D ∧ f x = a .vf (.inr 0)
    rw [domain]
    exact and_congr_right (fun hx => and_iff_right ((J.constant _ _ _ _ hx).2 hx₀))
  obtain ⟨poly,shape⟩ := geom q.1 q.2 x₀ hx₀
  refine ⟨Prod.swap '' cell,old,positionedCell_swap_isTwoCell B poly shape setDef graphDef,?_⟩
  have equivalence (y x : K) (b : Fin n → K) (o : A.tags → RV0 O) :
      ((Fin.cons y (Fin.cons x b),o) ∈ A.carrier ∧
        (contractHead J.toTagged.liftPoint ∘ contractHead H.toTagged.liftPoint)
          (Fin.cons y (Fin.cons x b),o) = q) ↔
        b = q.1 ∧ o = old ∧ (x,y) ∈ cell := by
    let r' : H.target.tags → RV0 O :=
      (contractHead H.toTagged.liftPoint (Fin.cons y (Fin.cons x b),o)).2
    have h₀ : contractHead H.toTagged.liftPoint (Fin.cons y (Fin.cons x b),o) = (Fin.cons x b,r') :=
      Prod.ext (Fin.cons_comp_succ y (Fin.cons x b)) rfl
    have h₁ : (contractHead J.toTagged.liftPoint ∘ contractHead H.toTagged.liftPoint)
        (Fin.cons y (Fin.cons x b),o) = contractHead J.toTagged.liftPoint (Fin.cons x b,r') :=
      congrArg (contractHead J.toTagged.liftPoint) h₀
    have h₂ := contractHead_eq_iff J x b r' q
    refine (and_congr_right (fun _ =>
      ⟨fun h => h₂.1 (h₁.symm.trans h), fun h => h₁.trans (h₂.2 h)⟩)).trans ?_
    constructor
    · rintro ⟨ha,rfl,er,el⟩
      have e₁ : contractHead H.toTagged.liftPoint (Fin.cons y (Fin.cons x q.1),o) =
          (Fin.cons x q.1,r) := h₀.trans (Prod.ext rfl er)
      obtain ⟨_,eo,ey⟩ := (contractHead_eq_iff H _ _ _ _).1 e₁
      change o = old at eo
      have ha' : (Fin.cons y (Fin.cons x q.1),old) ∈ A.carrier := eo ▸ ha
      exact ⟨rfl,eo,(positioned (x,y)).2 ⟨(recordedFamily_mem_headHistory J _ _ _).2
        ⟨(J.constant _ _ _ _ (el.trans hl₀.symm)).2 hx₀,el⟩,
        (recordedFamily_mem_headHistory H _ _ _).2 ⟨ha',ey⟩⟩⟩
    · rintro ⟨rfl,rfl,hxy⟩
      obtain ⟨hx,hy⟩ := (positioned (x,y)).1 hxy
      obtain ⟨ha,ey⟩ := (recordedFamily_mem_headHistory H _ _ _).1 hy
      have e₁ := (contractHead_eq_iff H y (Fin.cons x q.1) old (Fin.cons x q.1,r)).2 ⟨rfl,rfl,ey⟩
      exact ⟨ha,rfl,congrArg Prod.snd (h₀.symm.trans e₁),
        ((recordedFamily_mem_headHistory J _ _ _).1 hx).2⟩
  ext a
  let y := a.1 0
  let x := a.1 (Fin.succ 0)
  let b := a.1 ∘ Fin.succ ∘ Fin.succ
  have ea : (Fin.cons y (Fin.cons x b),a.2) = a := by
    refine Prod.ext (funext fun i => ?_) rfl
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  constructor
  · intro ha
    obtain ⟨eb,eo,hxy⟩ := (equivalence y x b a.2).1 (ea ▸ ha)
    refine ⟨(y,x),⟨(x,y),hxy,rfl⟩,?_⟩
    change (Fin.cons y (Fin.cons x q.1),old) = a
    rw [eb,eo] at ea
    exact ea
  · rintro ⟨z,⟨w,hw,rfl⟩,rfl⟩
    exact (equivalence w.2 w.1 q.1 old).2 ⟨rfl,rfl,hw⟩

private abbrev PairTags (a b : ℕ) (I : Type) := HistoryIndex b ⊕ (HistoryIndex a ⊕ I)

private def pairLeadIndex {J₁ J₂ I : Type} (cs₁ : List J₁) (cs₂ : List J₂) :
    PairTags cs₁.length cs₂.length I → PairTags (markedLength cs₁) (markedLength cs₂) I :=
  Sum.map (leadIndex cs₂) (Sum.map (leadIndex cs₁) id)

private def markPairTags {J₁ J₂ I : Type} (cs₁ : List J₁) (cs₂ : List J₂)
    (t : PairTags cs₁.length cs₂.length I → RV0 O) :
    PairTags (markedLength cs₁) (markedLength cs₂) I → RV0 O :=
  Sum.elim (markHistory cs₂ (t ∘ Sum.inl))
    (Sum.elim (markHistory cs₁ (t ∘ Sum.inr ∘ Sum.inl)) (t ∘ Sum.inr ∘ Sum.inr))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem markPairTags_leads {J₁ J₂ I : Type} (cs₁ : List J₁) (cs₂ : List J₂)
    (t : PairTags cs₁.length cs₂.length I → RV0 O) :
    markPairTags cs₁ cs₂ t ∘ pairLeadIndex cs₁ cs₂ = t := by
  funext i
  rcases i with i | (i | i)
  · exact congrFun (markHistory_leads cs₂ (t ∘ Sum.inl)) i
  · exact congrFun (markHistory_leads cs₁ (t ∘ Sum.inr ∘ Sum.inl)) i
  · rfl

private theorem markHistory_mem {I : Type} {T : SortedSubstructure M₀}
    (h1 : rv O 1 ∈ T.carrier .rv) (h2 : rv O 2 ∈ T.carrier .rv)
    (cs : List I) (t : HistoryIndex cs.length → RV0 O)
    (ht : ∀ i, t i ∈ T.carrier .rv) (i : HistoryIndex (markedLength cs)) :
    markHistory cs t i ∈ T.carrier .rv := by
  induction cs with
  | nil => exact ht i
  | cons c cs ih =>
    rcases i with (i | ⟨⟩) | i
    · exact ih (t ∘ Sum.inl) (fun j => ht (.inl j)) i
    · change clause O (t (.inl (lastIndex cs.length))) (t (.inr ())) ∈ T.carrier .rv
      unfold clause
      split <;> assumption
    · exact ht (.inr i)

private theorem markPairTags_base {J₁ J₂ I : Type} (cs₁ : List J₁) (cs₂ : List J₂)
    (h1 : rv O 1 ∈ S.carrier .rv) (h2 : rv O 2 ∈ S.carrier .rv)
    (t : PairTags cs₁.length cs₂.length I → RV0 O) :
    S.adjoinRV (range (markPairTags cs₁ cs₂ t)) = S.adjoinRV (range t) := by
  have old (i) : t i ∈ (S.adjoinRV (range t)).carrier .rv :=
    S.subset_adjoinRV_rv _ (mem_range_self i)
  have h1' := S.subset_adjoinRV (range t) .rv h1
  have h2' := S.subset_adjoinRV (range t) .rv h2
  apply sortedSubstructure_eq_of_carriers
  intro s
  apply Set.Subset.antisymm
  · refine SortedSubstructure.adjoinRV_le (S.subset_adjoinRV _) ?_ s
    rintro _ ⟨i, rfl⟩
    rcases i with i | (i | i)
    · exact markHistory_mem h1' h2' cs₂ _ (fun j => old (.inl j)) i
    · exact markHistory_mem h1' h2' cs₁ _ (fun j => old (.inr (.inl j))) i
    · exact old (.inr (.inr i))
  · apply S.adjoinRV_mono _ s
    rintro _ ⟨i, rfl⟩
    exact ⟨pairLeadIndex cs₁ cs₂ i, congrFun (markPairTags_leads cs₁ cs₂ t) i⟩

/-- **Lemma 5.21**. The positioned heads can be certified with two-cell fibers over the field tail. -/
private theorem exists_certifiedTwoCellHeads (head : HeadPreparationHypotheses O hO.out P S)
    (chart : ChartsAtMixedBases S n) (basePoint : S.carrier .vf)
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1) (A : Fam (n + 2) k) :
    ∃ (H : PseudoContractionHead A) (J : PseudoContractionHead H.toTagged.target),
      TwoHeadCellFibers H.toTagged.liftPoint J.toTagged.liftPoint := by
  classical
  -- Record the original leading term before choosing the first list of centers.
  let initial (a : SortedAssignment Z (MixedVariables (n + 2) A.tags)) (_ : Fin 1) :=
    rv O (a .vf 0)
  have initialGraph : DefinableRelation M₀ S.carrier
      (fun a (r : SortedAssignment Z (RVVariables (Fin 1))) => initial a = r .rv) :=
    positionLabel_rv A
  let A' := A.withRecordedLabels initial initialGraph
  obtain ⟨m₁, terms₁, stable₁, graph₁, _⟩ := uniform_vertical_preparation O hO.out P S
    head.minusOne head.minusOne_realizes head.fieldTerms head.fieldTerms_realize
    (head.saturated _ A'.tags A'.finiteTags) (head.immediate _)
    A'.verticalCarrier A'.verticalCarrier_definable
  let cs₁ := List.ofFn (id : Fin m₁ → Fin m₁)
  let center₁ := centerValues O hO.out P S terms₁
  let H' := headOfPreparation (A := A') center₁ cs₁ graph₁ stable₁
  let H := forgetRecordedHead A initial initialGraph H'
  have hold {x y : K} {b : Fin (n + 1) → K} {a : A.tags → RV0 O}
      (hx : (x,b,a) ∈ A.verticalCarrier)
      (hxy : (H.preparation b).label x = (H.preparation b).label y) : rv O x = rv O y :=
    (congrFun (forgetRecordedHead_preserves A initial initialGraph H' hx hxy).2 0).symm
  obtain ⟨oldLead, oldGraph, oldEval⟩ := exists_headOriginalLead H (fun _ _ _ _ => hold)
  let V := VerticalPairVariables n H.target.tags
  let dom (a : SortedAssignment Z (SumVariables V U)) : Prop :=
    (Fin.cons (a .vf (.inr 0)) (a .vf ∘ Sum.inl ∘ Sum.inr), a .rv ∘ Sum.inl) ∈ H.target.carrier
  let graph (a : SortedAssignment Z (SumVariables (SumVariables V U) U)) : Prop :=
    dom (fun s => a s ∘ Sum.inl) ∧
    H.recordedCenter (Fin.cons (a .vf (.inl (.inr 0))) (a .vf ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr))
      (a .rv ∘ Sum.inl ∘ Sum.inl) = a .vf (.inr 0)
  let rename (s : TCsort) : MixedVariables (n + 1) H.target.tags s → SumVariables V U s :=
    match s with
    | .vf => Fin.cases (.inr 0) (Sum.inl ∘ Sum.inr)
    | .rv => Sum.inl
  have hd : SortedDefinableOver M₀ S.carrier {a | dom a} := by
    apply definable_of_iff (H.target.definable.pullback_relabel rename)
    intro a
    have h : a .vf ∘ rename .vf = Fin.cons (a .vf (.inr 0))
        (a .vf ∘ Sum.inl ∘ Sum.inr) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simp only [mixedTuple, h, Set.mem_ofPred_eq, dom, rename]
  have hg : SortedDefinableOver M₀ S.carrier {a | graph a} := by
    have hC := H.recordedCenter_graph O hO.out P S head.fieldTerms head.minusOne
      head.minusOne_realizes head.fieldTerms_realize
    unfold DefinableRelation at hC
    apply definable_of_iff (hC.pullback_relabel (fun s => Sum.map (rename s) id))
    intro a
    have h : a .vf ∘ Sum.inl ∘ rename .vf = Fin.cons (a .vf (.inl (.inr 0)))
        (a .vf ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    change ((a .vf ∘ Sum.inl ∘ rename .vf, a .rv ∘ Sum.inl ∘ Sum.inl) ∈ H.target.carrier ∧
      H.recordedCenter (a .vf ∘ Sum.inl ∘ rename .vf) (a .rv ∘ Sum.inl ∘ Sum.inl) =
        a .vf (.inr 0)) ↔ graph a
    rw [h]
    rfl
  let position (p : SortedAssignment Z V) (x : K) :=
    H.recordedCenter (Fin.cons x (p .vf ∘ Sum.inr)) (p .rv)
  have ge (p : SortedAssignment Z V) (x y : fieldAssignment 1 Z)
      (hx : appendAssignments p x ∈ {a | dom a}) :
      appendAssignments (appendAssignments p x) y ∈ {a | graph a} ↔ position p (x .vf 0) = y .vf 0 :=
    and_iff_right hx
  obtain ⟨l, label, labelGraph, leaf⟩ :=
    existsPositioningLeafLabel head (chart H.target.tags H.target.finiteTags)
      (head.saturated n H.target.tags H.target.finiteTags) he small _ _ hd hg position ge
  let chooseParam (b : Fin n → K) (r : H.target.tags → RV0 O) : SortedAssignment Z V
    | .vf => Sum.elim (fun _ => basePoint.val) b
    | .rv => r
  let baseCode (a : SortedAssignment Z (MixedVariables (n + 1) H.target.tags)) :=
    label (appendAssignments (chooseParam (a .vf ∘ Fin.succ) (a .rv))
      (fieldTupleAssignment (fun _ => a .vf 0)))
  have baseGraph : DefinableRelation M₀ S.carrier
      (fun a (r : SortedAssignment Z (RVVariables (Fin l))) => baseCode a = r .rv) :=
    positionLabel_pullback basePoint label labelGraph
  let secondCode (a : SortedAssignment Z (MixedVariables (n + 1) H.target.tags)) :
      (Fin 1 ⊕ (Fin 1 ⊕ Fin l)) → RV0 O :=
    Sum.elim (fun _ => rv O (a .vf 0)) (Sum.elim (oldLead a) (baseCode a))
  have secondGraph : DefinableRelation M₀ S.carrier
      (fun a (r : SortedAssignment Z (RVVariables (Fin 1 ⊕ (Fin 1 ⊕ Fin l)))) =>
        secondCode a = r .rv) :=
    positionLabel_join (positionLabel_rv H.target) (positionLabel_join oldGraph baseGraph)
  -- The second list preserves both original leading terms and the positioning leaf.
  let B' := H.target.withRecordedLabels secondCode secondGraph
  obtain ⟨m₂, terms₂, stable₂, graph₂, _⟩ := uniform_vertical_preparation O hO.out P S
    head.minusOne head.minusOne_realizes head.fieldTerms head.fieldTerms_realize
    (head.saturated _ B'.tags B'.finiteTags) (head.immediate _)
    B'.verticalCarrier B'.verticalCarrier_definable
  let cs₂ := List.ofFn (id : Fin m₂ → Fin m₂)
  let center₂ := centerValues O hO.out P S terms₂
  let J' := headOfPreparation (A := B') center₂ cs₂ graph₂ stable₂
  let J := forgetRecordedHead H.target secondCode secondGraph J'
  have geom : ∀ (b : Fin n → K) (q : J.target.tags → RV0 O) (x₀ : K),
        (x₀, b, q ∘ Sum.inr) ∈ H.target.verticalCarrier →
        let D := (J.preparation b).label ⁻¹' {(J.preparation b).label x₀}
        let f (x : K) := H.recordedCenter (Fin.cons x b) (q ∘ Sum.inr)
        let t := q (.inr (.inl (lastIndex H.length)))
        (∃ u v, positionedCell O D f t ⊆ (rv O ⁻¹' {u}) ×ˢ (rv O ⁻¹' {v})) ∧
        ((∃ a, D = {a}) ∨ ∃ c r, r ≠ 0 ∧ D = openDisc O c r ∧
          ((∀ a ∈ D, ∀ b ∈ D, f a = f b) ∨ ∃ d s u, s ≠ 0 ∧
            f '' D = openDisc O d s ∧ RVAffineOn O D f u)) := by
    intro b q x₀ hx₀ D f t
    let r := q ∘ Sum.inr
    let a (x : K) := mixedAssignment (Fin.cons x b) r
    have keep (x : K) (hx : x ∈ D) :
        (x,b,r) ∈ H.target.verticalCarrier ∧ secondCode (a x) = secondCode (a x₀) :=
      forgetRecordedHead_preserves H.target secondCode secondGraph J' hx₀ hx.symm
    have pp (z : K × K) (hz : z ∈ positionedCell O D f t) :
        (z.2, Fin.cons z.1 b, r) ∈ H.recordedFamily.verticalCarrier :=
      (H.recordedFamily_position _ _ _).2 ⟨(keep _ hz.1).1,hz.2⟩
    refine ⟨⟨rv O x₀, oldLead (a x₀) 0, fun z hz => ?_⟩, ?_⟩
    · have eq := (keep _ hz.1).2
      exact ⟨congrFun eq (.inl 0), (oldEval _ _ _ (pp z hz)).symm.trans
        (congrFun eq (.inr (.inl 0)))⟩
    · let p := chooseParam b r
      have hx : appendAssignments p (fieldTupleAssignment (fun _ => x₀)) ∈ {a | dom a} := hx₀
      obtain hleaf := leaf p x₀ hx
      apply restrict_affine_leaf O (P := J.preparation b) (x := x₀) (f := f) hleaf
      intro x hx
      exact ⟨(keep _ hx).1, funext fun i => congrFun (keep _ hx).2 (.inr (.inr i))⟩

  -- The second preparation reads the original first history in the marked target.
  let Hm := markPrescribedHead head A center₁ cs₁ graph₁ H.constant
    (fun _ => rfl) (centerValues_mem head terms₁)
  let projectH : H.target.tags → Hm.toTagged.target.tags := Sum.map (leadIndex cs₁) id
  have firstCarrier (b : Fin (n + 1) → K) (r : Hm.toTagged.target.tags → RV0 O) :
      (b,r) ∈ Hm.toTagged.target.carrier ↔
        (b,r ∘ projectH) ∈ H.target.carrier ∧ hasClauses cs₁ (r ∘ Sum.inl) := by
    change (∃ x, (x,b,r ∘ Sum.inr) ∈ A.verticalCarrier ∧
        markLabels cs₁ ((H.preparation b).label x) = decodeHistory O _ (r ∘ Sum.inl)) ↔
      (∃ x, (x,b,r ∘ Sum.inr) ∈ A.verticalCarrier ∧
        (H.preparation b).label x = decodeHistory O _ (r ∘ Sum.inl ∘ leadIndex cs₁)) ∧
        hasClauses cs₁ (r ∘ Sum.inl)
    constructor
    · rintro ⟨x,hx,hl⟩
      obtain ⟨hlead,hclauses⟩ := (markLabels_eq_decode cs₁ _ _).1 hl
      exact ⟨⟨x,hx,hlead⟩,hclauses⟩
    · rintro ⟨⟨x,hx,hl⟩,hclauses⟩
      exact ⟨x,hx,(markLabels_eq_decode cs₁ _ _).2 ⟨hl,hclauses⟩⟩
  have secondStable (b : Fin n → K) (x y : K)
      (t : Hm.toTagged.target.tags → RV0 O)
      (eq : (J.preparation b).label x = (J.preparation b).label y) :
      ((x,b,t) ∈ Hm.toTagged.target.verticalCarrier ↔
        (y,b,t) ∈ Hm.toTagged.target.verticalCarrier) := by
    change ((Fin.cons x b,t) ∈ Hm.toTagged.target.carrier ↔
      (Fin.cons y b,t) ∈ Hm.toTagged.target.carrier)
    rw [firstCarrier (Fin.cons x b) t, firstCarrier (Fin.cons y b) t]
    exact and_congr_left' (J.constant b x y (t ∘ projectH) eq)
  let Jm := markPrescribedHead head Hm.toTagged.target center₂ cs₂ graph₂ secondStable
    (fun _ => rfl) (centerValues_mem head terms₂)
  let oldMap := contractHead J.toTagged.liftPoint ∘ contractHead H.toTagged.liftPoint
  let newMap := contractHead Jm.toTagged.liftPoint ∘ contractHead Hm.toTagged.liftPoint
  let extend (q : Pt n J.toTagged.target.tags) : Pt n Jm.toTagged.target.tags :=
    (q.1, markPairTags cs₁ cs₂ q.2)
  have extend_injective : Function.Injective extend := by
    intro q r h
    refine Prod.ext (congrArg (fun p : Pt n Jm.toTagged.target.tags => p.1) h) ?_
    have ht := congrArg (fun p : Pt n Jm.toTagged.target.tags =>
      p.2 ∘ pairLeadIndex cs₁ cs₂) h
    change markPairTags cs₁ cs₂ q.2 ∘ pairLeadIndex cs₁ cs₂ =
      markPairTags cs₁ cs₂ r.2 ∘ pairLeadIndex cs₁ cs₂ at ht
    exact (markPairTags_leads cs₁ cs₂ q.2).symm.trans (ht.trans (markPairTags_leads cs₁ cs₂ r.2))
  have marked (p : Pt (n + 2) A.tags) : newMap p = extend (oldMap p) := by
    refine Prod.ext rfl ?_
    simp only [newMap, oldMap, extend, Function.comp_apply, contractHead,
      TaggedHeadContractionData.liftPoint, Fin.cons_comp_succ,
      Hm, Jm, markPrescribedHead, markedPreparation, UnaryPreparation.map,
      markLabels, encode_decode_history]
    rfl
  have oldImage : oldMap '' A.carrier = J.toTagged.target.carrier :=
    (Set.image_comp _ _ _).trans
      ((congrArg (Set.image (contractHead J.toTagged.liftPoint))
        (ContractionHead.pseudo H.toTagged).image_contractHead.2).trans
        (ContractionHead.pseudo J.toTagged).image_contractHead.2)
  have newImage : newMap '' A.carrier = Jm.toTagged.target.carrier :=
    (Set.image_comp _ _ _).trans
      ((congrArg (Set.image (contractHead Jm.toTagged.liftPoint))
        (ContractionHead.pseudo Hm.toTagged).image_contractHead.2).trans
        (ContractionHead.pseudo Jm.toTagged).image_contractHead.2)
  obtain ⟨_, _, h1, h2⟩ := simultaneous_constants head.fieldTerms head.minusOne
    head.minusOne_realizes head.fieldTerms_realize (S := S)
  refine ⟨Hm, Jm, fun q hq => ?_⟩
  obtain ⟨p, hp, rfl⟩ := newImage.symm ▸ hq
  change ∃ cell old, IsTwoCell (((M₀).termGenerated
      (centerAssignment O hO.out P S (newMap p).1)).adjoinRV (range (newMap p).2)) cell ∧
      A.carrier ∩ newMap ⁻¹' {newMap p} =
        (fun z : K × K => (Fin.cons z.1 (Fin.cons z.2 (newMap p).1), old)) '' cell
  rw [marked]
  obtain ⟨cell, old, hc, hf⟩ :=
    twoHeadCellFibers_of_positioning head H J geom (oldMap p) (oldImage ▸ mem_image_of_mem _ hp)
  let B := (M₀).termGenerated (centerAssignment O hO.out P S (oldMap p).1)
  have hbase : B.adjoinRV (range (extend (oldMap p)).2) =
      B.adjoinRV (range (oldMap p).2) :=
    markPairTags_base cs₁ cs₂ (S := B)
      ⟨SortedTerm.var (.inl ⟨_, h1⟩), rfl⟩
      ⟨SortedTerm.var (.inl ⟨_, h2⟩), rfl⟩ _
  refine ⟨cell, old, hbase.symm ▸ hc, ?_⟩
  change A.carrier ∩ oldMap ⁻¹' {oldMap p} = _ at hf
  change A.carrier ∩ newMap ⁻¹' {extend (oldMap p)} = _
  rw [← hf]
  ext r
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, marked,
    extend_injective.eq_iff]

/-- **Lemma 5.21**. A pseudo standard contraction with special covariant chains on its
unary fibers and two-cells as its terminal plane fibers. -/
theorem ContractionPair.lemma_5_21_paper {m : ℕ} {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (chart : ChartsAtMixedBases S 0) (A : ContractionPair S 2 m 0) :
    ∃ (σ : Equiv.Perm (Fin 2)) (C : PaperStandardContraction A.graphFamily σ),
      ∀ s ∈ C.val.terminalObject.carrier, IsTwoCell (S.adjoinRV (range s)) (C.val.planeFiber s) := by
  let instTopology := Preorder.topology K
  obtain ⟨eps, he, small⟩ := Icov.section2.nontrivial
  have base : head.minusOne.realize (Empty.elim : Empty → K) ∈
      vfReductOfSortedSubstructure O hO.out P S :=
    FirstOrder.Language.Term.realize_mem _ _ (fun i => i.elim)
  obtain ⟨H, J, cells⟩ := exists_certifiedTwoCellHeads head chart ⟨_, base⟩ he small
    (A.graphFamily.permuteVF order12)
  refine ⟨order12, PaperStandardContraction.ofRun A.graphFamily_headStart
    (.next H (.next J (.done J.toTagged.target))), ?_⟩
  exact StandardContraction.isTwoCell_planeFiber_ofTwoHeadCellFibers
    (kind := .pseudo) A.graphFamily_headStart (fun h => nomatch h) (.pseudo H.toTagged) (.pseudo J.toTagged) cells

/-- **Remark after Lemma 5.21**. Two consecutive certified heads at the indicated stage
have two-cell fibers with the complementary field tuple and accumulated tags fixed. -/
inductive PaperContractionRun.HasTwoCellFibersAt :
    ℕ → {v k d : ℕ} → {A : Fam v k} → {T : Fam 0 d} →
      {f : Pt v A.tags → Pt v T.tags} → PaperContractionRun A T f → Prop
  | here {n k d : ℕ} {A : Fam (n + 2) k} {T : Fam 0 d}
      (first : PseudoContractionHead A) (second : PseudoContractionHead first.toTagged.target)
      (cells : TwoHeadCellFibers first.toTagged.liftPoint second.toTagged.liftPoint)
      {h : Pt n second.toTagged.target.tags → Pt n T.tags}
      (tail : PaperContractionRun second.toTagged.target T h) :
      HasTwoCellFibersAt 0 (.next first (.next second tail))
  | next {j v k d : ℕ} {A : Fam (v + 1) k} {T : Fam 0 d}
      (head : PseudoContractionHead A)
      {g : Pt v head.toTagged.target.tags → Pt v T.tags}
      {tail : PaperContractionRun head.toTagged.target T g}
      (cells : HasTwoCellFibersAt j tail) : HasTwoCellFibersAt (j + 1) (.next head tail)

private theorem PaperContractionRun.HasTwoCellFibersAt.toTwoCellFiberRun
    {j v k d : ℕ} {A : Fam v k} {T : Fam 0 d} {f : Pt v A.tags → Pt v T.tags}
    {run : PaperContractionRun A T f} (cells : run.HasTwoCellFibersAt j) :
    TwoCellFiberRun .pseudo j A T f := by
  induction cells with
  | here first second cells tail => exact .here (.pseudo first.toTagged) (.pseudo second.toTagged) cells tail.toRun
  | next head _ ih => exact .next (.pseudo head.toTagged) ih

/-- **Remark after Lemma 5.21**. A pseudo standard contraction with certified heads can
have two-cell fibers at any designated consecutive pair of heads. -/
private theorem exists_certifiedTwoCellFiberRun {m : ℕ} {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (chart : ChartsAtMixedBases S n) (before : ℕ) (A : ContractionPair S (n + 2 + before) m 0) :
    ∃ (σ : Equiv.Perm (Fin (n + 2 + before))) (C : PaperStandardContraction A.graphFamily σ),
      C.property.run.HasTwoCellFibersAt before := by
  let instTopology := Preorder.topology K
  obtain ⟨eps, he, small⟩ := Icov.section2.nontrivial
  have base : head.minusOne.realize (Empty.elim : Empty → K) ∈
      vfReductOfSortedSubstructure O hO.out P S :=
    FirstOrder.Language.Term.realize_mem _ _ (fun i => i.elim)
  have build (j : ℕ) {k' : ℕ} (X : Fam (n + 2 + j) k') :
      ∃ (d : ℕ) (T : Fam 0 d) (f : Pt (n + 2 + j) X.tags → Pt (n + 2 + j) T.tags)
        (run : PaperContractionRun X T f), run.HasTwoCellFibersAt j := by
    induction j generalizing k' with
    | zero =>
      obtain ⟨H, J, cells⟩ := exists_certifiedTwoCellHeads head chart ⟨_, base⟩ he small X
      obtain ⟨T, f, tail⟩ := PaperContractionRun.exists_run head J.toTagged.target
      exact ⟨_, T, _, .next H (.next J tail), .here H J cells tail⟩
    | succ j ih =>
      obtain ⟨H⟩ := PseudoContractionHead.exists_of_preparation head X
      obtain ⟨d, T, g, tail, cells⟩ := ih H.toTagged.target
      exact ⟨d, T, _, .next H tail, .next H cells⟩
  let σ : Equiv.Perm (Fin (n + 2 + before)) := Equiv.refl _
  obtain ⟨d, T, f, run, cells⟩ := build before (A.graphFamily.permuteVF σ)
  obtain rfl : 0 + (n + 2 + before) = d := run.toRun.selected_count
  exact ⟨σ, PaperStandardContraction.ofRun A.graphFamily_headStart run, cells⟩

/-- **Remark after Lemma 5.21**. The fiberwise two-cell run is realized by a pseudo
standard contraction with certified heads. -/
theorem ContractionPair.remark_5_21_paper {m : ℕ} {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (chart : ChartsAtMixedBases S n) (before : ℕ) (A : ContractionPair S (n + 2 + before) m 0) :
    ∃ (σ : Equiv.Perm (Fin (n + 2 + before))) (C : PaperStandardContraction A.graphFamily σ),
      TwoCellFiberRun .pseudo before (A.graphFamily.permuteVF σ) C.val.terminal C.val.lift := by
  obtain ⟨σ, C, cells⟩ := exists_certifiedTwoCellFiberRun Icov head chart before A
  exact ⟨σ, C, cells.toTwoCellFiberRun⟩

end IntegrationTCVF.Section5

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section5 IntegrationTCVF.Section2
  FirstOrder Set

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {T : L.Theory} [T.IsUniversal]
  {Tv : (convexLanguage L).Theory} {powerGraph : E → L.Formula (Fin 2)}

/-- Over an admissible base, a planar pair admits a certified pseudo standard contraction
with two-cells as its terminal plane fibers. -/
theorem TCVFModel.lemma_5_21_paper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {m : ℕ} (A : ContractionPair S 2 m 0),
      ∃ (σ : Equiv.Perm (Fin 2)) (C : PaperStandardContraction A.graphFamily σ),
        ∀ s ∈ C.val.terminalObject.carrier, IsTwoCell (S.adjoinRV (range s)) (C.val.planeFiber s) := by
  let instField := M.d.field
  let instOrder := M.d.order
  let instRing := M.d.orderedRing
  let instStructure := M.d.languageStructure
  let instResidueStructure := M.d.residueStructure
  let instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS m A
  let prep := M.preparationInputs hS
  obtain ⟨t, ht⟩ := prep.minusOne
  obtain ⟨f, hf⟩ := prep.fieldTerms
  let head : HeadPreparationHypotheses (L := L) M.d.ring M.d.convex M.d.rvPowers.pow S :=
    ⟨t, ht, f, hf, prep.sat, prep.immediate⟩
  exact ContractionPair.lemma_5_21_paper M.toPaperModel.covarianceInputs head
    (M.chartsAtMixedBases hS 0) A

/-- **Remark after Lemma 5.21**. Over an admissible base, any designated consecutive pair
of certified pseudo heads can have two-cell fibers. -/
theorem TCVFModel.remark_5_21_paper_hasTwoCellFibersAt (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {n m : ℕ} (before : ℕ) (A : ContractionPair S (n + 2 + before) m 0),
      ∃ (σ : Equiv.Perm (Fin (n + 2 + before))) (C : PaperStandardContraction A.graphFamily σ),
        C.property.run.HasTwoCellFibersAt before := by
  let instField := M.d.field
  let instOrder := M.d.order
  let instRing := M.d.orderedRing
  let instStructure := M.d.languageStructure
  let instResidueStructure := M.d.residueStructure
  let instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n m before A
  let C := M.context hS
  let prep := C.base.prep
  obtain ⟨t, ht⟩ := prep.minusOne
  obtain ⟨f, hf⟩ := prep.fieldTerms
  let head : HeadPreparationHypotheses (L := L) M.d.ring M.d.convex M.d.rvPowers.pow S :=
    ⟨t, ht, f, hf, prep.sat, prep.immediate⟩
  exact exists_certifiedTwoCellFiberRun C.cov head
    (M.chartsAtMixedBases hS n) before A

/-- **Remark after Lemma 5.21**. Over an admissible base, any designated consecutive pair
of certified pseudo heads can have two-cell fibers. -/
theorem TCVFModel.remark_5_21_paper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {n m : ℕ} (before : ℕ) (A : ContractionPair S (n + 2 + before) m 0),
      ∃ (σ : Equiv.Perm (Fin (n + 2 + before))) (C : PaperStandardContraction A.graphFamily σ),
        TwoCellFiberRun .pseudo before (A.graphFamily.permuteVF σ) C.val.terminal C.val.lift := by
  let instField := M.d.field
  let instOrder := M.d.order
  let instRing := M.d.orderedRing
  let instStructure := M.d.languageStructure
  let instResidueStructure := M.d.residueStructure
  let instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n m before A
  obtain ⟨σ, C, cells⟩ := M.remark_5_21_paper_hasTwoCellFibersAt hS before A
  exact ⟨σ, C, cells.toTwoCellFiberRun⟩

end IntegrationTCVF.Section5

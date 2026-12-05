module

public import Section5.FieldArityPreparation
public import Section5.SpecialBlowupLength
import Section5.SpecialPrefixGraphs
import all Section5.SpecialHeadPreparation

/-!
# Definable steps in the field-arity preparation

The successor preparation first applies a tail chain, then prepares the
head coordinate using the transported centres, and finally applies another
tail chain. Each head translation has a definable graph read from two
successive prefixes. Regularizations retain enough tags to recover the
previous RV tuple.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section5 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "X" => CanonicalSort O

/-- Reading leading terms and existing RV coordinates gives a definable map. -/
private theorem regularizeBy_definable {S : SortedSubstructure M₀} {n : ℕ} {I J : Type}
    [Finite J] (source : J → Fin n ⊕ I) :
    PointMapDefinable M₀ S (regularizeBy O source) := by
  let V := SumVariables (MixedVariables n I) (MixedVariables n J)
  have hVF := SortedDefinableOver.iInter (fun i : Fin n =>
    SortedDefinableOver.coordinate_eq (M := M₀) (A := S.carrier) (Var := V)
      .vf (.inl i) (.inr i))
  have hRV (j : J) : SortedDefinableOver M₀ S.carrier
      {a : SortedAssignment X V | a .rv (.inr j) =
        Sum.elim (rv O ∘ a .vf ∘ Sum.inl) (a .rv ∘ Sum.inl) (source j)} := by
    cases h : source j with
    | inl i =>
      simpa only [h, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
        eval_rvOfVF O hO.out P, SortedTerm.realize] using
        (SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier) (Var := V)
          .rv (.inr j) (rvOfVF (.var (.inr (.inl i)))))
    | inr i =>
      simpa only [h, Sum.elim_inr, Function.comp_apply] using
        (SortedDefinableOver.coordinate_eq (M := M₀) (A := S.carrier) (Var := V)
          .rv (.inr j) (.inl i))
  unfold PointMapDefinable DefinableRelation
  convert hVF.inter (SortedDefinableOver.iInter hRV) using 1
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · intro h
    exact ⟨fun i => congrFun (congrArg Prod.fst h) i,
      fun j => (congrFun (congrArg Prod.snd h) j).symm⟩
  · rintro ⟨hf, hr⟩
    exact Prod.ext (funext hf) (funext fun j => (hr j).symm)

/-- The image of a definable set of prepared points under a definable map is definable. -/
private theorem pointMap_image_definable {S : SortedSubstructure M₀} {m n : ℕ} {I J : Type}
    [Finite I] {B : Set (PreparationPoint O (Fin m) I)}
    {f : PreparationPoint O (Fin m) I → PreparationPoint O (Fin n) J}
    (hf : PointMapDefinable M₀ S f)
    (defB : SortedDefinableOver M₀ S.carrier
      {a : SortedAssignment X (MixedVariables m I) | mixedTuple a ∈ B}) :
    SortedDefinableOver M₀ S.carrier
      {a : SortedAssignment X (MixedVariables n J) | mixedTuple a ∈ f '' B} := by
  unfold PointMapDefinable at hf
  convert hf.image defB using 1
  ext a
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨x, rfl⟩ := mixedTuple_surjective p
    exact ⟨x, hp, he⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨mixedTuple x, hx, he⟩

/-- Restrict a definable chain to a definable subset, keeping its length and definable image. -/
theorem definableSpecialChain_restrict {S : SortedSubstructure M₀} {n len : ℕ}
    {I J : Type} [finiteI : Finite I] {A B : Set (PreparationPoint O (Fin n) I)}
    {f : PreparationPoint O (Fin n) I → PreparationPoint O (Fin n) J}
    (h : DefinableSpecialChainOfLength O hO.out P S n len A f) (hB : B ⊆ A)
    (defB : SortedDefinableOver M₀ S.carrier
      {a : SortedAssignment X (MixedVariables n I) | mixedTuple a ∈ B}) :
    DefinableSpecialChainOfLength O hO.out P S n len B f ∧
      Finite J ∧ SortedDefinableOver M₀ S.carrier
        {a : SortedAssignment X (MixedVariables n J) | mixedTuple a ∈ f '' B} := by
  revert finiteI
  induction h with
  | id =>
    intro finiteI
    exact ⟨.id B, inferInstance, by simpa only [Set.image_id] using defB⟩
  | translation A C valid graph =>
    intro finiteI
    have graphB : TranslationGraph (S := S) B C :=
      (graph.inter_left defB).congr fun a b =>
        ⟨fun ⟨⟨_, he⟩, hb⟩ => ⟨hb, he⟩,
          fun ⟨hb, he⟩ => ⟨⟨hB hb, he⟩, hb⟩⟩
    exact ⟨.translation B C (fun p hp => valid p (Set.image_mono hB hp)) graphB,
      inferInstance, graphB.image_definable⟩
  | regularization A source finite recover =>
    intro finiteI
    exact ⟨.regularization B source finite (fun a ha b hb => recover a (hB ha) b (hB hb)),
      finite, pointMap_image_definable (regularizeBy_definable source) defB⟩
  | append _ _ ihf ihg =>
    intro finiteI
    obtain ⟨hf, hfin, hdf⟩ := ihf hB defB
    obtain ⟨hg, hgfin, hdg⟩ := ihg (Set.image_mono hB) hdf
    exact ⟨.append hf hg, hgfin, by simpa only [Set.image_comp] using hdg⟩
  | congr _ he ih =>
    intro finiteI
    obtain ⟨hf, hfin, hdf⟩ := ih hB defB
    have he' := he.mono hB
    exact ⟨.congr hf he', hfin, by rwa [← he'.image_eq]⟩

/-- The preparation hull of a definable set of prepared points is definable. -/
theorem preparationHull_definable {S : SortedSubstructure M₀} {n : ℕ} {I : Type}
    [Finite I] {B : Set (PreparationPoint O (Fin n) I)}
    (defB : SortedDefinableOver M₀ S.carrier
      {a : SortedAssignment X (MixedVariables n I) | mixedTuple a ∈ B}) :
    SortedDefinableOver M₀ S.carrier
      {a : SortedAssignment X (MixedVariables n I) | mixedTuple a ∈ preparationHull O B} := by
  have R := packPullbackLabel_definable hO.out P S (n := n) (I := I)
  convert R.preimage (R.image defB) using 1
  ext a
  constructor
  · rintro ⟨b, hb, he⟩
    obtain ⟨x, rfl⟩ := mixedTuple_surjective b
    let y : SortedAssignment X (RVVariables (Fin n ⊕ I))
      | .vf => PEmpty.elim
      | .rv => packPullbackLabel (mixedTuple x)
    refine ⟨y, ⟨x, hb, rfl⟩, ?_⟩
    exact congrArg (fun p : (Fin n → RV0 O) × (I → RV0 O) => Sum.elim p.1 p.2) he.symm
  · rintro ⟨_, ⟨b, hb, hby⟩, hay⟩
    have he := hby.trans hay.symm
    exact ⟨mixedTuple b, hb, Prod.ext (funext fun i => congrFun he (.inl i))
      (funext fun i => congrFun he (.inr i))⟩

private theorem translationGraph_liftTail {S : SortedSubstructure M₀} {n : ℕ} {I : Type}
    {A : Set (PreparationPoint O (Fin n) I)} {C : CoordinatePreparation O (Fin n) I}
    (h : TranslationGraph (S := S) A C) :
    TranslationGraph (S := S) (tailPoint ⁻¹' A) C.liftTail := by
  let V := SumVariables (MixedVariables (n + 1) I) (MixedVariables (n + 1) (Option I))
  let rename : ∀ s, SumVariables (MixedVariables n I) (MixedVariables n (Option I)) s → V s
    | .vf => Sum.map Fin.succ Fin.succ
    | .rv => id
  unfold TranslationGraph DefinableRelation at h ⊢
  have hhead := SortedDefinableOver.coordinate_eq (M := M₀) (A := S.carrier) (Var := V)
    .vf (.inl 0) (.inr 0)
  convert (h.pullback_relabel rename).inter hhead using 1
  ext a
  let b : PreparationPoint O (Fin (n + 1)) I := (a .vf ∘ Sum.inl, a .rv ∘ Sum.inl)
  let c : PreparationPoint O (Fin (n + 1)) (Option I) := (a .vf ∘ Sum.inr, a .rv ∘ Sum.inr)
  change (tailPoint b ∈ A ∧ C.liftTail.map b = c) ↔
    (tailPoint b ∈ A ∧ C.map (tailPoint b) = tailPoint c) ∧ b.1 0 = c.1 0
  rw [C.liftTail_map]
  constructor
  · rintro ⟨hb, hc⟩
    exact ⟨⟨hb, congrArg tailPoint hc⟩, congrFun (congrArg Prod.fst hc) 0⟩
  · rintro ⟨⟨hb, hc⟩, hzero⟩
    have htags : (C.map (tailPoint b)).2 = (tailPoint c).2 := congrArg Prod.snd hc
    have htail : (C.map (tailPoint b)).1 = (tailPoint c).1 := congrArg Prod.fst hc
    refine ⟨hb, Prod.ext ?_ htags⟩
    funext i
    exact Fin.cases hzero (congrFun htail) i

/-- Replay a definable special chain while keeping the first field coordinate fixed. -/
private theorem definableSpecialChain_liftTail {S : SortedSubstructure M₀}
    {n len : ℕ} {I J : Type}
    {A : Set (PreparationPoint O (Fin n) I)}
    {f : PreparationPoint O (Fin n) I → PreparationPoint O (Fin n) J}
    (h : DefinableSpecialChainOfLength O hO.out P S n len A f) :
    DefinableSpecialChainOfLength O hO.out P S (n + 1) len (tailPoint ⁻¹' A)
      (liftTailMap f) := by
  induction h with
  | id A =>
    exact .congr (.id _) (fun p _ => (joinHead_separate p).symm)
  | translation A C valid graph =>
    exact .congr (.translation _ C.liftTail (C.liftTail_valid A valid)
      (translationGraph_liftTail graph)) (fun p _ => C.liftTail_map p)
  | regularization A source finite recover =>
    let projected := Sum.map Fin.succ _root_.id ∘ source
    have eq (p) : regularizeBy O projected p = liftTailMap (regularizeBy O source) p := by
      refine Prod.ext ?_ ?_
      · change p.1 = Fin.cons (p.1 0) (p.1 ∘ Fin.succ)
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      · funext i
        change Sum.elim (rv O ∘ p.1) p.2 (Sum.map Fin.succ _root_.id (source i)) =
          Sum.elim (rv O ∘ p.1 ∘ Fin.succ) p.2 (source i)
        cases source i <;> rfl
    have hrec a (ha : a ∈ tailPoint ⁻¹' A) b (hb : b ∈ tailPoint ⁻¹' A)
        (he : preparationLabel (regularizeBy O projected a) =
          preparationLabel (regularizeBy O projected b)) : a.2 = b.2 := by
      rw [eq, eq] at he
      exact recover _ ha _ hb (tailPoint_label_eq _ _ he)
    exact .congr (.regularization _ projected finite hrec) (fun p _ => eq p)
  | @append _ _ _ _ _ A f _ _ _ ihf ihg =>
    exact .congr (.append ihf ((image_liftTailMap f A).symm ▸ ihg)) (fun _ _ => rfl)
  | congr hf he ih =>
    apply ih.congr
    intro p hp
    exact congrArg (fun a => joinHead (a, p.1 0)) (he hp)

/-- The translation between two successive head prefixes has a definable graph. Its field
output is read from the next prefix, while its RV output is read entirely from its input. -/
private theorem translationGraph_headStage {S : SortedSubstructure M₀}
    {n : ℕ} {I J C : Type} [Finite I] [Finite J]
    (centers : PreparationPoint O (Fin n) J → Option C → K)
    (hzero : ∀ b, centers b none = 0)
    (stable : ∀ b b', preparationLabel b = preparationLabel b' → ∀ i j,
      rv O (centers b i - centers b j) = rv O (centers b' i - centers b' j))
    (f : PreparationPoint O (Fin (n + 1)) I → PreparationPoint O (Fin (n + 1)) J)
    (cs : List C) (i : C)
    (hprev : PointMapDefinable M₀ S (headFamilyMap centers cs ∘ f))
    (hnext : PointMapDefinable M₀ S (headFamilyMap centers (i :: cs) ∘ f)) :
    TranslationGraph (S := S) (headFamilyMap centers cs '' (f '' univ))
      (headStage centers cs i) := by
  let U := MixedVariables (n + 1) (J ⊕ HistoryIndex cs.length)
  let V := MixedVariables (n + 1) (Option (J ⊕ HistoryIndex cs.length))
  let W := MixedVariables (n + 1) (J ⊕ HistoryIndex (i :: cs).length)
  let T := SumVariables (SumVariables U V) W
  let keep (s : TCsort) : SumVariables U W s → T s :=
    Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let x : SortedTerm L E (WithBase S.carrier T) .vf := .var (.inr (.inl (.inl 0)))
  have transition := hprev.prefixTransition hnext
  unfold DefinableRelation at transition
  have field := SortedDefinableOver.iInter (fun j : Fin (n + 1) =>
    SortedDefinableOver.coordinate_eq (M := M₀) (A := S.carrier) (Var := T)
      .vf (.inr j) (.inl (.inr j)))
  have aux := SortedDefinableOver.iInter (fun j : J ⊕ HistoryIndex cs.length =>
    SortedDefinableOver.coordinate_eq (M := M₀) (A := S.carrier) (Var := T)
      .rv (.inl (.inl j)) (.inl (.inr (some j))))
  have lead := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier) (Var := T)
    .rv (.inl (.inr none)) (rvOfVF x)
  unfold TranslationGraph DefinableRelation
  convert definable_project_mixed
    ((transition.pullback_relabel keep).inter (field.inter (aux.inter lead))) using 1
  ext a
  let p : PreparationPoint O (Fin (n + 1)) (J ⊕ HistoryIndex cs.length) :=
    (a .vf ∘ Sum.inl, a .rv ∘ Sum.inl)
  let q : PreparationPoint O (Fin (n + 1)) (Option (J ⊕ HistoryIndex cs.length)) :=
    (a .vf ∘ Sum.inr, a .rv ∘ Sum.inr)
  let prev := headFamilyMap centers cs ∘ f
  let next := headFamilyMap centers (i :: cs) ∘ f
  let stage := headStage centers cs i
  have move (r) : (stage.map (prev r)).1 = (next r).1 :=
    congrArg Prod.fst (headStage_agrees centers hzero stable cs i (f r))
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
    eval_rvOfVF O hO.out P]
  change (p ∈ headFamilyMap centers cs '' (f '' univ) ∧ stage.map p = q) ↔
    ∃ v : SortedAssignment X W, (∃ r, prev r = p ∧ next r = mixedTuple v) ∧
      (∀ j, v .vf j = q.1 j) ∧ (∀ j, p.2 j = q.2 (some j)) ∧
      q.2 none = rv O (p.1 0)
  constructor
  · rintro ⟨⟨_, ⟨r, _, rfl⟩, hp⟩, hq⟩
    obtain ⟨v, hv⟩ := mixedTuple_surjective (next r)
    refine ⟨v, ⟨r, hp, hv.symm⟩, ?_, ?_, ?_⟩
    · intro j
      have hfield : v .vf = q.1 := calc
        v .vf = (next r).1 := congrArg Prod.fst hv
        _ = (stage.map (prev r)).1 := (move r).symm
        _ = q.1 := congrArg Prod.fst ((congrArg stage.map hp).trans hq)
      exact congrFun hfield j
    · intro j
      exact (stage.old_aux p j).symm.trans (congrFun (congrArg Prod.snd hq) (some j))
    · exact (congrFun (congrArg Prod.snd hq) none).symm.trans (stage.old_lead p)
  · rintro ⟨v, ⟨r, hp, hv⟩, hfield, haux, hlead⟩
    refine ⟨⟨f r, ⟨r, trivial, rfl⟩, hp⟩, Prod.ext ?_ ?_⟩
    · exact (congrArg (Prod.fst ∘ stage.map) hp.symm).trans
        ((move r).trans ((congrArg Prod.fst hv).trans (funext hfield)))
    · funext j
      cases j with
      | none => exact (stage.old_lead p).trans hlead.symm
      | some j => exact (stage.old_aux p j).trans (haux j)

/-- The head preparation over a prepared tail consists of definable translations and
regularizations that retain the original RV data. -/
private theorem definableSpecialHeadFamily {S : SortedSubstructure M₀}
    {n : ℕ} {I J C : Type} [Finite I] [Finite J]
    (centers : PreparationPoint O (Fin n) J → Option C → K)
    (hzero : ∀ b, centers b none = 0)
    (stable : ∀ b b', preparationLabel b = preparationLabel b' → ∀ i j,
      rv O (centers b i - centers b j) = rv O (centers b' i - centers b' j))
    (f : PreparationPoint O (Fin (n + 1)) I → PreparationPoint O (Fin (n + 1)) J)
    (hprefix : ∀ cs, PointMapDefinable M₀ S (headFamilyMap centers cs ∘ f))
    (cs : List C) :
    DefinableSpecialChainOfLength O hO.out P S (n + 1) cs.length
      (f '' univ) (headFamilyMap centers cs) := by
  let A := f '' univ
  induction cs with
  | nil =>
    let pick : J ⊕ HistoryIndex 0 → Fin (n + 1) ⊕ J :=
      Sum.elim Sum.inr (fun _ => .inl 0)
    have recover a (_ : a ∈ A) b (_ : b ∈ A)
        (he : preparationLabel (regularizeBy O pick a) =
          preparationLabel (regularizeBy O pick b)) :
        a.2 = b.2 := funext fun j => congrFun (congrArg Prod.snd he) (.inl j)
    refine .congr (.regularization A pick inferInstance recover) ?_
    intro a _
    apply Prod.ext
    · funext j
      refine Fin.cases ?_ (fun _ => rfl) j
      simp [headFamilyMap, UnaryPreparation.map, UnaryPreparation.prepare,
        UnaryPreparation.regularize]
      rfl
    · funext j
      cases j with
      | inl _ => rfl
      | inr j => cases j; rfl
  | cons i cs ih =>
    let stage := headStage centers cs i
    let D := stage.map '' (headFamilyMap centers cs '' A)
    have recover a (ha : a ∈ D) b (hb : b ∈ D)
        (he : preparationLabel (regularizeBy O (headStageTag cs) a) =
          preparationLabel (regularizeBy O (headStageTag cs) b)) :
        a.2 = b.2 := by
      have haux := congrArg Prod.snd he
      have stay (j : J ⊕ HistoryIndex cs.length) : a.2 (some j) = b.2 (some j) := by
        cases j with
        | inl j => exact congrFun haux (.inl j)
        | inr j => exact congrFun haux (.inr (.inl j))
      have duplicate c (hc : c ∈ D) :
          c.2 none = c.2 (some (.inr (lastIndex cs.length))) := by
        obtain ⟨_, ⟨v, _, rfl⟩, rfl⟩ := hc
        exact old_head_leading_term centers cs i v
      funext j
      cases j with
      | none => exact (duplicate a ha).trans ((stay _).trans (duplicate b hb).symm)
      | some j => exact stay j
    have moved : DefinableSpecialChainOfLength O hO.out P S (n + 1) 1
        (headFamilyMap centers cs '' A) stage.map :=
      .translation _ stage (headStage_valid centers hzero stable cs i _)
        (translationGraph_headStage centers hzero stable f cs i (hprefix cs) (hprefix (i :: cs)))
    exact .congr (.append ih (.append moved (.regularization D (headStageTag cs)
      (inferInstance : Finite (J ⊕ HistoryIndex (cs.length + 1))) recover)))
      (fun a _ => headStage_agrees centers hzero stable cs i a)

/-- The three pieces of the successor preparation form a definable special chain. -/
theorem definableSpecialSuccessor {S : SortedSubstructure M₀} {n firstLen lastLen : ℕ}
    {I C R : Type} [Finite I]
    (center : (Fin n → K) → Option C → K)
    (first : PreparedMap M₀ S (CenterDifferenceTests (O := O) (I := I) center))
    (cs : List C) (hzero : ∀ b, center b none = 0)
    (hhead : ∀ ds : List C, PointMapDefinable M₀ S
      (headMap (I := I) (fun b => centerPreparation (O := O) (center b) ds)))
    (hfirst : DefinableSpecialChainOfLength O hO.out P S n firstLen univ first.map)
    {last : PreparationPoint O (Fin n) (first.tags ⊕ HistoryIndex cs.length) →
      PreparationPoint O (Fin n) R}
    (hlast : DefinableSpecialChainOfLength O hO.out P S n lastLen univ last) :
    DefinableSpecialChainOfLength O hO.out P S (n + 1) (firstLen + cs.length + lastLen) univ
      (liftTailMap last ∘ liftTailMap (mapKeepingTags first.map) ∘
        headMap (fun b => centerPreparation (O := O) (center b) cs)) := by
  let := first.finiteTags
  have firstLift : DefinableSpecialChainOfLength O hO.out P S (n + 1) firstLen univ
      (liftTailMap first.map) := by
    simpa only [preimage_univ] using definableSpecialChain_liftTail hfirst
  have lastLift : DefinableSpecialChainOfLength O hO.out P S (n + 1) lastLen univ
      (liftTailMap last) := by
    simpa only [preimage_univ] using definableSpecialChain_liftTail hlast
  have prefixGraph ds := transportedHeadPrefix_definable center first ds (hhead ds)
  have headChain := definableSpecialHeadFamily (transportedCenters center first)
    (transportedCenters_zero center first hzero) (transportedCenters_stable center first)
    (liftTailMap first.map) prefixGraph cs
  have initialDef : SortedDefinableOver M₀ S.carrier
      {a : SortedAssignment X (MixedVariables (n + 1) I) | mixedTuple a ∈ univ} :=
    ⟨SortedFormula.falsum.neg, fun _ =>
      ⟨fun _ => by rw [SortedFormula.realize_neg]; exact id, fun _ => mem_univ _⟩⟩
  have middleDef := pointMap_image_definable (prefixGraph cs) initialDef
  have lastRestricted := (definableSpecialChain_restrict lastLift (subset_univ _) middleDef).1
  exact ((firstLift.append headChain).append lastRestricted).congr
    (fun p _ => congrArg (liftTailMap last) (transportedHeadMap center first cs p))

end IntegrationTCVF.Section4

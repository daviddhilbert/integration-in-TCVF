module

public import TCVFSection5.Lemma522
public import TCVFSection5.Lemma521Certified
public import TCVFSection5.PaperContractions
public import TCVFSection5.PaperInputsRV
import all TCVFSection5.Lemma522
import all TCVFSection5.Lemma522Terminals
import all TCVFSection5.Lemma522ProperHeads
import all TCVFSection5.PaperContractionsExistence
import all TCVFSection5.PaperContractionsPreparation
import all TCVFSection4.SimultaneousSpecial

/-! Certified pseudo contractions of a two-cell in both coordinate orders. -/

public section

noncomputable section

namespace IntegrationTCVF.Section5.ContractionPair

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

section ProjectionFoci

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {m : ℕ}
  {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Tags" => A.graphFamily.tags

/-- A stable projection focus can be replaced by zero on the tags where
its leading term misses the projection. -/
private theorem exists_paper_projection_focus {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (cell : IsTwoCellFamily S A.planeFamily)
    (i : Fin 2) (c : (Tags → RV0 O) → K) (hc : A.ProjectionFocusGraph c)
    (stable : ∀ q, CentersFiber O (A.graphFamily.factorProjection i) q (c q)) :
    ∃ f : (Tags → RV0 O) → K, A.ProjectionFocusGraph f ∧
      (∀ q, CentersFiber O (A.graphFamily.factorProjection i) q (f q)) ∧
      ∀ x q, (x,q) ∈ A.graphFamily.factorProjection i → f q = 0 ∨ rv O (f q) = rv O x := by
  classical
  let D := A.graphFamily.factorProjection i
  let X : Set (K × (Tags → RV0 O)) := {z | ∃ x, (x,z.2) ∈ D ∧ rv O x = rv O z.1}
  let Q : Set (Tags → RV0 O) := {q | (c q,q) ∈ X}
  let f (q : Tags → RV0 O) := if q ∈ Q then c q else 0
  let W := Fin 1 ⊕ Fin 1
  let R := Tags ⊕ Unit
  have hD : MixedPred S (fun (a : Fin 1 → K) (q : Tags → RV0 O) => (a 0,q) ∈ D) :=
    A.graphFamily.factorProjection_mixed_definable i
  have hX : MixedPred S (fun (a : Fin 1 → K) (t : Tags → RV0 O) => (a 0,t) ∈ X) := by
    have hl := mixedPred_rv_eq (S := S) (I := W) (R := R) (.inl 0) (.inr ())
    have hr := mixedPred_rv_eq (S := S) (I := W) (R := R) (.inr 0) (.inr ())
    refine (((hD.comap Sum.inr Sum.inl).and (hl.and hr)).exists_mixed).congr fun a t => ?_
    change (∃ (b : Fin 1 → K) (z : Unit → RV0 O), (b 0,t) ∈ D ∧
      z () = rv O (a 0) ∧ z () = rv O (b 0)) ↔ _
    exact ⟨fun ⟨b,z,hb,e₁,e₂⟩ => ⟨b 0,hb,e₂.symm.trans e₁⟩,
      fun ⟨x,hx,e⟩ => ⟨fun _ => x,fun _ => rv O x,hx,e,rfl⟩⟩
  have hQ : isRVSet M₀ S Q := tag_center_mem_definable c hc X hX
  have hzero : A.ProjectionFocusGraph (fun _ => 0) := by
    let ρ (s : TCsort) : VRVars (Fin 1) Empty s →
        SumVariables (RVVariables Tags) (MixedVariables 1 Empty) s :=
      match s with
      | .vf => Sum.inr
      | .rv => Empty.elim
    have hh := (MixedPred.eq_zero (S := S) (R := Empty) hF (0 : Fin 1)).pullback_relabel ρ
    exact (show DefinableRelation M₀ S.carrier (fun
      (_ : SortedAssignment (CanonicalSort O) (RVVariables Tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => b .vf 0 = 0) from hh).congr
      (fun _ _ => eq_comm)
  refine ⟨f, DefinableRelation.cases_graph hQ (fun a => f (a .rv)) (fun a => c (a .rv))
    (fun _ => 0) hc hzero (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h), ?_, ?_⟩
  · intro q x y h
    by_cases hq : q ∈ Q
    · rw [show f q = c q from ite_eq_left hq] at h
      exact stable q x y h
    · rw [show f q = 0 from ite_eq_right hq, sub_zero, sub_zero] at h
      have whole (z : K) (hz : (z,q) ∈ D) : {w | (w,q) ∈ D} = rv O ⁻¹' {rv O z} :=
        stable_fiber_eq_original_rv_fiber_of_inactive
          (fun _ hw => A.projection_rv_eq cell hw hz) (fun w hw => (stable q w z hw).mpr hz)
          (le_refl (O.valuation z)) (Or.inr fun e => hq ⟨z,hz,e.symm⟩)
      constructor
      · intro hx
        change y ∈ {w | (w,q) ∈ D}
        rw [whole x hx]
        exact h.symm
      · intro hy
        change x ∈ {w | (w,q) ∈ D}
        rw [whole y hy]
        exact h
  · intro x q hx
    by_cases hq : q ∈ Q
    · have hf : f q = c q := ite_eq_left hq
      obtain ⟨y,hy,e⟩ := hq
      exact Or.inr ((congrArg (rv O) hf).trans (e.symm.trans (A.projection_rv_eq cell hy hx)))
    · exact Or.inl (ite_eq_right hq)

private theorem nonproduct_projection_zero_absent (cell : IsTwoCellFamily S A.planeFamily)
    (i : Fin 2) (q : Tags → RV0 O) : (0,q) ∉ A.nonproductFamily.factorProjection i := by
  rintro ⟨a,ha,hi⟩
  have hz : (0,q) ∈ A.graphFamily.factorProjection i := ⟨a,ha.1,hi⟩
  have zero_coordinate {b : Fin 2 → K} (hb : (b,q) ∈ A.graphFamily.carrier) : b i = 0 :=
    (rv_eq_zero_iff O).mp ((A.projection_rv_eq cell ⟨b,hb,rfl⟩ hz).trans (map_zero _))
  apply ha.2
  intro b hb₀ hb₁
  fin_cases i
  · obtain ⟨v,hv,hv₁⟩ := hb₁
    obtain ⟨w,hw,hw₀⟩ := hb₀
    have hv₀ : v 0 = b 0 := (zero_coordinate hv).trans ((zero_coordinate hw).symm.trans hw₀)
    have h : v = b := by
      funext j
      fin_cases j
      · exact hv₀
      · exact hv₁
    exact h ▸ hv
  · obtain ⟨v,hv,hv₀⟩ := hb₀
    obtain ⟨w,hw,hw₁⟩ := hb₁
    have hv₁ : v 1 = b 1 := (zero_coordinate hv).trans ((zero_coordinate hw).symm.trans hw₁)
    have h : v = b := by
      funext j
      fin_cases j
      · exact hv₀
      · exact hv₁
    exact h ▸ hv

/-- The normalized balanced centers preserve the partitions and zero loci
of the two translated projections. -/
private theorem exists_paper_centerData {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (cell : IsTwoCellFamily S A.planeFamily)
    (B : TwoCellCenterData G) :
    ∃ B' : TwoCellCenterData G,
      (∀ x q, (x,q) ∈ A.nonproductFamily.factorProjection 0 →
        B'.centerD q = 0 ∨ rv O (B'.centerD q) = rv O x) ∧
      ∀ x q, (x,q) ∈ A.nonproductFamily.factorProjection 1 →
        B'.centerE q = 0 ∨ rv O (B'.centerE q) = rv O x := by
  obtain ⟨c,hc,hs,hcact,hceq,hc₀⟩ :=
    exists_normalized_projection_focus hF cell (nonproduct_projection_zero_absent cell)
      0 B.centerD B.centerDDef B.centersD
  obtain ⟨d,hd,ht,hdact,hdeq,hd₀⟩ :=
    exists_normalized_projection_focus hF cell (nonproduct_projection_zero_absent cell)
      1 B.centerE B.centerEDef B.centersE
  exact ⟨{ B with
    centerD := c
    centerE := d
    centerDDef := hc
    centerEDef := hd
    centersD := hs
    centersE := ht
    compatible := fun q hq x x' hx hx' =>
      (hdeq _ _ q (B.maps q hq x hx) (B.maps q hq x' hx')).trans
        ((B.compatible q hq x x' hx hx').trans (hceq x x' q hx hx').symm)
    compatibleZero := fun q hq x hx =>
      (hd₀ _ q (B.maps q hq x hx)).trans
        ((B.compatibleZero q hq x hx).trans (hc₀ x q hx).symm) },hcact,hdact⟩

private theorem PositionedTerminals.paper_pseudo_order_class_eq {B : TwoCellCenterData G}
    (T : A.PositionedTerminals (kind := .pseudo) B) (I : RVAlgebraInputs S)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    {w : (Tags → RV0 O) → RV0 O} (hform : T.ReadsForms w)
    (inside : (T.src.tagPiece (BalancedTagGeometry.insideTags B)
      (BalancedTagGeometry.insideTags_definable B)).Isomorphic
      (T.dst.tagPiece (BalancedTagGeometry.insideTags B) (BalancedTagGeometry.insideTags_definable B)))
    (exterior : (muRV M₀ S).lpcls (T.src.tagPiece (BalancedTagGeometry.exteriorTags B)
      (BalancedTagGeometry.exteriorTags_definable B)) =
      (muRV M₀ S).lpcls (T.dst.tagPiece (BalancedTagGeometry.exteriorTags B)
        (BalancedTagGeometry.exteriorTags_definable B))) :
    (muRV M₀ S).lpcls (A.measured T.second) = (muRV M₀ S).lpcls (A.measured T.first) := by
  let Q : Fin 3 → Set (Tags → RV0 O) :=
    ![A.graphFamily.productFibers, BalancedTagGeometry.insideTags B, BalancedTagGeometry.exteriorTags B]
  have hQ (i : Fin 3) : isRVSet M₀ S (Q i) := by
    fin_cases i
    · exact A.graphFamily.productFibers_definable
    · exact BalancedTagGeometry.insideTags_definable B
    · exact BalancedTagGeometry.exteriorTags_definable B
  have hd : Pairwise fun i j => Disjoint (Q i) (Q j) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun q hi hj => ?_
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hj.1 hi
    · exact hj.1 hi
    · exact hi.1 hj
    · exact hij rfl
    · exact hj.2 hi.2
    · exact hi.1 hj
    · exact hi.2 hj.2
    · exact hij rfl
  have hc (q) : ∃ i, q ∈ Q i := by
    by_cases hp : q ∈ A.graphFamily.productFibers
    · exact ⟨0, hp⟩
    by_cases hi : (B.centerD q,q) ∈ A.nonproductFamily.factorProjection 0
    · exact ⟨1, hp, hi⟩
    · exact ⟨2, hp, hi⟩
  symm
  rw [T.src.piece_class_partition I Q hQ hd hc, T.dst.piece_class_partition I Q hQ hd hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases i
  · exact GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) (T.product_piece_iso_of_read_forms I head hform)
  · exact GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) inside
  · exact exterior

end ProjectionFoci

end IntegrationTCVF.Section5.ContractionPair

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder FirstOrder.Language Set

section TranslationHeads

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n k : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Srt" => CanonicalSort O

private def translationOffset (O : ValuationSubring K) (c : K) (s : RV0 O) : K := by
  classical
  exact if s ≠ 0 ∧ rv O c = s then c else 0

private def translationHistory (O : ValuationSubring K) (s u : RV0 O) : HistoryIndex 2 → RV0 O
  | .inl (.inl _) => s
  | .inl (.inr _) => clause O s u
  | .inr _ => u

private abbrev translationPreparation (c : K) : UnaryPreparation O (PreparationLabels O (RV0 O) 2) :=
  markedPreparation (O := O) (fun (_ : Option Unit) => c) [()]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem translationPreparation_eval (c x : K) :
    (translationPreparation (O := O) c).map x =
      (x - translationOffset O c (rv O x), decodeHistory O 2
        (translationHistory O (rv O x) (rv O (x - translationOffset O c (rv O x))))) := by
  classical
  have hoff : (UnaryPreparation.regularize (O := O)).nextOffset c (rv O x) =
      translationOffset O c (rv O x) := by
    change (if rv O x ≠ 0 ∧ rv O (c - 0) = rv O x then c else 0) = _
    rw [sub_zero, translationOffset]
  simp only [UnaryPreparation.map, translationPreparation, markedPreparation, readLeads_markLabels]
  change (x - (UnaryPreparation.regularize (O := O)).nextOffset c (rv O x),
      decodeHistory O 2 (markHistory [()] (encodeHistory O 1
        (ULift.up (rv O x), rv O (x - (UnaryPreparation.regularize (O := O)).nextOffset c (rv O x)))))) = _
  rw [hoff]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem translationOffset_eq (c x : K) (h : c = 0 ∨ rv O c = rv O x) :
    translationOffset O c (rv O x) = c := by
  classical
  rcases h with rfl | h
  · simp [translationOffset]
  · by_cases hz : rv O x = 0
    · have hc : c = 0 := (rv_eq_zero_iff O).1 (h.trans hz)
      simp [hc, translationOffset]
    · simp [translationOffset, hz, h]

private theorem translationOffset_graph {A : Fam (n + 1) k}
    (H : TaggedTranslationHead S A) (hz : (0 : K) ∈ S.carrier .vf)
    (hzr : (0 : RV0 O) ∈ S.carrier .rv) :
    MixedPred S (I := (Fin 1 ⊕ Fin 1) ⊕ Fin n) (R := A.tags) (fun v t =>
      v (.inl (.inr 0)) = translationOffset O (H.center (v ∘ Sum.inr) t)
        (rv O (v (.inl (.inl 0))))) := by
  classical
  let I := (Fin 1 ⊕ Fin 1) ⊕ Fin n
  let X := I ⊕ Unit
  let R := A.tags ⊕ Unit
  let x : X := .inl (.inl (.inl 0))
  let z : X := .inl (.inl (.inr 0))
  let c : X := .inr ()
  let s : R := .inr ()
  let rename : (sort : TCsort) →
      SumVariables (MixedVariables n A.tags) (MixedVariables 1 Empty) sort → VRVars X R sort
    | .vf => Sum.elim (Sum.inl ∘ Sum.inr) (fun _ => c)
    | .rv => Sum.elim Sum.inl Empty.elim
  have hc : MixedPred S (I := X) (R := R) (fun v t =>
      H.center (v ∘ Sum.inl ∘ Sum.inr) (t ∘ Sum.inl) = v c) :=
    H.centerDef.pullback_relabel rename
  have hs := mixedPred_rv_eq (S := S) x s
  have guard := (mixedPred_rv_eq_param (S := S) (I := X) s 0 hzr).not.and
    (mixedPred_rv_eq (S := S) c s)
  have branches := (guard.and (MixedPred.eq_vf (S := S) (R := R) z c)).or
    (guard.not.and (simultaneous_zero_definable (S := S) (R := R) hz z))
  refine (MixedPred.exists_mixed (Y := Unit) (Z := Unit) (hc.and (hs.and branches))).congr
    fun v t => ?_
  change (∃ w : Unit → K, ∃ r : Unit → RV0 O,
    H.center (v ∘ Sum.inr) t = w () ∧ r () = rv O (v (.inl (.inl 0))) ∧
      (((r () ≠ 0 ∧ r () = rv O (w ())) ∧ v (.inl (.inr 0)) = w ()) ∨
       (¬ (r () ≠ 0 ∧ r () = rv O (w ())) ∧ v (.inl (.inr 0)) = 0))) ↔ _
  let a := H.center (v ∘ Sum.inr) t
  let b := rv O (v (.inl (.inl 0)))
  have hbranch :
      ((b ≠ 0 ∧ b = rv O a) ∧ v (.inl (.inr 0)) = a ∨
        ¬ (b ≠ 0 ∧ b = rv O a) ∧ v (.inl (.inr 0)) = 0) ↔
      v (.inl (.inr 0)) = translationOffset O a b := by
    rw [eq_comm (a := b) (b := rv O a)]
    by_cases h : b ≠ 0 ∧ rv O a = b <;> simp [translationOffset, h]
  exact ⟨fun ⟨w,r,hw,hr,hb⟩ => hbranch.mp (by rwa [← hw, hr] at hb),
    fun h => ⟨fun _ => a, fun _ => b, rfl, rfl, hbranch.mpr h⟩⟩

private theorem translationPreparation_graph
    (head : HeadPreparationHypotheses O hO.out P S) {A : Fam (n + 1) k}
    (H : TaggedTranslationHead S A) :
    SortedDefinableOver M₀ S.carrier
      {a : SortedAssignment Srt (TaggedHistoryGraphVariables n 2 A.tags) |
        (translationPreparation (O := O) (H.center (a .vf ∘ Sum.inr) (a .rv ∘ Sum.inr))).map
          (a .vf (.inl 0)) = (a .vf (.inl 1), decodeHistory O 2 (a .rv ∘ Sum.inl))} := by
  let I := Fin 2 ⊕ Fin n
  let X := I ⊕ Unit
  let R := HistoryIndex 2 ⊕ A.tags
  let a : X := .inl (.inl 0)
  let b : X := .inl (.inl 1)
  let c : X := .inr ()
  let s : R := .inl (.inl (.inl ()))
  let u : R := .inl (.inr ())
  let F := head.fieldTerms
  obtain ⟨hz,hzr,h₁,h₂⟩ := simultaneous_constants F head.minusOne head.minusOne_realizes
    head.fieldTerms_realize (S := S)
  let rename : (Fin 1 ⊕ Fin 1) ⊕ Fin n → X :=
    Sum.elim (Sum.elim (fun _ => a) (fun _ => c)) (Sum.inl ∘ Sum.inr)
  have hc := (translationOffset_graph H hz hzr).comap rename (Sum.inr : A.tags → R)
  have hsub : MixedPred S (I := X) (R := R) (fun v _ => v b = v a - v c) := by
    have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
      (Var := VRVars X R) .vf b
      (subVF F (.var (.inr a)) (.var (.inr c)))
    apply definable_of_iff h
    intro q
    simp only [mem_ofPred_eq, eval_subVF O hO.out P F head.minusOne head.minusOne_realizes
      head.fieldTerms_realize, SortedTerm.realize]
    rfl
  have leads := (mixedPred_rv_eq (S := S) a s).and (mixedPred_rv_eq (S := S) b u)
  have marker := hasClauses_definable (X := X) [()] (Sum.inl : HistoryIndex 2 → R) hzr h₁ h₂
  apply definable_of_iff ((hc.and (hsub.and (leads.and marker))).exists_vf)
  intro q
  let x := q .vf (.inl 0)
  let y := q .vf (.inl 1)
  let d := x - translationOffset O (H.center (q .vf ∘ Sum.inr) (q .rv ∘ Sum.inr)) (rv O x)
  let off := translationOffset O (H.center (q .vf ∘ Sum.inr) (q .rv ∘ Sum.inr)) (rv O x)
  change (∃ w : Unit → K, w () = off ∧ y = x - w () ∧
    (q .rv s = rv O x ∧ q .rv u = rv O y) ∧
    (True ∧ q .rv (.inl (.inl (.inr ()))) = clause O (q .rv s) (q .rv u))) ↔
    (translationPreparation (O := O) (H.center (q .vf ∘ Sum.inr) (q .rv ∘ Sum.inr))).map x =
      (y, decodeHistory O 2 (q .rv ∘ Sum.inl))
  rw [translationPreparation_eval (O := O)]
  change _ ↔ (d, decodeHistory O 2 (translationHistory O (rv O x) (rv O d))) =
      (y, decodeHistory O 2 (q .rv ∘ Sum.inl))
  constructor
  · rintro ⟨w, hw, hy, ⟨hs, hu⟩, -, hm⟩
    have hy' : y = d := hy.trans (congrArg (x - ·) hw)
    refine Prod.ext hy'.symm (congrArg (decodeHistory O 2) (funext fun j => ?_))
    rcases j with (⟨⟩ | ⟨⟩) | ⟨⟩
    · exact hs.symm
    · exact (congrArg₂ (clause O) hs (hu.trans (congrArg (rv O) hy'))).symm.trans hm.symm
    · exact (hu.trans (congrArg (rv O) hy')).symm
  · intro h
    have hy : d = y := congrArg Prod.fst h
    have hist : translationHistory O (rv O x) (rv O y) = q .rv ∘ Sum.inl := by
      have e := congrArg (encodeHistory O 2 ∘ Prod.snd) h
      simpa only [Function.comp_apply, encode_decode_history, hy] using e
    have hs : q .rv s = rv O x := (congrFun hist (.inl (.inl ()))).symm
    have hu : q .rv u = rv O y := (congrFun hist (.inr ())).symm
    exact ⟨fun _ => off, rfl, hy.symm, ⟨hs, hu⟩, trivial, by
      rw [hs, hu]
      exact (congrFun hist (.inl (.inr ()))).symm⟩

private abbrev markedTranslation (head : HeadPreparationHypotheses O hO.out P S) {A : Fam (n + 1) k}
    (H : TaggedTranslationHead S A) : TaggedHeadContractionData A where
  length := 2
  preparation b t := translationPreparation (H.center b t)
  mapGraph := translationPreparation_graph head H
  constant b t x y h := by
    have he := congrArg (readLeads ([()] : List Unit)) h
    simp only [translationPreparation, markedPreparation, readLeads_markLabels] at he
    exact H.stable b t x y (((UnaryPreparation.regularize (O := O)).prepare_decides
      ((fun (_ : Option Unit) => H.center b t) ∘ some) [()] he).2 () (by simp))
  finiteOffsets b := ((H.finite b).insert (0 : K)).subset (by
    rintro _ ⟨t, h, rfl⟩
    change ((UnaryPreparation.regularize (O := O)).prepare (fun (_ : Unit) => H.center b t) []).nextOffset
      (H.center b t)
      ((readLeads ([()] : List Unit) h).1) ∈ insert 0 (range (H.center b))
    unfold UnaryPreparation.nextOffset
    split
    · exact Or.inr ⟨t, rfl⟩
    · exact Or.inl rfl)
  finalLead b t q := by
    change (readLeads ([()] : List Unit) (decodeHistory O 2 q)).2 = q (lastIndex 2)
    rfl

private def translationMove {I : Type} (c : (I → RV0 O) → K) :
    RelativeTranslation O (id : (I → RV0 O) → (I → RV0 O)) where
  locus := {p | p.2 ≠ 0 ∧ rv O (c p.1) = p.2}
  focus t _ := c t

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem translationMove_offset {I : Type} (c : (I → RV0 O) → K)
    (t : I → RV0 O) (s : RV0 O) :
    (translationMove c).offset t s = translationOffset O (c t) s := by
  classical
  by_cases e : s ≠ 0 ∧ rv O (c t) = s <;> simp [RelativeTranslation.offset,
    translationMove, translationOffset, e]

omit [IsStrictOrderedRing K] hO in
private theorem translationMarker_eq (c x : K) :
    let d := translationOffset O c (rv O x)
    (if d ≠ 0 ∧ x - d = 0 then rv O 2 else rv O 1) =
      clause O (rv O x) (rv O (x - d)) := by
  classical
  intro d
  have e : d ≠ 0 ∧ x - d = 0 ↔ rv O x ≠ 0 ∧ rv O (x - d) = 0 := by
    have hd : d ≠ 0 ∧ x - d = 0 ↔ x ≠ 0 ∧ x - d = 0 :=
      and_congr_left fun h => (sub_eq_zero.mp h) ▸ Iff.rfl
    exact hd.trans (and_congr (rv_eq_zero_iff O).not (rv_eq_zero_iff O)).symm
  simp only [clause, e]

private theorem markedTranslation_special (head : HeadPreparationHypotheses O hO.out P S)
    {A : Fam (n + 1) k} (H : TaggedTranslationHead S A)
    {r : ℕ} (src : Fin r ≃ A.tags) (a : Fin n → K) :
    IsSpecialCovariant ((M₀).termGenerated (centerAssignment O hO.out P S a)) .pseudo
      (headFiber (numberedFamily A src) a) (fun p =>
        let q := numberedMap src (stageNumbering src ([()] : List Unit))
          (markedTranslation head H).liftPoint (Fin.cons (p.1 0) a, p.2)
        (fun _ => q.1 0, q.2)) := by
  classical
  let dst := stageNumbering src ([()] : List Unit)
  let S' := (M₀).termGenerated (centerAssignment O hO.out P S a)
  let c (t : A.tags → RV0 O) := H.center a t
  let T := translationMove c
  let rename : (s : TCsort) → MixedVariables (n + 1) A.tags s → MixedVariables (n + 1) (Fin r) s
    | .vf => id
    | .rv => src.symm
  have hA : MixedPred S (fun v t => (v, t) ∈ numberedFamily A src) :=
    MixedPred.of_set (A.definable.pullback_relabel rename)
  have hz := simultaneous_constants head.fieldTerms head.minusOne head.minusOne_realizes
    head.fieldTerms_realize (S := S)
  let tagsFinite : Finite A.tags := A.finiteTags
  have hc : UnaryOffsetDefinable O hO.out P S' T := by
    unfold UnaryOffsetDefinable DefinableRelation
    let relabel : (s : TCsort) → VRVars (Fin 1 ⊕ Fin 1) A.tags s →
        SumVariables (MixedVariables 1 A.tags) (MixedVariables 1 Empty) s
      | .vf => id
      | .rv => Sum.inl
    have h := mixedPred_fixTail (translationOffset_graph H hz.1 hz.2.1) a
    unfold MixedPred at h
    refine definable_of_iff (h.pullback_relabel relabel) ?_
    intro q
    change q .vf (.inr 0) = translationOffset O (c (q .rv ∘ Sum.inl)) (rv O (q .vf (.inl 0))) ↔
      q .vf (.inr 0) = T.offset (q .rv ∘ Sum.inl) (rv O (q .vf (.inl 0)))
    rw [show T.offset (q .rv ∘ Sum.inl) (rv O (q .vf (.inl 0))) = _
      from translationMove_offset c _ _]
  refine ((simultaneousStep_special head.fieldTerms head.minusOne head.minusOne_realizes
    head.fieldTerms_realize src.symm (headFiber_mixedPred hA a) T (fun _ _ h => h.2) hc).comp
      (.regularize _ trivial)).congr ?_
  intro p _
  let x := p.1 0
  let d := translationOffset O (c (p.2 ∘ src.symm)) (rv O x)
  let history := translationHistory O (rv O x) (rv O (x - d))
  have e := translationPreparation_eval (O := O) (c (p.2 ∘ src.symm)) x
  change (translationPreparation (O := O) (c (p.2 ∘ src.symm))).map x =
      (x - d, decodeHistory O 2 history) at e
  have ev := congrArg Prod.fst e
  have et := congrArg Prod.snd e
  refine Prod.ext (funext fun _ => ?_) (funext fun i => ?_)
  · change x - T.offset (p.2 ∘ src.symm) (rv O x) =
      ((translationPreparation (c (p.2 ∘ src.symm))).map x).1
    exact (congrArg (x - ·) (translationMove_offset c _ _)).trans ev.symm
  · change ((regularize O ∘ simultaneousStep T src.symm) p).2 i =
      Sum.elim (encodeHistory O 2 (((translationPreparation (O := O) (c (p.2 ∘ src.symm))).map x).2))
        (p.2 ∘ src.symm) (dst i)
    rw [et, encode_decode_history]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change _ = Sum.elim history (p.2 ∘ src.symm)
        (stageNumbering src ([()] : List Unit) (Fin.castAdd (stageArity r ([()] : List Unit)) j))
      erw [stageNumbering_first]
      simp [regularize, simultaneousStep, T, translationMove_offset, history, x, d, Fin.eq_zero j]
      rfl
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · change _ = Sum.elim history (p.2 ∘ src.symm)
          (precede (appendMarker (stageNumbering src ([] : List Unit))) (Fin.natAdd 1 (Fin.last _)))
        rw [precede_old, appendMarker_last]
        simp only [Function.comp_apply, regularize, Fin.append_right, simultaneousStep,
          Fin.snoc_last, T, translationMove_offset]
        exact translationMarker_eq (c (p.2 ∘ src.symm)) x
      · change _ = Sum.elim history (p.2 ∘ src.symm)
          (precede (appendMarker (stageNumbering src ([] : List Unit))) (Fin.natAdd 1 j.castSucc))
        erw [precede_old, appendMarker_old]
        refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · have ei : stageNumbering src ([] : List Unit) (Fin.castAdd r l) = .inl () := by
            change (Equiv.sumCongr finOneEquiv src) (finSumFinEquiv.symm (Fin.castAdd r l)) = _
            rw [finSumFinEquiv_symm_apply_castAdd]
            rfl
          erw [ei]
          simp only [Function.comp_apply, regularize, Fin.append_right, simultaneousStep,
            Fin.snoc_castSucc, Fin.append_left]
          exact congrArg (fun j => rv O (p.1 j)) (Fin.eq_zero l)
        · have ei : stageNumbering src ([] : List Unit) (Fin.natAdd 1 l) = .inr (src l) := by
            change (Equiv.sumCongr finOneEquiv src) (finSumFinEquiv.symm (Fin.natAdd 1 l)) = _
            rw [finSumFinEquiv_symm_apply_natAdd]
            rfl
          erw [ei]
          change _ = p.2 (src.symm (src l))
          rw [src.symm_apply_apply]
          simp only [Function.comp_apply, regularize, Fin.append_right, simultaneousStep,
            Fin.snoc_castSucc]

/-- A prescribed translation on the lead of its focus gives a marked pseudo head. -/
private abbrev certifyTranslation (head : HeadPreparationHypotheses O hO.out P S)
    {A : Fam (n + 1) k} (H : TaggedTranslationHead S A)
    (_focus : ∀ x b t, (x,b,t) ∈ A.verticalCarrier → H.center b t = 0 ∨ rv O (H.center b t) = rv O x) :
    PseudoContractionHead A :=
  let src := (@Finite.equivFin A.tags A.finiteTags).symm
  ⟨markedTranslation head H, _, _, src, stageNumbering src ([()] : List Unit),
    markedTranslation_special head H src⟩

private theorem certifyTranslation_target_mem (head : HeadPreparationHypotheses O hO.out P S)
    {A : Fam (n + 1) k} (H : TaggedTranslationHead S A)
    (focus : ∀ x b t, (x,b,t) ∈ A.verticalCarrier → H.center b t = 0 ∨ rv O (H.center b t) = rv O x)
    (b : Fin n → K) (t : HistoryIndex 2 ⊕ A.tags → RV0 O) :
    (b,t) ∈ (certifyTranslation head H focus).toTagged.target.carrier ↔
      ∃ x, (x,b,t ∘ Sum.inr) ∈ A.verticalCarrier ∧
        t ∘ Sum.inl = translationHistory O (rv O x) (rv O (x - H.center b (t ∘ Sum.inr))) := by
  refine ((certifyTranslation head H focus).toTagged.target_mem b t).trans (exists_congr fun x =>
    and_congr_right fun hx => ?_)
  have e := translationPreparation_eval (O := O) (H.center b (t ∘ Sum.inr)) x
  rw [translationOffset_eq (O := O) (H.center b (t ∘ Sum.inr)) x (focus _ _ _ hx)] at e
  change ((translationPreparation (O := O) _).map x).2 = decodeHistory O 2 (t ∘ Sum.inl) ↔ _
  rw [e]
  exact ⟨fun h => (by simpa only [encode_decode_history] using congrArg (encodeHistory O 2) h.symm),
    fun h => congrArg (decodeHistory O 2) h.symm⟩

end TranslationHeads

end IntegrationTCVF.Section5

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)]
  {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {m : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

namespace ContractionPair

/-- The two pseudo orders have certified runs with the same degree-two measured RV class. -/
@[expose] def HasEqualMeasuredOrdersPaper (A : ContractionPair S 2 m 0) : Prop :=
  ∃ (C : PaperStandardContraction A.graphFamily order12)
    (D : PaperStandardContraction A.graphFamily order21),
    (muRV M₀ S).lpcls (A.measured C.val) = (muRV M₀ S).lpcls (A.measured D.val)

private theorem measured_iso_of_terminal_projection (I : RVAlgebraInputs S)
    (A : ContractionPair S 2 m 0) {σ : Equiv.Perm (Fin 2)}
    (C D : StandardContraction .pseudo A.graphFamily σ)
    (π : Fin D.arity → Fin C.arity)
    (hπ : Set.BijOn (fun t => t ∘ π) C.terminalObject.carrier D.terminalObject.carrier)
    (label : ∀ i, π (D.labelIndex i) = C.labelIndex i)
    (old : A.graphFamily.tags → Fin D.arity)
    (oldC : ∀ p ∈ A.graphFamily.carrier, C.contract p ∘ π ∘ old = p.2)
    (oldD : ∀ p ∈ A.graphFamily.carrier, D.contract p ∘ old = p.2) :
    (A.measured C).Isomorphic (A.measured D) := by
  let U := A.measured C
  let V := A.measured D
  have mem (t : Fin C.arity → RV0 O) (ht : t ∈ C.terminalObject.carrier) :
      t ∘ π ∈ V.carrier ↔ t ∈ U.carrier := by
    rw [A.mem_measured_iff, A.mem_measured_iff]
    have hdst : t ∘ π ∈ D.terminalObject.carrier := hπ.mapsTo ht
    simp only [Function.comp_apply, label, hdst, ht, true_and]
  let f (x : U.carrier) : V.carrier := ⟨x.val ∘ π, (mem x.val x.property.1).2 x.property⟩
  let e := Equiv.ofBijective f ⟨fun x y h =>
    Subtype.ext (hπ.injOn x.property.1 y.property.1 (congrArg Subtype.val h)), by
      intro y
      obtain ⟨x, hx, he⟩ := hπ.surjOn y.property.1
      change x ∘ π = y.val at he
      have hy : x ∘ π ∈ V.carrier := by rw [he]; exact y.property
      exact ⟨⟨x, (mem x hx).1 hy⟩, Subtype.ext he⟩⟩
  refine measured_iso_of_preserved_labels I U V e
    (rvGraph_comp_coords (fun x : U.carrier => x.val)
      (definable_identity_label M₀ S U.definable) π) ?_ ?_
  · intro x
    rw [A.measured_label_eq, A.measured_label_eq]
    exact funext fun i => congrArg x.val (label i)
  · intro x
    rw [A.measured_form_of_tags C (fun t => t ∘ π ∘ old) oldC,
      A.measured_form_of_tags D (fun t => t ∘ old) oldD]
    rfl

private noncomputable def projectionLead (A : ContractionPair S 2 m 0)
    (i : Fin 2) (q : A.graphFamily.tags → RV0 O) : RV0 O := by
  classical
  exact if h : ∃ x, (x,q) ∈ A.graphFamily.factorProjection i then rv O h.choose else 0

private theorem projectionLead_eq (A : ContractionPair S 2 m 0) (cell : IsTwoCellFamily S A.planeFamily)
    (i : Fin 2) (q : A.graphFamily.tags → RV0 O) {x : K}
    (hx : (x,q) ∈ A.graphFamily.factorProjection i) :
    A.projectionLead i q = rv O x := by
  rw [projectionLead, dite_eq_left ⟨x,hx⟩]
  exact A.projection_rv_eq cell (Classical.choose_spec (⟨x,hx⟩ : ∃ y, (y,q) ∈ A.graphFamily.factorProjection i)) hx

private theorem vertical_mem_projection (A : ContractionPair S 2 m 0)
    (σ : Equiv.Perm (Fin 2)) (i : Fin 2) {x : K} {b : Fin 1 → K}
    {q : A.graphFamily.tags → RV0 O}
    (hq : (x,b,q) ∈ (A.graphFamily.permuteVF σ).verticalCarrier) :
    ((Fin.cons x b : Fin 2 → K) i,q) ∈ A.graphFamily.factorProjection (σ i) := by
  refine ⟨Fin.cons x b ∘ σ.symm, hq, ?_⟩
  exact congrArg (Fin.cons x b : Fin 2 → K) (σ.symm_apply_apply i)

private theorem exists_certified_terminal_of_oldTags
    (I : RVAlgebraInputs S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (A : ContractionPair S 2 m 0) (cell : IsTwoCellFamily S A.planeFamily)
    (σ : Equiv.Perm (Fin 2)) (L₁ : (A.graphFamily.tags → RV0 O) → RV0 O → Prop)
    (f : (Fin 1 → K) → (A.graphFamily.tags → RV0 O) → K)
    (c : (A.graphFamily.tags → RV0 O) → K)
    (hf : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (MixedVariables 1 A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => f (a .vf) (a .rv) = b .vf 0))
    (hc : A.ProjectionFocusGraph c)
    (hfin : ∀ b, (range (f b)).Finite) (hfin' : (range c).Finite)
    (hshape : ∀ x b q, (x,b,q) ∈ (A.graphFamily.permuteVF σ).verticalCarrier ↔
      (b 0,q) ∈ A.graphFamily.factorProjection (σ 1) ∧ L₁ q (rv O (x - f b q)))
    (hstable : ∀ q, CentersFiber O (A.graphFamily.factorProjection (σ 1)) q (c q))
    (act₁ : ∀ x b q, (x,b,q) ∈ (A.graphFamily.permuteVF σ).verticalCarrier →
      f b q = 0 ∨ rv O (f b q) = rv O x)
    (act₂ : ∀ x q, (x,q) ∈ A.graphFamily.factorProjection (σ 1) →
      c q = 0 ∨ rv O (c q) = rv O x) :
    ∃ (D : StandardContraction .pseudo A.graphFamily σ) (T : A.TwoCellTerminal D),
      (∀ t, t ∈ D.terminalObject.carrier ↔
        A.translatedProjection (σ 1) c (T.old t) (T.labels t (σ 1)) ∧
          L₁ (T.old t) (T.labels t (σ 0))) ∧
      (∀ p, T.old (D.contract p) = p.2) ∧
      ∃ C : PaperStandardContraction A.graphFamily σ,
        (A.measured C.val).Isomorphic (A.measured D) := by
  classical
  let X := A.graphFamily.permuteVF σ
  let H₀ : TaggedTranslationHead S X := ⟨f, hf, hfin, fun b q x y e => by
    rw [hshape, hshape, e]⟩
  let H := certifyTranslation head H₀ act₁
  let Y := H.toTagged.target
  -- On a realized tag each projection has a unique input lead.
  let lead := A.projectionLead
  let u : HistoryIndex 2 := lastIndex 2
  have hist_last (s v) : translationHistory O s v u = v := rfl
  have hY (b : Fin 1 → K) (t : HistoryIndex 2 ⊕ X.tags → RV0 O) :
      (b,t) ∈ Y.carrier ↔
        let q := t ∘ Sum.inr
        let v := t (.inl u)
        (b 0,q) ∈ A.graphFamily.factorProjection (σ 1) ∧ L₁ q v ∧
          t ∘ Sum.inl = translationHistory O (lead (σ 0) q) v := by
    refine (certifyTranslation_target_mem head H₀ act₁ b t).trans ?_
    let q := t ∘ Sum.inr
    let v := t (.inl u)
    constructor
    · rintro ⟨x, hx, ht⟩
      have hlead : lead (σ 0) q = rv O x :=
        A.projectionLead_eq cell _ _ (A.vertical_mem_projection σ 0 hx)
      have hv : v = rv O (x - f b q) := (congrFun ht u).trans (hist_last _ _)
      refine ⟨((hshape _ _ _).mp hx).1, ?_, ?_⟩
      · change L₁ q v
        rw [hv]
        exact ((hshape _ _ _).mp hx).2
      · change t ∘ Sum.inl = translationHistory O (lead (σ 0) q) v
        rw [hlead, hv]
        exact ht
    · rintro ⟨hb, hv, ht⟩
      obtain ⟨y, hy⟩ := rv_surjective O v
      let x := y + f b q
      have hrv : rv O (x - f b q) = v := by rw [show x - f b q = y from add_sub_cancel_right _ _, hy]
      have hx := (hshape x b q).mpr ⟨hb, hrv.symm ▸ hv⟩
      have hlead : lead (σ 0) q = rv O x :=
        A.projectionLead_eq cell _ _ (A.vertical_mem_projection σ 0 hx)
      refine ⟨x, hx, ?_⟩
      change t ∘ Sum.inl = translationHistory O (rv O x) (rv O (x - f b q))
      rw [← hlead, hrv]
      exact ht
  let J₀ : TaggedTranslationHead S Y :=
    ⟨fun _ t => c (t ∘ Sum.inr), tag_function_mixed_graph c Sum.inr hc,
      fun _ => hfin'.subset (by rintro _ ⟨t,rfl⟩; exact ⟨t ∘ Sum.inr,rfl⟩),
      fun b t x y e => by
        change (Fin.cons x b,t) ∈ Y.carrier ↔ (Fin.cons y b,t) ∈ Y.carrier
        exact (hY (Fin.cons x b) t).trans
          ((and_congr_left' (hstable _ _ _ e)).trans (hY (Fin.cons y b) t).symm)⟩
  have jact : ∀ x b t, (x,b,t) ∈ Y.verticalCarrier →
      J₀.center b t = 0 ∨ rv O (J₀.center b t) = rv O x := fun x b t hx =>
    act₂ x _ ((hY (Fin.cons x b) t).mp hx).1
  let J := certifyTranslation head J₀ jact
  let Z := J.toTagged.target
  let C : PaperStandardContraction A.graphFamily σ :=
    .ofRun A.graphFamily_headStart (.next H (.next J (.done Z)))
  obtain ⟨D, T, hD, hold⟩ := exists_pseudo_terminal_of_oldTags head A σ
    (A.graphFamily.factorProjection (σ 1)) L₁ f c hf hc hfin hfin' hshape hstable
  refine ⟨D, T, hD, hold, C, ?_⟩
  let keep : Unit ⊕ (Unit ⊕ A.graphFamily.tags) → Z.tags
    | .inl _ => .inl u
    | .inr (.inl _) => .inr (.inl u)
    | .inr (.inr i) => .inr (.inr i)
  let π : Fin D.arity → Fin C.val.arity :=
    C.val.tags.symm ∘ keep ∘ (translationOrderIndex A.graphFamily.tags σ).symm ∘ T.index
  let old : A.graphFamily.tags → Fin D.arity := T.index.symm ∘ Sum.inr
  let unnumber (t : Fin C.val.arity → RV0 O) : HistoryIndex 2 ⊕ (HistoryIndex 2 ⊕ X.tags) → RV0 O :=
    t ∘ C.val.tags.symm
  have old_eq (t : Fin C.val.arity → RV0 O) :
      T.old (t ∘ π) = unnumber t ∘ Sum.inr ∘ Sum.inr := by
    funext i
    change unnumber t (keep ((translationOrderIndex A.graphFamily.tags σ).symm
      (T.index (T.index.symm (.inr i))))) = _
    rw [T.index.apply_symm_apply]
    rfl
  have out₁ (t : Fin C.val.arity → RV0 O) :
      T.labels (t ∘ π) (σ 0) = unnumber t (.inr (.inl u)) := by
    change unnumber t (keep ((translationOrderIndex A.graphFamily.tags σ).symm
      (T.index (T.index.symm (.inl (σ 0)))))) = _
    rw [T.index.apply_symm_apply]
    change unnumber t (keep (Fin.cases _ _ (σ.symm (σ 0)))) = _
    rw [σ.symm_apply_apply]
    rfl
  have out₂ (t : Fin C.val.arity → RV0 O) :
      T.labels (t ∘ π) (σ 1) = unnumber t (.inl u) := by
    change unnumber t (keep ((translationOrderIndex A.graphFamily.tags σ).symm
      (T.index (T.index.symm (.inl (σ 1)))))) = _
    rw [T.index.apply_symm_apply]
    change unnumber t (keep (Fin.cases _ _ (σ.symm (σ 1)))) = _
    rw [σ.symm_apply_apply]
    rfl
  -- Restore the two input leads and their collapse markers from the retained tags and labels.
  let extend (t : Fin D.arity → RV0 O) : HistoryIndex 2 ⊕ (HistoryIndex 2 ⊕ X.tags) → RV0 O :=
    Sum.elim (translationHistory O (lead (σ 1) (T.old t)) (T.labels t (σ 1)))
      (Sum.elim (translationHistory O (lead (σ 0) (T.old t)) (T.labels t (σ 0))) (T.old t))
  have terminal (t : Fin C.val.arity → RV0 O) :
      t ∈ C.val.terminalObject.carrier ↔
        t ∘ π ∈ D.terminalObject.carrier ∧ unnumber t = extend (t ∘ π) := by
    let r := unnumber t
    let q := r ∘ Sum.inr ∘ Sum.inr
    let v := r (.inl u)
    let w := r (.inr (.inl u))
    have reduced : t ∘ π ∈ D.terminalObject.carrier ↔
        (∃ x, (x,q) ∈ A.graphFamily.factorProjection (σ 1) ∧ rv O (x - c q) = v) ∧ L₁ q w := by
      refine (hD (t ∘ π)).trans ?_
      change A.translatedProjection (σ 1) c (T.old (t ∘ π)) (T.labels (t ∘ π) (σ 1)) ∧
        L₁ (T.old (t ∘ π)) (T.labels (t ∘ π) (σ 0)) ↔ _
      rw [old_eq t, out₁ t, out₂ t]
      rfl
    refine (certifyTranslation_target_mem head J₀ jact Fin.elim0 r).trans
      (Iff.trans ?_ (and_congr_left' reduced.symm))
    have extend_eq : extend (t ∘ π) = Sum.elim (translationHistory O (lead (σ 1) q) v)
        (Sum.elim (translationHistory O (lead (σ 0) q) w) q) := by
      simp only [extend, old_eq, out₁, out₂, q, v, w, r]
    constructor
    · rintro ⟨x, hx, ht⟩
      obtain ⟨hx, hw, hr⟩ := (hY (Fin.cons x Fin.elim0) (r ∘ Sum.inr)).mp hx
      have hv : v = rv O (x - c q) := (congrFun ht u).trans (hist_last _ _)
      have hlead : lead (σ 1) q = rv O x := A.projectionLead_eq cell (σ 1) q hx
      refine ⟨⟨⟨x, hx, hv.symm⟩, hw⟩, extend_eq.symm ▸ funext ?_⟩
      rintro (j | (j | j))
      · exact (congrFun ht j).trans
          (congrArg₂ (fun s a => translationHistory O s a j) hlead.symm hv.symm)
      · exact congrFun hr j
      · rfl
    · rintro ⟨⟨⟨x, hx, hv⟩, hw⟩, hr⟩
      change rv O (x - c q) = v at hv
      have er := hr.trans extend_eq
      have hlead := A.projectionLead_eq cell (σ 1) q hx
      refine ⟨x, (hY (Fin.cons x Fin.elim0) (r ∘ Sum.inr)).mpr ⟨hx, hw, ?_⟩, ?_⟩
      · funext j
        exact congrFun er (.inr (.inl j))
      · change r ∘ Sum.inl = translationHistory O (rv O x) (rv O (x - c q))
        rw [← hlead, hv]
        exact funext fun j => congrFun er (.inl j)
  have keep_label (i : Fin 2) : π (D.labelIndex i) = C.val.labelIndex i := by
    obtain ⟨i, rfl⟩ := σ.surjective i
    change C.val.tags.symm (keep ((translationOrderIndex A.graphFamily.tags σ).symm
      (T.index (D.labelIndex (σ i))))) =
      C.val.tags.symm (Z.select (Fin.addCases (fun j => Fin.natAdd 0 (σ.symm j)) (Fin.castAdd 2)
        (Fin.castAdd 0 (σ i))))
    rw [T.index_label, Fin.addCases_left, σ.symm_apply_apply]
    fin_cases i
    · change C.val.tags.symm (keep (Fin.cases _ _ (σ.symm (σ 0)))) = _
      rw [σ.symm_apply_apply]
      rfl
    · change C.val.tags.symm (keep (Fin.cases _ _ (σ.symm (σ 1)))) = _
      rw [σ.symm_apply_apply]
      rfl
  refine measured_iso_of_terminal_projection I A C.val D π ⟨?_, ?_, ?_⟩ keep_label old ?_ (fun p _ => hold p)
  · exact fun _ ht => ((terminal _).mp ht).1
  · intro t ht t' ht' eq
    have h : unnumber t = unnumber t' := by
      rw [((terminal t).mp ht).2, ((terminal t').mp ht').2]
      exact congrArg extend eq
    funext i
    have hi := congrFun h (C.val.tags i)
    change t (C.val.tags.symm (C.val.tags i)) = t' (C.val.tags.symm (C.val.tags i)) at hi
    rwa [C.val.tags.symm_apply_apply] at hi
  · intro t ht
    let v := extend t ∘ C.val.tags
    have hv : unnumber v = extend t :=
      funext fun i => congrArg (extend t) (C.val.tags.apply_symm_apply i)
    have hkeep : v ∘ π = t := by
      apply T.ext_of_labels_of_old
      · funext i
        obtain ⟨i, rfl⟩ := σ.surjective i
        fin_cases i
        · exact (out₁ v).trans (congrFun hv (.inr (.inl u)))
        · exact (out₂ v).trans (congrFun hv (.inl u))
      · rw [old_eq, hv]
        rfl
    exact ⟨v, (terminal v).mpr ⟨hkeep.symm ▸ ht, hv.trans (congrArg extend hkeep).symm⟩, hkeep⟩
  · intro p _
    change T.old (C.val.contract p ∘ π) = p.2
    rw [old_eq]
    let a := (p.1 ∘ σ, p.2)
    funext i
    change (C.val.lift a).2 (C.val.tags (C.val.tags.symm (.inr (.inr i)))) = p.2 i
    exact (congrArg (C.val.lift a).2 (C.val.tags.apply_symm_apply _)).trans
      ((congrFun (J.toTagged.liftPoint_tags (contractHead H.toTagged.liftPoint a)) (.inr i)).trans
        (congrFun (H.toTagged.liftPoint_tags a) i))

end ContractionPair
end IntegrationTCVF.Section5

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)]
  {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {m : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

namespace ContractionPair

/-- The two orders of a two-cell with tag-dependent volume form have certified pseudo
contractions whose degree-two measured RV classes agree. -/
theorem lemma_5_22_tag_form_paper (I : RVAlgebraInputs S)
    {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    (charts : PositioningChartHypotheses S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (pts : BaseVFPoints S) (A : ContractionPair S 2 m 0) (cell : IsTwoCellFamily S A.planeFamily)
    (tagForm : ∃ w : (Fin m → RV0 O) → RV0 O, ∀ p ∈ A.carrier, A.form p = w p.2) :
    A.HasEqualMeasuredOrdersPaper := by
  classical
  let instTopology := Preorder.topology K
  let X := A.graphFamily
  let instFiniteTags : Finite X.tags := X.finiteTags
  obtain ⟨w, hw⟩ := tagForm
  obtain ⟨ε, hεS, hε, small⟩ := exists_small_base_point Icov pts
  have hbase : head.minusOne.realize (Empty.elim : Empty → K) ∈
      vfReductOfSortedSubstructure O hO.out P S :=
    FirstOrder.Language.Term.realize_mem _ _ (fun i => i.elim)
  let default : S.carrier .vf := ⟨_, hbase⟩
  obtain ⟨G⟩ := A.exists_uniform_nonproduct_positioning_of_tag_form hw cell charts head default
  obtain ⟨B₀⟩ := G.exists_centerData S head charts hε small default
  obtain ⟨B, actD, actE⟩ := exists_paper_centerData Icov.section2.terms cell B₀
  have center (i : Fin 2) (b : (X.tags → RV0 O) → K) (hb : A.ProjectionFocusGraph b)
      (hs : ∀ q, CentersFiber O (A.nonproductFamily.factorProjection i) q (b q))
      (ha : ∀ x q, (x,q) ∈ A.nonproductFamily.factorProjection i → b q = 0 ∨ rv O (b q) = rv O x) :
      ∃ c : (X.tags → RV0 O) → K, A.ProjectionFocusGraph c ∧
        (∀ q, CentersFiber O (X.factorProjection i) q (c q)) ∧
        (∀ q ∉ X.productFibers, c q = b q) ∧
        ∀ x q, (x,q) ∈ X.factorProjection i → c q = 0 ∨ rv O (c q) = rv O x := by
    obtain ⟨d, hd, hds⟩ := tagged_definable_center O hO.out P S head
      (charts.saturatedCenters X.tags X.finiteTags) charts.immediate hε small default
      (X.factorProjection i) (X.factorProjection_mixed_definable i) (A.projection_shapes_of_tag_form hw cell i)
    obtain ⟨d, hd, hds, hact⟩ := exists_paper_projection_focus Icov.section2.terms cell i d hd hds
    let c (q : X.tags → RV0 O) := if q ∈ X.productFibers then d q else b q
    refine ⟨c, DefinableRelation.cases_graph X.productFibers_definable (fun a => c (a .rv))
      (fun a => d (a .rv)) (fun a => b (a .rv)) hd hb
      (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h), ?_, fun _ h => ite_eq_right h, ?_⟩
    · intro q
      by_cases hq : q ∈ X.productFibers
      · simpa only [c, ite_eq_left hq] using hds q
      · intro x y eq
        rw [← A.nonproduct_factorProjection q hq i x, ← A.nonproduct_factorProjection q hq i y]
        exact hs q x y (by simpa only [c, ite_eq_right hq] using eq)
    · intro x q hx
      by_cases hq : q ∈ X.productFibers
      · simpa only [c, ite_eq_left hq] using hact x q hx
      · simpa only [c, ite_eq_right hq] using ha x q ((A.nonproduct_factorProjection q hq i x).mpr hx)
  obtain ⟨d, hd, hds, hdn, hda⟩ := center 0 B.centerD B.centerDDef B.centersD actD
  obtain ⟨e, he, hes, hen, hea⟩ := center 1 B.centerE B.centerEDef B.centersE actE
  obtain ⟨H, hH⟩ := A.first_positioned_focus_order21 head B hε small e he (fun q _ => hes q)
  obtain ⟨J, hJ⟩ := A.first_positioned_focus_order12 head B hε small d hd (fun q _ => hds q)
  let Q : A.PositionedFocusPair B := ⟨d,e,hd,he,hds,hes,hdn,hen,H,J,hH,hJ⟩
  have focus21 (x b q) (hx : (x,b,q) ∈ (X.permuteVF order21).verticalCarrier) :
      H.focus b q = 0 ∨ rv O (H.focus b q) = rv O x := by
    by_cases hq : q ∈ A.graphFamily.productFibers
    · have hp : (x,q) ∈ X.factorProjection 1 := A.vertical_mem_projection order21 0 hx
      have hh : H.focus b q = e q :=
        (congrFun (congrFun hH b) q).trans (ite_eq_left hq)
      rw [hh]
      exact hea x q hp
    · exact Or.inr (Q.first21_rv_eq cell hq hx)
  have focus12 (x b q) (hx : (x,b,q) ∈ (X.permuteVF order12).verticalCarrier) :
      J.focus b q = 0 ∨ rv O (J.focus b q) = rv O x := by
    by_cases hq : q ∈ A.graphFamily.productFibers
    · have hp : (x,q) ∈ X.factorProjection 0 := A.vertical_mem_projection order12 0 hx
      have hj : J.focus b q = d q :=
        (congrFun (congrFun hJ b) q).trans (ite_eq_left hq)
      rw [hj]
      exact hda x q hp
    · exact Or.inr (Q.first12_rv_eq cell hq hx)
  have finite (c : (X.tags → RV0 O) → K) (hc : A.ProjectionFocusGraph c) : (range c).Finite :=
    finite_tagged_center_range O hO.out P S head hε small (n := 0) (fun _ => c)
      (tag_function_mixed_graph c id hc) Fin.elim0
  have graphH := positioningFocus_definable A e G.position he G.positionDef
  have graphJ := positioningFocus_definable A d B.inverse hd B.inverseDef
  obtain ⟨U₀, U, hU, oldU, C, isoC⟩ := exists_certified_terminal_of_oldTags I head A cell order21
    _ H.focus d (hH.symm ▸ graphH) hd H.finite (finite d hd) H.shape hds focus21 hda
  obtain ⟨V₀, V, hV, oldV, D, isoD⟩ := exists_certified_terminal_of_oldTags I head A cell order12
    _ J.focus e (hJ.symm ▸ graphJ) he J.finite (finite e he) J.shape hes focus12 hea
  let T : A.PositionedTerminals (kind := .pseudo) B :=
    ⟨U₀, V₀, U, V, d, e, hdn, hen, hU, hV⟩
  have hform : T.ReadsForms (fun q => q (Fin.last m)) :=
    ⟨A.measured_form_of_tags U₀ U.old (fun p _ => oldU p),
      A.measured_form_of_tags V₀ V.old (fun p _ => oldV p)⟩
  have eq := T.paper_pseudo_order_class_eq I head hform
    (T.inside_piece_iso_of_read_forms I head hform hε small _ _ (fun _ h => h))
    (T.exterior_piece_classes_of_read_forms I head hform ⟨ε,hεS⟩ hε small)
  exact ⟨D, C, (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) isoD).trans
    (eq.trans (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) isoC).symm)⟩

/-- A two-cell with constant volume form has equal measured classes for its two
certified pseudo contraction orders. -/
theorem lemma_5_22_paper (I : RVAlgebraInputs S)
    {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    (charts : PositioningChartHypotheses S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (pts : BaseVFPoints S) (A : ContractionPair S 2 m 0) (cell : IsTwoCellFamily S A.planeFamily)
    (constant : ∃ w, ∀ p ∈ A.carrier, A.form p = w) : A.HasEqualMeasuredOrdersPaper := by
  obtain ⟨w, hw⟩ := constant
  exact lemma_5_22_tag_form_paper I Icov charts head pts A cell ⟨fun _ => w, hw⟩

end ContractionPair
end IntegrationTCVF.Section5

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {T : L.Theory} [T.IsUniversal]
  {Tv : (convexLanguage L).Theory} {powerGraph : E → L.Formula (Fin 2)}

/-- Over an admissible base, a two-cell family with tag-dependent form has equal measured
classes for its two certified pseudo contraction orders. -/
theorem TCVFModel.lemma_5_22_tag_form_paper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {m : ℕ} (A : ContractionPair S 2 m 0),
      IsTwoCellFamily S A.planeFamily →
      (∃ w : (Fin m → RV0 M.d.ring) → RV0 M.d.ring, ∀ p ∈ A.carrier, A.form p = w p.2) →
      A.HasEqualMeasuredOrdersPaper := by
  let instField := M.d.field
  let instOrder := M.d.order
  let instRing := M.d.orderedRing
  let instStructure := M.d.languageStructure
  let instResidueStructure := M.d.residueStructure
  let instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS m A cell tagForm
  obtain ⟨I, _⟩ := M.exists_rvAlgebraInputs hS
  let prep := M.preparationInputs hS
  obtain ⟨t, ht⟩ := prep.minusOne
  obtain ⟨f, hf⟩ := prep.fieldTerms
  let head : HeadPreparationHypotheses (L := L) M.d.ring M.d.convex M.d.rvPowers.pow S :=
    ⟨t, ht, f, hf, prep.sat, prep.immediate⟩
  exact ContractionPair.lemma_5_22_tag_form_paper I M.toPaperModel.covarianceInputs
    (M.positioningCharts hS.2) head (M.toPaperModel.baseVFPoints hS.1) A cell tagForm

/-- The two certified pseudo contraction orders of a two-cell family with constant form
have equal measured classes over an admissible base. -/
theorem TCVFModel.lemma_5_22_paper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {m : ℕ} (A : ContractionPair S 2 m 0),
      IsTwoCellFamily S A.planeFamily →
      (∃ w, ∀ p ∈ A.carrier, A.form p = w) → A.HasEqualMeasuredOrdersPaper := by
  intro S hS m A cell constant
  obtain ⟨w, hw⟩ := constant
  exact M.lemma_5_22_tag_form_paper hS A cell ⟨fun _ => w, hw⟩

end IntegrationTCVF.Section5

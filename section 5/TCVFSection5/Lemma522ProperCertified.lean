module

public import TCVFSection5.Lemma514Certified
public import TCVFSection5.PaperProperHeads
public import TCVFSection5.Lemma521
public import TCVFSection5.Lemma522
public import TCVFSection5.Lemma523
public import TCVFSection5.PaperInputsRV
import all TCVFSection5.Lemma514Certified
import all TCVFSection5.PaperHeadsCertified
import all TCVFSection5.Lemma522
import all TCVFSection5.Lemma522ProperReadout
import all TCVFSection5.Lemma522Preparations
import all TCVFSection5.Lemma522Exterior

/-! The two proper contraction orders of a plane cell with their measured terminal classes. -/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I

attribute [local instance] Preorder.topology

set_option maxHeartbeats 1600000

section

open Classical

local notation:max "UnPt" r:arg => ((Fin 1 → K) × (Fin r → RV0 O))

variable {r : ℕ}

/-- A single aperture move is a descending proper chain from the fully live mask. -/
private theorem exists_descendingApertureStage (I : CovarianceInputs (L := L) O P F)
    {D : Set (UnPt r)} (hD : MixedPred S (fun a t => (a,t) ∈ D))
    (hDp : IsProperInvariant O D) (hDb : IsDoublyBoundedVF O (Prod.fst '' D))
    {Q : Set (Fin r → RV0 O)} (hQ : isRVSet M₀ S Q)
    (c : (Fin r → RV0 O) → K)
    (hc : MixedPred S (I := Fin 1 ⊕ Unit) (R := Fin r) (fun a t => a (.inr ()) = c t))
    {d e : K} (hd : d ∈ S.carrier .vf) (hd₀ : d ≠ 0)
    (he : e ∈ S.carrier .vf) (he₀ : e ≠ 0) (he₁ : O.valuation e ≤ 1)
    (hnear : ∀ p ∈ D, p.2 ∈ Q → ∀ y, O.valuation (y - p.1 0) < O.valuation d →
      unaryAperturePoint y p.2 ∈ D)
    (hlower : ∀ p ∈ D, p.2 ∈ Q → O.valuation d ≤ O.valuation (p.1 0))
    (hap : ∀ p ∈ D, p.2 ∈ Q → O.valuation (p.1 0) * O.valuation e < O.valuation d) :
    ∃ lift : UnPt r → UnPt ((1 + r) + 1), IsPaperProperSpecialCovariant S (fun _ _ => True) D lift ∧
      ∀ p ∈ D, lift p = unaryAperturePoint (if p.2 ∈ Q then unaryApertureMove O (c p.2) e (p.1 0) else p.1 0)
        (Fin.snoc ((regularize O p).2)
          (if p.2 ∈ Q ∧ unaryApertureCap O (c p.2) e (p.1 0) then rv O 2 else rv O 1)) := by
  let R := regularize (n := 1) (r := r) O
  let D₀ := R '' D
  let old := Fin.natAdd 1 (m := r)
  let lead := Fin.castAdd r (0 : Fin 1)
  let Q₀ : Set (Fin (1 + r) → RV0 O) := {t | t ∘ old ∈ Q}
  let c₀ (t : Fin (1 + r) → RV0 O) := if t ∈ Q₀ then c (t ∘ old) else 0
  have hkeep (p : UnPt r) : (R p).2 ∘ old = p.2 := funext (Fin.append_right _ _)
  have hlead (p : UnPt r) : (R p).2 lead = rv O (p.1 0) :=
    Fin.append_left (rv O ∘ p.1) p.2 (0 : Fin 1)
  have hR := IsContSpecialCovariant.regularize (S := S) (kind := .proper) D ⟨hDp,hDb,hDp.doublyBounded⟩
  obtain ⟨hD₀p,hD₀b⟩ := hR.toSpecial.isProperInvariant_image I hDp hDb
  have hD₀ := mixedPred_image (hR.toSpecial.mixedPred_graph I.section2.terms hD)
  have hreg (p : UnPt (1 + r)) (hp : p ∈ D₀) : p.2 lead = rv O (p.1 0) := by
    obtain ⟨q, _, rfl⟩ := hp
    exact hlead q
  have hc₀ : MixedPred S (I := Fin 1 ⊕ Unit) (R := Fin (1 + r)) (fun a t => a (.inr ()) = c₀ t) :=
    maskedFocus_definable (isRVSet_comap_numbering hQ old) I.section2.terms (hc.comap id old)
  have hon (t : Fin (1 + r) → RV0 O) (ht : O.valuation d ≤ O.valuation (c₀ t)) : t ∈ Q₀ := by
    by_contra ht'
    exact ((map_ne_zero O.valuation).mpr hd₀) (le_antisymm (by simpa [c₀, ht'] using ht) zero_le)
  have hi (t : Fin (1 + r) → RV0 O) (ht : O.valuation d ≤ O.valuation (c₀ t)) :
      IsInvariant O (fun _ : Fin 1 => O.valuation d) (vfFiber D₀ t) := by
    refine (isInvariant_const_iff ((map_ne_zero O.valuation).mpr hd₀)).mpr fun a ha b hab => ?_
    obtain ⟨p,hp,eq⟩ : ∃ p ∈ D, R p = (a,t) := ha
    have hva : p.1 = a := congrArg Prod.fst eq
    have hvt : (R p).2 = t := congrArg Prod.snd eq
    have hq : p.2 ∈ Q := by simpa only [Q₀, mem_ofPred_eq, ← hvt, hkeep] using hon t ht
    have hclose : O.valuation (b 0 - p.1 0) < O.valuation d := by
      rw [hva]
      exact mem_openPolydisc.mp hab 0
    refine ⟨unaryAperturePoint (b 0) p.2, hnear p hp hq _ hclose, Prod.ext ?_ ?_⟩
    · exact funext fun i => congrArg b (Fin.eq_zero i).symm
    · rw [← hvt]
      change Fin.append _ p.2 = Fin.append _ p.2
      congr 1
      funext i
      rw [Fin.eq_zero i]
      exact rv_eq_of_valuation_sub_lt (hclose.trans_le (hlower p hp hq))
  have bounds (p : UnPt (1 + r)) (hp : p ∈ D₀) (ht : O.valuation d ≤ O.valuation (c₀ p.2)) :
      O.valuation d ≤ O.valuation (p.1 0) ∧ O.valuation (p.1 0) * O.valuation e ≤ O.valuation d := by
    obtain ⟨q,hq,rfl⟩ := hp
    have hqQ : q.2 ∈ Q := by simpa only [Q₀, mem_ofPred_eq,hkeep] using hon (R q).2 ht
    exact ⟨hlower q hq hqQ, (hap q hq hqQ).le⟩
  obtain ⟨T,hT,hdef,hfocus,heq,hloc⟩ := exists_proper_unary_center_on_locus I lead hD₀ hD₀p hD₀b
    hreg c₀ hc₀ hd hd hd₀ he he₀ he₁ hi (fun p hp h => (bounds p hp h).1) (fun p hp h => (bounds p hp h).2)
  let J (z : UnPt ((1 + r) + 1)) : Finset (Fin 1) :=
    if ∃ p ∈ D₀, T.lift p = z ∧ T.Collapsed p then ∅ else Finset.univ
  have hJ (p : UnPt (1 + r)) (hp : p ∈ D₀) :
      J (T.lift p) = if T.Collapsed p then (Finset.univ : Finset (Fin 1)).erase T.coord else Finset.univ := by
    by_cases hc : T.Collapsed p
    · have hex : ∃ q ∈ D₀, T.lift q = T.lift p ∧ T.Collapsed q := ⟨p, hp, rfl, hc⟩
      simp only [J, ite_eq_left hex, ite_eq_left hc]
      ext i
      simp [Subsingleton.elim i T.coord]
    · have hn : ¬ ∃ q ∈ D₀, T.lift q = T.lift p ∧ T.Collapsed q := by
        rintro ⟨q, hq, he, hqc⟩
        exact hc ((T.lift_injOn hT hq hp he) ▸ hqc)
      simp only [J, ite_eq_right hn, ite_eq_right hc]
  have hdesc : T.DescendsOn D₀ (fun _ => Finset.univ) := by
    refine ⟨fun _ _ _ => Finset.mem_univ _, ?_⟩
    intro p _ q _ _ _ hu
    rw [hfocus]
    exact congrArg c₀ (IntegrationTCVF.Section4.snd_eq_of_unliftPoint hu)
  refine ⟨T.lift ∘ R, .special ((IsDescendingSpecialOfLength.regularize (kind := .proper) D
    ⟨hDp, hDb, hDp.doublyBounded⟩ (fun _ _ => rfl)).comp
      (.centripetal D₀ T hT hdef ⟨hD₀p,hD₀b,hD₀p.doublyBounded⟩ trivial hdesc hJ)), fun p hp => ?_⟩
  have hc₀eq : c₀ (R p).2 = if p.2 ∈ Q then c p.2 else 0 := by
    simp only [c₀,Q₀,mem_ofPred_eq,hkeep]
  have loc : T.InLocus (R p) ↔ p.2 ∈ Q ∧ rv O (c p.2) = rv O (p.1 0) := by
    rw [hloc _ (mem_image_of_mem R hp), hc₀eq]
    change O.valuation d ≤ O.valuation (if p.2 ∈ Q then c p.2 else 0) ∧
      rv O (if p.2 ∈ Q then c p.2 else 0) = rv O (p.1 0) ↔ _
    by_cases hq : p.2 ∈ Q
    · simp only [hq,ite_true,true_and]
      refine and_iff_right_of_imp fun h => ?_
      have hv : O.valuation (c p.2) = O.valuation (p.1 0) := by
        simpa only [unsignedValue_rv] using congrArg (unsignedValue O) h
      exact hv ▸ hlower p hp hq
    · simp only [hq,ite_false,false_and, map_zero]
      exact ⟨fun h => ((map_ne_zero O.valuation).mpr hd₀ (le_antisymm h.1 zero_le)).elim, False.elim⟩
  have col : T.Collapsed (R p) ↔ p.2 ∈ Q ∧ unaryApertureCap O (c p.2) e (p.1 0) := by
    unfold Centripetal.Collapsed Centripetal.collapseRadius
    rw [loc, Fin.eq_zero T.coord, ← hT.center_value, ← hT.liftPoint_rv, unsignedValue_rv, heq]
    unfold unaryApertureCap
    rw [← and_assoc]
    refine and_congr_right fun ⟨hq,hr⟩ => ?_
    have hv : O.valuation (c p.2) = O.valuation (p.1 0) := by
      simpa only [unsignedValue_rv] using congrArg (unsignedValue O) hr
    have hc : c p.2 ≠ 0 := by
      apply (map_ne_zero O.valuation).mp
      rw [hv]
      exact ((pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hd₀)).trans_le (hlower p hp hq)).ne'
    rw [hfocus]
    change SameClass O (O.valuation (p.1 0) * O.valuation e) (p.1 0) (c₀ (R p).2) ↔ _
    rw [hc₀eq, ite_eq_left hq]
    rw [← hv, ← map_mul]
    exact sameClass_iff ((map_ne_zero O.valuation).mpr (mul_ne_zero hc he₀))
  refine Prod.ext (funext fun i => ?_) ?_
  · rw [Fin.eq_zero i]
    change (T.lift (R p)).1 0 = _
    unfold Centripetal.lift
    simp only [Fin.eq_zero T.coord, Function.update_self, hfocus, hc₀eq, heq, col, loc, unaryAperturePoint]
    change p.1 0 - (if p.2 ∈ Q ∧ unaryApertureCap O (c p.2) e (p.1 0) then _ else _) = _
    by_cases hq : p.2 ∈ Q
    · simp only [hq,true_and,ite_true,unaryApertureMove]
      split_ifs <;> first | rfl | exact sub_zero _
    · simp only [hq,false_and,ite_false,sub_zero]
  · simp only [Function.comp_apply, Centripetal.lift, unaryAperturePoint, col, R]

end

private theorem paperFiber_presentation_of_graph
    {n k r q : ℕ} {X : Fam (n + 1) k} {J : Type} [Finite J]
    (I : CovarianceInputs (L := L) O P F) (src : Fin r ≃ X.tags)
    (f : Pt (n + 1) X.tags → Pt (n + 1) J) (b : Fin n → K) (t : X.tags → RV0 O)
    (G : Pt 1 (Fin r) → Pt 1 (Fin q))
    (hG : IsPaperProperSpecialCovariant (paperMixedBase S b t) (fun _ _ => True)
      (paperFiberSource X src b t) G)
    (keep : ∀ p ∈ X.carrier, (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ)
    (graph : MixedPred S (paperHeadGraph X.carrier f))
    (field : ∀ p ∈ paperFiberSource X src b t, (G p).1 0 = (f (Fin.cons (p.1 0) b, t)).1 0)
    (tags : ∀ p ∈ paperFiberSource X src b t, ∀ p' ∈ paperFiberSource X src b t,
      paperRawLabels (G p) = paperRawLabels (G p') ↔
        (f (Fin.cons (p.1 0) b, t)).2 = (f (Fin.cons (p'.1 0) b, t)).2) :
    PaperFiberPresentation X src b t f G := by
  classical
  let instFiniteTags := X.finiteTags
  let U := paperFiberSource X src b t
  let B := paperMixedBase S b t
  let W := paperRawLabels '' (G '' U)
  let out (p : Pt 1 (Fin r)) := (f (Fin.cons (p.1 0) b, t)).2
  let code (a : Unit ⊕ Fin q → RV0 O) : J → RV0 O :=
    if h : ∃ p ∈ U, paperRawLabels (G p) = a then out h.choose else fun _ => 0
  have eval p (hp : p ∈ U) : code (paperRawLabels (G p)) = out p := by
    have h : ∃ z ∈ U, paperRawLabels (G z) = paperRawLabels (G p) := ⟨p, hp, rfl⟩
    simpa only [code, dite_eq_left h] using (tags _ h.choose_spec.1 _ hp).mp h.choose_spec.2
  refine ⟨code, ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ _ ⟨_, ⟨p', hp', rfl⟩, rfl⟩ h
    exact (tags p hp p' hp').mpr ((eval p hp).symm.trans (h.trans (eval p' hp')))
  · have hD := paperFiberSource_mixedPred X src b t
    have hpG := hG.mixedPred_graph I.section2.terms hD
    have hbase := centerBase_subset_paperMixedBase S b t
    have hpin (j : X.tags) : t j ∈ B.carrier .rv :=
      ((M₀).termGeneratedAssignment (namedTuple S (mixedAssignment b t)) .rv (.inr j)).property
    have hpinDef : MixedPred B (I := Fin 1 ⊕ Fin (n + 1)) (R := X.tags)
        (fun _ a => a = t) :=
      (MixedPred.iInter fun j : X.tags => mixedPred_rv_eq_param j _ (hpin j)).congr
        fun _ _ => ⟨funext, congrFun⟩
    let ix : Fin (n + 1) ⊕ Fin (n + 1) →
        ((Fin 1 ⊕ Fin (n + 1)) ⊕ Fin n) :=
      Sum.elim (Fin.cases (.inl (.inl 0)) Sum.inr) (Sum.inl ∘ Sum.inr)
    have hfix : MixedPred B (I := Fin 1 ⊕ Fin (n + 1)) (R := X.tags ⊕ J)
        (fun v a => paperHeadGraph X.carrier f (Sum.elim v b ∘ ix) a) :=
      (mixedPred_fixTail (graph.comap ix id) b).mono hbase
    have hix (v : Fin 1 ⊕ Fin (n + 1) → K) :
        Sum.elim v b ∘ ix ∘ Sum.inl = Fin.cons (v (.inl 0)) b :=
      funext fun j => Fin.cases rfl (fun _ => rfl) j
    have hpinGraph : MixedPred B (I := Fin 1 ⊕ Fin (n + 1)) (R := J)
        (fun v a => (Fin.cons (v (.inl 0)) b, t) ∈ X.carrier ∧
          f (Fin.cons (v (.inl 0)) b, t) = (v ∘ Sum.inr, a)) := by
      refine (((hfix.comap (Sum.inl : (Fin 1 ⊕ Fin (n + 1)) → _ ⊕ Empty)
        (Sum.elim Sum.inr Sum.inl)).and (hpinDef.comap Sum.inl Sum.inr)).exists_mixed
        (Y := Empty) (Z := X.tags)).congr fun v a => ?_
      change (∃ (_ : Empty → K) (w : X.tags → RV0 O),
        ((Sum.elim v b ∘ ix ∘ Sum.inl, w) ∈ X.carrier ∧
          f (Sum.elim v b ∘ ix ∘ Sum.inl, w) = (v ∘ Sum.inr, a)) ∧ w = t) ↔ _
      rw [hix]
      exact ⟨fun ⟨_, _, hw, rfl⟩ => hw, fun h => ⟨Empty.elim, t, h, rfl⟩⟩
    let FI := Fin 1 ⊕ (Fin 1 ⊕ Fin (n + 1))
    let RI := (Unit ⊕ Fin q) ⊕ J
    let ig : Fin 1 ⊕ Fin 1 → FI := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
    let iff' : Fin 1 ⊕ Fin (n + 1) → FI := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
    let rr : Fin r ⊕ Fin q → RI ⊕ Fin r :=
      Sum.elim Sum.inr (Sum.inl ∘ Sum.inl ∘ Sum.inr)
    let rrg : Unit → RI ⊕ Fin r := Sum.inl ∘ Sum.inl ∘ Sum.inl
    have hrel := ((hpG.comap ig rr).and (hpinGraph.comap iff' (Sum.inl ∘ Sum.inr))).and
      (mixedPred_rv_eq (S := B) (.inr (.inl (0 : Fin 1))) (rrg ()))
    apply IntegrationTCVF.Section4.isRVSet_of_mixedPred (S := B)
    refine ((hrel.comap Sum.inr id).exists_mixed (Y := FI) (Z := Fin r)).congr fun _ a => ?_
    change (∃ (v : FI → K) (w : Fin r → RV0 O),
      (((v ∘ Sum.inl,w) ∈ U ∧ G (v ∘ Sum.inl,w) = (v ∘ Sum.inr ∘ Sum.inl, a ∘ Sum.inl ∘ Sum.inr)) ∧
        (Fin.cons (v (.inl 0)) b,t) ∈ X.carrier ∧
          f (Fin.cons (v (.inl 0)) b,t) = (v ∘ Sum.inr ∘ Sum.inr,a ∘ Sum.inr)) ∧
        a (.inl (.inl ())) = rv O (v (.inr (.inl 0)))) ↔ _
    constructor
    · rintro ⟨v, w, ⟨⟨hp, hgp⟩, ⟨_, hf⟩⟩, hr⟩
      let p : Pt 1 (Fin r) := (v ∘ Sum.inl, w)
      change p ∈ U at hp
      have hs : paperRawLabels (G p) = a ∘ Sum.inl := by
        funext i
        cases i with
        | inl i =>
          cases i
          change a (.inl (.inl ())) = rv O (v (.inr (.inl 0))) at hr
          exact (congrArg (fun z : Pt 1 (Fin q) => rv O (z.1 0)) hgp).trans hr.symm
        | inr i => exact congrFun (congrArg Prod.snd hgp) i
      exact ⟨⟨_, mem_image_of_mem _ hp, hs⟩, hs ▸ (eval p hp).trans (congrArg Prod.snd hf)⟩
    · rintro ⟨⟨_, ⟨p, hp, rfl⟩, hraw⟩, hc⟩
      let v : FI → K := Sum.elim p.1 (Sum.elim (G p).1 (f (Fin.cons (p.1 0) b, t)).1)
      refine ⟨v, p.2, ⟨⟨hp, Prod.ext rfl (funext fun i => congrFun hraw (.inr i))⟩,
        ⟨hp.2, Prod.ext rfl ?_⟩⟩, (congrFun hraw (.inl ())).symm⟩
      exact (eval p hp).symm.trans (hraw ▸ hc)
  · intro p hp
    rw [eval p hp, field p hp]
    refine Prod.ext ?_ rfl
    exact (Fin.cons_self_tail _).symm.trans (congrArg (Fin.cons _) ((keep _ hp.2).trans
      (Fin.cons_comp_succ _ _)))

private theorem pinnedFocusGraph {n k r : ℕ} {X : Fam (n + 1) k}
    (_src : Fin r ≃ X.tags) (b : Fin n → K) (t : X.tags → RV0 O)
    (c : (Fin n → K) → (X.tags → RV0 O) → K)
    (hc : MixedPred S (I := Fin n ⊕ Unit) (R := X.tags)
      (fun v w => v (.inr ()) = c (v ∘ Sum.inl) w)) :
    MixedPred (paperMixedBase S b t) (I := Fin 1 ⊕ Unit) (R := Fin r)
      (fun v _ => v (.inr ()) = c b t) := by
  let B := paperMixedBase S b t
  let instFiniteTags := X.finiteTags
  let ix : Fin n ⊕ Unit → (Fin 1 ⊕ Unit) ⊕ Fin n := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
  have hbase := centerBase_subset_paperMixedBase S b t
  have hc' : MixedPred B (I := Fin 1 ⊕ Unit) (R := X.tags)
      (fun v w => v (.inr ()) = c b w) :=
    (mixedPred_fixTail ((hc.comap ix id).congr fun _ _ => Iff.rfl) b).mono hbase
  have hpin (j : X.tags) : t j ∈ B.carrier .rv :=
    ((M₀).termGeneratedAssignment (namedTuple S (mixedAssignment b t)) .rv (.inr j)).property
  have hpinDef : MixedPred B (I := Fin 1 ⊕ Unit) (R := X.tags) (fun _ a => a = t) :=
    (MixedPred.iInter fun j : X.tags => mixedPred_rv_eq_param j _ (hpin j)).congr
      fun _ _ => ⟨funext, congrFun⟩
  refine (((hc'.and hpinDef).comap (Sum.inl : (Fin 1 ⊕ Unit) → _ ⊕ Empty)
    (Sum.inr : X.tags → Fin r ⊕ X.tags)).exists_mixed (Y := Empty) (Z := X.tags)).congr fun v w => ?_
  change (∃ (_ : Empty → K) (a : X.tags → RV0 O), v (.inr ()) = c b a ∧ a = t) ↔ _
  exact ⟨fun ⟨_, _, h, rfl⟩ => h, fun h => ⟨Empty.elim, t, h, rfl⟩⟩

private theorem pinnedProperAperture {n k r : ℕ} {X : Fam (n + 1) k}
    (I : CovarianceInputs (L := L) O P F) (src : Fin r ≃ X.tags)
    (b : Fin n → K) (t : X.tags → RV0 O)
    (hX : IsProperInvariant O X.carrier)
    (c : (Fin n → K) → (X.tags → RV0 O) → K)
    (hc : MixedPred S (I := Fin n ⊕ Unit) (R := X.tags)
      (fun v w => v (.inr ()) = c (v ∘ Sum.inl) w))
    {d e : K} (hd : d ∈ S.carrier .vf) (hd₀ : d ≠ 0)
    (he : e ∈ S.carrier .vf) (he₀ : e ≠ 0) (he₁ : O.valuation e ≤ 1)
    (hnear : ∀ x, (Fin.cons x b, t) ∈ X.carrier → ∀ y, O.valuation (y - x) < O.valuation d →
      (Fin.cons y b, t) ∈ X.carrier)
    (hlower : ∀ x, (Fin.cons x b, t) ∈ X.carrier → O.valuation d ≤ O.valuation x)
    (hap : ∀ x, (Fin.cons x b, t) ∈ X.carrier → O.valuation x * O.valuation e < O.valuation d) :
    ∃ G : Pt 1 (Fin r) → Pt 1 (Fin ((1 + r) + 1)),
      IsPaperProperSpecialCovariant (paperMixedBase S b t) (fun _ _ => True)
        (paperFiberSource X src b t) G ∧
      ∀ p ∈ paperFiberSource X src b t, G p =
        unaryAperturePoint (unaryApertureMove O (c b t) e (p.1 0))
          (Fin.snoc ((Section4.regularize O p).2) (properApertureMarker O (c b t) e (p.1 0))) := by
  let B := paperMixedBase S b t
  let U := paperFiberSource X src b t
  let V := headFiber (numberedFamily X src) b
  have hU : U = tagSlice V id (t ∘ src) := by
    ext z
    change z.2 = t ∘ src ∧ (Fin.cons (z.1 0) b, t) ∈ X.carrier ↔
      (Fin.cons (z.1 0) b, z.2 ∘ src.symm) ∈ X.carrier ∧ z.2 = t ∘ src
    constructor
    · rintro ⟨ht, hz⟩
      exact ⟨by simpa [ht, Function.comp_def] using hz, ht⟩
    · rintro ⟨hz, ht⟩
      exact ⟨ht, by simpa [ht, Function.comp_def] using hz⟩
  have hUp : IsProperInvariant O U := hU.symm ▸
    tagSlice_proper (headFiber_proper (numberedFamily_isProperInvariant X src hX) b) id _
  have hdb : IsDoublyBoundedVF O (Prod.fst '' U) := by
    obtain ⟨δ,hδ,hδb⟩ := (isBoundedVF_iff _).mp hUp.bounded
    have hdv := (map_ne_zero O.valuation).mpr hd₀
    have hn : min δ⁻¹ (O.valuation d) ≠ 0 := (lt_min (zero_lt_iff.mpr (inv_ne_zero hδ)) (zero_lt_iff.mpr hdv)).ne'
    refine (isDoublyBoundedVF_iff _).mpr ⟨_, hn, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ j
    have hp' : p ∈ U := hp
    rw [Fin.eq_zero j]
    exact ⟨(min_le_right _ _).trans (hlower _ hp'.2),
      (hδb _ (mem_image_of_mem Prod.fst hp) 0).trans (by
        simpa only [inv_inv] using inv_anti₀ (zero_lt_iff.mpr hn) (min_le_left δ⁻¹ (O.valuation d)))⟩
  have base {a : K} (ha : a ∈ S.carrier .vf) : a ∈ B.carrier .vf :=
    (centerBase_subset_paperMixedBase S b t) _ ⟨SortedTerm.var (.inl ⟨a, ha⟩), rfl⟩
  obtain ⟨G, hG, hEval⟩ := exists_descendingApertureStage I (paperFiberSource_mixedPred X src b t)
    hUp hdb (Q := Set.univ) (isRVSet_univ (S := B) (I := Fin r))
    (fun _ => c b t) (pinnedFocusGraph src b t c hc) (base hd) hd₀ (base he) he₀ he₁
    (fun p hp _ y hy => ⟨hp.1, hnear _ hp.2 y hy⟩) (fun p hp _ => hlower _ hp.2)
    (fun p hp _ => hap _ hp.2)
  exact ⟨G, hG, fun p hp => by
    have ha : p.2 ∈ (Set.univ : Set (Fin r → RV0 O)) := mem_univ _
    by_cases hcap : rv O (c b t) = rv O (p.1 0) ∧
        O.valuation (p.1 0 - c b t) < O.valuation (c b t * e)
    · simpa only [ha, true_and, ite_true, unaryApertureCap, properApertureMarker, ite_eq_left hcap] using hEval p hp
    · simpa only [ha, true_and, ite_true, unaryApertureCap, properApertureMarker, ite_eq_right hcap] using hEval p hp⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem pinnedAperture_labels_eq_iff {r : ℕ}
    {G : Pt 1 (Fin r) → Pt 1 (Fin ((1 + r) + 1))}
    {c e : K} {p q : Pt 1 (Fin r)}
    (hp : G p = unaryAperturePoint (unaryApertureMove O c e (p.1 0))
      (Fin.snoc ((Section4.regularize O p).2) (properApertureMarker O c e (p.1 0))))
    (hq : G q = unaryAperturePoint (unaryApertureMove O c e (q.1 0))
      (Fin.snoc ((Section4.regularize O q).2) (properApertureMarker O c e (q.1 0)))) :
    paperRawLabels (G p) = paperRawLabels (G q) ↔ p.2 = q.2 ∧ rv O (p.1 0) = rv O (q.1 0) ∧
      (properApertureLead O c e (p.1 0), properApertureMarker O c e (p.1 0)) =
      (properApertureLead O c e (q.1 0), properApertureMarker O c e (q.1 0)) := by
  rw [hp, hq]
  have h (p : Pt 1 (Fin r)) :
      rv O (unaryApertureMove O c e (p.1 0)) = properApertureLead O c e (p.1 0) :=
    unaryApertureMove_rv
  constructor
  · intro eq
    have ht := funext fun j : Fin ((1 + r) + 1) => congrFun eq (.inr j)
    change Fin.snoc (α := fun _ => RV0 O) (Fin.append (rv O ∘ p.1) p.2) _ =
      Fin.snoc (α := fun _ => RV0 O) (Fin.append (rv O ∘ q.1) q.2) _ at ht
    rw [Fin.snoc_inj] at ht
    refine ⟨funext fun j => ?_, ?_, Prod.ext ?_ ht.2⟩
    · simpa only [Fin.append_right] using congrFun ht.1 (Fin.natAdd 1 j)
    · simpa only [Fin.append_left, Function.comp_apply] using congrFun ht.1 (Fin.castAdd r (0 : Fin 1))
    · have he := congrFun eq (.inl ())
      change rv O (unaryApertureMove O c e (p.1 0)) = rv O (unaryApertureMove O c e (q.1 0)) at he
      rwa [h p, h q] at he
  · rintro ⟨ht, hv, he⟩
    funext i
    cases i with
    | inl i =>
      cases i
      exact (h p).trans ((congrArg Prod.fst he).trans (h q).symm)
    | inr i =>
      change Fin.snoc (α := fun _ => RV0 O) (Fin.append (rv O ∘ p.1) p.2) _ i =
        Fin.snoc (α := fun _ => RV0 O) (Fin.append (rv O ∘ q.1) q.2) _ i
      have hm : properApertureMarker O c e (p.1 0) = properApertureMarker O c e (q.1 0) :=
        congrArg Prod.snd he
      rw [ht, show rv O ∘ p.1 = rv O ∘ q.1 from funext fun j => Fin.eq_zero j ▸ hv, hm]

private def ProperContractionHead.certifiedHead
    {n k : ℕ} {X : Fam (n + 1) k} {Y : Fam n (k + 1)}
    {f : Pt (n + 1) X.tags → Pt (n + 1) Y.tags}
    (H : ProperContractionHead X Y f) (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    (old : X.tags ↪ Y.tags) (fresh : Y.select (Fin.last k) ∉ range old)
    (selected : ∀ j, Y.select j.castSucc = old (X.select j))
    (hold : ∀ p ∈ X.carrier, (f p).2 ∘ old = p.2)
    (cert : ∀ b t, (paperFiberSource X H.src b t).Nonempty →
      ∃ (s : ℕ) (G : Pt 1 (Fin H.srcArity) → Pt 1 (Fin s)),
        IsPaperProperSpecialCovariant (paperMixedBase S b t) (fun _ _ => True)
          (paperFiberSource X H.src b t) G ∧ PaperFiberPresentation X H.src b t f G) :
    PaperProperHead X where
  target := Y
  lift := f
  old := old
  lead := Y.select (Fin.last k)
  fresh := fresh
  oldSel := selected
  newSel := rfl
  keepTail := fun p hp => (H.keep p hp).1
  keepOld := hold
  srcArity := H.srcArity
  dstArity := H.dstArity
  src := H.src
  dst := H.dst
  sourceProper := H.sourceProper
  covariant := (isProperCovariantOver_iff_isProperCovariant I pts H.graph H.continuous).mpr H.covariant
  continuous := H.continuous
  image := H.image
  special := fun b t h => by
    obtain ⟨s, G, hf, hp⟩ := cert b t h
    exact ⟨s, G, .proper, hf, hp⟩

private theorem ProperContractionHead.retainedGraph
    {n k : ℕ} {X : Fam (n + 1) k} {Y : Fam n (k + 1)}
    {f : Pt (n + 1) X.tags → Pt (n + 1) Y.tags} (H : ProperContractionHead X Y f) :
    MixedPred S (paperHeadGraph X.carrier f) := by
  refine (H.graph.comap id (Sum.map H.src H.dst)).congr fun v t => ?_
  have e : (t ∘ Sum.inl ∘ H.src) ∘ H.src.symm = t ∘ Sum.inl :=
    funext fun i => congrArg (t ∘ Sum.inl) (H.src.apply_symm_apply i)
  change ((v ∘ Sum.inl, (t ∘ Sum.inl ∘ H.src) ∘ H.src.symm) ∈ X.carrier ∧
    ((f (v ∘ Sum.inl, (t ∘ Sum.inl ∘ H.src) ∘ H.src.symm)).1,
      (f (v ∘ Sum.inl, (t ∘ Sum.inl ∘ H.src) ∘ H.src.symm)).2 ∘ H.dst) =
      (v ∘ Sum.inr, t ∘ Sum.inr ∘ H.dst)) ↔ _
  rw [e]
  simp only [paperHeadGraph, Prod.ext_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => H.dst.surjective.injective_comp_right h, fun h => congrArg (· ∘ H.dst) h⟩

private theorem UnaryAperturePreparation.exists_certifiedSecondHead
    {r k : ℕ} (Icov : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    (X : Fam 1 k) (src : Fin r ≃ X.tags) {c ap : (Fin r → RV0 O) → K} {values : Finset K}
    (H : UnaryAperturePreparation S (numberedFamily X src) c ap values)
    {Y : Fam 0 (k + 1)} {g : Pt 1 X.tags → Pt 1 Y.tags} (J : ProperContractionHead X Y g)
    (idx : Fin H.arity ≃ Y.tags) (hmap : numberedMap src idx g = H.lift)
    (hlead : idx.symm (Y.select (Fin.last k)) = H.lead)
    (holdSel : ∀ j, idx.symm (Y.select j.castSucc) = H.old (src.symm (X.select j)))
    (hinj : Function.Injective H.old) (hfresh : H.lead ∉ range H.old)
    (hc : MixedPred S (I := Fin 1 ⊕ Unit) (R := Fin r) (fun v t => v (.inr ()) = c t))
    {d : K} (hd : d ∈ S.carrier .vf) (hd₀ : d ≠ 0)
    (base : ∀ a ∈ values, a ∈ S.carrier .vf ∧ a ≠ 0 ∧ O.valuation a ≤ 1)
    (cover : ∀ t, ap t ∈ values)
    (hnear : ∀ p ∈ numberedFamily X src, ∀ y, O.valuation (y - p.1 0) < O.valuation d →
      unaryAperturePoint y p.2 ∈ numberedFamily X src)
    (hbound : ∀ p ∈ numberedFamily X src, O.valuation d ≤ O.valuation (p.1 0) ∧
      O.valuation (p.1 0) * O.valuation (ap p.2) < O.valuation d) :
    ∃ (old : X.tags ↪ Y.tags) (fresh : Y.select (Fin.last k) ∉ range old)
      (selected : ∀ j, Y.select j.castSucc = old (X.select j))
      (keep : ∀ p ∈ X.carrier, (g p).2 ∘ old = p.2)
      (cert : ∀ b t, (paperFiberSource X J.src b t).Nonempty →
        ∃ (s : ℕ) (G : Pt 1 (Fin J.srcArity) → Pt 1 (Fin s)),
          IsPaperProperSpecialCovariant (paperMixedBase S b t) (fun _ _ => True)
            (paperFiberSource X J.src b t) G ∧ PaperFiberPresentation X J.src b t g G),
      (J.certifiedHead Icov pts old fresh selected keep cert).IsProperFibered := by
  let instFiniteY := Y.finiteTags
  let old : X.tags ↪ Y.tags := ⟨idx ∘ H.old ∘ src.symm, idx.injective.comp (hinj.comp src.symm.injective)⟩
  have fresh : Y.select (Fin.last k) ∉ range old := by
    rintro ⟨j, hj⟩
    exact hfresh ⟨src.symm j, by simpa only [old, Function.Embedding.coeFn_mk, Function.comp_apply,
      Equiv.symm_apply_apply, hlead] using congrArg idx.symm hj⟩
  have selected (j : Fin k) : Y.select j.castSucc = old (X.select j) :=
    idx.symm.injective (by simpa only [old, Function.Embedding.coeFn_mk, Function.comp_apply,
      Equiv.symm_apply_apply] using holdSel j)
  have htags (t : X.tags → RV0 O) : (t ∘ src) ∘ src.symm = t :=
    funext fun j => congrArg t (src.apply_symm_apply j)
  have hnumber (p : Pt 1 X.tags) : ((g p).1, (g p).2 ∘ idx) = H.lift (p.1, p.2 ∘ src) := by
    simpa only [numberedMap, htags] using congrFun hmap (p.1, p.2 ∘ src)
  have hD (p : Pt 1 X.tags) (hp : p ∈ X.carrier) : (p.1, p.2 ∘ src) ∈ numberedFamily X src := by
    change (p.1, (p.2 ∘ src) ∘ src.symm) ∈ X.carrier
    rwa [htags]
  have keep (p : Pt 1 X.tags) (hp : p ∈ X.carrier) : (g p).2 ∘ old = p.2 := by
    funext j
    exact (congrFun (congrArg Prod.snd (hnumber p)) (H.old (src.symm j))).trans
      ((congrFun (H.keeps _ (hD p hp)) (src.symm j)).trans (congrArg p.2 (src.apply_symm_apply j)))
  let c' (_ : Fin 0 → K) (t : X.tags → RV0 O) := c (t ∘ src)
  have hc' : MixedPred S (I := Fin 0 ⊕ Unit) (R := X.tags)
      (fun v t => v (.inr ()) = c' (v ∘ Sum.inl) t) :=
    (hc.comap (Sum.elim (fun _ => Sum.inr ()) Sum.inr) src).congr fun _ _ => Iff.rfl
  have cert (b : Fin 0 → K) (t : X.tags → RV0 O) :
      ∃ (s : ℕ) (G : Pt 1 (Fin J.srcArity) → Pt 1 (Fin s)),
        IsPaperProperSpecialCovariant (paperMixedBase S b t) (fun _ _ => True)
          (paperFiberSource X J.src b t) G ∧ PaperFiberPresentation X J.src b t g G := by
    let u := t ∘ src
    let e := ap u
    have he := cover u
    obtain ⟨heS, he₀, he₁⟩ := base e he
    have hpoint (x : K) (hx : (Fin.cons x b, t) ∈ X.carrier) :
        (Fin.cons x b, u) ∈ numberedFamily X src := hD _ hx
    have hnear' (x : K) (hx : (Fin.cons x b, t) ∈ X.carrier) (y : K)
        (hy : O.valuation (y - x) < O.valuation d) : (Fin.cons y b, t) ∈ X.carrier := by
      have hy' := hnear _ (hpoint x hx) y (by simpa only [Fin.cons_zero] using hy)
      have hb : (fun _ : Fin 1 => y) = Fin.cons y b := funext fun j => by rw [Fin.eq_zero j, Fin.cons_zero]
      change ((fun _ : Fin 1 => y), (t ∘ src) ∘ src.symm) ∈ X.carrier at hy'
      simpa only [hb, htags] using hy'
    obtain ⟨G, hG, hG_eval⟩ := pinnedProperAperture Icov J.src b t J.sourceProper c' hc'
      hd hd₀ heS he₀ he₁ hnear'
      (fun x hx => by simpa only [Fin.cons_zero] using (hbound _ (hpoint x hx)).1)
      (fun x hx => by simpa only [Fin.cons_zero] using (hbound _ (hpoint x hx)).2)
    refine ⟨_, G, hG, paperFiber_presentation_of_graph Icov J.src g b t G hG
      (fun p hp => (J.keep p hp).1) J.retainedGraph ?_ ?_⟩
    · intro p hp
      have hp' := hpoint (p.1 0) hp.2
      have h := congrFun (congrArg Prod.fst (hnumber (Fin.cons (p.1 0) b, t))) 0
      change (g (Fin.cons (p.1 0) b, t)).1 0 = (H.lift (Fin.cons (p.1 0) b, u)).1 0 at h
      rw [h, hG_eval p hp, H.field_eq _ hp', ite_eq_left he]
      simp only [unaryAperturePoint, Fin.cons_zero, c', e, u]
    · intro p hp q hq
      have hp' := hpoint (p.1 0) hp.2
      have hq' := hpoint (q.1 0) hq.2
      have hOut (x : K) :
          (g (Fin.cons x b, t)).2 ∘ idx = (H.lift (Fin.cons x b, u)).2 :=
        congrArg Prod.snd (hnumber (Fin.cons x b, t))
      have hEq : (g (Fin.cons (p.1 0) b, t)).2 = (g (Fin.cons (q.1 0) b, t)).2 ↔
          (H.lift (Fin.cons (p.1 0) b, u)).2 = (H.lift (Fin.cons (q.1 0) b, u)).2 := by
        rw [← hOut (p.1 0), ← hOut (q.1 0)]
        exact ⟨fun h => congrArg (· ∘ idx) h, fun h => idx.surjective.injective_comp_right h⟩
      rw [hEq, H.tags_eq_iff_code _ _ hp' hq' he he,
        pinnedAperture_labels_eq_iff (hG_eval p hp) (hG_eval q hq), hp.1, hq.1]
      simp only [Fin.cons_zero, eq_self, true_and, c', e, u]
  exact ⟨old, fresh, selected, keep, fun b t _ => cert b t, fun b t _ => cert b t⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem prescribedProperLift_field [CharZero K] {n r : ℕ}
    {c : (Fin n → K) → (Fin r → RV0 O) → K} {d e : K}
    (p : Pt (n + 1) (Fin r))
    (hd : O.valuation d ≤ O.valuation (p.1 0)) :
    (prescribedProperLift c d e p).1 0 =
      unaryApertureMove O (c (p.1 ∘ Fin.succ) p.2) e (p.1 0) := by
  classical
  let z := c (p.1 ∘ Fin.succ) p.2
  by_cases hz : rv O z = rv O (p.1 0)
  · let R := regularizeHead O p
    let c₀ (a : Fin n → K) (t : Fin (1 + r) → RV0 O) := c a (t ∘ Fin.natAdd 1)
    have hfocus : c₀ (p.1 ∘ Fin.succ) R.2 = z :=
      congrArg (c (p.1 ∘ Fin.succ)) (funext (regularizeHead_old p))
    have hv : O.valuation z = O.valuation (p.1 0) := by
      simpa only [unsignedValue_rv] using congrArg (unsignedValue O) hz
    have hact : headCenterActive O c₀ d (p.1 ∘ Fin.succ) R.2 := by
      rw [headCenterActive, hfocus, regularizeHead_lead]
      exact ⟨not_lt_of_ge (hv.symm ▸ hd), hz⟩
    have hcol : headCenterCollapsed O c₀ d e R ↔ O.valuation (p.1 0 - z) < O.valuation (z * e) := by
      change (headCenterActive O c₀ d (p.1 ∘ Fin.succ) R.2 ∧
        O.valuation (p.1 0 - c₀ (p.1 ∘ Fin.succ) R.2) < O.valuation (p.1 0) * O.valuation e) ↔ _
      rw [hfocus, map_mul, hv, and_iff_right hact]
    change (headCenterLift O c₀ d e R).1 0 = unaryApertureMove O z e (p.1 0)
    rw [headCenterLift_head, unaryApertureMove, ite_eq_left hz]
    by_cases ha : O.valuation (p.1 0 - z) < O.valuation (z * e)
    · have hcol' := hcol.mpr ha
      simp only [headCenterLift, hcol', ite_true, headCenterOffset, Fin.snoc_last, Fin.init_snoc,
        show R.1 = p.1 from rfl, hfocus, unaryApertureCap, hz, ha, and_self]
    · have hcol' := hcol.not.mpr ha
      have hmarker := IntegrationTCVF.Section4.rv_two_ne_rv_one O
      simp only [headCenterLift, hcol', ite_false, headCenterOffset, Fin.snoc_last, Fin.init_snoc,
        Ne.symm hmarker, show R.1 = p.1 from rfl, hact, ite_true, hfocus, unaryApertureCap, hz, ha,
        and_false, ite_false, mul_one]
  · have h := (prescribedProperLift_of_inactive (d := d) (e := e) p (Or.inr hz)).1
    rw [h]
    change p.1 0 = unaryApertureMove O z e (p.1 0)
    simp only [unaryApertureMove, unaryApertureCap, hz, false_and, ite_false]

private theorem ContractionPair.PreparedFirstHead.exists_paperHead
    {m r : ℕ} {A : ContractionPair S 2 m 0} {σ : Equiv.Perm (Fin 2)}
    {test : (A.graphFamily.tags → RV0 O) → RV0 O → Prop} {H : A.FirstPositionedFocus σ test}
    {src : Fin r ≃ A.graphFamily.tags} {d e : K}
    (C : A.PreparedFirstHead H src d e)
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    (hd : d ∈ S.carrier .vf) (hd₀ : d ≠ 0) (he : e ∈ S.carrier .vf) (he₀ : e ≠ 0)
    (he₁ : O.valuation e ≤ 1) :
    ∃ old fresh selected keep cert,
      (C.head.certifiedHead I pts old fresh selected keep cert).IsProperFibered := by
  let X := A.graphFamily.permuteVF σ
  let f : Pt 2 X.tags → Pt 2 C.target.tags := C.liftPoint
  let oldIdx : Fin r → Fin (1 + ((1 + r) + 1)) :=
    Fin.natAdd 1 ∘ Fin.castSucc ∘ Fin.natAdd 1
  let old : X.tags ↪ C.target.tags :=
    ⟨C.dst ∘ oldIdx ∘ src.symm, C.dst.injective.comp
      ((Fin.natAdd_injective _ _).comp ((Fin.castSucc_injective _).comp
        ((Fin.natAdd_injective _ _).comp src.symm.injective)))⟩
  have fresh : C.target.select (Fin.last 0) ∉ range old := by
    rintro ⟨i, hi⟩
    have hv := congrArg Fin.val ((congrArg C.dst.symm hi).trans C.lead_eq)
    have he : C.dst.symm (old i) = oldIdx (src.symm i) := C.dst.symm_apply_apply _
    rw [he] at hv
    simp only [oldIdx, Function.comp_apply, Fin.val_natAdd, Fin.val_castSucc, Fin.val_castAdd, Fin.val_zero] at hv
    omega
  let c (b : Fin 1 → K) (t : Fin r → RV0 O) := H.focus b (t ∘ src.symm)
  have eval (v : Fin 2 → K) (t : X.tags → RV0 O) :
      ((f (v,t)).1, (f (v,t)).2 ∘ C.dst) = prescribedProperLift c d e (v,t ∘ src) := by
    have h := congrFun C.lift_eq (v,t ∘ src)
    have ht : (t ∘ src) ∘ src.symm = t := funext fun i => congrArg t (src.apply_symm_apply i)
    change ((C.liftPoint (v, (t ∘ src) ∘ src.symm)).1,
      (C.liftPoint (v, (t ∘ src) ∘ src.symm)).2 ∘ C.dst) =
        prescribedProperLift c d e (v, t ∘ src) at h
    rw [ht] at h
    exact h
  have hold (p : Pt 2 X.tags) (_ : p ∈ X.carrier) : (f p).2 ∘ old = p.2 := by
    funext j
    have h := congrFun (congrArg Prod.snd (eval p.1 p.2)) (oldIdx (src.symm j))
    change (f p).2 (old j) = _ at h
    change (f p).2 (old j) = p.2 j
    exact h.trans ((prescribedProperLift_old c d e (p.1,p.2 ∘ src) (src.symm j)).trans
      (congrArg p.2 (src.apply_symm_apply j)))
  have hc : MixedPred S (I := Fin 1 ⊕ Unit) (R := X.tags)
      (fun v w => v (.inr ()) = H.focus (v ∘ Sum.inl) w) :=
    (H.numbered_graph src).comap id src |>.congr (fun _ _ => by
      simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id])
  have cert (b : Fin 1 → K) (t : X.tags → RV0 O)
      (_ : (paperFiberSource X C.head.src b t).Nonempty) :
      ∃ (s : ℕ) (G : Pt 1 (Fin C.head.srcArity) → Pt 1 (Fin s)),
        IsPaperProperSpecialCovariant (paperMixedBase S b t) (fun _ _ => True)
          (paperFiberSource X C.head.src b t) G ∧ PaperFiberPresentation X C.head.src b t f G := by
    have hdv := (map_ne_zero O.valuation).mpr hd₀
    have mem (x : K) (hx : (Fin.cons x b,t) ∈ X.carrier) :
        (Fin.cons x b,t ∘ src) ∈ numberedFamily X src := by
      change (Fin.cons x b, (t ∘ src) ∘ src.symm) ∈ X.carrier
      rwa [show (t ∘ src) ∘ src.symm = t from funext fun i => congrArg t (src.apply_symm_apply i)]
    have near (x : K) (hx : (Fin.cons x b,t) ∈ X.carrier) (y : K)
        (hy : O.valuation (y-x) < O.valuation d) : (Fin.cons y b,t) ∈ X.carrier := by
      have hi : ∀ i : Fin 2, O.valuation ((Fin.cons (α := fun _ : Fin 2 => K) y b) i -
          (Fin.cons (α := fun _ : Fin 2 => K) x b) i) < O.valuation d := by
        intro i
        refine Fin.cases (motive := fun j : Fin 2 =>
          O.valuation ((Fin.cons (α := fun _ : Fin 2 => K) y b) j -
            (Fin.cons (α := fun _ : Fin 2 => K) x b) j) < O.valuation d) ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using hy
        · simp only [Fin.cons_succ, sub_self, map_zero]
          exact pos_iff_ne_zero.mpr hdv
      have h := (isInvariant_const_iff hdv).mp (C.invariant (t ∘ src)) _ (mem x hx)
        (mem_openPolydisc.mpr hi)
      change (Fin.cons y b,(t ∘ src) ∘ src.symm) ∈ X.carrier at h
      rwa [show (t ∘ src) ∘ src.symm = t from funext fun i => congrArg t (src.apply_symm_apply i)] at h
    obtain ⟨G,hG,hEval⟩ := pinnedProperAperture I C.head.src b t C.head.sourceProper H.focus hc
      hd hd₀ he he₀ he₁ near (fun x hx => C.lower _ (mem x hx)) (fun x hx => C.aperture _ (mem x hx))
    let instFiniteTarget := C.target.finiteTags
    refine ⟨_, G, hG, paperFiber_presentation_of_graph I C.head.src f b t G hG
      (fun p hp => (C.head.keep p hp).1) C.head.retainedGraph ?_ ?_⟩
    · intro p hp
      rw [hEval p hp]
      have hf := congrFun (congrArg Prod.fst (eval (Fin.cons (p.1 0) b) t)) 0
      rw [prescribedProperLift_field _ (C.lower _ (mem _ hp.2))] at hf
      have ht : (t ∘ src) ∘ src.symm = t := funext fun i => congrArg t (src.apply_symm_apply i)
      simpa only [unaryAperturePoint, c, Fin.cons_comp_succ, Fin.cons_zero, ht] using hf.symm
    · intro p hp q hq
      rw [pinnedAperture_labels_eq_iff (hEval p hp) (hEval q hq), hp.1, hq.1]
      have hist (p : Pt 1 (Fin C.head.srcArity)) (hp : p ∈ paperFiberSource X C.head.src b t) :
          (f (Fin.cons (p.1 0) b,t)).2 ∘ C.dst =
            properHeadHistory O (properApertureLead O (H.focus b t) e (p.1 0)) (rv O (p.1 0))
              (properApertureMarker O (H.focus b t) e (p.1 0)) (t ∘ src) := by
        have hr := (congrArg Prod.snd (eval (Fin.cons (p.1 0) b) t)).trans
          (prescribedProperLift_read _ hd₀ he₀ (C.lower _ (mem _ hp.2)))
        have ht : (t ∘ src) ∘ src.symm = t := funext fun i => congrArg t (src.apply_symm_apply i)
        simpa only [c, Fin.cons_comp_succ, Fin.cons_zero, ht] using hr
      rw [← C.dst.surjective.injective_comp_right.eq_iff, hist p hp, hist q hq, properHeadHistory_eq_iff]
      simp only [Prod.mk.injEq, true_and, and_true]
      exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩, fun h => ⟨h.2.1,h.1,h.2.2⟩⟩
  exact ⟨old, fresh, fun j => j.elim0, hold, cert, cert⟩


section
open Classical

local notation:max "UnPt" r:arg => ((Fin 1 → K) × (Fin r → RV0 O))

variable {r : ℕ}

private theorem exists_unaryAperturePreparation_distinct (I : CovarianceInputs (L := L) O P F)
    {d : K} (hd : d ∈ S.carrier .vf) (hd₀ : d ≠ 0) (values : Finset K)
    (base : ∀ e ∈ values, e ∈ S.carrier .vf ∧ e ≠ 0 ∧ O.valuation e ≤ 1)
    {D : Set (UnPt r)} (hD : MixedPred S (fun a t => (a,t) ∈ D))
    (hDp : IsProperInvariant O D) (hDb : IsDoublyBoundedVF O (Prod.fst '' D))
    (c ap : (Fin r → RV0 O) → K)
    (hc : MixedPred S (I := Fin 1 ⊕ Unit) (R := Fin r) (fun a t => a (.inr ()) = c t))
    (hap : ∀ e ∈ values, isRVSet M₀ S {t | ap t = e})
    (hnear : ∀ p ∈ D, ap p.2 ∈ values → ∀ y, O.valuation (y - p.1 0) < O.valuation d →
      unaryAperturePoint y p.2 ∈ D)
    (hbound : ∀ p ∈ D, ap p.2 ∈ values → O.valuation d ≤ O.valuation (p.1 0) ∧
      O.valuation (p.1 0) * O.valuation (ap p.2) < O.valuation d)
    (hstable : ∀ p ∈ D, ap p.2 ∈ values → ∀ y, rv O y = rv O (p.1 0) →
      rv O (y - c p.2) = rv O (p.1 0 - c p.2) → unaryAperturePoint y p.2 ∈ D)
    (hfull : ∀ p ∈ D, ap p.2 ∉ values → ∀ y, rv O y = rv O (p.1 0) → unaryAperturePoint y p.2 ∈ D) :
    ∃ H : UnaryAperturePreparation S D c ap values,
      Function.Injective H.old ∧ H.lead ∉ range H.old := by
  induction values using Finset.induction_on generalizing r with
  | empty =>
    let lead := Fin.castAdd r (0 : Fin 1)
    let R := regularize (n := 1) (r := r) O
    have hv (p : UnPt r) : (R p).2 lead = rv O (p.1 0) :=
      Fin.append_left (rv O ∘ p.1) p.2 (0 : Fin 1)
    have ht (p : UnPt r) : (R p).2 ∘ Fin.natAdd 1 = p.2 := funext (Fin.append_right _ _)
    refine ⟨⟨1+r,R,Fin.natAdd 1,lead,lead,∅,
      IsContSpecialCovariant.regularize D ⟨hDp,hDb,hDp.doublyBounded⟩,fun p _ => ht p,
      fun p _ => hv p,fun p _ => hv p,by simp,fun p _ => by simp only [Finset.notMem_empty, ite_false]; rfl,?_,?_⟩,
      Fin.natAdd_injective r 1, ?_⟩
    · intro p hp q hq
      simp only [Finset.notMem_empty, false_and, iff_self, and_true, R]
      constructor
      · intro h
        have h₁ := (ht p).symm.trans ((congrArg (· ∘ Fin.natAdd 1) h).trans (ht q))
        have h₂ := (hv p).symm.trans ((congrFun h lead).trans (hv q))
        exact ⟨h₁,h₂,h₂⟩
      · rintro ⟨h₁,h₂,_⟩
        change Fin.append (rv O ∘ p.1) p.2 = Fin.append (rv O ∘ q.1) q.2
        rw [h₁,show rv O ∘ p.1 = rv O ∘ q.1 from funext fun i => Fin.eq_zero i ▸ h₂]
    · rintro _ ⟨p,hp,rfl⟩ y hy
      refine ⟨unaryAperturePoint y p.2,hfull p hp (Finset.notMem_empty _) _ hy,Prod.ext rfl ?_⟩
      change Fin.append (fun _ => rv O y) p.2 = Fin.append (rv O ∘ p.1) p.2
      rw [show (fun _ : Fin 1 => rv O y) = rv O ∘ p.1 from funext fun i => Fin.eq_zero i ▸ hy]
    · rintro ⟨j, hj⟩
      have hv := congrArg Fin.val hj
      change 1 + j.val = 0 at hv
      omega
  | @insert e es he ih =>
    let Q : Set (Fin r → RV0 O) := {t | ap t = e}
    obtain ⟨heS,he₀,he₁⟩ := base e (Finset.mem_insert_self _ _)
    have hQes {t : Fin r → RV0 O} (ht : t ∈ Q) : ap t ∈ insert e es :=
      Finset.mem_insert.mpr (Or.inl ht)
    obtain ⟨T,hT,eval⟩ := exists_unaryApertureStage I hD hDp hDb (Q := Q) (hap e (Finset.mem_insert_self _ _))
      c hc hd hd₀ heS he₀ he₁ (fun p hp hq => hnear p hp (hQes hq))
      (fun p hp hq => (hbound p hp (hQes hq)).1)
      (fun p hp hq => by
        have hq' : ap p.2 = e := hq
        rw [← hq']
        exact (hbound p hp (hQes hq)).2)
    let old : Fin r → Fin ((1+r)+1) := Fin.castSucc ∘ Fin.natAdd 1
    let start := (Fin.castAdd r (0 : Fin 1)).castSucc
    let marker := Fin.last (1+r)
    let move (p : UnPt r) := if p.2 ∈ Q then unaryApertureMove O (c p.2) e (p.1 0) else p.1 0
    let cap (p : UnPt r) := p.2 ∈ Q ∧ unaryApertureCap O (c p.2) e (p.1 0)
    have ev (p : UnPt r) (hp : p ∈ D) :
        T p = unaryAperturePoint (move p) (Fin.snoc ((regularize O p).2)
          (if cap p then rv O 2 else rv O 1)) := by
      by_cases hq : p.2 ∈ Q <;> by_cases hs : unaryApertureCap O (c p.2) e (p.1 0) <;>
        simpa [move,cap,hq,hs] using eval p hp
    have fst (p : UnPt r) (hp : p ∈ D) : (T p).1 0 = move p := congrFun (congrArg Prod.fst (ev p hp)) 0
    have keep (p : UnPt r) (hp : p ∈ D) : (T p).2 ∘ old = p.2 := by
      rw [ev p hp]
      funext j
      simp only [unaryAperturePoint, old, Function.comp_apply, Fin.snoc_castSucc, regularize, Fin.append_right]
    have fstLead (p : UnPt r) (hp : p ∈ D) : (T p).2 start = rv O (p.1 0) := by
      rw [ev p hp]
      simp only [unaryAperturePoint, start, Fin.snoc_castSucc, regularize, Fin.append_left, Function.comp_apply]
    have tagMark (p : UnPt r) (hp : p ∈ D) : (T p).2 marker = rv O 2 ↔ cap p := by
      rw [ev p hp]
      simp only [unaryAperturePoint, marker, Fin.snoc_last]
      have h : rv O 2 ≠ 1 := by simpa using rv_two_ne_rv_one O
      by_cases hs : cap p <;> simp [hs,h.symm]
    have tagEq (p q : UnPt r) (hp : p ∈ D) (hq : q ∈ D) : (T p).2 = (T q).2 ↔
        p.2 = q.2 ∧ rv O (p.1 0) = rv O (q.1 0) ∧ (cap p ↔ cap q) := by
      constructor
      · intro h
        refine ⟨(keep p hp).symm.trans ((congrArg (· ∘ old) h).trans (keep q hq)),
          (fstLead p hp).symm.trans ((congrFun h start).trans (fstLead q hq)),?_⟩
        rw [← tagMark p hp, ← tagMark q hq, h]
      · rintro ⟨ht,hx,hc⟩
        rw [ev p hp, ev q hq]
        simp only [unaryAperturePoint, regularize]
        rw [Fin.snoc_inj]
        refine ⟨congrArg₂ Fin.append (funext fun i => Fin.eq_zero i ▸ hx) ht,?_⟩
        by_cases hs : cap p <;> simp [hs,show cap q ↔ cap p from hc.symm]
    let W := T '' D
    let c' (t : Fin ((1+r)+1) → RV0 O) := c (t ∘ old)
    let ap' (t : Fin ((1+r)+1) → RV0 O) := ap (t ∘ old)
    have fap (p : UnPt r) (hp : p ∈ D) : ap' (T p).2 = ap p.2 := congrArg ap (keep p hp)
    have fc (p : UnPt r) (hp : p ∈ D) : c' (T p).2 = c p.2 := congrArg c (keep p hp)
    have unused (p : UnPt r) (hp : p ∈ D) (h : ap p.2 ∈ es) : (T p).1 0 = p.1 0 := by
      rw [fst p hp]
      dsimp only [move]
      rw [ite_eq_right (show p.2 ∉ Q from fun heq => he ((show ap p.2 = e from heq) ▸ h))]
    have preserve (p : UnPt r) (hp : p ∈ D) (y : K) (hy : unaryAperturePoint y p.2 ∈ D)
        (hr : rv O y = rv O (p.1 0)) (hcap : cap (unaryAperturePoint y p.2) ↔ cap p) :
        unaryAperturePoint (move (unaryAperturePoint y p.2)) (T p).2 ∈ W :=
      ⟨unaryAperturePoint y p.2,hy,Prod.ext (funext fun i => by
        rw [Fin.eq_zero i]
        exact fst _ hy) ((tagEq _ _ hy hp).mpr ⟨rfl,hr,hcap⟩)⟩
    have skip (p : UnPt r) (hp : p ∈ D) (hn : p.2 ∉ Q) (y : K) (hy : unaryAperturePoint y p.2 ∈ D)
        (hr : rv O y = rv O (p.1 0)) : unaryAperturePoint y (T p).2 ∈ W := by
      have hh := preserve p hp y hy hr (iff_of_false (fun h => hn h.1) (fun h => hn h.1))
      simpa only [move, unaryAperturePoint, ite_eq_right hn] using hh
    have hWp : IsProperInvariant O W := (hT.toSpecial.isProperInvariant_image I hDp hDb).1
    have hWb : IsDoublyBoundedVF O (Prod.fst '' W) := (hT.toSpecial.isProperInvariant_image I hDp hDb).2
    have hW := mixedPred_image (hT.toSpecial.mixedPred_graph I.section2.terms hD)
    have hNear' : ∀ p ∈ W, ap' p.2 ∈ es → ∀ y, O.valuation (y - p.1 0) < O.valuation d →
        unaryAperturePoint y p.2 ∈ W := by
      rintro _ ⟨p,hp,rfl⟩ h y hy
      rw [fap p hp] at h
      have hn : p.2 ∉ Q := fun heq => he ((show ap p.2 = e from heq) ▸ h)
      rw [unused p hp h] at hy
      have hb := (hbound p hp (Finset.mem_insert_of_mem h)).1
      exact skip p hp hn y (hnear p hp (Finset.mem_insert_of_mem h) y hy)
        (rv_eq_of_valuation_sub_lt (hy.trans_le hb))
    have hBound' : ∀ p ∈ W, ap' p.2 ∈ es → O.valuation d ≤ O.valuation (p.1 0) ∧
        O.valuation (p.1 0) * O.valuation (ap' p.2) < O.valuation d := by
      rintro _ ⟨p,hp,rfl⟩ h
      rw [fap p hp] at h ⊢
      rw [unused p hp h]
      exact hbound p hp (Finset.mem_insert_of_mem h)
    have hStable' : ∀ p ∈ W, ap' p.2 ∈ es → ∀ y, rv O y = rv O (p.1 0) →
        rv O (y - c' p.2) = rv O (p.1 0 - c' p.2) → unaryAperturePoint y p.2 ∈ W := by
      rintro _ ⟨p,hp,rfl⟩ h y hy hv
      rw [fap p hp] at h
      have hn : p.2 ∉ Q := fun heq => he ((show ap p.2 = e from heq) ▸ h)
      rw [unused p hp h] at hy hv
      rw [fc p hp] at hv
      exact skip p hp hn y (hstable p hp (Finset.mem_insert_of_mem h) y hy hv) hy
    have hFull' : ∀ p ∈ W, ap' p.2 ∉ es → ∀ y, rv O y = rv O (p.1 0) →
        unaryAperturePoint y p.2 ∈ W := by
      rintro _ ⟨p,hp,rfl⟩ h y hy
      rw [fap p hp] at h
      by_cases hq : p.2 ∈ Q
      · have hq' : ap p.2 = e := hq
        have hb := hbound p hp (hQes hq)
        rw [hq'] at hb
        rw [fst p hp,show move p = unaryApertureMove O (c p.2) e (p.1 0) from ite_eq_left hq] at hy
        obtain ⟨z,hz,hr,hcap,hmove⟩ := unaryApertureMove_full hb.1 hd₀ he₀ hb.2
          (hnear p hp (hQes hq)) (hstable p hp (hQes hq)) y hy
        have hh := preserve p hp z hz hr (by simpa only [cap,unaryAperturePoint,hq,true_and] using hcap)
        simpa only [move,unaryAperturePoint,ite_eq_left hq,hmove] using hh
      · rw [fst p hp,show move p = p.1 0 from ite_eq_right hq] at hy
        exact skip p hp hq y (hfull p hp (fun h' => (Finset.mem_insert.mp h').elim hq h) y hy) hy
    obtain ⟨H, hinj, hfresh⟩ := ih (fun a ha => base a (Finset.mem_insert_of_mem ha)) hW hWp hWb c' ap' (hc.comap id old)
      (fun a ha => isRVSet_comap_numbering (hap a (Finset.mem_insert_of_mem ha)) old) hNear' hBound' hStable' hFull'
    let caps := insert (H.old marker) (H.capMarkers)
    have marker_iff (p : UnPt r) (hp : p ∈ D) : (∃ i ∈ caps, (H.lift (T p)).2 i = rv O 2) ↔
        cap p ∨ (ap' (T p).2 ∈ es ∧ unaryApertureCap O (c' (T p).2) (ap' (T p).2) ((T p).1 0)) := by
      have hh := H.keeps (T p) (mem_image_of_mem T hp)
      constructor
      · rintro ⟨i,hi,hv⟩
        rcases Set.mem_insert_iff.mp hi with rfl | hi'
        · exact Or.inl ((tagMark p hp).mp ((congrFun hh marker).symm.trans hv))
        · exact Or.inr ((H.cap_iff _ (mem_image_of_mem T hp)).mp ⟨i,hi',hv⟩)
      · rintro (h | h)
        · exact ⟨H.old marker,Set.mem_insert _ _, (congrFun hh marker).trans ((tagMark p hp).mpr h)⟩
        · obtain ⟨i,hi,hv⟩ := (H.cap_iff _ (mem_image_of_mem T hp)).mpr h
          exact ⟨i,Set.mem_insert_of_mem _ hi,hv⟩
    have restCap (p : UnPt r) (hp : p ∈ D) :
        (ap' (T p).2 ∈ es ∧ unaryApertureCap O (c' (T p).2) (ap' (T p).2) ((T p).1 0)) ↔
        (ap p.2 ∈ es ∧ unaryApertureCap O (c p.2) (ap p.2) (p.1 0)) := by
      rw [fap p hp,fc p hp]
      exact and_congr_right fun h => by rw [unused p hp h]
    have capAll (p : UnPt r) :
        (cap p ∨ (ap p.2 ∈ es ∧ unaryApertureCap O (c p.2) (ap p.2) (p.1 0))) ↔
        (ap p.2 ∈ insert e es ∧ unaryApertureCap O (c p.2) (ap p.2) (p.1 0)) := by
      change ((_ = e ∧ _) ∨ (_ ∈ es ∧ _)) ↔ _
      by_cases h : ap p.2 = e <;> simp [h,Finset.mem_insert] at *
    have point (p : UnPt r) (hp : p ∈ D) : (H.lift (T p)).1 0 =
        if ap p.2 ∈ insert e es then unaryApertureMove O (c p.2) (ap p.2) (p.1 0) else p.1 0 := by
      rw [H.field_eq _ (mem_image_of_mem T hp),fap p hp,fc p hp]
      by_cases h : ap p.2 ∈ es
      · rw [ite_eq_left h,unused p hp h,ite_eq_left (Finset.mem_insert_of_mem h)]
      · rw [ite_eq_right h,fst p hp]
        dsimp only [move]
        by_cases heq : ap p.2 = e <;> simp [Q,heq,h,Finset.mem_insert]
    refine ⟨⟨H.arity,H.lift ∘ T,H.old ∘ old,H.old start,H.lead,caps,hT.comp H.special,
      fun p hp => ((congrArg (· ∘ old) (H.keeps _ (mem_image_of_mem T hp))).trans (keep p hp)),
      fun p hp => (congrFun (H.keeps _ (mem_image_of_mem T hp)) start).trans (fstLead p hp),
      fun p hp => H.outputLead _ (mem_image_of_mem T hp),
      fun p hp => (marker_iff p hp).trans ((or_congr Iff.rfl (restCap p hp)).trans (capAll p)),
      point,?_,?_⟩,
      hinj.comp ((Fin.castSucc_injective _).comp (Fin.natAdd_injective r 1)), ?_⟩
    · intro p hp q hq
      change (H.lift (T p)).2 = (H.lift (T q)).2 ↔ _
      rw [H.tags_eq_iff _ (mem_image_of_mem T hp) _ (mem_image_of_mem T hq),tagEq p q hp hq,
        restCap p hp,restCap q hq,← capAll p,← capAll q]
      constructor
      · rintro ⟨⟨ht,hx,hcap⟩,hm,hout,hrest⟩
        exact ⟨ht,hx,hout,or_congr hcap hrest⟩
      · rintro ⟨ht,hx,hout,hcap⟩
        have eq : ap p.2 = ap q.2 := congrArg ap ht
        by_cases heq : ap p.2 = e
        · have heq' : ap q.2 = e := eq.symm.trans heq
          have hn : ap p.2 ∉ es := heq.symm ▸ he
          have hn' : ap q.2 ∉ es := heq'.symm ▸ he
          have hpQ : p.2 ∈ Q := heq
          have hqQ : q.2 ∈ Q := heq'
          have hfirst : cap p ↔ cap q := by simpa only [hn,hn',false_and,or_false] using hcap
          have hf : (H.lift (T p)).1 0 = (T p).1 0 := by
            rw [H.field_eq _ (mem_image_of_mem T hp),fap p hp,ite_eq_right hn]
          have hg : (H.lift (T q)).1 0 = (T q).1 0 := by
            rw [H.field_eq _ (mem_image_of_mem T hq),fap q hq,ite_eq_right hn']
          exact ⟨⟨ht,hx,hfirst⟩,hf ▸ hg ▸ hout,hout,by simp [hn,hn']⟩
        · have hpQ : p.2 ∉ Q := heq
          have hqQ : q.2 ∉ Q := fun h => heq (eq.trans h)
          have hnocap (z : UnPt r) (h : z.2 ∉ Q) : ¬ cap z := fun h' => h h'.1
          have hrest := hcap
          rw [or_iff_right (hnocap p hpQ),or_iff_right (hnocap q hqQ)] at hrest
          refine ⟨⟨ht,hx,iff_of_false (hnocap p hpQ) (hnocap q hqQ)⟩,?_,hout,hrest⟩
          rw [fst p hp,fst q hq]
          simpa only [move,ite_eq_right hpQ,ite_eq_right hqQ] using hx
    · rw [image_comp]
      exact H.full
    · rintro ⟨j,hj⟩
      exact hfresh ⟨old j,hj⟩

end

namespace ContractionPair.PreparedFirstHead

local notation:max "UnPt" r:arg => ((Fin 1 → K) × (Fin r → RV0 O))

variable {m r : ℕ} {A : ContractionPair S 2 m 0} {σ : Equiv.Perm (Fin 2)}
  {test : (A.graphFamily.tags → RV0 O) → RV0 O → Prop} {J : A.FirstPositionedFocus σ test}
  {src : Fin r ≃ A.graphFamily.tags} {d e : K} (C : A.PreparedFirstHead J src d e)

local notation "X" => numberedFamily (A.graphFamily.permuteVF σ) src
local notation "W" => numberedFamily C.target C.dst
local notation "lift₁" => prescribedProperLift (fun a t => J.focus a (t ∘ src.symm)) d e
local notation "qArity" => (1 + ((1 + r) + 1))

private theorem exists_certifiableSecond (I : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S)
    (hd : d ∈ S.carrier .vf) (hd₀ : d ≠ 0) (values : Finset K)
    (base : ∀ a ∈ values, a ∈ S.carrier .vf ∧ a ≠ 0 ∧ O.valuation a ≤ 1)
    (c : (A.graphFamily.tags → RV0 O) → K) (hc : A.ProjectionFocusGraph c)
    (stable : ∀ q, CentersFiber O (A.graphFamily.factorProjection (σ 1)) q (c q))
    (ap : (A.graphFamily.tags → RV0 O) → K)
    (hap : ∀ a ∈ values, isRVSet M₀ S {q | ap q = a}) (cover : ∀ q, ap q ∈ values)
    (hbound : ∀ q x, (x,q) ∈ A.graphFamily.factorProjection (σ 1) →
      O.valuation d ≤ O.valuation x ∧ O.valuation x * O.valuation (ap q) < O.valuation d)
    (replaceTail : ∀ p ∈ X, ∀ a : Fin 1 → K,
      (a 0,p.2 ∘ src.symm) ∈ A.graphFamily.factorProjection (σ 1) →
      ∃ x, (Fin.cons x a,p.2) ∈ X ∧ (lift₁ (Fin.cons x a,p.2)).2 = (lift₁ p).2) :
    let c' (t : Fin qArity → RV0 O) := c (initialTags (src := src) t)
    let ap' (t : Fin qArity → RV0 O) := ap (initialTags (src := src) t)
    ∃ (H : UnaryAperturePreparation S W c' ap' values) (Z : RetainedFieldFamily M₀ S 0 2)
      (g : PreparationPoint O (Fin 1) C.target.tags → PreparationPoint O (Fin 1) Z.tags)
      (idx : Fin H.arity ≃ Z.tags), Nonempty (ProperContractionHead C.target Z g) ∧
      numberedMap C.dst idx g = H.lift ∧ numberedFamily Z idx = contractHead H.lift '' W ∧
      idx.symm (Z.select 1) = H.lead ∧
      idx.symm (Z.select 0) = H.old (C.dst.symm (C.target.select 0)) ∧
      Function.Injective H.old ∧ H.lead ∉ range H.old ∧
      MixedPred S (I := Fin 1 ⊕ Unit) (R := Fin qArity) (fun a t => a (.inr ()) = c' t) ∧
      (∀ p ∈ W, ∀ y, O.valuation (y - p.1 0) < O.valuation d → unaryAperturePoint y p.2 ∈ W) ∧
      (∀ p ∈ W, O.valuation d ≤ O.valuation (p.1 0) ∧
        O.valuation (p.1 0) * O.valuation (ap' p.2) < O.valuation d) := by
  let c' (t : Fin qArity → RV0 O) := c (initialTags (src := src) t)
  let ap' (t : Fin qArity → RV0 O) := ap (initialTags (src := src) t)
  have hW : MixedPred S (fun a t => (a,t) ∈ W) :=
    (show MixedPred S (fun a t => (a,t) ∈ C.target.carrier) from C.target.definable).comap id C.dst.symm
  have hWp := numberedFamily_isProperInvariant C.target C.dst C.head.targetProper
  have hc' : MixedPred S (I := Fin 1 ⊕ Unit) (R := Fin qArity) (fun v t => v (.inr ()) = c' t) := by
    let ren : (s : TCsort) → SumVariables (RVVariables A.graphFamily.tags) (MixedVariables 1 Empty) s →
        VRVars (Fin 1 ⊕ Unit) (Fin qArity) s
      | .vf => Sum.elim PEmpty.elim (fun _ => .inr ())
      | .rv => Sum.elim (initialTagIndex ∘ src.symm) Empty.elim
    have hh : MixedPred S (I := Fin 1 ⊕ Unit) (R := Fin qArity) (fun a t => c' t = a (.inr ())) :=
      hc.pullback_relabel ren
    exact hh.congr fun _ _ => eq_comm
  have hq (p : UnPt qArity) (hp : p ∈ W) :
      (p.1 0,initialTags (src := src) p.2) ∈ A.graphFamily.factorProjection (σ 1) :=
    (C.numbered_target_fiber_eq_projection replaceTail hp p.1).mp hp
  have hb (p : UnPt qArity) (hp : p ∈ W) : O.valuation d ≤ O.valuation (p.1 0) ∧
      O.valuation (p.1 0) * O.valuation (ap' p.2) < O.valuation d := hbound _ _ (hq p hp)
  have hdv := (map_ne_zero O.valuation).mpr hd₀
  have hWb : IsDoublyBoundedVF O (Prod.fst '' W) := by
    let a : Fin 0 → K := Fin.elim0
    have eq : headFiber W a = W := by
      ext p
      change (Fin.cons (p.1 0) a,p.2) ∈ W ↔ p ∈ W
      have h : Fin.cons (p.1 0) a = p.1 := funext fun j => by rw [Fin.eq_zero j,Fin.cons_zero]
      rw [h,Prod.eta]
    rw [← eq]
    exact headFiber_doublyBounded hWp.bounded hdv (fun p hp => (hb p hp).1) a
  have hnear (p : UnPt qArity) (hp : p ∈ W) (y : K)
      (hy : O.valuation (y - p.1 0) < O.valuation d) : unaryAperturePoint y p.2 ∈ W := by
    have hp' := hp
    rw [C.image_eq] at hp'
    obtain ⟨v,hv,heq⟩ := hp'
    have ht : (lift₁ v).2 = p.2 := congrArg Prod.snd heq
    have hvf : v.1 ∘ Fin.succ = p.1 := congrArg Prod.fst heq
    let a : Fin 1 → K := fun _ => y
    let z : PreparationPoint O (Fin 2) (Fin r) := (Fin.cons (v.1 0) a,v.2)
    have hz : z ∈ X := by
      refine (isInvariant_const_iff hdv).mp (C.invariant v.2) _ hv (mem_openPolydisc.mpr fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [z,Fin.cons_zero,sub_self,map_zero] using pos_iff_ne_zero.mpr hdv
      · rw [Fin.eq_zero j]
        have hv1 : v.1 (Fin.succ (0 : Fin 1)) = p.1 0 := congrFun hvf 0
        simpa only [z,Fin.cons_succ,a,hv1] using hy
    have hm := ((J.shape _ _ _).mp (FirstPositionedFocus.numbered_vertical_mem src hz)).1
    have hmem : (p.1,(lift₁ v).2) ∈ W := by rwa [ht]
    rw [← ht]
    change (a,(lift₁ v).2) ∈ W
    refine (C.numbered_target_fiber_eq_projection replaceTail hmem a).mpr ?_
    rw [initialTags_lift (H := J)]
    change ((z.1 ∘ Fin.succ) 0,v.2 ∘ src.symm) ∈ A.graphFamily.factorProjection (σ 1) at hm
    simpa only [z,Fin.cons_comp_succ] using hm
  have hstable (p : UnPt qArity) (hp : p ∈ W) (y : K)
      (hy : rv O (y - c' p.2) = rv O (p.1 0 - c' p.2)) : unaryAperturePoint y p.2 ∈ W := by
    exact (C.numbered_target_fiber_eq_projection replaceTail hp _).mpr ((stable _ y (p.1 0) hy).mpr (hq p hp))
  have hap' (a : K) (ha : a ∈ values) : isRVSet M₀ S {t | ap' t = a} := by
    let ren : (s : TCsort) → RVVariables A.graphFamily.tags s → RVVariables (Fin qArity) s
      | .vf => PEmpty.elim
      | .rv => initialTagIndex ∘ src.symm
    exact (hap a ha).pullback_relabel ren
  obtain ⟨H, hinj, hfresh⟩ := exists_unaryAperturePreparation_distinct I hd hd₀ values base hW hWp hWb c' ap' hc' hap'
    (fun p hp _ => hnear p hp) (fun p hp _ => hb p hp) (fun p hp _ y _ => hstable p hp y)
    (fun p _ hn => (hn (cover (initialTags (src := src) p.2))).elim)
  obtain ⟨Z,g,idx,head,hmap,himage,hlast,hold⟩ := H.exists_properHead I Pin C.target C.dst C.head.targetProper hWb
  exact ⟨H,Z,g,idx,head,hmap,himage,hlast,hold 0,hinj,hfresh,hc',hnear,hb⟩

end ContractionPair.PreparedFirstHead

namespace ContractionPair

/-- The two proper contraction orders have equal pre-blowup measured classes in degree two. -/
@[expose] def HasEqualMeasuredOrdersDbPaper {m : ℕ} (A : ContractionPair S 2 m 0) : Prop :=
  ∃ (C : {C : PaperProperStandardContraction A.graphFamily order12 // C.run.IsProperFibered})
    (D : {D : PaperProperStandardContraction A.graphFamily order21 // D.run.IsProperFibered}),
    (muRVdb M₀ S).lpcls (A.measuredPaperProperDb C.val) =
      (muRVdb M₀ S).lpcls (A.measuredPaperProperDb D.val)

private def certifiedTwoHeadRun {m r : ℕ} {A : ContractionPair S 2 m 0}
    {σ : Equiv.Perm (Fin 2)} (hA : IsProperInvariant O A.graphFamily.carrier)
    (H : PaperProperHead (A.graphFamily.permuteVF σ)) (J : PaperProperHead H.target)
    (idx : Fin r ≃ J.target.tags) : PaperProperStandardContraction A.graphFamily σ :=
  ⟨A.graphFamily_headStart, hA, J.target, consLift H.lift (consLift J.lift id),
    .next H (.next J (.done J.target)), r, idx⟩

private theorem measured_certifiedTwoHeadRun_eq {m r : ℕ} {A : ContractionPair S 2 m 0}
    {σ : Equiv.Perm (Fin 2)} (hA : IsProperInvariant O A.graphFamily.carrier)
    (H : PaperProperHead (A.graphFamily.permuteVF σ)) (J : PaperProperHead H.target)
    (idx : Fin r ≃ J.target.tags)
    (legacyH : ProperContractionHead (A.graphFamily.permuteVF σ) H.target H.lift)
    (legacyJ : ProperContractionHead H.target J.target J.lift) :
    A.measuredPaperProper (certifiedTwoHeadRun hA H J idx) =
      A.measured (twoHeadProper hA legacyH legacyJ idx) := by
  let C := twoHeadProper hA legacyH legacyJ idx
  let D := certifiedTwoHeadRun hA H J idx
  change A.measuredPaperProper D = A.measured C
  apply muRVObject_eq_of_form
  funext t
  have ht : t.val ∈ C.terminalObject.carrier := t.property.1
  rw [← C.contract_image] at ht
  obtain ⟨p, hp, he⟩ := ht
  exact (A.measuredPaperProper_form D p hp t he).trans (A.measured_form C p hp t he).symm

private theorem twoHead_eqMeasured {m r : ℕ} {A : ContractionPair S 2 m 0}
    {σ : Equiv.Perm (Fin 2)} (hA : IsProperInvariant O A.graphFamily.carrier)
    (H : PaperProperHead (A.graphFamily.permuteVF σ)) (J : PaperProperHead H.target)
    (hH : H.IsProperFibered) (hJ : J.IsProperFibered) (idx : Fin r ≃ J.target.tags)
    (legacyH : ProperContractionHead (A.graphFamily.permuteVF σ) H.target H.lift)
    (legacyJ : ProperContractionHead H.target J.target J.lift) :
    ∃ C : {C : PaperProperStandardContraction A.graphFamily σ // C.run.IsProperFibered},
      A.measuredPaperProper C.val = A.measured (twoHeadProper hA legacyH legacyJ idx) :=
  ⟨⟨certifiedTwoHeadRun hA H J idx, .next H hH (.next J hJ (.done J.target))⟩,
    measured_certifiedTwoHeadRun_eq hA H J idx legacyH legacyJ⟩

private abbrev rvPaperHead {n k : ℕ} (I : CovarianceInputs (L := L) O P F)
    (pts : BaseVFPoints S) (X : Fam (n + 1) k)
    (full : ∀ a t x, (a, t) ∈ X.carrier → rv O x = rv O (a 0) →
      (Fin.cons x (a ∘ Fin.succ), t) ∈ X.carrier)
    (hX : IsProperInvariant O X.carrier) (hdb : IsDoublyBoundedVF O (Prod.fst '' X.carrier)) :
    {H : PaperProperHead X // H.IsProperFibered} := by
  let H := rvProperHead X full hX hdb
  letI instFiniteTags := X.finiteTags
  have hgraph : MixedPred S (paperHeadGraph X.carrier rvHeadLift) := by
    refine (H.graph.comap id (Sum.map H.src H.dst)).congr fun v t => ?_
    have e : (t ∘ Sum.inl ∘ H.src) ∘ H.src.symm = t ∘ Sum.inl :=
      funext fun i => congrArg (t ∘ Sum.inl) (H.src.apply_symm_apply i)
    change ((v ∘ Sum.inl, (t ∘ Sum.inl ∘ H.src) ∘ H.src.symm) ∈ X.carrier ∧
      ((rvHeadLift (v ∘ Sum.inl, (t ∘ Sum.inl ∘ H.src) ∘ H.src.symm)).1,
        (rvHeadLift (v ∘ Sum.inl, (t ∘ Sum.inl ∘ H.src) ∘ H.src.symm)).2 ∘ H.dst) =
        (v ∘ Sum.inr, t ∘ Sum.inr ∘ H.dst)) ↔ _
    rw [e]
    simp only [paperHeadGraph, Prod.ext_iff]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h => H.dst.surjective.injective_comp_right h, fun h => congrArg (· ∘ H.dst) h⟩
  have cert : ∀ b t, (paperFiberSource X H.src b t).Nonempty →
      ∃ (q : ℕ) (G : Pt 1 (Fin H.srcArity) → Pt 1 (Fin q)),
        IsPaperProperSpecialCovariant (paperMixedBase S b t) (fun _ _ => True)
          (paperFiberSource X H.src b t) G ∧ PaperFiberPresentation X H.src b t rvHeadLift G := by
    intro b t _
    let U := paperFiberSource X H.src b t
    let D := headFiber (numberedFamily X H.src) b
    let r := H.srcArity
    let G := Section4.regularize (n := 1) (r := r) O
    have hU : U = tagSlice D id (t ∘ H.src) := by
      ext z
      change z.2 = t ∘ H.src ∧ (Fin.cons (z.1 0) b, t) ∈ X.carrier ↔
        (Fin.cons (z.1 0) b, z.2 ∘ H.src.symm) ∈ X.carrier ∧ z.2 = t ∘ H.src
      constructor
      · rintro ⟨ht, hz⟩
        exact ⟨by simpa [ht, Function.comp_def] using hz, ht⟩
      · rintro ⟨hz, ht⟩
        exact ⟨ht, by simpa [ht, Function.comp_def] using hz⟩
    have hD := rvHeadFiber_domain X H.src hX hdb b
    have hsub : U ⊆ D := fun _ hp => (hU ▸ hp).1
    have hUp : IsProperInvariant O U := hU.symm ▸ tagSlice_proper hD.1 id (t ∘ H.src)
    have hG : IsPaperProperSpecialCovariant (paperMixedBase S b t) (fun _ _ => True) U G :=
      .special (.regularize (J' := fun _ => Finset.univ) U
        ⟨hUp, isDoublyBoundedVF_mono hD.2.1 (image_mono hsub), hUp.doublyBounded⟩ (fun _ _ => rfl))
    refine ⟨_, G, hG, paperFiber_presentation_of_graph I H.src rvHeadLift b t G hG
      (fun p hp => (H.keep p hp).1) hgraph (fun _ _ => rfl) ?_⟩
    intro p hp q hq
    have htags : p.2 = q.2 := hp.1.trans hq.1.symm
    constructor
    · intro hr
      have he : rv O (p.1 0) = rv O (q.1 0) := congrFun hr (.inl ())
      funext j
      cases j with
      | inl i => exact he
      | inr i => rfl
    · intro hr
      have he : rv O (p.1 0) = rv O (q.1 0) := congrFun hr (.inl 0)
      have he' : rv O ∘ p.1 = rv O ∘ q.1 := funext fun i => Fin.eq_zero i ▸ he
      have ht : (G p).2 = (G q).2 := congrArg₂ Fin.append he' htags
      funext j
      cases j with
      | inl i => exact he
      | inr i => exact congrFun ht i
  let old : X.tags ↪ (rvHeadTarget X full).tags := ⟨Sum.inr, Sum.inr_injective⟩
  have fresh : (rvHeadTarget X full).select (Fin.last k) ∉ range old := by
    rintro ⟨i, hi⟩
    have h : (Sum.inr i : Fin 1 ⊕ X.tags) = Sum.inl 0 := by
      simpa only [old, Function.Embedding.coeFn_mk, rvHeadTarget, Fin.lastCases_last] using hi
    exact Sum.inr_ne_inl h
  have selected (j : Fin k) : (rvHeadTarget X full).select j.castSucc = old (X.select j) := by
    simp only [rvHeadTarget, Fin.lastCases_castSucc, old, Function.Embedding.coeFn_mk, Function.comp_apply]
  exact ⟨H.certifiedHead I pts old fresh selected (fun _ _ => rfl) cert, cert⟩

private abbrev rvPaperOrder (I : CovarianceInputs (L := L) O P F)
    (pts : BaseVFPoints S) (X : Fam 2 0) (σ : Equiv.Perm (Fin 2))
    (hstart : IsRVHeadStart X) (hX : IsProperInvariant O X.carrier)
    (h : IsProperInvariant O (X.permuteVF σ).carrier)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' (X.permuteVF σ).carrier))
    (full : ∀ p ∈ (X.permuteVF σ).carrier, ∀ a, rv O ∘ a = rv O ∘ p.1 →
      (a,p.2) ∈ (X.permuteVF σ).carrier) :
    {C : PaperProperStandardContraction X σ // C.run.IsProperFibered} := by
  let Y := X.permuteVF σ
  have hfirst (a t x) (ha : (a,t) ∈ Y.carrier) (hx : rv O x = rv O (a 0)) :
      (Fin.cons x (a ∘ Fin.succ),t) ∈ Y.carrier := by
    apply full (a,t) ha _
    funext j
    exact Fin.cases hx (fun _ => rfl) j
  let U := rvHeadTarget Y hfirst
  have hsecond (a t x) (ha : (a,t) ∈ U.carrier) (hx : rv O x = rv O (a 0)) :
      (Fin.cons x (a ∘ Fin.succ),t) ∈ U.carrier := by
    obtain ⟨z,hz,hr⟩ := ha
    refine ⟨z,full _ hz _ ?_,hr⟩
    funext i
    exact Fin.cases rfl (fun j => by rw [Fin.eq_zero j]; exact hx) i
  have hU := rvHeadTarget_invariant Y hfirst h hdb
  have hUdb : IsDoublyBoundedVF O (Prod.fst '' U.carrier) := by
    obtain ⟨δ,hδ,hd⟩ := (isDoublyBoundedVF_iff _).mp hdb
    refine (isDoublyBoundedVF_iff _).mpr ⟨δ,hδ,?_⟩
    rintro _ ⟨⟨a,t⟩,⟨z,hz,_⟩,rfl⟩ i
    exact hd _ ⟨_,hz,rfl⟩ i.succ
  let V := rvHeadTarget U hsecond
  let C := rvPaperHead I pts Y hfirst h hdb
  let D := rvPaperHead I pts U hsecond hU hUdb
  letI instFiniteTags := X.finiteTags
  exact ⟨{
    headStart := hstart
    properDomain := hX
    terminal := V
    lift := consLift rvHeadLift (consLift rvHeadLift id)
    run := .next C.val (.next D.val (.done V))
    arity := Nat.card (Fin 1 ⊕ (Fin 1 ⊕ X.tags))
    tags := (Finite.equivFin (Fin 1 ⊕ (Fin 1 ⊕ X.tags))).symm },
    .next C.val C.property (.next D.val D.property (.done V))⟩

private theorem measured_rvPaperOrder_eq {m : ℕ} (I : CovarianceInputs (L := L) O P F)
    (pts : BaseVFPoints S) (A : ContractionPair S 2 m 0) (σ : Equiv.Perm (Fin 2))
    (hX : IsProperInvariant O A.graphFamily.carrier)
    (h : IsProperInvariant O (A.graphFamily.permuteVF σ).carrier)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' (A.graphFamily.permuteVF σ).carrier))
    (full : ∀ p ∈ (A.graphFamily.permuteVF σ).carrier, ∀ a, rv O ∘ a = rv O ∘ p.1 →
      (a,p.2) ∈ (A.graphFamily.permuteVF σ).carrier) :
    A.measuredPaperProper (rvPaperOrder I pts A.graphFamily σ A.graphFamily_headStart hX h hdb full).val =
      A.measured (rvProperOrder A.graphFamily σ A.graphFamily_headStart hX h hdb full) := by
  let C := rvProperOrder A.graphFamily σ A.graphFamily_headStart hX h hdb full
  let D := (rvPaperOrder I pts A.graphFamily σ A.graphFamily_headStart hX h hdb full).val
  change A.measuredPaperProper D = A.measured C
  apply muRVObject_eq_of_form
  funext t
  have ht : t.val ∈ C.terminalObject.carrier := t.property.1
  rw [← C.contract_image] at ht
  obtain ⟨p, hp, he⟩ := ht
  exact (A.measuredPaperProper_form D p hp t he).trans (A.measured_form C p hp t he).symm

private theorem lemma_5_22_proper_rv_pullback_of_tags_paper {m : ℕ}
    (I : RVAlgebraInputs S) (Icov : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    (A : ContractionPair S 2 m 0)
    (hA : IsProperInvariant O A.graphFamily.carrier)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' A.graphFamily.carrier))
    (full : ∀ p ∈ A.graphFamily.carrier, ∀ a, rv O ∘ a = rv O ∘ p.1 →
      (a,p.2) ∈ A.graphFamily.carrier) : A.HasEqualMeasuredOrdersDbPaper := by
  let X := A.graphFamily
  have perm_full (σ : Equiv.Perm (Fin 2)) (p : Pt 2 (X.permuteVF σ).tags)
      (hp : p ∈ (X.permuteVF σ).carrier) (a : Fin 2 → K) (ha : rv O ∘ a = rv O ∘ p.1) :
      (a,p.2) ∈ (X.permuteVF σ).carrier :=
    full (p.1 ∘ σ.symm,p.2) hp _ (congrArg (· ∘ σ.symm) ha)
  let C := rvProperOrder X order21 A.graphFamily_headStart hA (rvProperOrder_permute X order21 hA hdb).1
    (rvProperOrder_permute X order21 hA hdb).2 (perm_full order21)
  let D := rvProperOrder X order12 A.graphFamily_headStart hA (rvProperOrder_permute X order12 hA hdb).1
    (rvProperOrder_permute X order12 hA hdb).2 (perm_full order12)
  let c : Fin C.arity ≃ Fin 1 ⊕ (Fin 1 ⊕ X.tags) := C.tags
  let d : Fin D.arity ≃ Fin 1 ⊕ (Fin 1 ⊕ X.tags) := D.tags
  let e := reverseHistories (Fin 1) (Fin 1) X.tags
  let ix := (d.trans e).trans c.symm
  have he (p : Pt 2 X.tags) : C.contract p ∘ ix = D.contract p := by
    funext j
    change (C.lift (p.1 ∘ order21,p.2)).2 (c (c.symm (e (d j)))) =
      (D.lift (p.1 ∘ order12,p.2)).2 (d j)
    rw [c.apply_symm_apply]
    generalize d j = b
    rcases b with (i | (i | i))
    · change rv O (p.1 (order21 0)) = rv O (p.1 1)
      rw [show order21 0 = 1 from Equiv.swap_apply_left _ _]
    · change rv O (p.1 (order21 1)) = rv O (p.1 0)
      rw [show order21 1 = 0 from Equiv.swap_apply_right _ _]
    · rfl
  have hIso : (A.measured C).Isomorphic (A.measured D) := by
    refine measured_iso_of_reindex_of_form I.laws I.sat A C D ix ?_ ?_ ?_
    · intro t
      rw [← C.contract_image, ← D.contract_image]
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨p,hp,(he p).symm⟩
      · rintro ⟨p,hp,hp'⟩
        refine ⟨p,hp,?_⟩
        funext j
        have h := congrFun ((he p).trans hp') (ix.symm j)
        change C.contract p (ix (ix.symm j)) = t (ix (ix.symm j)) at h
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
    · intro i
      change Fin 2 at i
      have hl : e (D.terminal.select (Fin.natAdd 0 i)) =
          C.terminal.select (Fin.natAdd 0 (order21.symm i)) := by fin_cases i <;> rfl
      have hc : C.labelIndex i = c.symm (C.terminal.select (Fin.natAdd 0 (order21.symm i))) := by
        fin_cases i <;> rfl
      have hd : D.labelIndex i = d.symm (D.terminal.select (Fin.natAdd 0 i)) := by
        fin_cases i <;> rfl
      rw [hc,hd]
      change c.symm (e (d (d.symm (D.terminal.select (Fin.natAdd 0 i))))) =
        c.symm (C.terminal.select (Fin.natAdd 0 (order21.symm i)))
      exact congrArg c.symm ((congrArg e (d.apply_symm_apply _)).trans hl)
    · intro t s hs
      have ht : t.val ∈ C.terminalObject.carrier := t.property.1
      rw [← C.contract_image] at ht
      obtain ⟨p,hp,hpt⟩ := ht
      rw [A.measured_form C p hp t hpt, A.measured_form D p hp s
        ((he p).symm.trans ((congrArg (· ∘ ix) hpt).trans hs.symm))]
  let P12 := rvPaperOrder Icov pts X order12 A.graphFamily_headStart hA
    (rvProperOrder_permute X order12 hA hdb).1 (rvProperOrder_permute X order12 hA hdb).2 (perm_full order12)
  let P21 := rvPaperOrder Icov pts X order21 A.graphFamily_headStart hA
    (rvProperOrder_permute X order21 hA hdb).1 (rvProperOrder_permute X order21 hA hdb).2 (perm_full order21)
  refine ⟨P12, P21, Eq.symm ((muRVdb_lpcls_eq_iff I).mpr ?_)⟩
  change (A.measuredPaperProper P21.val).Isomorphic (A.measuredPaperProper P12.val)
  rw [measured_rvPaperOrder_eq, measured_rvPaperOrder_eq]
  exact hIso


end ContractionPair

end IntegrationTCVF.Section5

namespace IntegrationTCVF.Section5.ContractionPair

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

private theorem proper_terminal_classes_eq_of_tag_pieces {m : ℕ} (I : RVAlgebraInputs S)
    {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
    (C : StandardContraction .proper A.graphFamily order21)
    (D : StandardContraction .proper A.graphFamily order12)
    (oldC : A.graphFamily.tags → Fin C.arity) (oldD : A.graphFamily.tags → Fin D.arity)
    (B : TwoCellCenterData G)
    (product : (muRV M₀ S).lpcls (terminalTagPiece C oldC A.graphFamily.productFibers
        A.graphFamily.productFibers_definable) =
      (muRV M₀ S).lpcls (terminalTagPiece D oldD A.graphFamily.productFibers A.graphFamily.productFibers_definable))
    (inside : (muRV M₀ S).lpcls (terminalTagPiece C oldC (BalancedTagGeometry.insideTags B)
        (BalancedTagGeometry.insideTags_definable B)) =
      (muRV M₀ S).lpcls (terminalTagPiece D oldD (BalancedTagGeometry.insideTags B)
        (BalancedTagGeometry.insideTags_definable B)))
    (exterior : (muRV M₀ S).lpcls (terminalTagPiece C oldC (BalancedTagGeometry.exteriorTags B)
        (BalancedTagGeometry.exteriorTags_definable B)) =
      (muRV M₀ S).lpcls (terminalTagPiece D oldD (BalancedTagGeometry.exteriorTags B)
        (BalancedTagGeometry.exteriorTags_definable B))) :
    (muRVdb M₀ S).lpcls ⟨A.measured D, proper_terminal_measured_bound A D⟩ =
      (muRVdb M₀ S).lpcls ⟨A.measured C, proper_terminal_measured_bound A C⟩ := by
  let Q : Fin 3 → Set (A.graphFamily.tags → RV0 O) :=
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
  refine (muRVdb_lpcls_eq_iff I).mpr ((muRV_lpcls_eq_iff I).mp ?_)
  symm
  rw [terminalTagPiece_partition C I oldC Q hQ hd hc, terminalTagPiece_partition D I oldD Q hQ hd hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases i
  · exact product
  · exact inside
  · exact exterior


namespace ProperTerminalReading

variable {m : ℕ} {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
  {C : StandardContraction .proper A.graphFamily order21}
  {D : StandardContraction .proper A.graphFamily order12}

private theorem measured_classes_eq_of_matching (R : ProperTerminalReading C) (T : ProperTerminalReading D)
    (B : TwoCellCenterData G) (I : RVAlgebraInputs S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (ε : S.carrier .vf) (hε : ε.val ≠ 0) (small : O.valuation ε.val < 1)
    (e : (A.measured C).carrier ≃ (A.measured D).carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (hm : ∀ x, properTerminalMatch C D G x.val (e x).val)
    (product : ∀ a q, (a,q) ∈ A.graphFamily.carrier → q ∈ A.graphFamily.productFibers →
      ∀ i, (R.code (a,q) i).1 = (T.code (a,q) i).1)
    (inside : ∀ a b q, (a,q) ∈ A.graphFamily.carrier → (b,q) ∈ A.graphFamily.carrier →
      q ∈ BalancedTagGeometry.insideTags B → G.position (a 0) q = b 1 →
      ∀ H : A.BalancedTagGeometry B q,
        unsignedValue O (R.code (a,q) 0).1 < H.radius ∧
        (T.code (b,q) 0).1 = oppositeParadigm O (R.code (a,q) 1).1 H.slope ∧
        (T.code (b,q) 1).1 = (H.slope : RV0 O) * (R.code (a,q) 0).1)
    (exterior : ∀ a b q, (a,q) ∈ A.graphFamily.carrier → (b,q) ∈ A.graphFamily.carrier →
      q ∈ BalancedTagGeometry.exteriorTags B → G.position (a 0) q = b 1 →
      (R.code (a,q) 1).1 = G.paradigm q ∧ (T.code (b,q) 0).1 = B.opposite q ∧
      rv O (a 0 - B.centerD q) = (R.code (a,q) 0).1 ∧
      rv O (b 1 - B.centerE q) = (T.code (b,q) 1).1) :
    (muRVdb M₀ S).lpcls ⟨A.measured D, proper_terminal_measured_bound A D⟩ =
      (muRVdb M₀ S).lpcls ⟨A.measured C, proper_terminal_measured_bound A C⟩ := by
  have hold (x : (A.measured C).carrier) : x.val ∘ R.oldIndex = (e x).val ∘ T.oldIndex := by
    obtain ⟨a,b,q,ha,hb,hx,hy,_⟩ := hm x
    exact (hx ▸ R.old_contract _ ha).trans (hy ▸ T.old_contract _ hb).symm
  have cutMatch (Q : Set (A.graphFamily.tags → RV0 O)) (hQ : isRVSet M₀ S Q) :
      let U := terminalTagPiece C R.oldIndex Q hQ
      let V := terminalTagPiece D T.oldIndex Q hQ
      ∃ f : U.carrier ≃ V.carrier,
        SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (f x).val) ∧
        (∀ x, U.form x = V.form (f x)) ∧
        ∀ x : U.carrier, let q := x.val ∘ R.oldIndex
          ∃ a b : Fin 2 → K, (a,q) ∈ A.graphFamily.carrier ∧ (b,q) ∈ A.graphFamily.carrier ∧
            (q ∈ A.graphFamily.productFibers ∧ a = b ∨
              q ∉ A.graphFamily.productFibers ∧ G.position (a 0) q = b 1) ∧
            U.label x = (fun i => (R.code (a,q) i).1) ∧
            V.label (f x) = (fun i => (T.code (b,q) i).1) := by
    obtain ⟨f, hf, hval⟩ := terminalTagPiece_equiv C D R.oldIndex T.oldIndex e he hold Q hQ
    refine ⟨f, hf, ?_, ?_⟩
    · intro x
      obtain ⟨a,b,q,ha,hb,hx,hy,_⟩ := hm (terminalTagPiecePoint C x)
      change (A.measured C).form (terminalTagPiecePoint C x) =
        (A.measured D).form (terminalTagPiecePoint D (f x))
      rw [A.measured_form C (a,q) ha _ hx,
        A.measured_form D (b,q) hb _ (hy.trans (hval x).symm)]
    · intro x
      obtain ⟨a,b,q,ha,hb,hx,hy,hab⟩ := hm (terminalTagPiecePoint C x)
      have hq : x.val ∘ R.oldIndex = q := hx ▸ R.old_contract _ ha
      rw [hq]
      refine ⟨a,b,ha,hb,hab,R.label_eq ha hx,?_⟩
      have hy' : D.contract (b,q) = (terminalTagPiecePoint D (f x)).val := hy.trans (hval x).symm
      exact T.label_eq hb hy'
  apply proper_terminal_classes_eq_of_tag_pieces I C D R.oldIndex T.oldIndex B
  · let Q := A.graphFamily.productFibers
    let hQ := A.graphFamily.productFibers_definable
    obtain ⟨f,hf,hform,hmatch⟩ := cutMatch Q hQ
    refine (muRV_lpcls_eq_iff I).mpr (measured_iso_of_preserved_labels I _ _ f hf ?_ hform)
    intro x
    obtain ⟨a,b,ha,_,hab,h₀,h₁⟩ := hmatch x
    have hq : x.val ∘ R.oldIndex ∈ Q := x.property.2
    obtain rfl := hab.elim And.right (fun h => (h.1 hq).elim)
    rw [h₀,h₁]
    exact funext fun i => (product a _ ha hq i).symm
  · let Q := BalancedTagGeometry.insideTags B
    let hQ := BalancedTagGeometry.insideTags_definable B
    let U := terminalTagPiece C R.oldIndex Q hQ
    let V := terminalTagPiece D T.oldIndex Q hQ
    obtain ⟨f,hf,hform,hmatch⟩ := cutMatch Q hQ
    let tag (x : U.carrier) : Q := ⟨x.val ∘ R.oldIndex,x.property.2⟩
    let H (q : Q) : A.BalancedTagGeometry B q.val :=
      Classical.choice (exists_balancedTagGeometry B q.property.1)
    have hdata (x : U.carrier) : unsignedValue O (U.label x 0) < (H (tag x)).radius ∧
        V.label (f x) 0 = oppositeParadigm O (U.label x 1) (H (tag x)).slope ∧
        V.label (f x) 1 = ((H (tag x)).slope : RV0 O) * U.label x 0 := by
      have hq := (tag x).property
      obtain ⟨a,b,ha,hb,hab,h₀,h₁⟩ := hmatch x
      have hp := hab.elim (fun h => (hq.1 h.1).elim) And.right
      rw [h₀,h₁]
      exact inside a b _ ha hb hq hp (H (tag x))
    exact (muRV_lpcls_eq_iff I).mpr <| measured_iso_of_inside_prepared_labels I head hε small U V f hf
      hform tag H (fun x => (hdata x).1) (fun x => (hdata x).2.1) (fun x => (hdata x).2.2)
  · let Q := BalancedTagGeometry.exteriorTags B
    let hQ := BalancedTagGeometry.exteriorTags_definable B
    let U := terminalTagPiece C R.oldIndex Q hQ
    let V := terminalTagPiece D T.oldIndex Q hQ
    obtain ⟨f,hf,hform,hmatch⟩ := cutMatch Q hQ
    have hdata (x : U.carrier) : let q := x.val ∘ R.oldIndex
        U.label x 1 = G.paradigm q ∧ V.label (f x) 0 = B.opposite q ∧
        ∃ a, (a,q) ∈ A.nonproductFamily.factorProjection 0 ∧
          rv O (a - B.centerD q) = U.label x 0 ∧ rv O (G.position a q - B.centerE q) = V.label (f x) 1 := by
      let q := x.val ∘ R.oldIndex
      have hq : q ∈ Q := x.property.2
      obtain ⟨a,b,ha,hb,hab,h₀,h₁⟩ := hmatch x
      have hp := hab.elim (fun h => (hq.1 h.1).elim) And.right
      obtain ⟨hpar,hopp,hsrc,hdst⟩ := exterior a b q ha hb hq hp
      dsimp only
      rw [h₀,h₁]
      exact ⟨hpar,hopp,a 0,(A.nonproduct_factorProjection q hq.1 0 _).mpr ⟨a,ha,rfl⟩,
        hsrc,hp.symm ▸ hdst⟩
    exact exterior_classes_of_coordinate_matching I head ε hε small U V f hf C.labelIndex R.oldIndex
      (fun x => terminalTagPiece_label C x) hform (fun x => x.property.2)
      (fun x => (hdata x).1) (fun x => (hdata x).2.1) (fun x => (hdata x).2.2)

local notation "X" => A.graphFamily.carrier

private theorem measured_classes_eq_of_codes_of_tags (R : ProperTerminalReading C) (T : ProperTerminalReading D)
    (B : TwoCellCenterData G) (I : RVAlgebraInputs S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (ε : S.carrier .vf) (hε : ε.val ≠ 0) (small : O.valuation ε.val < 1)
    (product : ∀ a q, (a,q) ∈ X → q ∈ A.graphFamily.productFibers →
      R.code (a,q) = T.code (a,q))
    (paradigmD : ∀ a q, (a,q) ∈ X → q ∉ A.graphFamily.productFibers →
      R.code (a,q) 1 = (G.paradigm q, rv O 1))
    (paradigmE : ∀ b q, (b,q) ∈ X → q ∉ A.graphFamily.productFibers →
      T.code (b,q) 0 = (B.opposite q, rv O 1))
    (inside : ∀ a b q, (a,q) ∈ X → (b,q) ∈ X →
      q ∈ BalancedTagGeometry.insideTags B → G.position (a 0) q = b 1 →
      ∀ H : A.BalancedTagGeometry B q,
        unsignedValue O (R.code (a,q) 0).1 < H.radius ∧
        T.code (b,q) 1 = ((H.slope : RV0 O) * (R.code (a,q) 0).1,(R.code (a,q) 0).2))
    (exteriorD : ∀ a q, (a,q) ∈ X → q ∈ BalancedTagGeometry.exteriorTags B →
      R.code (a,q) 0 = (rv O (a 0 - B.centerD q),rv O 1))
    (exteriorE : ∀ b q, (b,q) ∈ X → q ∈ BalancedTagGeometry.exteriorTags B →
      T.code (b,q) 1 = (rv O (b 1 - B.centerE q),rv O 1)) :
    (muRVdb M₀ S).lpcls ⟨A.measured D, proper_terminal_measured_bound A D⟩ =
      (muRVdb M₀ S).lpcls ⟨A.measured C, proper_terminal_measured_bound A C⟩ := by
  have srcProj (a : Fin 2 → K) (q : A.graphFamily.tags → RV0 O) (ha : (a,q) ∈ X)
      (hq : q ∉ A.graphFamily.productFibers) :
      (a 0,q) ∈ A.nonproductFamily.factorProjection 0 :=
    (A.nonproduct_factorProjection q hq 0 _).mpr ⟨a,ha,rfl⟩
  have dstProj (b : Fin 2 → K) (q : A.graphFamily.tags → RV0 O) (hb : (b,q) ∈ X)
      (hq : q ∉ A.graphFamily.productFibers) :
      (b 1,q) ∈ A.nonproductFamily.factorProjection 1 :=
    (A.nonproduct_factorProjection q hq 1 _).mpr ⟨b,hb,rfl⟩
  obtain ⟨e,he,hm⟩ := R.exists_matching T B (fun a b a' b' q ha hb ha' hb' hab hab' => by
    by_cases hq : q ∈ A.graphFamily.productFibers
    · have h : a = b := hab.elim And.right (fun h => (h.1 hq).elim)
      have h' : a' = b' := hab'.elim And.right (fun h => (h.1 hq).elim)
      subst b b'
      rw [product a q ha hq, product a' q ha' hq]
    · have h : G.position (a 0) q = b 1 := hab.elim (fun h => (hq h.1).elim) And.right
      have h' : G.position (a' 0) q = b' 1 := hab'.elim (fun h => (hq h.1).elim) And.right
      rw [code_ext,code_ext,paradigmD _ _ ha hq, paradigmD _ _ ha' hq,
        paradigmE _ _ hb hq, paradigmE _ _ hb' hq]
      simp only [true_and, and_true]
      obtain ⟨H⟩ := exists_balancedTagGeometry B hq
      by_cases hi : q ∈ BalancedTagGeometry.insideTags B
      · rw [(inside a b q ha hb hi h H).2,(inside a' b' q ha' hb' hi h' H).2]
        constructor
        · intro h
          exact congrArg (fun p : RV0 O × RV0 O => ((H.slope : RV0 O) * p.1,p.2)) h
        · intro h
          have h₀ := congrArg (Prod.fst : RV0 O × RV0 O → RV0 O) h
          have h₁ := congrArg (Prod.snd : RV0 O × RV0 O → RV0 O) h
          exact Prod.ext (rv_mul_left_cancel O WithZero.coe_ne_zero h₀) h₁
      · have ho : q ∈ BalancedTagGeometry.exteriorTags B := ⟨hq,fun hin => hi ⟨hq,hin⟩⟩
        rw [exteriorD a q ha ho,exteriorD a' q ha' ho,exteriorE b q hb ho,exteriorE b' q hb' ho]
        simp only [Prod.mk.injEq, and_true]
        rw [← h,← h']
        exact (B.compatible q (A.nonproduct_not_product q hq) _ _ (srcProj a q ha hq)
          (srcProj a' q ha' hq)).symm)
  apply R.measured_classes_eq_of_matching T B I head ε hε small e he hm
  · exact fun a q ha hq i => congrArg Prod.fst (congrFun (product a q ha hq) i)
  · intro a b q ha hb hq h H
    rw [paradigmD _ _ ha hq.1, paradigmE _ _ hb hq.1, H.opposite_eq]
    exact ⟨(inside a b q ha hb hq h H).1,rfl,congrArg Prod.fst (inside a b q ha hb hq h H).2⟩
  · intro a b q ha hb hq _
    rw [paradigmD _ _ ha hq.1,paradigmE _ _ hb hq.1,exteriorD _ _ ha hq,exteriorE _ _ hb hq]
    exact ⟨rfl,rfl,rfl,rfl⟩

end ProperTerminalReading

end IntegrationTCVF.Section5.ContractionPair

namespace IntegrationTCVF.Section5.ContractionPair

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

variable {m : ℕ}
attribute [local instance] Preorder.topology

/-- A proper invariant two-cell with tag-dependent form has proper fiber chains in
both contraction orders with equal measured classes in K₊ μRV^db[2]. -/
theorem lemma_5_22_proper_tag_form_paper (I : RVAlgebraInputs S) (Pin : PreparationInputs S)
    {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    (charts : PositioningChartHypotheses S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (pts : BaseVFPoints S) (A : ContractionPair S 2 m 0)
    (hp : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (cell : IsTwoCellFamily S A.planeFamily)
    (tagForm : ∃ w : (Fin m → RV0 O) → RV0 O, ∀ p ∈ A.carrier, A.form p = w p.2) : A.HasEqualMeasuredOrdersDbPaper := by
  classical
  have hA : IsProperInvariant O A.graphFamily.carrier := hp.isProperInvariant_formGraph Icov
  obtain ⟨ε, hε, hsmall⟩ := Icov.section2.nontrivial
  have hdb : IsDoublyBoundedVF O (Prod.fst '' A.graphFamily.carrier) := by
    have hdom : IsProperInvariant O A.carrier := And.left hp
    apply isDoublyBoundedVF_mono (A.cell_doublyBoundedVF hdom cell hε hsmall)
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact mem_image_of_mem Prod.fst hp
  by_cases full : ∀ p ∈ A.graphFamily.carrier, ∀ a, rv O ∘ a = rv O ∘ p.1 →
      (a,p.2) ∈ A.graphFamily.carrier
  · exact lemma_5_22_proper_rv_pullback_of_tags_paper I Icov pts A hA hdb full
  obtain ⟨w, hw⟩ := tagForm
  obtain ⟨τ, hτS, hτ, hτsmall⟩ := exists_small_base_point Icov pts
  have hbase : head.minusOne.realize (Empty.elim : Empty → K) ∈
      vfReductOfSortedSubstructure O hO.out P S :=
    FirstOrder.Language.Term.realize_mem _ _ (fun i => i.elim)
  let default : S.carrier .vf := ⟨_, hbase⟩
  obtain ⟨G⟩ := A.exists_uniform_nonproduct_positioning_of_tag_form hw cell charts head default
  obtain ⟨B₀⟩ := G.exists_centerData S head charts hτ hτsmall default
  obtain ⟨B, activeD, activeE⟩ := exists_proper_centerData Icov.section2.terms cell hdb B₀
  obtain ⟨focus⟩ := exists_positioned_focus_pair_of_tag_form charts head A hw cell B default hτ hτsmall
  let src : Fin (m + 1) ≃ A.graphFamily.tags := Equiv.refl _
  obtain ⟨d, hd, hd0, e, he, he0, he1, params⟩ :=
    exists_two_head_base_parameters Icov pts A.graphFamily src hA hdb
  have hee : e * e ∈ S.carrier .vf := by
    change e * e ∈ vfReductOfSortedSubstructure O hO.out P S
    rw [← Icov.section2.terms.mul (fun _ => e)]
    exact FirstOrder.Language.Term.realize_mem _ _ (fun _ => he)
  let ap : S.carrier .vf := ⟨e * e, hee⟩
  have hap0 : ap.val ≠ 0 := mul_ne_zero he0 he0
  have hap_le : O.valuation ap.val ≤ O.valuation e := by
    change O.valuation (e * e) ≤ O.valuation e
    rw [map_mul]
    exact mul_le_of_le_one_right' he1
  have hap1 := hap_le.trans he1
  have hshrink (σ : Equiv.Perm (Fin 2)) :
      ∀ p ∈ numberedFamily (A.graphFamily.permuteVF σ) src,
        O.valuation (p.1 0) * O.valuation ap.val < O.valuation d :=
    fun p hp => (mul_le_mul_of_nonneg_left hap_le zero_le).trans_lt ((params σ).2.2.2 p hp)
  obtain ⟨C⟩ := PreparedFirstHead.exists_of_focus Icov Pin pts focus.first12 src hd hd0
    hee hap0 hap1 ⟨(params order12).1,(params order12).2.1,(params order12).2.2.1,hshrink order12⟩
  obtain ⟨D⟩ := PreparedFirstHead.exists_of_focus Icov Pin pts focus.first21 src hd hd0
    hee hap0 hap1 ⟨(params order21).1,(params order21).2.1,(params order21).2.2.1,hshrink order21⟩
  have hbound {q : A.graphFamily.tags → RV0 O} {i : Fin 2} {x : K}
      (hx : (x,q) ∈ A.graphFamily.factorProjection i) :
      O.valuation d ≤ O.valuation x ∧ O.valuation x * O.valuation e < O.valuation d :=
    aperture_projection_bounds (src := src)
      (fun σ p hp => ⟨(params σ).2.2.1 p hp,(params σ).2.2.2 p hp⟩) hx
  have hadd {q : A.graphFamily.tags → RV0 O} {c z : K}
      (hc : (c,q) ∈ A.graphFamily.factorProjection 0) (hz : O.valuation z < O.valuation d) :
      (c + z,q) ∈ A.graphFamily.factorProjection 0 :=
    aperture_projection_add hd0 (params order12).2.1 hc hz
  have h21₀ : order21 0 = 1 := Equiv.swap_apply_left _ _
  have h21₁ : order21 1 = 0 := Equiv.swap_apply_right _ _
  let ea := matchedSecondAperture B ap.val
  let values := (matchedSecondAperture_finite B Icov.section2.terms head ap hτ hτsmall).toFinset
  have cover (q) : ea q ∈ values := (Set.Finite.mem_toFinset _).mpr (mem_range_self q)
  have hvalues : ∀ a ∈ values, a ∈ S.carrier .vf ∧ a ≠ 0 ∧ O.valuation a ≤ 1 := by
    intro a ha
    obtain ⟨q,rfl⟩ := (Set.Finite.mem_toFinset _).mp ha
    have hb := matchedSecondAperture_bounds B cell hd0 he0 he1 hadd hbound q
    exact ⟨matchedSecondAperture_mem_base B Icov.section2.terms pts head ap hτ hτsmall q,hb.1,hb.2.1⟩
  obtain ⟨U, Z12, f, ix, ⟨J⟩, hJ, _, hix, hold12, hinj12, hfresh12, hc12, hnear12, hb12⟩ :=
    C.exists_certifiableSecond Icov Pin hd hd0 values hvalues
    focus.centerE focus.centerEGraph focus.centerEStable ea
    (fun a ha => matchedSecondAperture_fiber_definable B Icov.section2.terms ap ⟨a,(hvalues a ha).1⟩)
    cover (fun q x hx => ⟨(hbound hx).1,(matchedSecondAperture_bounds B cell hd0 he0 he1 hadd hbound q).2.2 x hx⟩)
    (C.replace_tail_of_positioned cell hτ hτsmall hd0 focus.centerD B.inverse B.opposite rfl focus.first12_focus
      (fun p hp hq => focus.first12_rv_eq cell hq (FirstPositionedFocus.numbered_vertical_mem src hp)))
  let constAp (_ : A.graphFamily.tags → RV0 O) : K := ap.val
  have constCover (q : A.graphFamily.tags → RV0 O) : constAp q ∈ ({ap.val} : Finset K) :=
    Finset.mem_singleton_self _
  have constBase : ∀ a ∈ ({ap.val} : Finset K), a ∈ S.carrier .vf ∧ a ≠ 0 ∧ O.valuation a ≤ 1 :=
    fun a ha => (Finset.mem_singleton.mp ha).symm ▸ ⟨hee,hap0,hap1⟩
  obtain ⟨V, Z21, g, iy, ⟨J'⟩, hJ', _, hiy, hold21, hinj21, hfresh21, hc21, hnear21, hb21⟩ :=
    D.exists_certifiableSecond Icov Pin hd hd0 {ap.val} constBase
    focus.centerD focus.centerDGraph (h21₁.symm ▸ focus.centerDStable) constAp
    (fun a ha => by
      have ha' := Finset.mem_singleton.mp ha
      change isRVSet M₀ S {q : A.graphFamily.tags → RV0 O | ap.val = a}
      simpa only [ha',eq_self,Set.ofPred_true] using
        (isRVSet_univ (S := S) (I := A.graphFamily.tags)))
    constCover
    (fun q x hx => ⟨(hbound hx).1,(mul_le_mul_of_nonneg_left hap_le zero_le).trans_lt (hbound hx).2⟩)
    (D.replace_tail_of_positioned cell hτ hτsmall hd0 focus.centerE G.position G.paradigm
      (congrArg (fun i => A.firstPositionedLabel i focus.centerE G.paradigm) h21₀).symm focus.first21_focus
      (fun p hp hq => focus.first21_rv_eq cell hq (FirstPositionedFocus.numbered_vertical_mem src hp)))
  let R₁ := focus.first21Reading D cell hd0 hap0 hτ hτsmall
  let T₁ := focus.first12Reading C cell hd0 hap0 hτ hτsmall
  let R₂ := ProperHeadReading.of_unary J' V iy hJ' hiy (fun t => constCover (PreparedFirstHead.initialTags (src := src) t))
  let T₂ := ProperHeadReading.of_unary J U ix hJ hix (fun t => cover (PreparedFirstHead.initialTags (src := src) t))
  let R := ProperTerminalReading.of_heads cell hA R₁ R₂ iy
  let T := ProperTerminalReading.of_heads cell hA T₁ T₂ ix
  have r₀ (a : Fin 2 → K) (q : A.graphFamily.tags → RV0 O) (ha : (a,q) ∈ A.graphFamily.carrier) :
      R.code (a,q) 0 =
        (properApertureLead O (focus.centerD q) ap.val (a 0),
          properApertureMarker O (focus.centerD q) ap.val (a 0)) := by
    have hr := ProperTerminalReading.code_second cell hA R₁ R₂ iy (a,q)
    rw [h21₁] at hr
    exact hr.trans (h21₁ ▸ D.unaryCode_contract J' (c := focus.centerD) (ap := constAp)
      V iy hJ' hiy constCover (a,q) ha)
  have t₁ (a : Fin 2 → K) (q : A.graphFamily.tags → RV0 O) (ha : (a,q) ∈ A.graphFamily.carrier) :
      T.code (a,q) 1 =
        (properApertureLead O (focus.centerE q) (ea q) (a 1),
          properApertureMarker O (focus.centerE q) (ea q) (a 1)) :=
    (ProperTerminalReading.code_second cell hA T₁ T₂ ix (a,q)).trans
      (C.unaryCode_contract J (c := focus.centerE) (ap := ea) U ix hJ hix cover (a,q) ha)
  have r₁ (a : Fin 2 → K) (q : A.graphFamily.tags → RV0 O) :
      R.code (a,q) 1 = if q ∈ A.graphFamily.productFibers then
        (properApertureLead O (focus.centerE q) ap.val (a 1),properApertureMarker O (focus.centerE q) ap.val (a 1))
      else (G.paradigm q,rv O 1) := by
    have hr := ProperTerminalReading.code_first cell hA R₁ R₂ iy (a,q)
    rw [h21₀] at hr
    exact hr
  have t₀ (a : Fin 2 → K) (q : A.graphFamily.tags → RV0 O) :
      T.code (a,q) 0 = if q ∈ A.graphFamily.productFibers then
        (properApertureLead O (focus.centerD q) ap.val (a 0),properApertureMarker O (focus.centerD q) ap.val (a 0))
      else (B.opposite q,rv O 1) :=
    ProperTerminalReading.code_first cell hA T₁ T₂ ix (a,q)
  obtain ⟨oldC, freshC, selC, keepC, certC, hC⟩ :=
    C.exists_paperHead Icov pts hd hd0 hee hap0 hap1
  obtain ⟨oldD, freshD, selD, keepD, certD, hD⟩ :=
    D.exists_paperHead Icov pts hd hd0 hee hap0 hap1
  obtain ⟨oldJ, freshJ, selJ, keepJ, certJ, hcertJ⟩ :=
    U.exists_certifiedSecondHead Icov pts C.target C.dst J ix hJ hix
      (fun j => by have h : j = 0 := Fin.eq_zero j; subst j; exact hold12)
      hinj12 hfresh12 hc12 hd hd0 hvalues (fun t => cover (PreparedFirstHead.initialTags (src := src) t))
      hnear12 hb12
  obtain ⟨oldJ', freshJ', selJ', keepJ', certJ', hcertJ'⟩ :=
    V.exists_certifiedSecondHead Icov pts D.target D.dst J' iy hJ' hiy
      (fun j => by have h : j = 0 := Fin.eq_zero j; subst j; exact hold21)
      hinj21 hfresh21 hc21 hd hd0 constBase (fun t => constCover (PreparedFirstHead.initialTags (src := src) t))
      hnear21 hb21
  obtain ⟨Cpaper, hCpaper⟩ := twoHead_eqMeasured hA
    (C.head.certifiedHead Icov pts oldC freshC selC keepC certC)
    (J.certifiedHead Icov pts oldJ freshJ selJ keepJ certJ) hC hcertJ ix C.head J
  obtain ⟨Dpaper, hDpaper⟩ := twoHead_eqMeasured hA
    (D.head.certifiedHead Icov pts oldD freshD selD keepD certD)
    (J'.certifiedHead Icov pts oldJ' freshJ' selJ' keepJ' certJ') hD hcertJ' iy D.head J'
  refine ⟨Cpaper, Dpaper, ?_⟩
  have eqC : A.measuredPaperProperDb Cpaper.val =
      ⟨_, proper_terminal_measured_bound A (twoHeadProper hA C.head J ix)⟩ := Subtype.ext hCpaper
  have eqD : A.measuredPaperProperDb Dpaper.val =
      ⟨_, proper_terminal_measured_bound A (twoHeadProper hA D.head J' iy)⟩ := Subtype.ext hDpaper
  rw [eqC, eqD]
  apply R.measured_classes_eq_of_codes_of_tags T B I head ⟨τ,hτS⟩ hτ hτsmall
  · intro a q ha hq
    have heq : ea q = ap.val := ite_eq_right (fun h => h.1 hq)
    funext i
    fin_cases i
    · exact (r₀ a q ha).trans ((t₀ a q).trans (ite_eq_left hq)).symm
    · exact ((r₁ a q).trans (ite_eq_left hq)).trans ((t₁ a q ha).trans
        (congrArg (fun v => (properApertureLead O (focus.centerE q) v (a 1),
          properApertureMarker O (focus.centerE q) v (a 1))) heq)).symm
  · exact fun a q _ hq => (r₁ a q).trans (ite_eq_right hq)
  · exact fun a q _ hq => (t₀ a q).trans (ite_eq_right hq)
  · intro a b q ha hb hq h H
    have hx : (a 0,q) ∈ A.nonproductFamily.factorProjection 0 :=
      (A.nonproduct_factorProjection q hq.1 0 _).mpr ⟨a,ha,rfl⟩
    rw [r₀ a q ha,t₁ b q hb,focus.centerDNonproduct q hq.1,focus.centerENonproduct q hq.1,← h]
    exact inside_matchedSecondAperture_code cell hd0 he0 he1 hadd hbound hq H hx
  · intro a q ha hq
    obtain ⟨H⟩ := exists_balancedTagGeometry B hq.1
    have hx : (a 0,q) ∈ A.graphFamily.factorProjection 0 := ⟨a,ha,rfl⟩
    have hx' := (A.nonproduct_factorProjection q hq.1 0 _).mpr hx
    rw [r₀ a q ha,focus.centerDNonproduct q hq.1]
    exact exterior_properAperture_code_source hq H hx' (activeD _ _ hx')
      (fun _ hz => hadd hx hz) he1 (hbound hx).2
  · intro b q hb hq
    obtain ⟨H⟩ := exists_balancedTagGeometry B hq.1
    have hx : (b 1,q) ∈ A.graphFamily.factorProjection 1 := ⟨b,hb,rfl⟩
    have hx' := (A.nonproduct_factorProjection q hq.1 1 _).mpr hx
    have hnear (z : K) (hz : O.valuation z < O.valuation d) :
        (b 1 + z,q) ∈ A.graphFamily.factorProjection 1 :=
      h21₀ ▸ aperture_projection_add_order hd0 (params order21).2.1 (h21₀.symm ▸ hx) hz
    rw [t₁ b q hb,focus.centerENonproduct q hq.1]
    exact exterior_properAperture_code_target hq H hx' (activeE _ _ hx') hnear he1 (hbound hx).2

/-- A proper invariant two-cell with constant form admits proper fiber chains with equal
measured terminal classes in both orders. -/
theorem lemma_5_22_proper_paper (I : RVAlgebraInputs S) (Pin : PreparationInputs S)
    {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    (charts : PositioningChartHypotheses S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (pts : BaseVFPoints S) (A : ContractionPair S 2 m 0)
    (hp : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (cell : IsTwoCellFamily S A.planeFamily)
    (constant : ∃ w, ∀ p ∈ A.carrier, A.form p = w) : A.HasEqualMeasuredOrdersDbPaper := by
  obtain ⟨w, hw⟩ := constant
  exact lemma_5_22_proper_tag_form_paper I Pin Icov charts head pts A hp cell ⟨fun _ => w, hw⟩

end IntegrationTCVF.Section5.ContractionPair

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {T : L.Theory} [T.IsUniversal]
  {Tv : (convexLanguage L).Theory} {powerGraph : E → L.Formula (Fin 2)}

/-- Over an admissible base, a two-cell family with tag-dependent form has equal measured
classes for its two proper contraction orders. -/
theorem TCVFModel.lemma_5_22_proper_tag_form_paper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {m : ℕ} (A : ContractionPair S 2 m 0),
      IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) A.carrier A.form →
      IsTwoCellFamily S A.planeFamily →
      (∃ w : (Fin m → RV0 M.d.ring) → RV0 M.d.ring, ∀ p ∈ A.carrier, A.form p = w p.2) →
      A.HasEqualMeasuredOrdersDbPaper := by
  let instField := M.d.field
  let instOrder := M.d.order
  let instRing := M.d.orderedRing
  let instStructure := M.d.languageStructure
  let instResidueStructure := M.d.residueStructure
  let instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS m A hp cell tagForm
  obtain ⟨I, _⟩ := M.exists_rvAlgebraInputs hS
  let prep := M.preparationInputs hS
  obtain ⟨t, ht⟩ := prep.minusOne
  obtain ⟨f, hf⟩ := prep.fieldTerms
  let head : HeadPreparationHypotheses (L := L) M.d.ring M.d.convex M.d.rvPowers.pow S :=
    ⟨t, ht, f, hf, prep.sat, prep.immediate⟩
  exact ContractionPair.lemma_5_22_proper_tag_form_paper I prep M.toPaperModel.covarianceInputs
    (M.positioningCharts hS.2) head (M.toPaperModel.baseVFPoints hS.1) A hp cell tagForm

/-- The two proper contraction orders of a two-cell family with constant form
have equal measured classes over an admissible base. -/
theorem TCVFModel.lemma_5_22_proper_paper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {m : ℕ} (A : ContractionPair S 2 m 0),
      IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) A.carrier A.form →
      IsTwoCellFamily S A.planeFamily →
      (∃ w, ∀ p ∈ A.carrier, A.form p = w) → A.HasEqualMeasuredOrdersDbPaper := by
  intro S hS m A hp cell constant
  obtain ⟨w, hw⟩ := constant
  exact M.lemma_5_22_proper_tag_form_paper hS A hp cell ⟨fun _ => w, hw⟩

end IntegrationTCVF.Section5

module

public import TCVFSection5.Lemma522ProperHeads
public import TCVFSection5.Lemma522Exterior
public import TCVFSection5.Lemma522ProperApertures
import Section5.NestedGeneratedBases
import all TCVFSection4.CenterPreparation
import all TCVFSection4.ChainContinuity
import all TCVFSection5.Lemma514Heads
import all TCVFSection5.Lemma522ProperHeads
import all TCVFSection5.StandardContractions

/-!
# Proper second heads and terminal histories

Variable-aperture unary chains, the codes of the proper contraction heads,
and the measured comparison obtained by matching their terminal histories.
-/

public section

noncomputable section

/-! ## A centering step supported on a definable tag set -/

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set Classical

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation:max "Pt" r:arg => (Fin 1 → K) × (Fin r → RV0 O)
attribute [local instance] Preorder.topology

variable {r : ℕ}

@[expose] def unaryAperturePoint (x : K) (t : Fin r → RV0 O) : Pt r := (fun _ => x, t)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem unaryAperturePoint_eta (p : Pt r) : unaryAperturePoint (p.1 0) p.2 = p :=
  Prod.ext (funext fun i => congrArg p.1 (Fin.eq_zero i).symm) rfl

variable (O) in
/-- The central disc selected by a unary proper contraction. -/
@[expose] def unaryApertureCap (c e x : K) : Prop :=
  rv O c = rv O x ∧ O.valuation (x - c) < O.valuation (c * e)

variable (O) in
/-- The field coordinate of a unary proper contraction, including the cap. -/
@[expose] def unaryApertureMove (c e x : K) : K :=
  if unaryApertureCap O c e x then x - c * (1 - e)
  else if rv O c = rv O x then x - c else x

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem unaryApertureMove_rv {c e x : K} :
    rv O (unaryApertureMove O c e x) =
      if rv O c = rv O x then cappedDiscLead O c (c * e) x else rv O x := by
  unfold unaryApertureMove unaryApertureCap cappedDiscLead
  by_cases hc : rv O c = rv O x
  · rw [ite_eq_left hc]
    by_cases h : O.valuation (x - c) < O.valuation (c * e)
    · simp only [hc, true_and, ite_eq_left h]
      have hce : c * e ≠ 0 := by
        intro hz
        rw [hz, map_zero] at h
        exact (not_lt_of_ge zero_le) h
      apply (rv_eq_rv_iff_valuation O hce).mpr
      convert h using 2
      ring
    · simp only [hc, true_and, ite_eq_right h, ite_true]
  · simp only [hc, false_and, ite_false]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem unaryApertureMove_full {D : Set (Pt r)} {d e c : K} {p : Pt r}
    (hd : O.valuation d ≤ O.valuation (p.1 0)) (hd0 : d ≠ 0) (he0 : e ≠ 0)
    (hap : O.valuation (p.1 0) * O.valuation e < O.valuation d)
    (hnear : ∀ y, O.valuation (y - p.1 0) < O.valuation d → unaryAperturePoint y p.2 ∈ D)
    (hstable : ∀ y, rv O y = rv O (p.1 0) →
      rv O (y - c) = rv O (p.1 0 - c) → unaryAperturePoint y p.2 ∈ D)
    (z : K) (hz : rv O z = rv O (unaryApertureMove O c e (p.1 0))) :
    ∃ y, unaryAperturePoint y p.2 ∈ D ∧ rv O y = rv O (p.1 0) ∧
      (unaryApertureCap O c e y ↔ unaryApertureCap O c e (p.1 0)) ∧
      unaryApertureMove O c e y = z := by
  classical
  let x := p.1 0
  change rv O z = rv O (unaryApertureMove O c e x) at hz
  have hdv : O.valuation d ≠ 0 := (map_ne_zero O.valuation).mpr hd0
  have hx0 : x ≠ 0 := (map_ne_zero O.valuation).mp ((pos_iff_ne_zero.mpr hdv).trans_le hd).ne'
  by_cases hrv : rv O c = rv O x
  · have hc0 : c ≠ 0 := fun h => hx0 ((rv_eq_zero_iff O).mp (by simpa [h] using hrv.symm))
    have hval : O.valuation c = O.valuation x := by
      simpa only [unsignedValue_rv] using congrArg (unsignedValue O) hrv
    have hce : O.valuation (c * e) < O.valuation d := by rwa [map_mul, hval]
    have hce' := hce.trans_le hd
    by_cases hcap : O.valuation (x - c) < O.valuation (c * e)
    · let y := z + c * (1 - e)
      have hz' : rv O z = rv O (c * e) := by
        rw [unaryApertureMove_rv, ite_eq_left hrv, cappedDiscLead, ite_eq_left hcap] at hz
        exact hz
      have hy': O.valuation (y - c) < O.valuation (c * e) := by
        have h := (rv_eq_rv_iff_valuation O (mul_ne_zero hc0 he0)).mp hz'
        convert h using 2
        dsimp only [y]
        ring
      have hyx : O.valuation (y - x) < O.valuation (c * e) := by
        refine le_trans (le_of_eq (congrArg O.valuation (show y - x = (y - c) - (x - c) by ring)))
          (Valuation.map_sub _ _ _) |>.trans_lt (max_lt hy' hcap)
      have hy := rv_eq_of_valuation_sub_lt (hyx.trans hce')
      refine ⟨y,hnear _ (hyx.trans hce),hy,iff_of_true ⟨hrv.trans hy.symm,hy'⟩ ⟨hrv,hcap⟩,?_⟩
      simp only [unaryApertureMove, ite_eq_left (show unaryApertureCap O c e y from ⟨hrv.trans hy.symm,hy'⟩)]
      exact add_sub_cancel_right _ _
    · have hz' : rv O z = rv O (x - c) := by
        simpa only [unaryApertureMove_rv, ite_eq_left hrv, cappedDiscLead, ite_eq_right hcap] using hz
      let y := z + c
      have hy' : y - c = z := add_sub_cancel_right _ _
      have hzx : O.valuation z = O.valuation (x - c) := by
        simpa only [unsignedValue_rv] using congrArg (unsignedValue O) hz'
      have hlt : O.valuation (x - c) < O.valuation c := by
        exact (rv_eq_rv_iff_valuation O hc0).mp hrv.symm
      have hyc := rv_eq_of_valuation_sub_lt (show O.valuation (y - c) < O.valuation c by rwa [hy', hzx])
      have hycap : ¬ unaryApertureCap O c e y := by
        rintro ⟨_, h⟩
        rw [hy', hzx] at h
        exact hcap h
      exact ⟨y,hstable _ (hyc.trans hrv) (hy' ▸ hz'),hyc.trans hrv,iff_of_false hycap (fun h => hcap h.2),by
        rw [unaryApertureMove, ite_eq_right hycap, ite_eq_left hyc.symm, hy']⟩
  · have hz' : rv O z = rv O x := by simpa only [unaryApertureMove_rv, ite_eq_right hrv] using hz
    have hzc : rv O c ≠ rv O z := fun h => hrv (h.trans hz')
    refine ⟨z,hstable _ hz' (rv_sub_eq_of_same_rv hz' (Ne.symm hrv)),hz',
      iff_of_false (fun h => hzc h.1) (fun h => hrv h.1),?_⟩
    rw [unaryApertureMove, ite_eq_right (fun h => hzc h.1), ite_eq_right hzc]

private theorem isRVSet_comap_numbering {r s : ℕ} {Q : Set (Fin r → RV0 O)}
    (hQ : isRVSet M₀ S Q) (i : Fin r → Fin s) :
    isRVSet M₀ S {t | t ∘ i ∈ Q} := by
  let ρ : ∀ j, RVVariables (Fin r) j → RVVariables (Fin s) j
    | .vf => PEmpty.elim
    | .rv => i
  exact hQ.pullback_relabel ρ

private theorem maskedFocus_definable {Q : Set (Fin r → RV0 O)} (hQ : isRVSet M₀ S Q)
    (hF : InterpretsOrderedFieldTerms (A := K) F) {c : (Fin r → RV0 O) → K}
    (hc : MixedPred S (I := Fin 1 ⊕ Unit) (R := Fin r) (fun a t => a (.inr ()) = c t)) :
    MixedPred S (I := Fin 1 ⊕ Unit) (R := Fin r)
      (fun a t => a (.inr ()) = if t ∈ Q then c t else 0) := by
  classical
  let ρ : ∀ j, RVVariables (Fin r) j → VRVars (Fin 1 ⊕ Unit) (Fin r) j
    | .vf => PEmpty.elim
    | .rv => id
  have h : MixedPred S (I := Fin 1 ⊕ Unit) (R := Fin r) (fun _ t => t ∈ Q) :=
    hQ.pullback_relabel ρ
  exact ((h.and hc).or (h.not.and (MixedPred.eq_zero hF (.inr ())))).congr fun a t => by
    by_cases ht : t ∈ Q <;> simp [ht]

omit hO in
private theorem cap_marker_iff {p q : Prop} [Decidable p] [Decidable q] :
    (if p then rv O 2 else rv O 1) = (if q then rv O 2 else rv O 1) ↔ (p ↔ q) := by
  classical
  have h : rv O 2 ≠ 1 := by simpa using rv_two_ne_rv_one O
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq,h,h.symm]

private theorem exists_unaryApertureStage (I : CovarianceInputs (L := L) O P F)
    {D : Set (Pt r)} (hD : MixedPred S (fun a t => (a,t) ∈ D))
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
    ∃ lift : Pt r → Pt ((1 + r) + 1), IsContSpecialCovariant S .proper D lift ∧
      ∀ p ∈ D, lift p = unaryAperturePoint (if p.2 ∈ Q then unaryApertureMove O (c p.2) e (p.1 0) else p.1 0)
        (Fin.snoc ((regularize O p).2)
          (if p.2 ∈ Q ∧ unaryApertureCap O (c p.2) e (p.1 0) then rv O 2 else rv O 1)) := by
  let R := regularize (n := 1) (r := r) O
  let D₀ := R '' D
  let old := Fin.natAdd 1 (m := r)
  let lead := Fin.castAdd r (0 : Fin 1)
  let Q₀ : Set (Fin (1 + r) → RV0 O) := {t | t ∘ old ∈ Q}
  let c₀ (t : Fin (1 + r) → RV0 O) := if t ∈ Q₀ then c (t ∘ old) else 0
  have hkeep (p : Pt r) : (R p).2 ∘ old = p.2 := funext (Fin.append_right _ _)
  have hlead (p : Pt r) : (R p).2 lead = rv O (p.1 0) :=
    Fin.append_left (rv O ∘ p.1) p.2 (0 : Fin 1)
  have hR := IsContSpecialCovariant.regularize (S := S) (kind := .proper) D ⟨hDp,hDb,hDp.doublyBounded⟩
  obtain ⟨hD₀p,hD₀b⟩ := hR.toSpecial.isProperInvariant_image I hDp hDb
  have hD₀ := mixedPred_image (hR.toSpecial.mixedPred_graph I.section2.terms hD)
  have hreg (p : Pt (1 + r)) (hp : p ∈ D₀) : p.2 lead = rv O (p.1 0) := by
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
  have bounds (p : Pt (1 + r)) (hp : p ∈ D₀) (ht : O.valuation d ≤ O.valuation (c₀ p.2)) :
      O.valuation d ≤ O.valuation (p.1 0) ∧ O.valuation (p.1 0) * O.valuation e ≤ O.valuation d := by
    obtain ⟨q,hq,rfl⟩ := hp
    have hqQ : q.2 ∈ Q := by simpa only [Q₀, mem_ofPred_eq,hkeep] using hon (R q).2 ht
    exact ⟨hlower q hq hqQ, (hap q hq hqQ).le⟩
  obtain ⟨T,hT,hdef,hfocus,heq,hloc⟩ := exists_proper_unary_center_on_locus I lead hD₀ hD₀p hD₀b
    hreg c₀ hc₀ hd hd hd₀ he he₀ he₁ hi (fun p hp h => (bounds p hp h).1) (fun p hp h => (bounds p hp h).2)
  have hTS := IsContSpecialCovariant.centripetal (S := S) D₀ T hT hdef
    (fun t => by simp only [hfocus]; exact continuousOn_const) ⟨hD₀p,hD₀b,hD₀p.doublyBounded⟩
  refine ⟨T.lift ∘ R, hR.comp hTS, fun p hp => ?_⟩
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

end IntegrationTCVF.Section5

/-! ## Unary preparation over a finite partition of apertures -/

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set Classical

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation:max "Pt" r:arg => (Fin 1 → K) × (Fin r → RV0 O)
attribute [local instance] Preorder.topology

variable {r : ℕ}

/-- A unary preparation whose histories are determined by the input tags,
original and terminal leading terms, and the cap marker. -/
structure UnaryAperturePreparation (S : SortedSubstructure M₀) (D : Set (Pt r))
    (c ap : (Fin r → RV0 O) → K) (values : Finset K) where
  arity : ℕ
  lift : Pt r → Pt arity
  old : Fin r → Fin arity
  original : Fin arity
  lead : Fin arity
  capMarkers : Set (Fin arity)
  special : IsContSpecialCovariant S .proper D lift
  keeps : ∀ p ∈ D, (lift p).2 ∘ old = p.2
  originalLead : ∀ p ∈ D, (lift p).2 original = rv O (p.1 0)
  outputLead : ∀ p ∈ D, (lift p).2 lead = rv O ((lift p).1 0)
  cap_iff : ∀ p ∈ D, (∃ i ∈ capMarkers, (lift p).2 i = rv O 2) ↔
    ap p.2 ∈ values ∧ unaryApertureCap O (c p.2) (ap p.2) (p.1 0)
  field_eq : ∀ p ∈ D, (lift p).1 0 =
    if ap p.2 ∈ values then unaryApertureMove O (c p.2) (ap p.2) (p.1 0) else p.1 0
  tags_eq_iff : ∀ p ∈ D, ∀ q ∈ D, (lift p).2 = (lift q).2 ↔
    p.2 = q.2 ∧ rv O (p.1 0) = rv O (q.1 0) ∧ rv O ((lift p).1 0) = rv O ((lift q).1 0) ∧
      ((ap p.2 ∈ values ∧ unaryApertureCap O (c p.2) (ap p.2) (p.1 0)) ↔
       (ap q.2 ∈ values ∧ unaryApertureCap O (c q.2) (ap q.2) (q.1 0)))
  full : ∀ p ∈ lift '' D, ∀ y, rv O y = rv O (p.1 0) → unaryAperturePoint y p.2 ∈ lift '' D

/-- Realize the piecewise choices by performing one proper centripetal move
per named aperture. Off each move's locus the previous field fiber is retained. -/
theorem exists_unaryAperturePreparation (I : CovarianceInputs (L := L) O P F)
    {d : K} (hd : d ∈ S.carrier .vf) (hd₀ : d ≠ 0) (values : Finset K)
    (base : ∀ e ∈ values, e ∈ S.carrier .vf ∧ e ≠ 0 ∧ O.valuation e ≤ 1)
    {D : Set (Pt r)} (hD : MixedPred S (fun a t => (a,t) ∈ D))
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
    Nonempty (UnaryAperturePreparation S D c ap values) := by
  induction values using Finset.induction_on generalizing r with
  | empty =>
    let lead := Fin.castAdd r (0 : Fin 1)
    let R := regularize (n := 1) (r := r) O
    have hv (p : Pt r) : (R p).2 lead = rv O (p.1 0) :=
      Fin.append_left (rv O ∘ p.1) p.2 (0 : Fin 1)
    have ht (p : Pt r) : (R p).2 ∘ Fin.natAdd 1 = p.2 := funext (Fin.append_right _ _)
    refine ⟨⟨1+r,R,Fin.natAdd 1,lead,lead,∅,
      IsContSpecialCovariant.regularize D ⟨hDp,hDb,hDp.doublyBounded⟩,fun p _ => ht p,
      fun p _ => hv p,fun p _ => hv p,by simp,fun p _ => by simp only [Finset.notMem_empty, ite_false]; rfl,?_,?_⟩⟩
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
    let move (p : Pt r) := if p.2 ∈ Q then unaryApertureMove O (c p.2) e (p.1 0) else p.1 0
    let cap (p : Pt r) := p.2 ∈ Q ∧ unaryApertureCap O (c p.2) e (p.1 0)
    have ev (p : Pt r) (hp : p ∈ D) :
        T p = unaryAperturePoint (move p) (Fin.snoc ((regularize O p).2)
          (if cap p then rv O 2 else rv O 1)) := by
      by_cases hq : p.2 ∈ Q <;> by_cases hs : unaryApertureCap O (c p.2) e (p.1 0) <;>
        simpa [move,cap,hq,hs] using eval p hp
    have fst (p : Pt r) (hp : p ∈ D) : (T p).1 0 = move p := congrFun (congrArg Prod.fst (ev p hp)) 0
    have keep (p : Pt r) (hp : p ∈ D) : (T p).2 ∘ old = p.2 := by
      rw [ev p hp]
      funext j
      simp only [unaryAperturePoint, old, Function.comp_apply, Fin.snoc_castSucc, regularize, Fin.append_right]
    have fstLead (p : Pt r) (hp : p ∈ D) : (T p).2 start = rv O (p.1 0) := by
      rw [ev p hp]
      simp only [unaryAperturePoint, start, Fin.snoc_castSucc, regularize, Fin.append_left, Function.comp_apply]
    have tagMark (p : Pt r) (hp : p ∈ D) : (T p).2 marker = rv O 2 ↔ cap p := by
      rw [ev p hp]
      simp only [unaryAperturePoint, marker, Fin.snoc_last]
      have h : rv O 2 ≠ 1 := by simpa using rv_two_ne_rv_one O
      by_cases hs : cap p <;> simp [hs,h.symm]
    have tagEq (p q : Pt r) (hp : p ∈ D) (hq : q ∈ D) : (T p).2 = (T q).2 ↔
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
    have fap (p : Pt r) (hp : p ∈ D) : ap' (T p).2 = ap p.2 := congrArg ap (keep p hp)
    have fc (p : Pt r) (hp : p ∈ D) : c' (T p).2 = c p.2 := congrArg c (keep p hp)
    have unused (p : Pt r) (hp : p ∈ D) (h : ap p.2 ∈ es) : (T p).1 0 = p.1 0 := by
      rw [fst p hp]
      dsimp only [move]
      rw [ite_eq_right (show p.2 ∉ Q from fun heq => he ((show ap p.2 = e from heq) ▸ h))]
    have preserve (p : Pt r) (hp : p ∈ D) (y : K) (hy : unaryAperturePoint y p.2 ∈ D)
        (hr : rv O y = rv O (p.1 0)) (hcap : cap (unaryAperturePoint y p.2) ↔ cap p) :
        unaryAperturePoint (move (unaryAperturePoint y p.2)) (T p).2 ∈ W :=
      ⟨unaryAperturePoint y p.2,hy,Prod.ext (funext fun i => by
        rw [Fin.eq_zero i]
        exact fst _ hy) ((tagEq _ _ hy hp).mpr ⟨rfl,hr,hcap⟩)⟩
    have skip (p : Pt r) (hp : p ∈ D) (hn : p.2 ∉ Q) (y : K) (hy : unaryAperturePoint y p.2 ∈ D)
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
    obtain ⟨H⟩ := ih (fun a ha => base a (Finset.mem_insert_of_mem ha)) hW hWp hWb c' ap' (hc.comap id old)
      (fun a ha => isRVSet_comap_numbering (hap a (Finset.mem_insert_of_mem ha)) old) hNear' hBound' hStable' hFull'
    let caps := insert (H.old marker) (H.capMarkers)
    have marker_iff (p : Pt r) (hp : p ∈ D) : (∃ i ∈ caps, (H.lift (T p)).2 i = rv O 2) ↔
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
    have restCap (p : Pt r) (hp : p ∈ D) :
        (ap' (T p).2 ∈ es ∧ unaryApertureCap O (c' (T p).2) (ap' (T p).2) ((T p).1 0)) ↔
        (ap p.2 ∈ es ∧ unaryApertureCap O (c p.2) (ap p.2) (p.1 0)) := by
      rw [fap p hp,fc p hp]
      exact and_congr_right fun h => by rw [unused p hp h]
    have capAll (p : Pt r) :
        (cap p ∨ (ap p.2 ∈ es ∧ unaryApertureCap O (c p.2) (ap p.2) (p.1 0))) ↔
        (ap p.2 ∈ insert e es ∧ unaryApertureCap O (c p.2) (ap p.2) (p.1 0)) := by
      change ((_ = e ∧ _) ∨ (_ ∈ es ∧ _)) ↔ _
      by_cases h : ap p.2 = e <;> simp [h,Finset.mem_insert] at *
    have point (p : Pt r) (hp : p ∈ D) : (H.lift (T p)).1 0 =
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
      point,?_,?_⟩⟩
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
          have hnocap (z : Pt r) (h : z.2 ∉ Q) : ¬ cap z := fun h' => h h'.1
          have hrest := hcap
          rw [or_iff_right (hnocap p hpQ),or_iff_right (hnocap q hqQ)] at hrest
          refine ⟨⟨ht,hx,iff_of_false (hnocap p hpQ) (hnocap q hqQ)⟩,?_,hout,hrest⟩
          rw [fst p hp,fst q hq]
          simpa only [move,ite_eq_right hpQ,ite_eq_right hqQ] using hx
    · rw [image_comp]
      exact H.full

namespace UnaryAperturePreparation

variable {c ap : (Fin r → RV0 O) → K} {values : Finset K}

/-- The final selected coordinate is the capped leading term for the assigned aperture. -/
theorem outputLead_eq {D : Set (Pt r)} (H : UnaryAperturePreparation S D c ap values)
    (p : Pt r) (hp : p ∈ D) (hv : ap p.2 ∈ values) :
    (H.lift p).2 H.lead = properApertureLead O (c p.2) (ap p.2) (p.1 0) := by
  rw [H.outputLead p hp, H.field_eq p hp, ite_eq_left hv, unaryApertureMove_rv]
  rfl

/-- The tagged lift is recognized by its input data and the configured lead and cap. -/
theorem tags_eq_iff_code {D : Set (Pt r)} (H : UnaryAperturePreparation S D c ap values)
    (p q : Pt r) (hp : p ∈ D) (hq : q ∈ D)
    (hv : ap p.2 ∈ values) (hw : ap q.2 ∈ values) :
    (H.lift p).2 = (H.lift q).2 ↔ p.2 = q.2 ∧ rv O (p.1 0) = rv O (q.1 0) ∧
      (properApertureLead O (c p.2) (ap p.2) (p.1 0), properApertureMarker O (c p.2) (ap p.2) (p.1 0)) =
      (properApertureLead O (c q.2) (ap q.2) (q.1 0), properApertureMarker O (c q.2) (ap q.2) (q.1 0)) := by
  rw [H.tags_eq_iff p hp q hq, H.field_eq p hp, H.field_eq q hq, ite_eq_left hv, ite_eq_left hw,
    unaryApertureMove_rv, unaryApertureMove_rv]
  simp only [hv,hw,true_and,Prod.mk.injEq,properApertureLead,properApertureMarker,cap_marker_iff,unaryApertureCap]

end UnaryAperturePreparation
end IntegrationTCVF.Section5

/-! ## Proper second heads from unary preparations -/

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set Classical

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation:max "Pt" r:arg => (Fin 1 → K) × (Fin r → RV0 O)
attribute [local instance] Preorder.topology

variable {r : ℕ}

namespace UnaryAperturePreparation

variable {c ap : (Fin r → RV0 O) → K} {values : Finset K}

private theorem centerAssignment_empty_eq (a : Fin 0 → K) :
    (M₀).termGenerated (centerAssignment O hO.out P S a) = S := by
  apply sortedSubstructure_eq_of_carriers
  intro s
  apply Subset.antisymm
  · refine termGenerated_carrier_subset_of_generators S _ (fun t i => ?_) _
    cases t with
    | vf => rcases i with v | i
            · exact v.property
            · exact i.elim0
    | rv => rcases i with v | i
            · exact v.property
            · exact i.elim
  · intro v hv
    refine ⟨SortedTerm.var (Sum.inl ⟨v,hv⟩),?_⟩
    cases s <;> rfl

/-- Package a unary variable-aperture lift as a proper standard contraction head. -/
theorem exists_properHead (I : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S)
    {k : ℕ} (A : RetainedFieldFamily M₀ S 1 k) (src : Fin r ≃ A.tags)
    (hA : IsProperInvariant O A.carrier)
    (hDb : IsDoublyBoundedVF O (Prod.fst '' numberedFamily A src))
    (H : UnaryAperturePreparation S (numberedFamily A src) c ap values) :
    ∃ (B : RetainedFieldFamily M₀ S 0 (k+1))
      (g : PreparationPoint O (Fin 1) A.tags → PreparationPoint O (Fin 1) B.tags)
      (dst : Fin H.arity ≃ B.tags), Nonempty (ProperContractionHead A B g) ∧
      numberedMap src dst g = H.lift ∧
      numberedFamily B dst = contractHead H.lift '' numberedFamily A src ∧
      dst.symm (B.select (Fin.last k)) = H.lead ∧
      ∀ j : Fin k, dst.symm (B.select j.castSucc) = H.old (src.symm (A.select j)) := by
  let D := numberedFamily A src
  have hD : MixedPred S (fun a t => (a,t) ∈ D) :=
    (show MixedPred S (fun a t => (a,t) ∈ A.carrier) from A.definable).comap id src.symm
  have hDp := numberedFamily_isProperInvariant A src hA
  have htarget := (H.special.toSpecial.isProperInvariant_image I hDp hDb).1
  have hg := H.special.toSpecial.mixedPred_graph I.section2.terms hD
  have hcont : HeadComponents D H.lift := H.special.continuousOn_fiber I hDp hDb
  have hcov := properCovariant_of_head_components I hDp htarget H.special.toSpecial.injOn hg H.old H.keeps hcont
  have hfull (p : Pt H.arity) (hp : p ∈ H.lift '' D) (x : K) (hx : rv O x = p.2 H.lead) :
      (Fin.cons x (p.1 ∘ Fin.succ),p.2) ∈ H.lift '' D := by
    have he : p.2 H.lead = rv O (p.1 0) := by
      obtain ⟨q,hq,rfl⟩ := hp
      exact H.outputLead q hq
    have h := H.full p hp x (hx.trans he)
    have eq : (fun _ : Fin 1 => x) = Fin.cons x (p.1 ∘ Fin.succ) :=
      funext fun j => by rw [Fin.eq_zero j,Fin.cons_zero]
    simpa only [unaryAperturePoint,eq] using h
  refine exists_properContractionHead_numbered_data I Pin A hA src H.lift H.old H.lead
    (fun p hp => ⟨Subsingleton.elim _ _,H.keeps p hp⟩) (fun p hp => (H.outputLead p hp).symm)
    htarget hfull hg (fun t u => (hcont t).1.mono fun _ h => h.1) hcov ?_
  intro a
  rw [centerAssignment_empty_eq a]
  have eq (p : Pt r) : (Fin.cons (p.1 0) a,p.2) = p := by
    refine Prod.ext ?_ rfl
    change Fin.cons (p.1 0) a = p.1
    funext j
    rw [Fin.eq_zero j,Fin.cons_zero]
  have hDom : headFiber D a = D := by
    ext p
    change (Fin.cons (p.1 0) a,p.2) ∈ D ↔ p ∈ D
    rw [eq]
  rw [hDom]
  exact .special (H.special.congr (fun p _ => by
    change H.lift p = (fun _ => (H.lift (Fin.cons (p.1 0) a,p.2)).1 0, (H.lift (Fin.cons (p.1 0) a,p.2)).2)
    rw [eq]
    exact (unaryAperturePoint_eta (H.lift p)).symm))

end UnaryAperturePreparation
namespace ContractionPair.PreparedFirstHead

variable {m : ℕ} {A : ContractionPair S 2 m 0} {σ : Equiv.Perm (Fin 2)}
  {test : (A.graphFamily.tags → RV0 O) → RV0 O → Prop} {J : A.FirstPositionedFocus σ test}
  {src : Fin r ≃ A.graphFamily.tags} {d e : K} (C : A.PreparedFirstHead J src d e)

local notation "X" => numberedFamily (A.graphFamily.permuteVF σ) src
local notation "W" => numberedFamily C.target C.dst
local notation "lift₁" => prescribedProperLift (fun a t => J.focus a (t ∘ src.symm)) d e
local notation "qArity" => (1 + ((1 + r) + 1))

/-- Prepare the remaining projection with an aperture determined by the original tags. -/
theorem exists_variableSecond (I : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S)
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
      idx.symm (Z.select 0) = H.old (C.dst.symm (C.target.select 0)) := by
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
  have hq (p : Pt qArity) (hp : p ∈ W) :
      (p.1 0,initialTags (src := src) p.2) ∈ A.graphFamily.factorProjection (σ 1) :=
    (C.numbered_target_fiber_eq_projection replaceTail hp p.1).mp hp
  have hb (p : Pt qArity) (hp : p ∈ W) : O.valuation d ≤ O.valuation (p.1 0) ∧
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
  have hnear (p : Pt qArity) (hp : p ∈ W) (y : K)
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
  have hstable (p : Pt qArity) (hp : p ∈ W) (y : K)
      (hy : rv O (y - c' p.2) = rv O (p.1 0 - c' p.2)) : unaryAperturePoint y p.2 ∈ W := by
    exact (C.numbered_target_fiber_eq_projection replaceTail hp _).mpr ((stable _ y (p.1 0) hy).mpr (hq p hp))
  have hap' (a : K) (ha : a ∈ values) : isRVSet M₀ S {t | ap' t = a} := by
    let ren : (s : TCsort) → RVVariables A.graphFamily.tags s → RVVariables (Fin qArity) s
      | .vf => PEmpty.elim
      | .rv => initialTagIndex ∘ src.symm
    exact (hap a ha).pullback_relabel ren
  obtain ⟨H⟩ := exists_unaryAperturePreparation I hd hd₀ values base hW hWp hWb c' ap' hc' hap'
    (fun p hp _ => hnear p hp) (fun p hp _ => hb p hp) (fun p hp _ y _ => hstable p hp y)
    (fun p _ hn => (hn (cover (initialTags (src := src) p.2))).elim)
  obtain ⟨Z,g,idx,head,hmap,himage,hlast,hold⟩ := H.exists_properHead I Pin C.target C.dst C.head.targetProper hWb
  exact ⟨H,Z,g,idx,head,hmap,himage,hlast,hold 0⟩

end ContractionPair.PreparedFirstHead
end IntegrationTCVF.Section5

/-! ## Terminal coordinates and their definable matching -/

namespace IntegrationTCVF.Section5.ContractionPair

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {m : ℕ} {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt" => PreparationPoint O (Fin 2) A.graphFamily.tags

/-- The two-head run formed from a proper first and second head. -/
@[expose] def twoHeadProper (hA : IsProperInvariant O A.graphFamily.carrier)
    {σ : Equiv.Perm (Fin 2)} {U : RetainedFieldFamily M₀ S 1 1}
    {V : RetainedFieldFamily M₀ S 0 2} {f g}
    (C : ProperContractionHead (A.graphFamily.permuteVF σ) U f)
    (D : ProperContractionHead U V g) {r : ℕ} (idx : Fin r ≃ V.tags) :
    StandardContraction .proper A.graphFamily σ where
  headStart := A.graphFamily_headStart
  properDomain := fun _ => hA
  terminal := V
  lift := consLift f (consLift g id)
  run := .next (.proper C) (.next (.proper D) (.done V))
  arity := r
  tags := idx

theorem contract_definable {σ : Equiv.Perm (Fin 2)} (C : StandardContraction .proper A.graphFamily σ) :
    MixedPred S (fun (a : Fin 2 → K) (v : A.graphFamily.tags ⊕ Fin C.arity → RV0 O) =>
      (a,v ∘ Sum.inl) ∈ A.graphFamily.carrier ∧ C.contract (a,v ∘ Sum.inl) = v ∘ Sum.inr) := by
  let r : A.graphFamily.tags ⊕ C.terminal.tags → A.graphFamily.tags ⊕ Fin C.arity :=
    Sum.map id C.tags.symm
  refine ((run_graph C.run).comap (Sum.map σ id) r).exists_vf.congr fun a v => ?_
  have hj (b : Fin 2 → K) :
      Sum.elim a b ∘ Sum.map σ (id : Fin 2 → Fin 2) ∘ Sum.inl = a ∘ σ := rfl
  have hk (b : Fin 2 → K) :
      Sum.elim a b ∘ Sum.map σ (id : Fin 2 → Fin 2) ∘ Sum.inr = b := rfl
  have hproj : (a ∘ σ,v ∘ Sum.inl) ∈ (A.graphFamily.permuteVF σ).carrier ↔
      (a,v ∘ Sum.inl) ∈ A.graphFamily.carrier := by
    change ((a ∘ σ) ∘ σ.symm,v ∘ Sum.inl) ∈ A.graphFamily.carrier ↔ _
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  change (∃ b : Fin 2 → K, (Sum.elim a b ∘ Sum.map σ id ∘ Sum.inl,v ∘ Sum.inl) ∈
      (A.graphFamily.permuteVF σ).carrier ∧
      C.lift (Sum.elim a b ∘ Sum.map σ id ∘ Sum.inl,v ∘ Sum.inl) =
        (Sum.elim a b ∘ Sum.map σ id ∘ Sum.inr,v ∘ Sum.inr ∘ C.tags.symm)) ↔ _
  simp only [hj, hk, hproj, Prod.ext_iff, exists_and_left, exists_eq_left']
  constructor
  · intro ⟨hp, h⟩
    exact ⟨hp, funext fun j => (congrFun h (C.tags j)).trans (congrArg v
      (congrArg Sum.inr (C.tags.symm_apply_apply j)))⟩
  · intro ⟨hp, h⟩
    exact ⟨hp, funext fun j => (congrArg (C.lift (a ∘ σ,v ∘ Sum.inl)).2
      (C.tags.apply_symm_apply j).symm).trans (congrFun h (C.tags.symm j))⟩

variable (C : StandardContraction .proper A.graphFamily order21)
  (D : StandardContraction .proper A.graphFamily order12)

/-- Product witnesses can use the same field coordinates. On balanced tags,
matching uses the positioning function on the two surviving coordinates. -/
@[expose] def properTerminalMatch (G : TwoCellFamily A.nonproductFamily)
    (s : Fin C.arity → RV0 O) (t : Fin D.arity → RV0 O) : Prop :=
  ∃ a b : Fin 2 → K, ∃ q : A.graphFamily.tags → RV0 O,
    (a,q) ∈ A.graphFamily.carrier ∧ (b,q) ∈ A.graphFamily.carrier ∧
    C.contract (a,q) = s ∧ D.contract (b,q) = t ∧
    (q ∈ A.graphFamily.productFibers ∧ a = b ∨
      q ∉ A.graphFamily.productFibers ∧ G.position (a 0) q = b 1)

theorem properTerminalMatch_definable (G : TwoCellFamily A.nonproductFamily) :
    isRVSet M₀ S {v : Fin C.arity ⊕ Fin D.arity → RV0 O |
      properTerminalMatch C D G (v ∘ Sum.inl) (v ∘ Sum.inr)} := by
  let : Finite A.graphFamily.tags := A.graphFamily.finiteTags
  let R := (Fin C.arity ⊕ Fin D.arity) ⊕ A.graphFamily.tags
  let I := Fin 2 ⊕ Fin 2
  let q : A.graphFamily.tags → R := Sum.inr
  have hC := (contract_definable C).comap (Sum.inl : Fin 2 → I)
    (Sum.elim q (Sum.inl ∘ Sum.inl))
  have hD := (contract_definable D).comap (Sum.inr : Fin 2 → I)
    (Sum.elim q (Sum.inl ∘ Sum.inr))
  let qρ (j : TCsort) : RVVariables A.graphFamily.tags j → VRVars I R j :=
    match j with
    | .vf => PEmpty.elim
    | .rv => q
  have hQ : MixedPred S (fun (_ : I → K) (v : R → RV0 O) => v ∘ q ∈ A.graphFamily.productFibers) :=
    (A.graphFamily.productFibers_definable).pullback_relabel qρ
  have hEq : MixedPred S (fun (a : I → K) (_ : R → RV0 O) => a ∘ Sum.inl = a ∘ Sum.inr) :=
    (MixedPred.iInter (fun i : Fin 2 => MixedPred.eq_vf (S := S) (.inl i) (.inr i))).congr
      fun _ _ => funext_iff.symm
  let ρ (j : TCsort) :
      SumVariables (MixedVariables 1 A.graphFamily.tags) (MixedVariables 1 Empty) j → VRVars I R j :=
    match j with
    | .vf => Sum.elim (fun _ => .inl 0) (fun _ => .inr 1)
    | .rv => Sum.elim q Empty.elim
  have hG : MixedPred S (fun (a : I → K) (v : R → RV0 O) =>
      G.position (a (.inl 0)) (v ∘ q) = a (.inr 1)) := G.positionDef.pullback_relabel ρ
  have h := hC.and (hD.and ((hQ.and hEq).or (hQ.not.and hG)))
  have h' := (h.comap (Sum.inr : I → PEmpty ⊕ I) id).exists_mixed
  change MixedPred S (fun (_ : PEmpty → K) (v : Fin C.arity ⊕ Fin D.arity → RV0 O) =>
    properTerminalMatch C D G (v ∘ Sum.inl) (v ∘ Sum.inr))
  refine h'.congr fun _ v => ?_
  change (∃ a : I → K, ∃ w : A.graphFamily.tags → RV0 O,
      ((a ∘ Sum.inl,w) ∈ A.graphFamily.carrier ∧ C.contract (a ∘ Sum.inl,w) = v ∘ Sum.inl) ∧
      ((a ∘ Sum.inr,w) ∈ A.graphFamily.carrier ∧ D.contract (a ∘ Sum.inr,w) = v ∘ Sum.inr) ∧
      (w ∈ A.graphFamily.productFibers ∧ a ∘ Sum.inl = a ∘ Sum.inr ∨
        w ∉ A.graphFamily.productFibers ∧ G.position (a (.inl 0)) w = a (.inr 1))) ↔ _
  constructor
  · rintro ⟨a,w,⟨ha,hs⟩,⟨hb,ht⟩,hm⟩
    exact ⟨a ∘ Sum.inl,a ∘ Sum.inr,w,ha,hb,hs,ht,hm⟩
  · rintro ⟨a,b,w,ha,hb,hs,ht,hm⟩
    exact ⟨Sum.elim a b,w,⟨ha,hs⟩,⟨hb,ht⟩,hm⟩

/-- The old coordinates, and the prepared leading term and cap marker of each
field coordinate, determine the complete proper terminal tuple. -/
structure ProperTerminalReading {σ : Equiv.Perm (Fin 2)}
    (C : StandardContraction .proper A.graphFamily σ) where
  oldIndex : A.graphFamily.tags → Fin C.arity
  code : Pt → Fin 2 → RV0 O × RV0 O
  old_contract : ∀ p ∈ A.graphFamily.carrier, C.contract p ∘ oldIndex = p.2
  label_contract : ∀ p ∈ A.graphFamily.carrier,
    C.contract p ∘ C.labelIndex = fun i => (code p i).1
  contract_eq : ∀ p ∈ A.graphFamily.carrier, ∀ q ∈ A.graphFamily.carrier,
    C.contract p = C.contract q ↔ p.2 = q.2 ∧ code p = code q

/-- The data needed to read a proper head are its new label and cap marker. -/
structure ProperHeadReading {n k : ℕ} {X : RetainedFieldFamily M₀ S (n + 1) k}
    {Y : RetainedFieldFamily M₀ S n (k + 1)} {f}
    (H : ProperContractionHead X Y f) where
  code : PreparationPoint O (Fin (n + 1)) X.tags → RV0 O × RV0 O
  label : ∀ p ∈ X.carrier, (f p).2 (Y.select (Fin.last k)) = (code p).1
  tags : ∀ p ∈ X.carrier, ∀ q ∈ X.carrier, (f p).2 = (f q).2 ↔
    p.2 = q.2 ∧ rv O (p.1 0) = rv O (q.1 0) ∧ code p = code q

/-- Reading the two heads together discards the original leading terms, which
are already determined by the old tag tuple on a 2-cell. -/
@[expose] def ProperTerminalReading.of_heads
    (cell : IsTwoCellFamily S A.planeFamily) (hA : IsProperInvariant O A.graphFamily.carrier)
    {σ : Equiv.Perm (Fin 2)} {U : RetainedFieldFamily M₀ S 1 1}
    {V : RetainedFieldFamily M₀ S 0 2} {f g}
    {H : ProperContractionHead (A.graphFamily.permuteVF σ) U f}
    {J : ProperContractionHead U V g} (R : ProperHeadReading H) (T : ProperHeadReading J)
    {r : ℕ} (idx : Fin r ≃ V.tags) :
    ProperTerminalReading (twoHeadProper hA H J idx) := by
  let X := A.graphFamily.permuteVF σ
  let C := twoHeadProper hA H J idx
  let p₁ (p : Pt) : PreparationPoint O (Fin 2) X.tags := (p.1 ∘ σ,p.2)
  let p₂ (p : Pt) : PreparationPoint O (Fin 1) U.tags := contractHead f (p₁ p)
  have h₁ (p : Pt) (hp : p ∈ A.graphFamily.carrier) : p₁ p ∈ X.carrier := by
    change ((p.1 ∘ σ) ∘ σ.symm,p.2) ∈ A.graphFamily.carrier
    rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have h₂ (p : Pt) (hp : p ∈ A.graphFamily.carrier) : p₂ p ∈ U.carrier :=
    (ContractionHead.proper H).image_contractHead.2.subset (mem_image_of_mem _ (h₁ p hp))
  have ht (p : Pt) (hp : p ∈ A.graphFamily.carrier) : (p₂ p).1 0 = p.1 (σ 1) :=
    congrFun (H.keep _ (h₁ p hp)).1 0
  let runCode (p : Pt) : Fin 2 → RV0 O × RV0 O :=
    ![R.code (p₁ p),T.code (p₂ p)]
  let code (p : Pt) : Fin 2 → RV0 O × RV0 O := runCode p ∘ σ.symm
  let old := idx.symm ∘ J.old ∘ H.old
  have he (p : Pt) : C.contract p = (g (p₂ p)).2 ∘ idx := rfl
  refine ⟨old,code,fun p hp => ?_,fun p hp => ?_,fun p hp q hq => ?_⟩
  · funext i
    change (g (p₂ p)).2 (idx (idx.symm (J.old (H.old i)))) = p.2 i
    rw [idx.apply_symm_apply]
    exact (congrFun (J.keep _ (h₂ p hp)).2 (H.old i)).trans (congrFun (H.keep _ (h₁ p hp)).2 i)
  · funext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    have hlabel : C.labelIndex (σ j) = idx.symm (V.select j) := by
      change idx.symm (V.select (Fin.addCases (fun i => Fin.natAdd 0 (σ.symm i))
        (Fin.castAdd 2) (σ j))) = _
      rw [show σ j = Fin.castAdd 0 (σ j) from rfl, Fin.addCases_left, σ.symm_apply_apply]
      exact congrArg (idx.symm ∘ V.select) (Fin.ext (Nat.zero_add j.val))
    change C.contract p (C.labelIndex (σ j)) = (code p (σ j)).1
    rw [he, hlabel, Function.comp_apply, idx.apply_symm_apply]
    change (g (p₂ p)).2 (V.select j) = (runCode p (σ.symm (σ j))).1
    rw [σ.symm_apply_apply]
    fin_cases j
    · exact (congrArg (g (p₂ p)).2 (J.selected (0 : Fin 1))).trans
        ((congrFun (J.keep _ (h₂ p hp)).2 (U.select 0)).trans (R.label _ (h₁ p hp)))
    · exact T.label _ (h₂ p hp)
  · have hcode : code p = code q ↔ R.code (p₁ p) = R.code (p₁ q) ∧ T.code (p₂ p) = T.code (p₂ q) := by
      constructor
      · intro h
        have e (i : Fin 2) : runCode p i = runCode q i := by
          have hi : runCode p (σ.symm (σ i)) = runCode q (σ.symm (σ i)) := congrFun h (σ i)
          rwa [σ.symm_apply_apply] at hi
        exact ⟨e 0,e 1⟩
      · rintro ⟨h,h'⟩
        unfold code runCode
        rw [h,h']
    have hix (b b' : V.tags → RV0 O) : b ∘ idx = b' ∘ idx ↔ b = b' := by
      refine ⟨fun h => funext fun i => ?_,fun h => h ▸ rfl⟩
      obtain ⟨j,rfl⟩ := idx.surjective i
      exact congrFun h j
    change ((g (p₂ p)).2 ∘ idx = (g (p₂ q)).2 ∘ idx) ↔ _
    rw [hix, T.tags _ (h₂ p hp) _ (h₂ q hq)]
    change ((f (p₁ p)).2 = (f (p₁ q)).2 ∧ rv O ((p₂ p).1 0) = rv O ((p₂ q).1 0) ∧
      T.code (p₂ p) = T.code (p₂ q)) ↔ _
    rw [R.tags _ (h₁ p hp) _ (h₁ q hq), hcode, ht p hp, ht q hq]
    constructor
    · rintro ⟨⟨hold,_,hr⟩,_,hj⟩
      exact ⟨hold,hr,hj⟩
    · rintro ⟨hold,hr,hj⟩
      have hq' : (q.1,p.2) ∈ A.graphFamily.carrier := hold.symm ▸ hq
      have hrv (i : Fin 2) : rv O (p.1 i) = rv O (q.1 i) :=
        A.projection_rv_eq cell ⟨p.1,hp,rfl⟩ ⟨q.1,hq',rfl⟩
      exact ⟨⟨hold,hrv (σ 0),hr⟩,hrv (σ 1),hj⟩

theorem ProperTerminalReading.code_first
    (cell : IsTwoCellFamily S A.planeFamily) (hA : IsProperInvariant O A.graphFamily.carrier)
    {σ : Equiv.Perm (Fin 2)} {U : RetainedFieldFamily M₀ S 1 1}
    {V : RetainedFieldFamily M₀ S 0 2} {f g}
    {H : ProperContractionHead (A.graphFamily.permuteVF σ) U f}
    {J : ProperContractionHead U V g} (R : ProperHeadReading H) (T : ProperHeadReading J)
    {r : ℕ} (idx : Fin r ≃ V.tags) (p : Pt) :
    (ProperTerminalReading.of_heads cell hA R T idx).code p (σ 0) = R.code (p.1 ∘ σ,p.2) := by
  change (![R.code (p.1 ∘ σ,p.2), T.code (contractHead f (p.1 ∘ σ,p.2))] :
    Fin 2 → RV0 O × RV0 O) (σ.symm (σ 0)) = _
  rw [σ.symm_apply_apply]
  rfl

theorem ProperTerminalReading.code_second
    (cell : IsTwoCellFamily S A.planeFamily) (hA : IsProperInvariant O A.graphFamily.carrier)
    {σ : Equiv.Perm (Fin 2)} {U : RetainedFieldFamily M₀ S 1 1}
    {V : RetainedFieldFamily M₀ S 0 2} {f g}
    {H : ProperContractionHead (A.graphFamily.permuteVF σ) U f}
    {J : ProperContractionHead U V g} (R : ProperHeadReading H) (T : ProperHeadReading J)
    {r : ℕ} (idx : Fin r ≃ V.tags) (p : Pt) :
    (ProperTerminalReading.of_heads cell hA R T idx).code p (σ 1) =
      T.code (contractHead f (p.1 ∘ σ,p.2)) := by
  change (![R.code (p.1 ∘ σ,p.2), T.code (contractHead f (p.1 ∘ σ,p.2))] :
    Fin 2 → RV0 O × RV0 O) (σ.symm (σ 1)) = _
  rw [σ.symm_apply_apply]
  rfl

namespace ProperTerminalReading

variable {C D}

theorem label_eq {σ : Equiv.Perm (Fin 2)} {H : StandardContraction .proper A.graphFamily σ}
    (R : ProperTerminalReading H) {p : Pt} (hp : p ∈ A.graphFamily.carrier)
    {s : (A.measured H).carrier} (hs : H.contract p = s.val) :
    (A.measured H).label s = fun i => (R.code p i).1 :=
  (measured_label_eq A H s).trans (hs ▸ R.label_contract p hp)

private theorem point_of_terminal {σ : Equiv.Perm (Fin 2)}
    {H : StandardContraction .proper A.graphFamily σ} (s : (A.measured H).carrier) :
    ∃ a q, (a,q) ∈ A.graphFamily.carrier ∧ H.contract (a,q) = s.val := by
  have hs : s.val ∈ H.contract '' A.graphFamily.carrier := H.contract_image.symm ▸ s.property.1
  rcases hs with ⟨⟨a,q⟩,ha,e⟩
  exact ⟨a,q,ha,e⟩

/-- The witness relation is a definable terminal bijection when it preserves
equality of the complete terminal codes over each old tag. -/
theorem exists_matching (R : ProperTerminalReading C) (T : ProperTerminalReading D)
    (B : TwoCellCenterData G)
    (codes : ∀ a b a' b' q, (a,q) ∈ A.graphFamily.carrier → (b,q) ∈ A.graphFamily.carrier →
      (a',q) ∈ A.graphFamily.carrier → (b',q) ∈ A.graphFamily.carrier →
      (q ∈ A.graphFamily.productFibers ∧ a = b ∨
        q ∉ A.graphFamily.productFibers ∧ G.position (a 0) q = b 1) →
      (q ∈ A.graphFamily.productFibers ∧ a' = b' ∨
        q ∉ A.graphFamily.productFibers ∧ G.position (a' 0) q = b' 1) →
      (R.code (a,q) = R.code (a',q) ↔ T.code (b,q) = T.code (b',q))) :
    ∃ e : (A.measured C).carrier ≃ (A.measured D).carrier,
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val) ∧
      ∀ x, properTerminalMatch C D G x.val (e x).val := by
  classical
  let U := A.measured C
  let V := A.measured D
  let M (x : U.carrier) (y : V.carrier) := properTerminalMatch C D G x.val y.val
  have forward (x : U.carrier) : ∃ y : V.carrier, M x y := by
    obtain ⟨a,q,ha,hx⟩ := point_of_terminal x
    have hb : ∃ b, (b,q) ∈ A.graphFamily.carrier ∧
        (q ∈ A.graphFamily.productFibers ∧ a = b ∨
          q ∉ A.graphFamily.productFibers ∧ G.position (a 0) q = b 1) := by
      by_cases hq : q ∈ A.graphFamily.productFibers
      · exact ⟨a,ha,Or.inl ⟨hq,rfl⟩⟩
      · have ha₀ : (a 0,q) ∈ A.nonproductFamily.factorProjection 0 :=
          (A.nonproduct_factorProjection q hq 0 _).mpr ⟨a,ha,rfl⟩
        obtain ⟨b,hb,hp⟩ := (A.nonproduct_factorProjection q hq 1 _).mp
          (B.maps q (A.nonproduct_not_product q hq) _ ha₀)
        exact ⟨b,hb,Or.inr ⟨hq,hp.symm⟩⟩
    obtain ⟨b,hb,h⟩ := hb
    have hb' : D.contract (b,q) ∈ D.terminalObject.carrier :=
      D.contract_image ▸ mem_image_of_mem _ hb
    have hy := (mem_measured_iff A D _).mpr
      ⟨hb', fun i => A.proper_terminal_label_ne_zero D hb' (D.labelIndex i)⟩
    exact ⟨⟨_,hy⟩,a,b,q,ha,hb,hx,rfl,h⟩
  have backward (y : V.carrier) : ∃ x : U.carrier, M x y := by
    obtain ⟨b,q,hb,hy⟩ := point_of_terminal y
    have ha : ∃ a, (a,q) ∈ A.graphFamily.carrier ∧
        (q ∈ A.graphFamily.productFibers ∧ a = b ∨
          q ∉ A.graphFamily.productFibers ∧ G.position (a 0) q = b 1) := by
      by_cases hq : q ∈ A.graphFamily.productFibers
      · exact ⟨b,hb,Or.inl ⟨hq,rfl⟩⟩
      · have hb₁ : (b 1,q) ∈ A.nonproductFamily.factorProjection 1 :=
          (A.nonproduct_factorProjection q hq 1 _).mpr ⟨b,hb,rfl⟩
        obtain ⟨h,he⟩ := B.onto q (A.nonproduct_not_product q hq) _ hb₁
        obtain ⟨a,ha,hp⟩ := (A.nonproduct_factorProjection q hq 0 _).mp h
        exact ⟨a,ha,Or.inr ⟨hq,hp.symm ▸ he⟩⟩
    obtain ⟨a,ha,h⟩ := ha
    have ha' : C.contract (a,q) ∈ C.terminalObject.carrier :=
      C.contract_image ▸ mem_image_of_mem _ ha
    have hx := (mem_measured_iff A C _).mpr
      ⟨ha', fun i => A.proper_terminal_label_ne_zero C ha' (C.labelIndex i)⟩
    exact ⟨⟨_,hx⟩,a,b,q,ha,hb,rfl,hy,h⟩
  have uniqueR {x : U.carrier} {y y' : V.carrier} (h : M x y) (h' : M x y') : y = y' := by
    obtain ⟨a,b,q,ha,hb,hx,hy,he⟩ := h
    obtain ⟨a',b',q',ha',hb',hx',hy',he'⟩ := h'
    obtain ⟨eq,hc⟩ := (R.contract_eq _ ha _ ha').mp (hx.trans hx'.symm)
    change q = q' at eq
    subst q'
    exact Subtype.ext (hy.symm.trans (((T.contract_eq _ hb _ hb').mpr
      ⟨rfl,(codes a b a' b' q ha hb ha' hb' he he').mp hc⟩).trans hy'))
  have uniqueL {x x' : U.carrier} {y : V.carrier} (h : M x y) (h' : M x' y) : x = x' := by
    obtain ⟨a,b,q,ha,hb,hx,hy,he⟩ := h
    obtain ⟨a',b',q',ha',hb',hx',hy',he'⟩ := h'
    obtain ⟨eq,hc⟩ := (T.contract_eq _ hb _ hb').mp (hy.trans hy'.symm)
    change q = q' at eq
    subst q'
    exact Subtype.ext (hx.symm.trans (((R.contract_eq _ ha _ ha').mpr
      ⟨rfl,(codes a b a' b' q ha hb ha' hb' he he').mpr hc⟩).trans hx'))
  choose f hf using forward
  let e := Equiv.ofBijective f ⟨fun x x' h => uniqueL (hf x) (h ▸ hf x'), fun y => by
    obtain ⟨x,hx⟩ := backward y
    exact ⟨x,uniqueR (hf x) hx⟩⟩
  refine ⟨e, ?_, hf⟩
  have hU := isRVSet_precomp (Sum.inl : Fin U.arity → Fin U.arity ⊕ Fin V.arity) U.definable
  have hV := isRVSet_precomp (Sum.inr : Fin V.arity → Fin U.arity ⊕ Fin V.arity) V.definable
  convert (hU.inter hV).inter (properTerminalMatch_definable C D G) using 1
  ext w
  change (∃ x : U.carrier, x.val = w .rv ∘ Sum.inl ∧ (e x).val = w .rv ∘ Sum.inr) ↔
    (w .rv ∘ Sum.inl ∈ U.carrier ∧ w .rv ∘ Sum.inr ∈ V.carrier) ∧
      properTerminalMatch C D G (w .rv ∘ Sum.inl) (w .rv ∘ Sum.inr)
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨⟨hx ▸ x.property,hy ▸ (e x).property⟩,hx ▸ hy ▸ hf x⟩
  · rintro ⟨⟨hx,hy⟩,h⟩
    let x : U.carrier := ⟨w .rv ∘ Sum.inl,hx⟩
    let y : V.carrier := ⟨w .rv ∘ Sum.inr,hy⟩
    exact ⟨x,rfl,congrArg Subtype.val (uniqueR (hf x) (show M x y from h))⟩

end ProperTerminalReading

end IntegrationTCVF.Section5.ContractionPair

/-! ## Proper head codes from numbered histories -/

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
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem comp_equiv_eq_iff {J : Type} {r : ℕ} (e : Fin r ≃ J) (a b : J → RV0 O) :
    a ∘ e = b ∘ e ↔ a = b := by
  refine ⟨fun h => funext fun j => ?_,fun h => h ▸ rfl⟩
  obtain ⟨i,rfl⟩ := e.surjective j
  exact congrFun h i

/-- Numbered histories suffice to read a head with arbitrary tag types. -/
@[expose] def ProperHeadReading.of_numbered {n k r s : ℕ}
    {X : RetainedFieldFamily M₀ S (n + 1) k} {Y : RetainedFieldFamily M₀ S n (k + 1)}
    {f} (H : ProperContractionHead X Y f)
    (src : Fin r ≃ X.tags) (dst : Fin s ≃ Y.tags)
    (g : Pt (n + 1) (Fin r) → Pt (n + 1) (Fin s)) (hg : numberedMap src dst f = g)
    (lead : Fin s) (hlead : dst.symm (Y.select (Fin.last k)) = lead)
    (code : Pt (n + 1) (Fin r) → RV0 O × RV0 O)
    (h : ∀ p ∈ numberedFamily X src, (g p).2 lead = (code p).1)
    (eq : ∀ p ∈ numberedFamily X src, ∀ q ∈ numberedFamily X src, (g p).2 = (g q).2 ↔
      p.2 = q.2 ∧ rv O (p.1 0) = rv O (q.1 0) ∧ code p = code q) :
    ProperHeadReading H := by
  let num (p : Pt (n + 1) X.tags) := (p.1,p.2 ∘ src)
  have back (p : Pt (n + 1) X.tags) : (p.2 ∘ src) ∘ src.symm = p.2 :=
    funext fun i => congrArg p.2 (src.apply_symm_apply i)
  have hm (p : Pt (n + 1) X.tags) (hp : p ∈ X.carrier) : num p ∈ numberedFamily X src := by
    change (p.1,(p.2 ∘ src) ∘ src.symm) ∈ X.carrier
    rwa [back,Prod.eta]
  have he (p : Pt (n + 1) X.tags) : (g (num p)).2 = (f p).2 ∘ dst := by
    rw [← hg]
    change (f (p.1,(p.2 ∘ src) ∘ src.symm)).2 ∘ dst = _
    rw [back,Prod.eta]
  refine ⟨code ∘ num,fun p hp => ?_,fun p hp q hq => ?_⟩
  · have hh := h (num p) (hm p hp)
    rw [he,← hlead,Function.comp_apply,dst.apply_symm_apply] at hh
    exact hh
  · have hh := eq (num p) (hm p hp) (num q) (hm q hq)
    rw [he,he,comp_equiv_eq_iff] at hh
    change _ ↔ (p.2 ∘ src = q.2 ∘ src ∧ _) at hh
    rwa [comp_equiv_eq_iff] at hh

/-- Extract the label, original leading term, and cap marker from the numbered history. -/
@[expose] def ProperHeadReading.of_history {n k r : ℕ}
    {X : RetainedFieldFamily M₀ S (n + 1) k} {Y : RetainedFieldFamily M₀ S n (k + 1)}
    {f} (H : ProperContractionHead X Y f)
    (src : Fin r ≃ X.tags) (dst : Fin (1 + ((1 + r) + 1)) ≃ Y.tags)
    (code : Pt (n + 1) X.tags → RV0 O × RV0 O)
    (lead : dst.symm (Y.select (Fin.last k)) = Fin.castAdd ((1 + r) + 1) (0 : Fin 1))
    (hist : ∀ p ∈ X.carrier, (f p).2 ∘ dst =
      properHeadHistory O (code p).1 (rv O (p.1 0)) (code p).2 (p.2 ∘ src)) :
    ProperHeadReading H := by
  refine ⟨code,fun p hp => ?_,fun p hp q hq => ?_⟩
  · have h := congrFun (hist p hp) (dst.symm (Y.select (Fin.last k)))
    rw [lead, properHeadHistory_lead] at h
    rw [← lead] at h
    simpa only [Function.comp_apply, dst.apply_symm_apply] using h
  · rw [← comp_equiv_eq_iff dst, hist p hp, hist q hq, properHeadHistory_eq_iff, comp_equiv_eq_iff src]
    constructor
    · rintro ⟨hl,ho,hm,ht⟩
      exact ⟨ht,ho,Prod.ext hl hm⟩
    · rintro ⟨ht,ho,hc⟩
      exact ⟨congrArg Prod.fst hc,ho,congrArg Prod.snd hc,ht⟩

variable {m r : ℕ} {A : ContractionPair S 2 m 0} {src : Fin r ≃ A.graphFamily.tags}
  {G : TwoCellFamily A.nonproductFamily} {B : TwoCellCenterData G} {d e : K}

/-- The intermediate numbered tags still contain the original tag tuple. -/
theorem PreparedFirstHead.initialTags_contract {σ : Equiv.Perm (Fin 2)}
    {test : (A.graphFamily.tags → RV0 O) → RV0 O → Prop}
    {H : A.FirstPositionedFocus σ test} (C : A.PreparedFirstHead H src d e)
    (p : Pt 2 A.graphFamily.tags) :
    PreparedFirstHead.initialTags (src := src)
      ((contractHead C.liftPoint (p.1 ∘ σ,p.2)).2 ∘ C.dst) = p.2 := by
  have hh := contractHead_numberedMap_eval src C.dst C.liftPoint (p.1 ∘ σ,p.2)
  rw [C.lift_eq] at hh
  have htag : (contractHead (prescribedProperLift (fun a t => H.focus a (t ∘ src.symm)) d e)
      (p.1 ∘ σ,p.2 ∘ src)).2 = (contractHead C.liftPoint (p.1 ∘ σ,p.2)).2 ∘ C.dst :=
    congrArg Prod.snd hh
  rw [← htag]
  funext i
  exact (prescribedProperLift_old (fun a t => H.focus a (t ∘ src.symm)) d e
    (p.1 ∘ σ,p.2 ∘ src) (src.symm i)).trans
    (congrArg p.2 (src.apply_symm_apply i))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem properHeadHistory_ite (Q : Prop) [Decidable Q]
    (x y : RV0 O × RV0 O) (v : RV0 O) (q : Fin r → RV0 O) :
    properHeadHistory O (if Q then x else y).1 v (if Q then x else y).2 q =
      if Q then properHeadHistory O x.1 v x.2 q else properHeadHistory O y.1 v y.2 q := by
  by_cases h : Q <;> simp only [h,ite_true,ite_false]

open Classical in
/-- Read the moved coordinate of the first head in order 12. -/
@[expose] def PositionedFocusPair.first12Reading (H : A.PositionedFocusPair B)
    (C : A.PreparedFirstHead H.first12 src d e)
    (cell : IsTwoCellFamily S A.planeFamily)
    (hd : d ≠ 0) (he : e ≠ 0) {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1) :
    ProperHeadReading C.head :=
  ProperHeadReading.of_history C.head src C.dst (fun p =>
    if p.2 ∈ A.graphFamily.productFibers then
      (properApertureLead O (H.centerD p.2) e (p.1 0),properApertureMarker O (H.centerD p.2) e (p.1 0))
    else (B.opposite p.2,rv O 1)) C.lead_eq <| by
      rintro ⟨a,q⟩ hp
      let p : Pt 2 A.graphFamily.tags := (a,q)
      have h := H.first12_tags C cell hd he hε small p hp
      have ht : (p.2 ∘ src) ∘ src.symm = p.2 :=
        funext fun i => congrArg p.2 (src.apply_symm_apply i)
      change (C.liftPoint (p.1,(p.2 ∘ src) ∘ src.symm)).2 ∘ C.dst = _ at h
      rw [ht] at h
      have hh := properHeadHistory_ite (O := O) (p.2 ∈ A.graphFamily.productFibers)
        (properApertureLead O (H.centerD p.2) e (p.1 0),properApertureMarker O (H.centerD p.2) e (p.1 0))
        (B.opposite p.2,rv O 1) (rv O (p.1 0)) (p.2 ∘ src)
      exact h.trans hh.symm

open Classical in
/-- Read the moved coordinate of the first head in order 21. -/
@[expose] def PositionedFocusPair.first21Reading (H : A.PositionedFocusPair B)
    (C : A.PreparedFirstHead H.first21 src d e)
    (cell : IsTwoCellFamily S A.planeFamily)
    (hd : d ≠ 0) (he : e ≠ 0) {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1) :
    ProperHeadReading C.head :=
  ProperHeadReading.of_history C.head src C.dst (fun p =>
    if p.2 ∈ A.graphFamily.productFibers then
      (properApertureLead O (H.centerE p.2) e (p.1 0),properApertureMarker O (H.centerE p.2) e (p.1 0))
    else (G.paradigm p.2,rv O 1)) C.lead_eq <| by
      rintro ⟨a,q⟩ hp
      let p : Pt 2 A.graphFamily.tags := (a,q)
      have h := H.first21_tags C cell hd he hε small (p.1 ∘ order21.symm,p.2) hp
      have ht : (p.2 ∘ src) ∘ src.symm = p.2 :=
        funext fun i => congrArg p.2 (src.apply_symm_apply i)
      have hv : (p.1 ∘ order21.symm) ∘ order21 = p.1 :=
        funext fun i => congrArg p.1 (order21.symm_apply_apply i)
      have hi : order21.symm 1 = 0 := Equiv.swap_apply_right _ _
      change (C.liftPoint ((p.1 ∘ order21.symm) ∘ order21,(p.2 ∘ src) ∘ src.symm)).2 ∘ C.dst = _ at h
      rw [ht,hv] at h
      change (C.liftPoint (p.1,p.2)).2 ∘ C.dst =
        if p.2 ∈ A.graphFamily.productFibers then
          properHeadHistory O (properApertureLead O (H.centerE p.2) e ((p.1 ∘ order21.symm) 1))
            (rv O ((p.1 ∘ order21.symm) 1))
            (properApertureMarker O (H.centerE p.2) e ((p.1 ∘ order21.symm) 1)) (p.2 ∘ src)
        else properHeadHistory O (G.paradigm p.2) (rv O ((p.1 ∘ order21.symm) 1)) (rv O 1) (p.2 ∘ src) at h
      have hx : (p.1 ∘ order21.symm) 1 = p.1 0 := congrArg p.1 hi
      rw [hx] at h
      have hh := properHeadHistory_ite (O := O) (p.2 ∈ A.graphFamily.productFibers)
        (properApertureLead O (H.centerE p.2) e (p.1 0),properApertureMarker O (H.centerE p.2) e (p.1 0))
        (G.paradigm p.2,rv O 1) (rv O (p.1 0)) (p.2 ∘ src)
      exact h.trans hh.symm

end IntegrationTCVF.Section5.ContractionPair

/-! ## Variable-aperture readout in the original coordinates -/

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
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I

/-- Read the final label and cap marker of a unary variable-aperture head. -/
@[expose] def ProperHeadReading.of_unary {r k : ℕ}
    {U : RetainedFieldFamily M₀ S 1 k} {V : RetainedFieldFamily M₀ S 0 (k + 1)}
    {g : Pt 1 U.tags → Pt 1 V.tags} (J : ProperContractionHead U V g)
    {src : Fin r ≃ U.tags} {c ap : (Fin r → RV0 O) → K} {values : Finset K}
    (H : UnaryAperturePreparation S (numberedFamily U src) c ap values)
    (idx : Fin H.arity ≃ V.tags) (hmap : numberedMap src idx g = H.lift)
    (hlead : idx.symm (V.select (Fin.last k)) = H.lead) (cover : ∀ t, ap t ∈ values) :
    ProperHeadReading J :=
  ProperHeadReading.of_numbered J src idx H.lift hmap H.lead hlead
    (fun p => (properApertureLead O (c p.2) (ap p.2) (p.1 0),properApertureMarker O (c p.2) (ap p.2) (p.1 0)))
    (fun p hp => H.outputLead_eq p hp (cover p.2))
    (fun p hp q hq => H.tags_eq_iff_code p q hp hq (cover p.2) (cover q.2))

namespace PreparedFirstHead

variable {m r : ℕ} {A : ContractionPair S 2 m 0} {src : Fin r ≃ A.graphFamily.tags}
  {σ : Equiv.Perm (Fin 2)} {d e : K}
  {test : (A.graphFamily.tags → RV0 O) → RV0 O → Prop} {F : A.FirstPositionedFocus σ test}
  (C : A.PreparedFirstHead F src d e)

local notation "old" => initialTags (src := src)

/-- On the original form-graph point, the second head reads its focus and
aperture from the original tags and moves coordinate `σ 1`. -/
theorem unaryCode_contract {V : RetainedFieldFamily M₀ S 0 2}
    {g : Pt 1 C.target.tags → Pt 1 V.tags} (J : ProperContractionHead C.target V g)
    {c ap : (A.graphFamily.tags → RV0 O) → K} {values : Finset K}
    (H : UnaryAperturePreparation S (numberedFamily C.target C.dst) (c ∘ old) (ap ∘ old) values)
    (idx : Fin H.arity ≃ V.tags) (hmap : numberedMap C.dst idx g = H.lift)
    (hlead : idx.symm (V.select 1) = H.lead) (cover : ∀ t, ap t ∈ values)
    (p : Pt 2 A.graphFamily.tags) (hp : p ∈ A.graphFamily.carrier) :
    (ProperHeadReading.of_unary J H idx hmap hlead (fun t => cover (old t))).code
        (contractHead C.liftPoint (p.1 ∘ σ,p.2)) =
      (properApertureLead O (c p.2) (ap p.2) (p.1 (σ 1)),
        properApertureMarker O (c p.2) (ap p.2) (p.1 (σ 1))) := by
  let b : Pt 1 C.target.tags := contractHead C.liftPoint (p.1 ∘ σ,p.2)
  have hp' : (p.1 ∘ σ,p.2) ∈ (A.graphFamily.permuteVF σ).carrier := by
    change ((p.1 ∘ σ) ∘ σ.symm,p.2) ∈ A.graphFamily.carrier
    simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using hp
  have hb : b.1 0 = p.1 (σ 1) := congrFun (C.head.keep _ hp').1 0
  change (properApertureLead O (c (old (b.2 ∘ C.dst))) (ap (old (b.2 ∘ C.dst))) (b.1 0),
    properApertureMarker O (c (old (b.2 ∘ C.dst))) (ap (old (b.2 ∘ C.dst))) (b.1 0)) = _
  rw [show old (b.2 ∘ C.dst) = p.2 from C.initialTags_contract p,hb]

end PreparedFirstHead

end IntegrationTCVF.Section5.ContractionPair

/-! ## Measured comparison from matching histories -/

namespace IntegrationTCVF.Section5.ContractionPair.ProperTerminalReading

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {m : ℕ} {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
  {C : StandardContraction .proper A.graphFamily order21}
  {D : StandardContraction .proper A.graphFamily order12}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- The geometric label formulas on the matched terminal witnesses give equal measured
classes in the two proper orders. -/
theorem measured_orders_of_matching_of_tags (R : ProperTerminalReading C) (T : ProperTerminalReading D)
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
    A.HasEqualMeasuredOrdersDb := by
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
  apply proper_orders_of_tag_piece_classes I C D R.oldIndex T.oldIndex B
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

theorem measured_orders_of_matching (R : ProperTerminalReading C) (T : ProperTerminalReading D)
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
    A.HasEqualMeasuredOrdersDb :=
  R.measured_orders_of_matching_of_tags T B I head ε hε small e he hm product inside exterior

end IntegrationTCVF.Section5.ContractionPair.ProperTerminalReading

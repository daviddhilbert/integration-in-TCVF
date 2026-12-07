module

public import TCVFSection5.PaperProperHeads
public import TCVFSection5.Lemma514
public import TCVFSection5.PaperInputsPreparation
import all TCVFSection5.Lemma514Heads
import all TCVFSection5.Lemma514
import all TCVFSection5.Lemma514Preparation
import all TCVFSection5.PaperHeadsCertified
import all TCVFSection4.CenterPreparation
import all TCVFSection4.DiamondPreparation
import all TCVFSection4.PaperCovarianceUniform
import TCVFSection4.SpecialRestriction

/-! Proper standard contractions with descending proper chains on their unary fibers. -/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder FirstOrder.Language Set Filter Topology

open scoped Topology

set_option maxHeartbeats 1600000

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n r : ℕ) => PreparationPoint O (Fin n) (Fin r)
local notation "Mask" => fun r => Pt 1 r → Finset (Fin 1)
local notation "Desc" => fun (B : SortedSubstructure M₀) =>
  IsDescendingSpecialOfLength (n := 0) B SpecialKind.proper (fun {_} _ _ => True)
local notation "TailBase" => fun (B : SortedSubstructure M₀) (a : Fin _ → K) =>
  SortedStructure.termGenerated M₀ (centerAssignment O (Fact.out (p := IsOrderConvex O)) P B a)
attribute [local instance] Preorder.topology

variable {n k r s : ℕ}

/-- A proper head admits descending proper special covariant presentations on every
nonempty fiber obtained by fixing the tail and all original RV coordinates. -/
@[expose] def PaperProperHead.IsProperFibered {A : Fam (n + 1) k} (H : PaperProperHead A) : Prop :=
  ∀ b t, (paperFiberSource A H.src b t).Nonempty →
    ∃ (q : ℕ) (G : Pt 1 H.srcArity → Pt 1 q),
      IsPaperProperSpecialCovariant (paperMixedBase S b t) (fun _ _ => True)
        (paperFiberSource A H.src b t) G ∧
      PaperFiberPresentation A H.src b t H.lift G

/-- Every head in the contraction run has proper special covariant fiber presentations. -/
inductive PaperProperRun.IsProperFibered :
    {n k d : ℕ} → {A : Fam n k} → {B : Fam 0 d} →
      {f : PreparationPoint O (Fin n) A.tags → PreparationPoint O (Fin n) B.tags} →
      PaperProperRun A B f → Prop
  | done {k : ℕ} (A : Fam 0 k) : IsProperFibered (PaperProperRun.done A)
  | next {n k d : ℕ} {A : Fam (n + 1) k} {B : Fam 0 d} (H : PaperProperHead A)
      {g : PreparationPoint O (Fin n) H.target.tags → PreparationPoint O (Fin n) B.tags}
      {tail : PaperProperRun H.target B g} (head : H.IsProperFibered)
      (rest : IsProperFibered tail) : IsProperFibered (PaperProperRun.next H tail)

/-- Every inactive unary coordinate has value below the threshold for centering. -/
private def LowMask (d : K) (D : Set (Pt 1 r)) (J : Mask r) : Prop :=
  ∀ p ∈ D, (0 : Fin 1) ∉ J p → O.valuation (p.1 0) < O.valuation d

private structure DescendingPreparedHead (S : SortedSubstructure M₀)
    (D : Set (Pt (n + 1) r)) (f : Pt (n + 1) r → Pt (n + 1) s) {d : K} where
  old : Fin r → Fin s
  lead : Fin s
  keep : ∀ p ∈ D, (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ ∧ (f p).2 ∘ old = p.2
  leadingTerm : ∀ p ∈ D, rv O ((f p).1 0) = (f p).2 lead
  proper : IsProperInvariant O (f '' D)
  full : ∀ a, rvHull O (headFiber (f '' D) a) = headFiber (f '' D) a
  graph : MixedPred S (GraphOn D f)
  continuous : HeadComponents D f
  old_injective : Function.Injective old
  lead_fresh : lead ∉ Set.range old
  descends : ∀ a (J : Mask r), LowMask d (headFiber D a) J →
    ∃ (ℓ : ℕ) (J' : Mask s), Desc (TailBase S a) ℓ (headFiber D a) J (headFiberMap f a) J' ∧
      LowMask d (headFiberMap f a '' headFiber D a) J'

private theorem descendingRegularize {D : Set (Pt (n + 1) r)} (hD : IsProperInvariant O D)
    {γ : O.ValueGroup} (hγ : γ ≠ 0) (hlo : ∀ p ∈ D, γ ≤ O.valuation (p.1 0))
    {d : K} (a : Fin n → K) (J : Mask r) (hJ : LowMask d (headFiber D a) J) :
    ∃ (ℓ : ℕ) (J' : Mask (1 + r)),
      Desc (TailBase S a) ℓ (headFiber D a) J (Section4.regularize O) J' ∧
      LowMask d (Section4.regularize O '' headFiber D a) J' := by
  let J' : Mask (1 + r) := fun p => J (p.1, p.2 ∘ Fin.natAdd 1)
  have hJ' (p : Pt 1 r) : J' (Section4.regularize O p) = J p := by
    simp [J', Section4.regularize, Function.comp_def]
  have hi := headFiber_proper hD a
  refine ⟨0, J', .regularize _ ⟨hi, headFiber_doublyBounded hD.bounded hγ hlo a,
    hi.doublyBounded⟩ (fun p _ => hJ' p), ?_⟩
  rintro _ ⟨p, hp, rfl⟩ hn
  exact hJ p hp (hJ' p ▸ hn)

private theorem descendingCenterLift (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A B : Set (Pt (n + 1) (1 + r))} (hBA : B ⊆ A)
    (hA : MixedPred S (fun v t => (v, t) ∈ A)) (hB : MixedPred S (fun v t => (v, t) ∈ B))
    (hAp : IsProperInvariant O A) {d ρ α e : K}
    (hd : d ∈ S.carrier .vf) (hρ : ρ ∈ S.carrier .vf) (hα : α ∈ S.carrier .vf)
    (he : e ∈ S.carrier .vf) (hρ0 : ρ ≠ 0) (hα0 : α ≠ 0) (he0 : e ≠ 0)
    (hαρ : O.valuation α ≤ O.valuation ρ) (he1 : O.valuation e ≤ 1)
    (hAi : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ) (vfFiber A t))
    (hBi : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ) (vfFiber B t))
    (hlo : ∀ p ∈ A, O.valuation ρ ≤ O.valuation (p.1 0))
    (hap : ∀ p ∈ A, O.valuation (p.1 0) * O.valuation e < O.valuation d ∧
      O.valuation (p.1 0) * O.valuation e ≤ O.valuation ρ)
    (hreg : ∀ p ∈ A, p.2 (Fin.castAdd r (0 : Fin 1)) = rv O (p.1 0))
    {c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K}
    (hc : HeadFocusGraph (S := S) c) (a : Fin n → K) (J : Mask (1 + r))
    (hLow : LowMask d (headFiber B a) J) :
    ∃ J', Desc (TailBase S a) 1 (headFiber B a) J (headFiberMap (headCenterLift O c d e) a) J' ∧
      LowMask d (headFiberMap (headCenterLift O c d e) a '' headFiber B a) J' := by
  classical
  let D := headFiber A a
  let G := headFiber B a
  let S' := (canonicalStructure (L := L) O hO.out P).termGenerated (centerAssignment O hO.out P S a)
  let c' (p : Pt 1 (1 + r)) := c a p.2
  let ℓ : Fin 1 → Fin (1 + r) := Fin.castAdd r
  let T := IntegrationTCVF.Section4.centerStep 0 (ℓ 0) D c' d ρ α e
  have hρv := (map_ne_zero O.valuation).mpr hρ0
  have hlo' (p : Pt 1 (1 + r)) (hp : p ∈ D) (i : Fin 1) :
      O.valuation ρ ≤ O.valuation (p.1 i) := Fin.eq_zero i ▸ hlo (Fin.cons (p.1 0) a, p.2) hp
  have hnz (p : Pt 1 (1 + r)) (hp : p ∈ D) : p.1 0 ≠ 0 :=
    (map_ne_zero O.valuation).mp ((zero_lt_iff.mpr hρv).trans_le (hlo' p hp 0)).ne'
  have hreg' (p : Pt 1 (1 + r)) (hp : p ∈ D) : p.2 (ℓ 0) = rv O (p.1 0) :=
    hreg (Fin.cons (p.1 0) a, p.2) hp
  have hcrv := unaryCenterLabelsConst D d (fun _ : Fin (0 + 1) => c a)
  have hfrozen : IntegrationTCVF.Section4.CenterFrozen 0 c' :=
    fun _ _ _ ht => congrArg (c a) ht
  have hT : T.Valid .proper D :=
    IntegrationTCVF.Section4.centerStep_valid (headFiber_proper hAp a)
      (headFiber_doublyBounded hAp.bounded hρv hlo a) (isInvariant_headFiber hAi a) hlo' hreg'
      hfrozen hcrv hρ0 hα0 he0 hαρ he1 (fun _ _ _ _ _ => sameClass_refl _ _)
      (fun p hp => (hap (Fin.cons (p.1 0) a, p.2) hp).2)
  have hmem {z : K} (hz : z ∈ S.carrier .vf) : z ∈ S'.carrier .vf :=
    ⟨SortedTerm.var (.inl ⟨z, hz⟩), rfl⟩
  have hc' : IntegrationTCVF.Section4.CenterGraph (S := S') c' := by
    let i : Fin n ⊕ Unit → (Fin 1 ⊕ Unit) ⊕ Fin n := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
    exact (mixedPred_fixTail (hc.comap i id) a).congr fun _ _ => Iff.rfl
  have hdef : CentripetalDefinable S' T := by
    have hl := IntegrationTCVF.Section4.mixedPred_centerStep_locus (k := (0 : Fin 1))
      (lead := ℓ 0) (ρ := ρ) (α := α) (e := e) hF (hmem hd) (headFiber_mixedPred hA a) hc'
    refine ⟨hl, hc', IntegrationTCVF.Section4.mixedPred_centerStep_radius hl (hmem hα),
      IntegrationTCVF.Section4.mixedPred_centerStep_radius hl (hmem hρ), ?_, hmem he⟩
    change rv O e ∈ S'.carrier .rv
    rw [← canonicalStructure_rvMap (L := L) O hO.out P]
    exact S'.rvMap_mem (hmem he)
  have hsub : G ⊆ D := fun _ hp => hBA hp
  have hres := hT.restrictLocus_of_isInvariant hρv (fun _ _ => ⟨hαρ, le_rfl⟩) hlo' hsub
    (isInvariant_headFiber hBi a)
  let f := headCenterLift O c d e
  let f' := headFiberMap f a
  have hf : EqOn f' T.lift D := fun p hp =>
    headCenterLift_eq_centerStep (c := fun _ : Fin (0 + 1) => c) (ρ := ρ) (α := α) he0 a hp (hnz p hp) (hreg' p hp)
  let U := T.restrictLocus G
  have hU : U.Valid .proper G := hres
  have heq : EqOn U.lift f' G :=
    Centripetal.restrictLocus_lift_eqOn.trans ((hf.mono hsub).symm)
  let J' (z : Pt 1 ((1 + r) + 1)) : Finset (Fin 1) :=
    if h : ∃ p ∈ G, U.lift p = z then
      if U.Collapsed h.choose then (J h.choose).erase U.coord else J h.choose
    else ∅
  have hmask (p : Pt 1 (1 + r)) (hp : p ∈ G) :
      J' (U.lift p) = if U.Collapsed p then (J p).erase U.coord else J p := by
    have hh : ∃ q ∈ G, U.lift q = U.lift p := ⟨p, hp, rfl⟩
    have hpick : hh.choose = p := U.lift_injOn hU hh.choose_spec.1 hp hh.choose_spec.2
    simp only [J', dite_eq_left hh, hpick]
  have hloc (p : Pt 1 (1 + r)) (hp : p ∈ G) (hl : U.InLocus p) :
      ¬ O.valuation (c a p.2) < O.valuation d ∧
        rv O (c a p.2) = rv O (p.1 0) :=
    (IntegrationTCVF.Section4.centerStep_inLocus_iff hcrv (hsub hp)).mp hl.1
  have hval (p : Pt 1 (1 + r)) (hp : p ∈ G) (hl : U.InLocus p) :
      O.valuation (c a p.2) = O.valuation (p.1 0) := by
    simpa only [unsignedValue_rv] using congrArg (unsignedValue O) (hloc p hp hl).2
  have hhigh (p : Pt 1 (1 + r)) (hp : p ∈ G) (hl : U.InLocus p) :
      O.valuation d ≤ O.valuation (p.1 0) := by
    rw [← hval p hp hl]
    exact le_of_not_gt (hloc p hp hl).1
  have hdesc : U.DescendsOn G J := by
    refine ⟨?_, ?_⟩
    · intro p hp hl
      change 0 ∈ J p
      by_contra hn
      exact (not_lt_of_ge (hhigh p hp hl)) (hLow p hp hn)
    · intro p _ q _ _ hj hu
      rw [← hj] at hu
      exact congrArg (c a) (IntegrationTCVF.Section4.snd_eq_of_unliftPoint hu)
  have hcolLow (p : Pt 1 (1 + r)) (hp : p ∈ G) (hcol : U.Collapsed p) :
      O.valuation ((U.lift p).1 0) < O.valuation d := by
    have hγ : O.valuation (p.1 0) * O.valuation e ≠ 0 :=
      mul_ne_zero ((map_ne_zero O.valuation).mpr (hnz p (hsub hp)))
        ((map_ne_zero O.valuation).mpr he0)
    have hsmall : O.valuation (p.1 0 - c a p.2) < O.valuation (p.1 0) * O.valuation e :=
      (sameClass_iff hγ).mp hcol.2
    have hlt : O.valuation (p.1 0) * O.valuation e < O.valuation d :=
      (hap (Fin.cons (p.1 0) a, p.2) (hsub hp)).1
    have hs : (U.lift p).1 0 = (p.1 0 - c a p.2) + c a p.2 * e := by
      simp only [Centripetal.lift, show U.coord = 0 from rfl, Function.update_self, ite_eq_left hcol,
        show U.focus p = c a p.2 from rfl, show U.liftPoint = e from rfl]
      ring
    rw [hs]
    apply (O.valuation.map_add _ _).trans_lt
    rw [map_mul, hval p hp hcol.1]
    exact max_lt (hsmall.trans hlt) hlt
  refine ⟨J', .congr (.centripetal G U hU
    (hdef.restrictLocus (headFiber_mixedPred hB a)) hU.domain trivial hdesc hmask)
    heq (fun p hp => congrArg J' (heq hp).symm), ?_⟩
  rintro _ ⟨p, hp, rfl⟩ hnot
  change 0 ∉ J' (f' p) at hnot
  change O.valuation ((f' p).1 0) < O.valuation d
  rw [← heq hp, hmask p hp] at hnot
  rw [← heq hp]
  by_cases hcol : U.Collapsed p
  · exact hcolLow p hp hcol
  · have hlow := hLow p hp (by simpa only [hcol, ite_false] using hnot)
    have hoff : ¬ U.InLocus p := fun hl => (not_lt_of_ge (hhigh p hp hl)) hlow
    simpa only [Centripetal.lift, show U.coord = 0 from rfl, Function.update_self,
      hcol, hoff, ite_false, sub_zero] using hlow


private theorem exists_descendingPreparedHead (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {d : K} (hd : d ∈ S.carrier .vf) (hd0 : d ≠ 0) :
    ∀ (M : ℕ) {r : ℕ} (A B : Set (Pt (n + 1) r)) (ρ : K)
      (c : Fin M → (Fin n → K) → (Fin r → RV0 O) → K),
      B ⊆ A → IsProperInvariant O A → IsProperInvariant O B →
      MixedPred S (fun v t => (v, t) ∈ A) → MixedPred S (fun v t => (v, t) ∈ B) →
      ρ ∈ S.carrier .vf → ρ ≠ 0 → O.valuation ρ ≤ O.valuation d →
      (∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ) (vfFiber A t)) →
      (∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ) (vfFiber B t)) →
      (∀ p ∈ A, O.valuation ρ ≤ O.valuation (p.1 0)) →
      (∀ a, rvHull O (headFiber A a) = headFiber A a) →
      (∀ j, HeadFocusGraph (S := S) (c j)) →
      (∀ j t, ContinuousOn (fun a => c j a t) ((fun v => v ∘ Fin.succ) '' vfFiber A t)) →
      (∀ a, IsCenterPullback (0 : Fin 1) d (fun j p => c j a p.2) (headFiber B a)) →
      ∃ (s : ℕ) (f : Pt (n + 1) r → Pt (n + 1) s), Nonempty (DescendingPreparedHead (d := d) S B f) := by
  classical
  have hF := I.section2.terms
  obtain ⟨u, hu0, hu⟩ := I.section2.nontrivial
  have nonzero {x ρ : K} (hρ : ρ ≠ 0) (hx : O.valuation ρ ≤ O.valuation x) : x ≠ 0 :=
    (map_ne_zero O.valuation).mp ((zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hρ)).trans_le hx).ne'
  intro M
  induction M with
  | zero =>
    intro r A B ρ c hBA hAp hBp hA hB hρ hρ0 hρd hAi hBi hlo hH hc hcc hPB
    have hρv := (map_ne_zero O.valuation).mpr hρ0
    have hBLo : ∀ p ∈ B, O.valuation ρ ≤ O.valuation (p.1 0) := fun p hp => hlo p (hBA hp)
    refine ⟨1 + r, regularizeHead O, ⟨Fin.natAdd 1, Fin.castAdd r (0 : Fin 1),
      fun p _ => ⟨rfl, funext (regularizeHead_old p)⟩, fun p _ => (regularizeHead_lead p).symm,
      isProperInvariant_regularizeHead_image hBp hρv hBLo, ?_, ?_,
      regularizeHead_continuousOn_fiber hu0 hu (fun p hp => nonzero hρ0 (hBLo p hp)),
      Fin.natAdd_injective r 1, ?_, ?_⟩⟩
    · intro a
      rw [headFiber_regularizeHead_image]
      exact rvHull_regularize (Subset.antisymm ((isCenterPullback_zero_iff 0 d _ _).mp (hPB a))
        (subset_rvHull O _))
    · exact regularize_head_graphOn hB
    · rintro ⟨j, hj⟩
      have hj' := congrArg Fin.val hj
      simp at hj'
    · intro a J hJ
      rw [show headFiberMap (regularizeHead O) a = Section4.regularize O from funext (regularizeHead_unary a)]
      exact descendingRegularize hBp hρv hBLo a J hJ
  | succ M ih =>
    intro r A B ρ c hBA hAp hBp hA hB hρ hρ0 hρd hAi hBi hlo hH hc hcc hPB
    let R := regularizeHead (n := n) (r := r) O
    let A₀ := R '' A
    let B₀ := R '' B
    let c₀ (j : Fin (M + 1)) (a : Fin n → K) (t : Fin (1 + r) → RV0 O) := c j a (t ∘ Fin.natAdd 1)
    have hBA₀ : B₀ ⊆ A₀ := image_mono hBA
    have hρv := (map_ne_zero O.valuation).mpr hρ0
    have hBLo : ∀ p ∈ B, O.valuation ρ ≤ O.valuation (p.1 0) := fun p hp => hlo p (hBA hp)
    have hA₀p := isProperInvariant_regularizeHead_image hAp hρv hlo
    have hB₀p := isProperInvariant_regularizeHead_image hBp hρv hBLo
    have hgra : MixedPred S (GraphOn A R) := regularize_head_graphOn hA
    have hgrb : MixedPred S (GraphOn B R) := regularize_head_graphOn hB
    have hA₀ := mixedPred_image hgra
    have hB₀ := mixedPred_image hgrb
    have hA₀i := isInvariant_regularizeHead_image hρv hAi hlo hρv le_rfl le_rfl
    have hB₀i := isInvariant_regularizeHead_image hρv hBi hBLo hρv le_rfl le_rfl
    have hlo₀ : ∀ p ∈ A₀, O.valuation ρ ≤ O.valuation (p.1 0) := by
      rintro _ ⟨p, hp, rfl⟩
      exact hlo p hp
    have hreg : ∀ p ∈ A₀, p.2 (Fin.castAdd r (0 : Fin 1)) = rv O (p.1 0) := by
      rintro _ ⟨p, _, rfl⟩
      exact regularizeHead_lead p
    have hc₀ (j) : HeadFocusGraph (S := S) (c₀ j) := (hc j).comap id (Fin.natAdd 1)
    have hcc₀ (j) (t : Fin (1 + r) → RV0 O) : ContinuousOn (fun a => c₀ j a t)
        ((fun v => v ∘ Fin.succ) '' vfFiber A₀ t) := by
      apply (hcc j (t ∘ Fin.natAdd 1)).mono
      rintro a ⟨_, ⟨p, hp, eq⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have ht : (R p).2 ∘ Fin.natAdd 1 = p.2 := funext (regularizeHead_old p)
      exact ⟨p.1, ht.symm ▸ hp, rfl⟩
    let C₀ (p : Pt (n + 1) (1 + r)) := c₀ 0 (p.1 ∘ Fin.succ) p.2
    have hfocus : IntegrationTCVF.Section4.CenterGraph (S := S) C₀ :=
      ((hc₀ 0).comap (Sum.map Fin.succ id) id).congr fun _ _ => Iff.rfl
    have hcont (t) : ContinuousOn (fun v : Fin (n + 1) → K => c₀ 0 (v ∘ Fin.succ) t) (vfFiber A₀ t) :=
      (hcc₀ 0 t).comp (continuous_pi fun j => continuous_apply j.succ).continuousOn
        (mapsTo_image _ _)
    obtain ⟨α, hα, hα0, hαρ, hcov⟩ := IntegrationTCVF.Section4.exists_center_radius I pts hρ hρ0
      (c := C₀) hA₀ hA₀p hA₀i hfocus hcont
    obtain ⟨e, he, he0, he1, hap⟩ := IntegrationTCVF.Section4.exists_center_aperture I pts
      (k := (0 : Fin (n + 1))) hd hd0 hρ hρ0 hA₀ hA₀p.bounded
    obtain ⟨β, hβ, hβ0, hβα, hβe⟩ := IntegrationTCVF.Section4.exists_center_image_radius pts hF hα hα0 hρ hρ0 he he0
    let T := headCenterLift O (c₀ 0) d e
    let A₁ := T '' A₀
    let B₁ := T '' B₀
    have hβαρ := hβα.trans hαρ
    have hβv := (map_ne_zero O.valuation).mpr hβ0
    have hCova p (hp : p ∈ A₀) a (ha : (Fin.cons (p.1 0) a, p.2) ∈ A₀)
        (h : ∀ i : Fin n, O.valuation (a i - p.1 i.succ) < O.valuation α) :
        O.valuation (c₀ 0 a p.2 - c₀ 0 (p.1 ∘ Fin.succ) p.2) < O.valuation ρ := by
      apply (sameClass_iff hρv).mp
      apply SameClass.symm (hcov p hp (Fin.cons (p.1 0) a) ha ?_)
      exact fun i => Fin.cases (by simpa using zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hα0)) h i
    have hAi₁ := isInvariant_headCenterLift_image (A := A₀) Subset.rfl hρv hβv hαρ hρd hβα hβe he1
      hA₀i hA₀i hlo₀ hCova
    have hBi₁ := isInvariant_headCenterLift_image hBA₀ hρv hβv hαρ hρd hβα hβe he1
      hA₀i hB₀i hlo₀ hCova
    have hAp₁ := isProperInvariant_headCenterLift_image hA₀p he1 hreg ⟨_, hβv, hAi₁⟩
    have hBp₁ := isProperInvariant_headCenterLift_image hB₀p he1 (fun p hp => hreg p (hBA₀ hp))
      ⟨_, hβv, hBi₁⟩
    have hga : MixedPred S (GraphOn A₀ T) := headCenterLift_graph hF (hc₀ 0) hd he hA₀
    have hgb : MixedPred S (GraphOn B₀ T) := headCenterLift_graph hF (hc₀ 0) hd he hB₀
    have hlo₁ : ∀ p ∈ A₁, O.valuation β ≤ O.valuation (p.1 0) := by
      rintro _ ⟨p, hp, rfl⟩
      exact hβe.trans (headCenterLift_lower he1 (hreg p hp) (hlo₀ p hp))
    have hs₁ a := headCenterLift_on_headFiber hF hBA₀ hA₀ hB₀ hA₀p hd hρ hα he hd0 hρ0 hα0 he0
      hαρ he1 hA₀i hB₀i hlo₀ hap hreg hc₀ a
      (by rw [headFiber_regularizeHead_image]; exact rvHull_regularize (hH a))
      (regularize_head_centerPullback c hPB a)
    obtain ⟨s, g, ⟨H⟩⟩ := ih A₁ B₁ β (headCenterTransport c₀ d e) (image_mono hBA₀) hAp₁ hBp₁
      (mixedPred_image hga) (mixedPred_image hgb) hβ hβ0 (hβαρ.trans hρd) hAi₁ hBi₁ hlo₁
      (fun a => (hs₁ a).2.1) (headCenterTransport_graph hF hc₀ hd he)
      (fun j t => continuousOn_headCenter_transport hu0 hu hd0 (hcc₀ j.succ) (hcc₀ 0) t)
      (fun a => (hs₁ a).2.2)
    have hcomp : ((g ∘ T) ∘ R) '' B = g '' B₁ := by simp only [Set.image_comp, B₁, B₀]
    refine ⟨s, (g ∘ T) ∘ R, ⟨H.old ∘ Fin.castSucc ∘ Fin.natAdd 1, H.lead, ?_, ?_, hcomp.symm ▸ H.proper,
      hcomp.symm ▸ H.full, mixedPred_graph_comp hgrb (mixedPred_graph_comp hgb H.graph),
      head_fiber_components_comp
        (regularizeHead_continuousOn_fiber hu0 hu (fun p hp => nonzero hρ0 (hBLo p hp)))
        (head_fiber_components_comp (headCenterLift_continuousOn_fiber hu0 hu hd0 he0
          (fun p hp => nonzero hρ0 (hlo₀ p (hBA₀ hp))) (fun t => (hcc₀ 0 t).mono (image_mono
            (fun _ hp => hBA₀ hp)))) H.continuous),
      H.old_injective.comp (Fin.castSucc_injective _ |>.comp (Fin.natAdd_injective r 1)),
      ?_, ?_⟩⟩
    · intro p hp
      obtain ⟨ht, ho⟩ := H.keep (T (R p)) (mem_image_of_mem T (mem_image_of_mem R hp))
      refine ⟨ht.trans (headCenterLift_keeps (c₀ 0) d e (R p)).1, funext fun j => ?_⟩
      exact (congrFun ho _).trans ((congrFun (headCenterLift_keeps (c₀ 0) d e (R p)).2 _).trans
        (regularizeHead_old p j))
    · exact fun p hp => H.leadingTerm (T (R p)) (mem_image_of_mem T (mem_image_of_mem R hp))
    · rintro ⟨i, hi⟩
      exact H.lead_fresh ⟨(Fin.natAdd 1 i).castSucc, hi⟩
    · intro a J hJ
      obtain ⟨l, J₀, hR, hl₀⟩ := descendingRegularize (S := S) hBp hρv hBLo a J hJ
      have heR : headFiber B₀ a = Section4.regularize O '' headFiber B a :=
        headFiber_regularizeHead_image a
      obtain ⟨J₁, hT, hl₁⟩ := descendingCenterLift hF hBA₀ hA₀ hB₀ hA₀p hd hρ hα he
        hρ0 hα0 he0 hαρ he1 hA₀i hB₀i hlo₀ hap hreg (hc₀ 0) a J₀ (heR.symm ▸ hl₀)
      have heT : headFiber B₁ a = headFiberMap T a '' headFiber B₀ a :=
        headFiber_image_of_keep (fun p _ => (headCenterLift_keeps (c₀ 0) d e p).1) a
      obtain ⟨m, J₂, hg, hl₂⟩ := H.descends a J₁ (heT.symm ▸ hl₁)
      have hc₁ := hR.comp (heR ▸ hT)
      have he₁ : (headFiberMap T a ∘ Section4.regularize O) '' headFiber B a = headFiber B₁ a := by
        rw [Set.image_comp, ← heR, heT]
      have hchain := hc₁.comp (he₁.symm ▸ hg)
      have hEq : EqOn (headFiberMap g a ∘ (headFiberMap T a ∘ Section4.regularize O))
          (headFiberMap ((g ∘ T) ∘ R) a) (headFiber B a) := by
        intro p hp
        have hTR := headFiberMap_comp_of_keep (D := B)
          (f := R) (g := g ∘ T) (fun _ _ => rfl) a hp
        have hp' : Section4.regularize O p ∈ headFiber B₀ a :=
          heR.symm ▸ mem_image_of_mem (Section4.regularize O) hp
        have hGT := headFiberMap_comp_of_keep (D := B₀)
          (f := T) (g := g) (fun p _ => (headCenterLift_keeps (c₀ 0) d e p).1) a hp'
        have hr : headFiberMap R a p = Section4.regularize O p := regularizeHead_unary a p
        simp only [Function.comp_apply] at hTR hGT ⊢
        rw [hr] at hTR
        exact hGT.trans hTR
      refine ⟨l + 1 + m, J₂, hchain.congr hEq (fun _ hp => congrArg J₂ (hEq hp).symm), ?_⟩
      rw [← hEq.image_eq, Set.image_comp, he₁]
      exact hl₂

private def tagSlice {q : ℕ} (D : Set (Pt 1 r)) (e : Fin q → Fin r)
    (t : Fin q → RV0 O) : Set (Pt 1 r) :=
  {p ∈ D | p.2 ∘ e = t}

private theorem special_retains {B : SortedSubstructure M₀} {ℓ : ℕ}
    {D : Set (Pt 1 r)} {f : Pt 1 r → Pt 1 s} (h : IsSpecialCovariantOfLength B .proper ℓ D f) :
    ∃ e : Fin r → Fin s, ∀ p ∈ D, (f p).2 ∘ e = p.2 := by
  induction h with
  | id D _ => exact ⟨id, fun _ _ => rfl⟩
  | regularize D _ =>
    exact ⟨Fin.natAdd 1, fun p _ => funext fun i => Fin.append_right _ _ i⟩
  | centripetal D T _ _ _ =>
    refine ⟨Fin.castSucc, fun p _ => funext fun j => ?_⟩
    simp only [Function.comp_apply, Centripetal.lift, Fin.snoc_castSucc]
  | comp _ _ ihf ihg =>
    obtain ⟨e, he⟩ := ihf
    obtain ⟨j, hj⟩ := ihg
    exact ⟨j ∘ e, fun p hp => (congrArg (· ∘ e) (hj _ (mem_image_of_mem _ hp))).trans (he p hp)⟩
  | congr _ he ih =>
    obtain ⟨e, he'⟩ := ih
    exact ⟨e, fun p hp => he hp ▸ he' p hp⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem image_tagSlice {q : ℕ} {D : Set (Pt 1 r)} {f : Pt 1 r → Pt 1 s}
    {old : Fin r → Fin s} (h : ∀ p ∈ D, (f p).2 ∘ old = p.2)
    (e : Fin q → Fin r) (t : Fin q → RV0 O) :
    f '' tagSlice D e t = tagSlice (f '' D) (old ∘ e) t := by
  ext z
  constructor
  · rintro ⟨p, ⟨hp, ht⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hp, (congrArg (· ∘ e) (h p hp)).trans ht⟩
  · rintro ⟨⟨p, hp, rfl⟩, ht⟩
    exact ⟨p, ⟨hp, (congrArg (· ∘ e) (h p hp)).symm.trans ht⟩, rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem tagSlice_proper {q : ℕ} {D : Set (Pt 1 r)} (hD : IsProperInvariant O D)
    (e : Fin q → Fin r) (t : Fin q → RV0 O) : IsProperInvariant O (tagSlice D e t) := by
  have hs : tagSlice D e t ⊆ D := fun _ hp => hp.1
  obtain ⟨γ, hγ, hi⟩ := hD.radius
  refine hD.subset_bounded hs ⟨γ, hγ, fun u => ?_⟩
  exact isInvariant_iff.mpr fun x y hxy =>
    and_congr ((isInvariant_iff.mp (hi u)) x y hxy) Iff.rfl

private theorem descending_mono_base {C B : SortedSubstructure M₀} {ℓ : ℕ}
    {D : Set (Pt 1 r)} {J : Mask r} {f : Pt 1 r → Pt 1 s} {J' : Mask s}
    (h : Desc C ℓ D J f J') (hbase : ∀ i, C.carrier i ⊆ B.carrier i) :
    Desc B ℓ D J f J' := by
  induction h with
  | id D hD hm => exact .id D hD hm
  | regularize D hD hm => exact .regularize D hD hm
  | centripetal D T hT hdef hD _ hdesc hm =>
    exact .centripetal D T hT
      ⟨hdef.locus.mono hbase, hdef.focus.mono hbase, hdef.radiusOther.mono hbase,
        hdef.radiusFocus.mono hbase, hbase _ hdef.center, hbase _ hdef.liftPoint⟩
      hD trivial hdesc hm
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | congr _ he hm ih => exact .congr ih he hm

/-- At each prefix, a fixed subset of the retained tags still specifies the fiber.
Consequently any polydisc meeting the slice has the same points in the slice as in the
ambient domain. -/
private theorem descending_tagSlice {B : SortedSubstructure M₀} {ℓ q : ℕ} {D : Set (Pt 1 r)}
    {J : Mask r} {f : Pt 1 r → Pt 1 s} {J' : Mask s} (h : Desc B ℓ D J f J')
    (I : CovarianceInputs (L := L) O P F) (e : Fin q → Fin r) (t : Fin q → RV0 O)
    (hD : MixedPred B (fun v u => (v, u) ∈ D)) (ht : ∀ i, t i ∈ B.carrier .rv) :
    Desc B ℓ (tagSlice D e t) J f J' := by
  apply h.restrict (fun _ hp => hp.1)
  · intro m w g hg
    obtain ⟨old, hold⟩ := special_retains hg
    rw [image_tagSlice hold]
    have hD := hg.domain
    obtain ⟨hD', hdb⟩ := IsSpecialCovariant.isProperInvariant_image I ⟨m, hg⟩ hD.1 hD.2.1
    have hs : tagSlice (g '' D) (old ∘ e) t ⊆ g '' D := fun _ hp => hp.1
    exact ⟨tagSlice_proper hD' _ _,
      isDoublyBoundedVF_mono hdb (image_mono hs),
      isDoublyBoundedRV_mono hD'.doublyBounded (image_mono hs)⟩
  · intro m w g hg T hT hdef _
    obtain ⟨old, hold⟩ := special_retains hg
    have hslice := image_tagSlice hold e t
    have hs : tagSlice (g '' D) (old ∘ e) t ⊆ g '' D := fun _ hp => hp.1
    have hImg := mixedPred_image (IsSpecialCovariant.mixedPred_graph I.section2.terms ⟨m, hg⟩ hD)
    have hdef' : MixedPred B (fun v u => (v, u) ∈ tagSlice (g '' D) (old ∘ e) t) :=
      (hImg.and (MixedPred.iInter fun i => mixedPred_rv_eq_param ((old ∘ e) i) (t i) (ht i))).congr
        fun _ _ => and_congr_right fun _ => ⟨funext, congrFun⟩
    rw [hslice]
    refine ⟨hT.restrictLocus hs ?_ (fun _ => ⟨tagSlice_proper hT.domain.1 _ _,
      isDoublyBoundedVF_mono hT.domain.2.1 (image_mono hs)⟩), hdef.restrictLocus hdef', trivial⟩
    intro u hu hmem
    obtain ⟨p, hp, he⟩ := hmem
    have huTag : u.2 ∘ (old ∘ e) = t := (congrArg Prod.snd he) ▸ hp.2
    have heq : {v | (v, u.2) ∈ tagSlice (g '' D) (old ∘ e) t ∧ rv O ∘ v = u.1} =
        {v | (v, u.2) ∈ g '' D ∧ rv O ∘ v = u.1} := by
      ext v
      exact and_congr ⟨fun hv => hv.1, fun hv => ⟨hv, huTag⟩⟩ Iff.rfl
    rw [heq]
    exact hT.invariant u hu

private theorem paperProperHead_of_numbered {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S) (pts : BaseVFPoints S) {n k r s : ℕ}
    (A : Fam (n + 1) k) (hA : IsProperInvariant O A.carrier) (src : Fin r ≃ A.tags)
    (f : Pt (n + 1) r → Pt (n + 1) s) (old : Fin r → Fin s) (lead : Fin s)
    (hkeep : ∀ p ∈ numberedFamily A src,
      (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ ∧ (f p).2 ∘ old = p.2)
    (hlead : ∀ p ∈ numberedFamily A src, rv O ((f p).1 0) = (f p).2 lead)
    (hfull : ∀ p ∈ f '' numberedFamily A src, ∀ x : K, rv O x = p.2 lead →
      (Fin.cons x (p.1 ∘ Fin.succ), p.2) ∈ f '' numberedFamily A src)
    (hgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn (numberedFamily A src) f))
    (hcont : ∀ u v, ContinuousOn (fiberMap f u) (fiberDom (numberedFamily A src) f u v))
    (hcov : IsProperCovariant (L := L) O P (numberedFamily A src) f)
    (hold : Function.Injective old) (hfresh : lead ∉ Set.range old)
    (hinj : InjOn f (numberedFamily A src))
    (hcert : ∀ b t, IsPaperProperSpecialCovariant (paperMixedBase S b t) (fun _ _ => True)
      (paperFiberSource A src b t) (headFiberMap f b)) :
    ∃ H : PaperProperHead A, H.IsProperFibered := by
  let D := numberedFamily A src
  let W := f '' D
  let proj (p : Pt (n + 1) s) := (p.1 ∘ Fin.succ, p.2)
  let C := proj '' W
  let sel : Fin (k + 1) → Fin s := Fin.lastCases lead (old ∘ src.symm ∘ A.select)
  have hC : MixedPred (O := O) (J := L) (P := P) S (fun a t => (a, t) ∈ C) := by
    let ix : Fin (n + 1) → Fin n ⊕ Unit := Fin.cases (.inr ()) Sum.inl
    have hW := mixedPred_image hgraph
    refine ((hW.comap ix id).exists_vf (Y := Unit)).congr fun a t => ?_
    have he (x : Unit → K) : Sum.elim a x ∘ ix = Fin.cons (x ()) a := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    constructor
    · rintro ⟨x, hx⟩
      rw [he] at hx
      exact ⟨(Fin.cons (x ()) a, t), hx, Prod.ext (Fin.cons_comp_succ (x ()) a) rfl⟩
    · rintro ⟨⟨b, u⟩, hb, hb'⟩
      have ha : b ∘ Fin.succ = a := congrArg Prod.fst hb'
      have ht : u = t := congrArg Prod.snd hb'
      refine ⟨fun _ => b 0, ?_⟩
      rw [he]
      change (Fin.cons (b 0) a, t) ∈ W
      rw [← ha, show Fin.cons (b 0) (b ∘ Fin.succ) = b from Fin.cons_self_tail b, ← ht]
      exact hb
  have hsel (p : Pt (n + 1) s) (v : Fin (k + 1) → RV0 O) (hv : p.2 ∘ sel = v)
      (j : Fin k) : p.2 (old (src.symm (A.select j))) = v j.castSucc := by
    simpa only [Function.comp_apply, sel, Fin.lastCases_castSucc] using congrFun hv j.castSucc
  let front : Fin (n + 1) → Fin (n + 1 + k) := Fin.castAdd k
  let back : Fin k → Fin (n + 1 + k) := Fin.natAdd (n + 1)
  let Dplus : Set (Pt (n + 1 + k) r) :=
    {p | (p.1 ∘ front, p.2) ∈ D ∧ ∀ j, rv O (p.1 (back j)) = p.2 (src.symm (A.select j))}
  let fplus (p : Pt (n + 1 + k) r) : Pt (n + 1 + k) s :=
    let y := f (p.1 ∘ front, p.2)
    (Fin.append y.1 (p.1 ∘ back), y.2)
  have hDplus : MixedPred (O := O) (J := L) (P := P) S (fun a t => (a, t) ∈ Dplus) := by
    refine (((mixedPred_graph_domain hgraph).comap front id).and
      (MixedPred.iInter fun j => mixedPred_rv_eq (S := S) (back j) (src.symm (A.select j)))).congr
      fun _ _ => ?_
    exact and_congr_right fun _ => forall_congr' fun _ => eq_comm
  have hGplus : MixedPred (O := O) (J := L) (P := P) S (GraphOn Dplus fplus) := by
    have hgf : MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1 + k) ⊕ Fin (n + 1 + k))
        (R := Fin r ⊕ Fin s) (fun a t => (a ∘ Sum.inl ∘ front, t ∘ Sum.inl) ∈ D ∧
          f (a ∘ Sum.inl ∘ front, t ∘ Sum.inl) = (a ∘ Sum.inr ∘ front, t ∘ Sum.inr)) :=
      (hgraph.comap (Sum.map front front) id).congr fun _ _ => Iff.rfl
    refine (((hDplus.comap Sum.inl Sum.inl).and hgf).and
      (MixedPred.iInter fun j => MixedPred.eq_vf (Sum.inl (back j)) (Sum.inr (back j)))).congr
      fun a t => ?_
    constructor
    · rintro ⟨⟨hp, _, hq⟩, hr⟩
      have hs : (f (a ∘ Sum.inl ∘ front, t ∘ Sum.inl)).2 = t ∘ Sum.inr := congrArg Prod.snd hq
      refine ⟨hp, Prod.ext (funext fun i => ?_) hs⟩
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [fplus, front, Fin.append_left, Function.comp_apply, Function.comp_assoc] using
          congrFun (congrArg Prod.fst hq) j
      · simpa only [fplus, back, Fin.append_right, Function.comp_apply] using hr j
    · rintro ⟨hp, hq⟩
      have hs : (fplus (a ∘ Sum.inl, t ∘ Sum.inl)).2 = t ∘ Sum.inr := congrArg Prod.snd hq
      refine ⟨⟨hp, hp.1, Prod.ext (funext fun j => ?_) hs⟩, fun j => ?_⟩
      · simpa only [fplus, front, Fin.append_left, Function.comp_apply, Function.comp_assoc] using
          congrFun (congrArg Prod.fst hq) (front j)
      · simpa only [fplus, back, Fin.append_right, Function.comp_apply] using
          congrFun (congrArg Prod.fst hq) (back j)
  have hfplus : InjOn fplus Dplus := by
    intro p hp q hq he
    have hs : (fplus p).2 = (fplus q).2 := congrArg Prod.snd he
    have hfront : f (p.1 ∘ front, p.2) = f (q.1 ∘ front, q.2) :=
      Prod.ext (funext fun i => by
        simpa only [fplus, front, Fin.append_left] using congrFun (congrArg Prod.fst he) (front i))
        hs
    have h := hinj hp.1 hq.1 hfront
    have ht : p.2 = q.2 := congrArg (fun z : Pt (n + 1) r => z.2) h
    refine Prod.ext (funext fun i => Fin.addCases (fun j => congrFun (congrArg Prod.fst h) j)
      (fun j => ?_) i) ht
    simpa only [fplus, back, Fin.append_right, Function.comp_apply] using
      congrFun (congrArg Prod.fst he) (back j)
  have hfinplus (b : Fin (n + 1 + k) → K) : {t | (b, t) ∈ Dplus}.Finite := by
    refine ((A.finiteFibers (b ∘ front) (rv O ∘ b ∘ back)).image (fun t => t ∘ src)).subset ?_
    intro t ht
    refine ⟨t ∘ src.symm, ⟨ht.1, funext fun j => (ht.2 j).symm⟩, funext fun j => ?_⟩
    exact congrArg t (src.symm_apply_apply j)
  have hfimage := prepFiniteFibers_image I Pin hGplus hfplus hfinplus
  have hfinite (a : Fin n → K) (v : Fin (k + 1) → RV0 O) :
      {t | (a, t) ∈ C ∧ t ∘ sel = v}.Finite := by
    obtain ⟨x, hx⟩ := rv_surjective O (v (Fin.last k))
    choose w hw using fun j : Fin k => rv_surjective O (v j.castSucc)
    refine (hfimage (Fin.append (Fin.cons x a) w)).subset ?_
    intro t ht
    obtain ⟨p, hp, he⟩ := ht.1
    have htail : p.1 ∘ Fin.succ = a := congrArg Prod.fst he
    have htag : p.2 = t := congrArg Prod.snd he
    have htlead : t lead = v (Fin.last k) := by
      simpa only [Function.comp_apply, sel, Fin.lastCases_last] using congrFun ht.2 (Fin.last k)
    obtain ⟨q, hq, hq'⟩ := hfull p hp x (hx.trans (htlead.symm.trans (congrArg (· lead) htag).symm))
    rw [htail, htag] at hq'
    let qplus : Pt (n + 1 + k) r := (Fin.append q.1 w, q.2)
    have hfront : qplus.1 ∘ front = q.1 := funext fun j => Fin.append_left _ _ j
    have hback : qplus.1 ∘ back = w := funext fun j => Fin.append_right _ _ j
    refine ⟨qplus, ⟨?_, fun j => ?_⟩, ?_⟩
    · simpa only [hfront] using hq
    · have hqtag : (f q).2 = t := congrArg Prod.snd hq'
      have hh := congrFun (hkeep q hq).2 (src.symm (A.select j))
      have hv : t (old (src.symm (A.select j))) = v j.castSucc := hsel (Fin.cons x a, t) v ht.2 j
      change rv O ((qplus.1 ∘ back) j) = q.2 (src.symm (A.select j))
      rw [hback, hw, ← hv, ← hqtag]
      exact hh
    · change (Fin.append (f (qplus.1 ∘ front, q.2)).1 (qplus.1 ∘ back),
        (f (qplus.1 ∘ front, q.2)).2) = _
      rw [hfront, hback, hq']
  let B : Fam n (k + 1) := ⟨Fin s, inferInstance, sel, C, hC.to_set, hfinite⟩
  let g (p : PreparationPoint O (Fin (n + 1)) A.tags) : PreparationPoint O (Fin (n + 1)) B.tags := f (p.1, p.2 ∘ src)
  have hnumber : numberedMap src (Equiv.refl (Fin s)) g = f := by
    funext p
    have ht : (p.2 ∘ src.symm) ∘ src = p.2 := funext fun j =>
      congrArg p.2 (src.symm_apply_apply j)
    simp [numberedMap, g, ht]
  have hD₀ (p : PreparationPoint O (Fin (n + 1)) A.tags) (hp : p ∈ A.carrier) : (p.1, p.2 ∘ src) ∈ D := by
    change (p.1, (p.2 ∘ src) ∘ src.symm) ∈ A.carrier
    rwa [show (p.2 ∘ src) ∘ src.symm = p.2 from funext fun j => congrArg p.2 (src.apply_symm_apply j)]
  have hgW : g '' A.carrier = W := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hD₀ p hp, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨(p.1, p.2 ∘ src.symm), hp, ?_⟩
      change f (p.1, (p.2 ∘ src.symm) ∘ src) = f p
      rw [show (p.2 ∘ src.symm) ∘ src = p.2 from funext fun j => congrArg p.2 (src.symm_apply_apply j)]
  have hlast : B.select (Fin.last k) = lead := by simp [B, sel]
  have hgimage : g '' A.carrier =
      {q | (q.1 ∘ Fin.succ, q.2) ∈ B.carrier ∧ rv O (q.1 0) = q.2 lead} := by
    rw [hgW]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨⟨f p, mem_image_of_mem f hp, rfl⟩, hlead p hp⟩
    · rintro p ⟨⟨q, hq, hq'⟩, hp⟩
      have htail : q.1 ∘ Fin.succ = p.1 ∘ Fin.succ := congrArg Prod.fst hq'
      have htag : q.2 = p.2 := congrArg (fun x : Pt n s => x.2) hq'
      rw [← htag] at hp
      simpa only [htail, htag, show Fin.cons (p.1 0) (p.1 ∘ Fin.succ) = p.1 from Fin.cons_self_tail p.1,
        Prod.eta] using hfull q hq (p.1 0) hp
  have hpres (b : Fin n → K) (t : A.tags → RV0 O) :
      PaperFiberPresentation A src b t g (headFiberMap f b) := by
    let U := paperFiberSource A src b t
    let G := headFiberMap f b
    let code (a : Unit ⊕ Fin s → RV0 O) : B.tags → RV0 O := a ∘ Sum.inr
    have hrecover (p : Pt 1 r) (hp : p ∈ U) :
        g (Fin.cons (p.1 0) b, t) =
          (Fin.cons ((G p).1 0) b, code (paperRawLabels (G p))) := by
      have hpin : p.2 = t ∘ src := hp.1
      have hp' : (Fin.cons (p.1 0) b, p.2) ∈ D := hpin.symm ▸ hD₀ _ hp.2
      have he := (hkeep _ hp').1
      rw [Fin.cons_comp_succ] at he
      simp only [G, headFiberMap, g, ← hpin]
      exact Prod.ext ((Fin.cons_self_tail _).symm.trans (congrArg (Fin.cons _) he)) rfl
    have hrv (p : Pt 1 r) (hp : p ∈ U) :
        rv O ((G p).1 0) = code (paperRawLabels (G p)) lead := by
      have hx := mem_image_of_mem g hp.2
      rw [hgimage, hrecover p hp] at hx
      simpa only [Fin.cons_zero] using hx.2
    refine ⟨code, ?_, ?_, hrecover⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ he
      funext i
      cases i with
      | inl i => exact (hrv p hp).trans ((congrFun he _).trans (hrv q hq).symm)
      | inr j => exact congrFun he j
    · have hG : MixedPred (O := O) (J := L) (P := P) (paperMixedBase S b t)
          (GraphOn U G) := (hcert b t).mixedPred_graph I.section2.terms
        (paperFiberSource_mixedPred A src b t)
      have hW := paperRawLabels_isRVSet (O := O) (L := L) (P := P) (mixedPred_image hG)
      apply IntegrationTCVF.Section4.isRVSet_of_mixedPred (S := paperMixedBase S b t)
      refine ((IntegrationTCVF.Section4.mixedPred_of_isRVSet (I := Empty) hW Sum.inl).and
        (MixedPred.iInter fun j : Fin s =>
          MixedPred.eq_rv (Sum.inl (Sum.inr j)) (Sum.inr j))).congr fun _ _ => ?_
      exact and_congr_right fun _ => ⟨funext, fun h j => congrFun h j⟩
  let H : PaperProperHead A := {
    target := B
    lift := g
    old := ⟨old ∘ src.symm, hold.comp src.symm.injective⟩
    lead := lead
    fresh := by
      rintro ⟨i, hi⟩
      exact hfresh ⟨src.symm i, hi⟩
    oldSel := fun j => by simp [B, sel]
    newSel := hlast
    keepTail := fun p hp => (hkeep _ (hD₀ p hp)).1
    keepOld := fun p hp => funext fun j =>
      (congrFun (hkeep _ (hD₀ p hp)).2 (src.symm j)).trans (congrArg p.2 (src.apply_symm_apply j))
    srcArity := r
    dstArity := s
    src := src
    dst := Equiv.refl _
    sourceProper := hA
    covariant := hnumber.symm ▸ (isProperCovariantOver_iff_isProperCovariant I pts hgraph hcont).mpr hcov
    continuous := hnumber.symm ▸ hcont
    image := hgimage
    special := fun b t _ => ⟨s, headFiberMap f b, .proper, hcert b t, hpres b t⟩ }
  exact ⟨H, fun b t _ => ⟨s, headFiberMap f b, hcert b t, hpres b t⟩⟩

/-- The unit RV tag records the sole piece of the preparation partition. -/
private def appendPiece (p : Pt n r) : Pt n (r + 1) := (p.1, Fin.snoc p.2 (rv O 1))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem invariant_appendPiece {D : Set (Pt n r)} {γ : O.ValueGroup}
    (hγ : γ ≠ 0) (hi : ∀ t, IsInvariant O (fun _ : Fin n => γ) (vfFiber D t)) :
    ∀ t, IsInvariant O (fun _ : Fin n => γ) (vfFiber (appendPiece '' D) t) := by
  intro t
  refine (isInvariant_const_iff hγ).mpr ?_
  rintro x ⟨p, hp, he⟩ y hxy
  have hx : p.1 = x := congrArg Prod.fst he
  have ht : Fin.snoc p.2 (rv O 1) = t := congrArg Prod.snd he
  exact ⟨(y, p.2), (isInvariant_const_iff hγ).mp (hi p.2) x (hx ▸ hp) hxy, Prod.ext rfl ht⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem proper_appendPiece {D : Set (Pt n r)} (hD : IsProperInvariant O D) :
    IsProperInvariant O (appendPiece '' D) := by
  obtain ⟨γ, hγ, hi⟩ := hD.radius
  obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedRV_iff _).mp hD.doublyBounded
  have hδ' : 0 < min δ 1 := lt_min (zero_lt_iff.mpr hδ) zero_lt_one
  refine ⟨?_, (isDoublyBoundedRV_iff _).mpr ⟨min δ 1, hδ'.ne', ?_⟩,
    γ, hγ, invariant_appendPiece hγ hi⟩
  · rw [image_image]
    change IsBoundedVF O (Prod.fst '' D)
    exact hD.bounded
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simpa only [appendPiece, Fin.snoc_last, unsignedValue_rv, map_one] using
        And.intro (min_le_right δ (1 : O.ValueGroup)) ((one_le_inv₀ hδ').mpr (min_le_right _ _))
    · obtain ⟨hl, hu⟩ := hb p.2 ⟨p, hp, rfl⟩ l
      simpa only [appendPiece, Fin.snoc_castSucc] using
        And.intro ((min_le_left δ 1).trans hl) (hu.trans (inv_anti₀ hδ' (min_le_left _ _)))

private theorem mixedPred_appendPiece {D : Set (Pt n r)}
    (hD : MixedPred S (fun v t => (v, t) ∈ D)) : MixedPred S (GraphOn D appendPiece) := by
  let R := Fin r ⊕ Fin (r + 1)
  have hone : rv O (1 : K) ∈ S.carrier .rv := by rw [map_one]; exact one_mem_base
  refine (((hD.comap Sum.inl Sum.inl).and
    (MixedPred.iInter fun j : Fin n => MixedPred.eq_vf (Sum.inl j) (Sum.inr j))).and
    ((MixedPred.iInter fun j : Fin r => MixedPred.eq_rv (Sum.inl j) (Sum.inr j.castSucc)).and
    (mixedPred_rv_eq_param (I := Fin n ⊕ Fin n) ((Sum.inr (Fin.last r)) : R) _ hone))).congr
    fun v t => ?_
  change (((v ∘ Sum.inl, t ∘ Sum.inl) ∈ D ∧ (∀ j : Fin n, v (.inl j) = v (.inr j))) ∧
      (∀ j : Fin r, t (.inl j) = t (.inr j.castSucc)) ∧ t (.inr (Fin.last r)) = rv O 1) ↔
    (v ∘ Sum.inl, t ∘ Sum.inl) ∈ D ∧ appendPiece (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)
  constructor
  · rintro ⟨⟨hp, hv⟩, ht, hlast⟩
    refine ⟨hp, Prod.ext (funext hv) (funext fun j => Fin.lastCases ?_ (fun l => ?_) j)⟩
    · simpa only [appendPiece, Fin.snoc_last, Function.comp_apply] using hlast.symm
    · simpa only [appendPiece, Fin.snoc_castSucc, Function.comp_apply] using ht l
  · rintro ⟨hp, he⟩
    refine ⟨⟨hp, congrFun (congrArg Prod.fst he)⟩, fun j => ?_, ?_⟩
    · simpa only [appendPiece, Fin.snoc_castSucc, Function.comp_apply] using congrFun (congrArg Prod.snd he) j.castSucc
    · simpa only [appendPiece, Fin.snoc_last, Function.comp_apply] using (congrFun (congrArg Prod.snd he) (Fin.last r)).symm

private def prepareHead (b : K) : Pt (n + 1) r → Pt (n + 1) (r + 1 + 1) :=
  appendPiece ∘ headBoundedPreparation O b

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem prepareHead_old (b : K) (p : Pt (n + 1) r) :
    (prepareHead b p).2 ∘ (Fin.castSucc ∘ Fin.castAdd 1) = p.2 := by
  funext j
  simpa only [prepareHead, appendPiece, Function.comp_apply, Fin.snoc_castSucc] using
    congrFun (headBoundedPreparation_old b p) j

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem prepareHead_unary (b : K) (a : Fin n → K) (p : Pt 1 r) :
    headFiberMap (prepareHead b) a p = appendPiece (boundedPreparation O b p) :=
  congrArg appendPiece (headBoundedPreparation_unary b a p)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem prepareHead_pullback {D : Set (Pt (n + 1) r)} {M : ℕ}
    {b d : K} (hb0 : b ≠ 0)
    (hbInv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation b) (vfFiber (prepareHead b '' D) t))
    (c : Fin M → (Fin n → K) → K)
    (hdec : ∀ a t x y, (∀ j, truncRV O d (x - c j a) = truncRV O d (y - c j a)) →
      ((Fin.cons x a, t) ∈ D ↔ (Fin.cons y a, t) ∈ D)) (a : Fin n → K) :
    IsCenterPullback 0 d (fun j _ => c j a) (headFiber (prepareHead b '' D) a) := by
  have hkeep : ∀ p ∈ D, (prepareHead b p).1 ∘ Fin.succ = p.1 ∘ Fin.succ :=
    fun p _ => headBoundedPreparation_tail b p
  have himage := headFiber_image_of_keep hkeep a
  intro x hx y he hl
  obtain ⟨p, hp, rfl⟩ := himage ▸ hx
  rw [prepareHead_unary] at he hl
  let z := appendPiece (boundedPreparation O b p)
  have hz : z ∈ headFiber (prepareHead b '' D) a :=
    himage.symm ▸ ⟨p, hp, prepareHead_unary b a p⟩
  have ht' := congrArg Prod.snd he
  have ht : y.2 = z.2 := ht'
  have hr : rv O (y.1 0) = rv O (z.1 0) := congrFun (congrArg Prod.fst he) 0
  by_cases hm : O.valuation (p.1 0) < O.valuation b
  · have hv : O.valuation (z.1 0) = O.valuation b := by
      simp only [z, appendPiece, valuation_boundedPreparation, ite_eq_left hm]
    have hz0 : z.1 0 ≠ 0 := by
      apply (map_ne_zero O.valuation).mp
      rw [hv]
      exact (map_ne_zero O.valuation).mpr hb0
    have hclose : O.valuation (y.1 0 - z.1 0) < O.valuation b :=
      hv ▸ (rv_eq_rv_iff_valuation O hz0).mp hr
    rw [show y = (y.1, z.2) from Prod.ext rfl ht]
    exact (isInvariant_const_iff ((map_ne_zero O.valuation).mpr hb0)).mp
      (isInvariant_headFiber hbInv a z.2) z.1 hz
        (mem_openPolydisc.mpr fun i => Fin.eq_zero i ▸ hclose)
  · have hz0 : z.1 0 = p.1 0 := by simp [z, appendPiece, boundedPreparation, hm]
    have hv : O.valuation (y.1 0) = O.valuation (p.1 0) := by
      simpa only [unsignedValue_rv, hz0] using congrArg (unsignedValue O) hr
    have hym : ¬ O.valuation (y.1 0) < O.valuation b := hv ▸ hm
    have hlabels (j : Fin M) : truncRV O d (y.1 0 - c j a) =
        truncRV O d (p.1 0 - c j a) := by
      have hj := hl j
      change truncRV O d (y.1 0 - c j a) = truncRV O d (z.1 0 - c j a) at hj
      simpa only [hz0] using hj
    have hy : (y.1, p.2) ∈ headFiber D a := (hdec _ _ _ _ hlabels).mpr hp
    apply himage.symm ▸ (show y ∈ headFiberMap (prepareHead b) a '' headFiber D a from ?_)
    refine ⟨(y.1, p.2), hy, ?_⟩
    rw [prepareHead_unary]
    apply Prod.ext
    · funext i
      rw [Fin.eq_zero i]
      simp [appendPiece, boundedPreparation, hym]
    · refine Eq.trans ?_ ht.symm
      simp [z, appendPiece, boundedPreparation, Fin.fin_one_eq_zero, hm, hym]

private theorem paperSpecial_prepareHead
    (I : CovarianceInputs (L := L) O P F) {A : Fam (n + 1) k}
    (hA : IsProperInvariant O A.carrier) (src : Fin r ≃ A.tags)
    {b d : K} (hb : b ∈ S.carrier .vf) (hb0 : b ≠ 0) (hbd : O.valuation b < O.valuation d)
    (hInv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation b) (vfFiber (numberedFamily A src) t))
    (hdef : MixedPred S (fun v t => (v, t) ∈ prepareHead b '' numberedFamily A src))
    {g : Pt (n + 1) (r + 1 + 1) → Pt (n + 1) s}
    (H : DescendingPreparedHead (d := d) S (prepareHead b '' numberedFamily A src) g)
    (a : Fin n → K) (t : A.tags → RV0 O) :
    IsPaperProperSpecialCovariant (paperMixedBase S a t) (fun _ _ => True)
      (paperFiberSource A src a t) (headFiberMap (g ∘ prepareHead b) a) := by
  classical
  let D := numberedFamily A src
  let U := paperFiberSource A src a t
  let B := paperMixedBase S a t
  let V := headFiber D a
  let W := headFiber (prepareHead b '' D) a
  let p : Pt 1 r → Pt 1 (r + 1 + 1) := headFiberMap (prepareHead b) a
  let e : Fin r → Fin (r + 1 + 1) := Fin.castSucc ∘ Fin.castAdd 1
  let u := t ∘ src
  have hU : U = tagSlice V id u := by
    ext z
    change z.2 = t ∘ src ∧ (Fin.cons (z.1 0) a, t) ∈ A.carrier ↔
      (Fin.cons (z.1 0) a, z.2 ∘ src.symm) ∈ A.carrier ∧ z.2 = t ∘ src
    constructor
    · rintro ⟨ht, hz⟩
      exact ⟨by simpa [ht, Function.comp_def] using hz, ht⟩
    · rintro ⟨hz, ht⟩
      exact ⟨ht, by simpa [ht, Function.comp_def] using hz⟩
  have hbase := centerBase_subset_paperMixedBase S a t
  have hUb : IsProperInvariant O U := hU.symm ▸
    tagSlice_proper (headFiber_proper (numberedFamily_isProperInvariant A src hA) a) id u
  have hUi (v : Fin r → RV0 O) :
      IsInvariant O (fun _ : Fin 1 => O.valuation b) (vfFiber U v) := by
    rw [hU]
    exact isInvariant_iff.mpr (fun x y hxy =>
      and_congr (isInvariant_iff.mp (isInvariant_headFiber hInv a v) x y hxy) Iff.rfl)
  have hbB : b ∈ B.carrier .vf := hbase _ ⟨SortedTerm.var (.inl ⟨b, hb⟩), rfl⟩
  let Q : ProperPreparationPartition (S := B) U 1 :=
    ⟨fun _ => U, fun _ => b, fun _ => paperFiberSource_mixedPred A src a t,
      fun i j h => (h (Subsingleton.elim i j)).elim, by ext x; simp,
      fun _ => hUb, fun _ => hbB, fun _ => hb0, fun _ => hUi⟩
  have hprep : EqOn (partitionPreparation Q) p U := by
    intro z hz
    change partitionPreparation Q z = headFiberMap (prepareHead b) a z
    rw [partitionPreparation_piece_eq Q (i := 0) hz, prepareHead_unary]
    simp [Q, appendPiece, natRVEmbedding_apply]
  have hkp : ∀ z ∈ D, (prepareHead b z).1 ∘ Fin.succ = z.1 ∘ Fin.succ :=
    fun z _ => headBoundedPreparation_tail b z
  have hW : W = p '' V := headFiber_image_of_keep hkp a
  have hpin : partitionPreparation Q '' U = tagSlice W e u := by
    rw [hprep.image_eq, hU, hW]
    simpa only [Function.comp_id] using
      image_tagSlice (f := p) (old := e) (fun z _ => prepareHead_old b (Fin.cons (z.1 0) a, z.2)) id u
  have hLow : LowMask d W (partitionPreparationMask Q) := by
    rw [hW]
    rintro _ ⟨z, _, rfl⟩ hn
    have hz : p z = appendPiece (boundedPreparation O b z) := prepareHead_unary b a z
    have hm : O.valuation (z.1 0) < O.valuation b := by
      by_contra hnm
      apply hn
      rw [hz]
      simp only [partitionPreparationMask, Finset.mem_filter, Finset.mem_univ, true_and,
        appendPiece, Fin.snoc_castSucc, boundedPreparation, Fin.append_right, ite_eq_right hnm]
    rw [hz]
    simpa only [appendPiece, valuation_boundedPreparation, ite_eq_left hm] using hbd
  obtain ⟨ℓ, J', hchain, _⟩ := H.descends a (partitionPreparationMask Q) hLow
  have hpin_mem (j : Fin r) : u j ∈ B.carrier .rv :=
    ((M₀).termGeneratedAssignment (namedTuple S (mixedAssignment a t)) .rv (.inr (src j))).property
  have hslice := descending_tagSlice (descending_mono_base hchain hbase) I e u
    ((headFiber_mixedPred hdef a).mono hbase) hpin_mem
  refine .prepared Q (hpin.symm ▸ hslice) ?_
  intro z hz
  rw [Function.comp_apply, hprep hz]
  exact headFiberMap_comp_of_keep (g := g) hkp a (paperFiberSource_subset_headFiber A src a t hz)

private theorem exists_paperProperHead (I : CovarianceInputs (L := L) O P F)
    (Pin : PreparationInputs S) (pts : BaseVFPoints S) (A : Fam (n + 1) k)
    (hA : IsProperInvariant O A.carrier) : ∃ H : PaperProperHead A, H.IsProperFibered := by
  classical
  let instFiniteTags := A.finiteTags
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin A.tags
  let src := e.symm
  let D := numberedFamily A src
  have hD : MixedPred S (fun v t => (v, t) ∈ D) := by
    have hd : MixedPred S (fun v t => (v, t) ∈ A.carrier) := A.definable
    exact hd.comap id e
  have hDp := numberedFamily_isProperInvariant A src hA
  obtain ⟨d, hd, hd0, hDi⟩ := exists_head_base_radius I pts hD hDp
  -- Keep the center threshold above the value of every initially moved origin disc.
  obtain ⟨M, c, hc, hcc, hdec⟩ := exists_head_centers I Pin hD hDi hd hd0
  obtain ⟨u, hu, hu0, hu1⟩ := IntegrationTCVF.Section4.exists_small_base_value I pts
  let b := d * u
  let W := subfieldOfFieldSubstructure F I.section2.terms (vfReductOfSortedSubstructure O hO.out P S)
  have hW (x : K) : x ∈ W ↔ x ∈ S.carrier .vf :=
    mem_subfieldOfFieldSubstructure F I.section2.terms _ x
  have hb : b ∈ S.carrier .vf := (hW _).mp (W.mul_mem ((hW _).mpr hd) ((hW _).mpr hu))
  have hb0 : b ≠ 0 := mul_ne_zero hd0 hu0
  have hbd : O.valuation b < O.valuation d := by
    rw [show b = d * u from rfl, map_mul]
    exact mul_lt_of_lt_one_right (zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hd0)) hu1
  have hbv := (map_ne_zero O.valuation).mpr hb0
  have hInv (t) : IsInvariant O (fun _ : Fin (n + 1) => O.valuation b) (vfFiber D t) :=
    (hDi t).mono (fun _ => hbd.le)
  let p := prepareHead (O := O) (n := n) (r := r) b
  let B₀ := p '' D
  let A₀ := headHull O B₀
  have hbgraph := mixedPred_headBoundedPreparation_graph I.section2.terms hb hD
  have hpgraph : MixedPred S (GraphOn D p) :=
    mixedPred_graph_comp hbgraph (mixedPred_appendPiece (mixedPred_image hbgraph))
  have hB₀ := mixedPred_image hpgraph
  have hB₀p : IsProperInvariant O B₀ := by
    rw [show B₀ = appendPiece '' (headBoundedPreparation O b '' D) from image_comp _ _ _]
    exact proper_appendPiece (isProperInvariant_headBoundedPreparation_image hb0 hDp hInv)
  have hB₀i : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation b) (vfFiber B₀ t) := by
    rw [show B₀ = appendPiece '' (headBoundedPreparation O b '' D) from image_comp _ _ _]
    exact invariant_appendPiece hbv (isInvariant_headBoundedPreparation_image hb0 hInv)
  have hB₀lo : ∀ z ∈ B₀, O.valuation b ≤ O.valuation (z.1 0) := by
    rintro _ ⟨z, _, rfl⟩
    exact headBoundedPreparation_head b z
  have hA₀ := mixedPred_headHull hB₀
  have hA₀p := isProperInvariant_headHull hB₀p hbv hB₀i hB₀lo
  have hA₀i := isInvariant_headHull hbv hB₀i hB₀lo
  let C (j : Fin M) (a : Fin n → K) (_ : Fin (r + 1 + 1) → RV0 O) := c j a
  have hCont (j) (t : Fin (r + 1 + 1) → RV0 O) : ContinuousOn (fun a => C j a t)
      ((fun v => v ∘ Fin.succ) '' vfFiber A₀ t) := by
    refine (hcc j).mono ?_
    rintro _ ⟨v, ⟨x, ⟨z, hz, he⟩, _⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    have ht := congrArg (fun w : Pt (n + 1) (r + 1 + 1) => w.1 ∘ Fin.succ) he
    rw [Fin.cons_comp_succ] at ht
    exact (headBoundedPreparation_tail b z).symm.trans ht
  obtain ⟨s, g, ⟨H⟩⟩ := exists_descendingPreparedHead I pts hd hd0 M A₀ B₀ b C subset_headHull
    hA₀p hB₀p hA₀ hB₀ hb hb0 hbd.le hA₀i hB₀i (headHull_head_lower hB₀lo)
    (fun a => by rw [headFiber_headHull, rvHull_idem])
    (fun j => (hc j).comap id Empty.elim) hCont (prepareHead_pullback hb0 hB₀i c hdec)
  let f := g ∘ p
  let old := H.old ∘ Fin.castSucc ∘ Fin.castAdd 1
  have himg : f '' D = g '' B₀ := image_comp _ _ _
  have hkeep z (hz : z ∈ D) :
      (f z).1 ∘ Fin.succ = z.1 ∘ Fin.succ ∧ (f z).2 ∘ old = z.2 := by
    obtain ⟨ht, hr⟩ := H.keep (p z) (mem_image_of_mem p hz)
    exact ⟨ht.trans (headBoundedPreparation_tail b z),
      (congrArg (· ∘ (Fin.castSucc ∘ Fin.castAdd 1)) hr).trans (prepareHead_old b z)⟩
  have hlead z (hz : z ∈ D) : rv O ((f z).1 0) = (f z).2 H.lead :=
    H.leadingTerm (p z) (mem_image_of_mem p hz)
  have hprop : IsProperInvariant O (f '' D) := himg.symm ▸ H.proper
  have hfull z (hz : z ∈ f '' D) x (hx : rv O x = z.2 H.lead) :
      (Fin.cons x (z.1 ∘ Fin.succ), z.2) ∈ f '' D := by
    obtain ⟨y, hy, rfl⟩ := hz
    exact himg.symm ▸ full_head_image H.full _ (mem_image_of_mem g (mem_image_of_mem p hy)) x (hx.trans (hlead y hy).symm)
  have hgraph : MixedPred S (GraphOn D f) := mixedPred_graph_comp hpgraph H.graph
  have hpc : HeadComponents D p := by
    intro t
    obtain ⟨h₁, h₂⟩ := continuousOn_headBoundedPreparation I hb0 (D := D) t
    refine ⟨h₁, fun x hx => (h₂ x hx).mono fun _ he => ?_⟩
    exact congrArg (fun v : Fin (r + 1) → RV0 O => Fin.snoc (α := fun _ => RV0 O) v (rv O 1)) he
  have hcont : HeadComponents D f := head_fiber_components_comp hpc H.continuous
  have hcert := paperSpecial_prepareHead I hA src hb hb0 hbd hInv hB₀ H
  have hinj : InjOn f D := by
    intro z hz w hw he
    have htail : z.1 ∘ Fin.succ = w.1 ∘ Fin.succ := by
      rw [← (hkeep z hz).1, he, (hkeep w hw).1]
    have htags : z.2 = w.2 := by rw [← (hkeep z hz).2, he, (hkeep w hw).2]
    let a := z.1 ∘ Fin.succ
    let t := z.2 ∘ src.symm
    let x : Pt 1 r := (fun _ => z.1 0, z.2)
    let y : Pt 1 r := (fun _ => w.1 0, w.2)
    have ht : t ∘ src = z.2 := funext fun j => congrArg z.2 (src.symm_apply_apply j)
    have hx : x ∈ paperFiberSource A src a t := ⟨ht.symm, by
      change (Fin.cons (z.1 0) a, t) ∈ A.carrier
      rw [show Fin.cons (z.1 0) a = z.1 from Fin.cons_self_tail z.1]
      exact hz⟩
    have hy : y ∈ paperFiberSource A src a t := ⟨htags.symm.trans ht.symm, by
      change (Fin.cons (w.1 0) a, t) ∈ A.carrier
      rw [show a = w.1 ∘ Fin.succ from htail,
        show Fin.cons (w.1 0) (w.1 ∘ Fin.succ) = w.1 from Fin.cons_self_tail w.1,
        show t = w.2 ∘ src.symm from congrArg (· ∘ src.symm) htags]
      exact hw⟩
    have hx' : (Fin.cons (x.1 0) a, x.2) = z := Prod.ext (Fin.cons_self_tail _) rfl
    have hy' : (Fin.cons (y.1 0) a, y.2) = w :=
      Prod.ext (by rw [show a = w.1 ∘ Fin.succ from htail]; exact Fin.cons_self_tail _) rfl
    have hxy : x = y := (hcert a t).injOn hx hy (by
      unfold headFiberMap
      rw [hx', hy']
      change (fun _ : Fin 1 => (f z).1 0, (f z).2) = (fun _ : Fin 1 => (f w).1 0, (f w).2)
      rw [he])
    exact Prod.ext (funext fun j => Fin.cases (congrFun (congrArg Prod.fst hxy) 0)
      (fun i => congrFun htail i) j) htags
  have hcov := properCovariant_of_head_components I hDp hprop hinj hgraph old
    (fun z hz => (hkeep z hz).2) hcont
  exact paperProperHead_of_numbered I Pin pts A hA src f old H.lead hkeep hlead hfull hgraph
    (fun t u => (hcont t).1.mono (fun _ h => h.1)) hcov
    (H.old_injective.comp ((Fin.castSucc_injective _).comp (Fin.castAdd_injective r 1)))
    (fun ⟨i, hi⟩ => H.lead_fresh ⟨_, hi⟩) hinj hcert

private theorem exists_properFiberedRun (I : CovarianceInputs (L := L) O P F)
    (Pin : PreparationInputs S) (pts : BaseVFPoints S) (A : Fam n k)
    (hA : IsProperInvariant O A.carrier) :
    ∃ (B : Fam 0 (k + n))
      (f : PreparationPoint O (Fin n) A.tags → PreparationPoint O (Fin n) B.tags)
      (run : PaperProperRun A B f), run.IsProperFibered := by
  have anyLength {n k : ℕ} (A : Fam n k) (hA : IsProperInvariant O A.carrier) :
      ∃ (d : ℕ) (B : Fam 0 d)
        (f : PreparationPoint O (Fin n) A.tags → PreparationPoint O (Fin n) B.tags)
        (run : PaperProperRun A B f), run.IsProperFibered := by
    induction n generalizing k with
    | zero => exact ⟨k, A, id, .done A, .done A⟩
    | succ n ih =>
      obtain ⟨H, hH⟩ := exists_paperProperHead I Pin pts A hA
      obtain ⟨d, B, g, tail, ht⟩ := ih H.target (H.targetProper I)
      exact ⟨d, B, consLift H.lift g, .next H tail, .next H hH ht⟩
  obtain ⟨d, B, f, run, hr⟩ := anyLength A hA
  have hd := run.selected_count
  subst d
  exact ⟨B, f, run, hr⟩

/-- A proper invariant pair admits a standard contraction of its form graph in every order,
with a descending proper special covariant chain on each nonempty pinned head fiber. -/
theorem ContractionPair.lemma_5_14_paper {m : ℕ} (A : ContractionPair S n m k)
    (Icov : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S) (pts : BaseVFPoints S)
    (hp : IsProperInvariantPair (L := L) (P := P) A.carrier A.form) (order : Equiv.Perm (Fin n)) :
    Nonempty {C : PaperProperStandardContraction A.graphFamily order // C.run.IsProperFibered} := by
  have hA := hp.isProperInvariant_formGraph Icov
  obtain ⟨B, f, run, hr⟩ := exists_properFiberedRun Icov Pin pts (A.graphFamily.permuteVF order)
    (properInvariant_permuteVF _ hA order)
  let instFiniteTags := B.finiteTags
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin B.tags
  exact ⟨⟨⟨A.graphFamily_headStart, hA, B, f, run, r, e.symm⟩, hr⟩⟩

end IntegrationTCVF.Section5

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section5 IntegrationTCVF.Section4 FirstOrder

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)}
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}

set_option linter.style.haveILetI false in
/-- Over an admissible base of a saturated T-convex valued field, each order of contraction
has a proper standard contraction with descending proper chains on its pinned fibers. -/
theorem TCVFModel.lemma_5_14_paper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidue := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)},
      M.IsPaperBase S → ∀ {n m k : ℕ} (A : ContractionPair S n m k),
      IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) A.carrier A.form →
      ∀ order : Equiv.Perm (Fin n),
        Nonempty {C : PaperProperStandardContraction A.graphFamily order // C.run.IsProperFibered} := by
  letI instField := M.d.field
  letI instOrder := M.d.order
  letI instRing := M.d.orderedRing
  letI instStructure := M.d.languageStructure
  letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n m k A hp order
  exact A.lemma_5_14_paper M.toPaperModel.covarianceInputs (M.preparationInputs hS)
    (M.toPaperModel.baseVFPoints hS.1) hp order

end IntegrationTCVF.Section5

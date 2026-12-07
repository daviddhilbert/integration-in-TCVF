module

public import TCVFSection5.Lemma514Certified
public import TCVFSection5.PaperProperHeads
public import TCVFSection5.Lemma521
import all TCVFSection5.Lemma514Certified
import all TCVFSection5.Lemma514Heads
import all TCVFSection5.Lemma521Proper
import all TCVFSection5.PaperHeadsCertified
import all TCVFSection4.CenterPreparation
import all TCVFSection4.DiamondPreparation

/-! Two-cell decomposition by proper contractions with descending fiber chains. -/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder FirstOrder.Language Set Filter Topology

open scoped Topology

set_option maxHeartbeats 2000000

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n r : ℕ) => PreparationPoint O (Fin n) (Fin r)
local notation "TailBase" => fun (B : SortedSubstructure M₀) (a : Fin _ → K) =>
  SortedStructure.termGenerated M₀ (centerAssignment O (Fact.out (p := IsOrderConvex O)) P B a)

attribute [local instance] Preorder.topology

variable {n k r s : ℕ}

/-- The source plane over a full terminal tuple, in the original field coordinates. -/
@[expose] def PaperProperStandardContraction.planeFiber {A : Fam 2 k} {σ : Equiv.Perm (Fin 2)}
    (C : PaperProperStandardContraction A σ) (s : Fin C.arity → RV0 O) : Set (K × K) :=
  {z | ∃ t, (![z.1, z.2], t) ∈ A.carrier ∧ C.contract (![z.1, z.2], t) = s}

private theorem exists_descendingPreparedHead_refining (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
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
      ∃ (s : ℕ) (f : Pt (n + 1) r → Pt (n + 1) s), Nonempty (DescendingPreparedHead (d := d) S B f) ∧
        ∀ p ∈ B, ∀ q ∈ B, p.1 ∘ Fin.succ = q.1 ∘ Fin.succ → (f p).2 = (f q).2 →
          rv O (p.1 0) = rv O (q.1 0) ∧ ∀ j,
            truncRV O d (p.1 0 - c j (p.1 ∘ Fin.succ) p.2) =
              truncRV O d (q.1 0 - c j (q.1 ∘ Fin.succ) q.2) := by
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
      Fin.natAdd_injective r 1, ?_, ?_⟩, ?_⟩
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
    · intro p _ q _ _ h
      exact ⟨by simpa only [regularizeHead_lead] using congrFun h (Fin.castAdd r (0 : Fin 1)),
        fun j => j.elim0⟩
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
    obtain ⟨s, g, ⟨H⟩, reads⟩ := ih A₁ B₁ β (headCenterTransport c₀ d e) (image_mono hBA₀) hAp₁ hBp₁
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
      ?_, ?_⟩, ?_⟩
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
    · intro p hp q hq ha heq
      have hp₀ : R p ∈ A₀ := mem_image_of_mem R (hBA hp)
      have hq₀ : R q ∈ A₀ := mem_image_of_mem R (hBA hq)
      have hp₁ : T (R p) ∈ B₁ := mem_image_of_mem T (mem_image_of_mem R hp)
      have hq₁ : T (R q) ∈ B₁ := mem_image_of_mem T (mem_image_of_mem R hq)
      have ha₁ : (T (R p)).1 ∘ Fin.succ = (T (R q)).1 ∘ Fin.succ := ha
      have heq₁ : (g (T (R p))).2 = (g (T (R q))).2 := heq
      obtain ⟨hl, hl'⟩ := reads _ hp₁ _ hq₁ ha₁ heq₁
      have ht₁ : (T (R p)).2 = (T (R q)).2 := (H.keep _ hp₁).2.symm.trans
        ((congrArg (· ∘ H.old) heq₁).trans (H.keep _ hq₁).2)
      have ht₀ : (R p).2 = (R q).2 := ((headCenterLift_keeps (c₀ 0) d e (R p)).2).symm.trans
        ((congrArg (· ∘ Fin.castSucc) ht₁).trans (headCenterLift_keeps (c₀ 0) d e (R q)).2)
      have hfield (z : Pt (n + 1) r) : (R z).1 = z.1 := rfl
      have hold (z : Pt (n + 1) r) : (R z).2 ∘ Fin.natAdd 1 = z.2 := funext (regularizeHead_old z)
      refine ⟨by simpa only [R, regularizeHead_lead] using congrFun ht₀ (Fin.castAdd r (0 : Fin 1)), ?_⟩
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · have h := headCenterLift_truncatedLabel (hreg _ hp₀) (hreg _ hq₀) ha
          (hap _ hp₀).1 (hap _ hq₀).1 ht₁ hl
        simpa only [c₀, hold, hfield] using h
      · have hsub (z : Pt (n + 1) r) :
            (T (R z)).1 0 - headCenterTransport c₀ d e i ((T (R z)).1 ∘ Fin.succ) (T (R z)).2 =
              z.1 0 - c i.succ (z.1 ∘ Fin.succ) z.2 := by
          have htail : (T (R z)).1 ∘ Fin.succ = z.1 ∘ Fin.succ := rfl
          have hinit : Fin.init (T (R z)).2 = (R z).2 := by simp [T, headCenterLift]
          rw [headCenterTransport, htail, hinit, show (T (R z)).1 0 =
            z.1 0 - headCenterOffset O (c₀ 0) d e (z.1 ∘ Fin.succ) (T (R z)).2 from rfl,
            sub_sub_sub_cancel_right]
          simp only [c₀, hold]
        simpa only [hsub] using hl' i

private theorem exists_properFiberedHead_refining (I : CovarianceInputs (L := L) O P F)
    (Pin : PreparationInputs S) (pts : BaseVFPoints S) {k M : ℕ} (A : Fam (n + 1) k)
    (hA : IsProperInvariant O A.carrier) {d : K} (hd : d ∈ S.carrier .vf) (hd0 : d ≠ 0)
    (hi : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation d) (vfFiber A.carrier t))
    (hlo : ∀ p ∈ A.carrier, O.valuation d ≤ O.valuation (p.1 0))
    (c : Fin M → (Fin n → K) → (A.tags → RV0 O) → K)
    (hc : ∀ j, MixedPred S (I := Fin n ⊕ Unit) (R := A.tags)
      (fun v t => v (.inr ()) = c j (v ∘ Sum.inl) t))
    (hcc : ∀ j t, ContinuousOn (fun a => c j a t) ((fun v => v ∘ Fin.succ) '' vfFiber A.carrier t)) :
    ∃ (H : PaperProperHead A), H.IsProperFibered ∧
      Nonempty (ProperContractionHead A H.target H.lift) ∧
      ∀ p ∈ A.carrier, ∀ q ∈ A.carrier, contractHead H.lift p = contractHead H.lift q →
        rv O (p.1 0) = rv O (q.1 0) ∧ ∀ j,
          truncRV O d (p.1 0 - c j (p.1 ∘ Fin.succ) p.2) =
            truncRV O d (q.1 0 - c j (q.1 ∘ Fin.succ) q.2) := by
  classical
  let instFiniteTags := A.finiteTags
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin A.tags
  let D := numberedFamily A e.symm
  let G := headHull O D
  have hD : MixedPred S (fun a t => (a, t) ∈ D) := by
    have h : MixedPred S (fun a t => (a, t) ∈ A.carrier) := A.definable
    exact h.comap id e
  have hDp := numberedFamily_isProperInvariant A e.symm hA
  have hDi (t) : IsInvariant O (fun _ : Fin (n + 1) => O.valuation d) (vfFiber D t) := hi (t ∘ e)
  have hDlo (p) (hp : p ∈ D) : O.valuation d ≤ O.valuation (p.1 0) := hlo (p.1, p.2 ∘ e) hp
  have hdv := (map_ne_zero O.valuation).mpr hd0
  obtain ⟨N, c₀, hc₀, hcc₀, hdec⟩ := exists_head_centers I Pin hD hDi hd hd0
  let C : Fin (N + M) → (Fin n → K) → (Fin r → RV0 O) → K :=
    Fin.append (fun j a _ => c₀ j a) (fun j a t => c j a (t ∘ e))
  have hC (j) : HeadFocusGraph (S := S) (C j) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [C, Fin.append_left, Function.comp_id] using (hc₀ i).comap id Empty.elim (R' := Fin r)
    · simpa only [C, Fin.append_right, Function.comp_id] using (hc i).comap id e
  have htail (t : Fin r → RV0 O) : ((fun (v : Fin (n + 1) → K) => v ∘ Fin.succ) '' vfFiber G t) ⊆
      ((fun v => v ∘ Fin.succ) '' vfFiber D t) := by
    rintro _ ⟨v, ⟨x, hx, _⟩, rfl⟩
    exact ⟨Fin.cons x (v ∘ Fin.succ), hx, Fin.cons_comp_succ _ _⟩
  have hCC (j t) : ContinuousOn (fun a => C j a t) ((fun v => v ∘ Fin.succ) '' vfFiber G t) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [C, Fin.append_left]
      refine (hcc₀ i).mono ((htail t).trans ?_)
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨(v, t), hv, rfl⟩
    · simpa only [C, Fin.append_right] using (hcc i (t ∘ e)).mono (htail t)
  have hPull (a : Fin n → K) :
      IsCenterPullback (0 : Fin 1) d (fun j p => C j a p.2) (headFiber D a) := by
    intro p hp q hrv h
    apply headFiber_isCenterPullback hdec a p hp q hrv
    intro j
    simpa only [C, Fin.append_left] using h (Fin.castAdd M j)
  obtain ⟨s, f, ⟨H⟩, hreads⟩ := exists_descendingPreparedHead_refining I pts hd hd0 (N + M) G D d C
    subset_headHull (isProperInvariant_headHull hDp hdv hDi hDlo) hDp (mixedPred_headHull hD) hD
    hd hd0 le_rfl (isInvariant_headHull hdv hDi hDlo) hDi (headHull_head_lower hDlo)
    (fun a => by rw [headFiber_headHull, rvHull_idem]) hC hCC hPull
  have hchains (a : Fin n → K) :
      ∃ (ℓ : ℕ) (J : Pt 1 s → Finset (Fin 1)),
        IsDescendingSpecialOfLength (TailBase S a) .proper (fun _ _ => True)
          ℓ (headFiber D a) (fun _ => Finset.univ) (headFiberMap f a) J := by
    obtain ⟨ℓ, J, h, _⟩ := H.descends a (fun _ => Finset.univ) (by simp [LowMask])
    exact ⟨ℓ, J, h⟩
  have hspecial (a : Fin n → K) : IsContProperSpecialCovariant
      (TailBase S a) (headFiber D a) (headFiberMap f a) := by
    obtain ⟨ℓ, J, h⟩ := hchains a
    exact unaryProperSpecial_toContinuous (.special ⟨ℓ, h.toOfLength⟩)
  have hinj := IntegrationTCVF.Section5.headwise_injective (S := S) (fun p hp => (H.keep p hp).1) hspecial
  have hcov := properCovariant_of_head_components I hDp H.proper hinj H.graph H.old
    (fun p hp => (H.keep p hp).2) H.continuous
  have hfull p (hp : p ∈ f '' D) x (hx : rv O x = p.2 H.lead) :
      (Fin.cons x (p.1 ∘ Fin.succ), p.2) ∈ f '' D := by
    obtain ⟨q, hq, rfl⟩ := hp
    exact full_head_image H.full _ (mem_image_of_mem f hq) x (hx.trans (H.leadingTerm q hq).symm)
  have hcont t u := (H.continuous t).1.mono (fun _ (h : _ ∧ _) => h.1 : fiberDom D f t u ⊆ vfFiber D t)
  obtain ⟨B, g, dst, ⟨J⟩, hnumber, _, hlead, hsel⟩ :=
    exists_properContractionHead_numbered_data I Pin A hA e.symm f H.old H.lead
      H.keep H.leadingTerm H.proper hfull H.graph hcont hcov hspecial
  let old : A.tags ↪ B.tags :=
    ⟨dst ∘ H.old ∘ e, dst.injective.comp (H.old_injective.comp e.injective)⟩
  have hto (p : PreparationPoint O (Fin (n + 1)) A.tags) :
      g p = ((f (p.1, p.2 ∘ e.symm)).1, (f (p.1, p.2 ∘ e.symm)).2 ∘ dst.symm) := by
    have h := congrFun hnumber (p.1, p.2 ∘ e.symm)
    have he : (p.2 ∘ e.symm) ∘ e = p.2 := funext fun i =>
      congrArg p.2 (e.symm_apply_apply i)
    simp only [numberedMap, Equiv.symm_symm, he] at h
    rw [Prod.eta p] at h
    exact Prod.ext (congrArg (fun z : Pt (n + 1) s => z.1) h) (funext fun j =>
      (congrArg (g p).2 (dst.apply_symm_apply j)).symm.trans
        (congrFun (congrArg Prod.snd h) (dst.symm j)))
  have hD₀ (p : PreparationPoint O (Fin (n + 1)) A.tags) (hp : p ∈ A.carrier) :
      (p.1, p.2 ∘ e.symm) ∈ D := by
    change (p.1, (p.2 ∘ e.symm) ∘ e) ∈ A.carrier
    rwa [show (p.2 ∘ e.symm) ∘ e = p.2 from funext fun j => congrArg p.2 (e.symm_apply_apply j)]
  have hlast : B.select (Fin.last k) = dst H.lead := dst.symm.injective (by simpa only
    [Equiv.symm_apply_apply] using hlead)
  have hcert (a : Fin n → K) (t : A.tags → RV0 O) :
      IsPaperProperSpecialCovariant (paperMixedBase S a t) (fun _ _ => True)
        (paperFiberSource A e.symm a t) (headFiberMap f a) := by
    let u := t ∘ e.symm
    have hU : paperFiberSource A e.symm a t = tagSlice (headFiber D a) id u := by
      ext z
      change z.2 = t ∘ e.symm ∧ (Fin.cons (z.1 0) a, t) ∈ A.carrier ↔
        (Fin.cons (z.1 0) a, z.2 ∘ e) ∈ A.carrier ∧ z.2 = t ∘ e.symm
      constructor
      · rintro ⟨ht, hz⟩
        exact ⟨by simpa [ht, Function.comp_def] using hz, ht⟩
      · rintro ⟨hz, ht⟩
        exact ⟨ht, by simpa [ht, Function.comp_def] using hz⟩
    have hbase := centerBase_subset_paperMixedBase S a t
    have hu (j : Fin r) : u j ∈ (paperMixedBase S a t).carrier .rv :=
      ((M₀).termGeneratedAssignment (namedTuple S (mixedAssignment a t)) .rv (.inr (e.symm j))).property
    obtain ⟨ℓ, J', hchain⟩ := hchains a
    exact .special (hU.symm ▸ descending_tagSlice (descending_mono_base hchain hbase)
      I id u ((headFiber_mixedPred hD a).mono hbase) hu)
  have hpres (a : Fin n → K) (t : A.tags → RV0 O) :
      PaperFiberPresentation A e.symm a t g (headFiberMap f a) := by
    let U := paperFiberSource A e.symm a t
    let G := headFiberMap f a
    let code (z : Unit ⊕ Fin s → RV0 O) : B.tags → RV0 O := z ∘ Sum.inr ∘ dst.symm
    have hrecover (p : Pt 1 r) (hp : p ∈ U) :
        g (Fin.cons (p.1 0) a, t) =
          (Fin.cons ((G p).1 0) a, code (paperRawLabels (G p))) := by
      have hpin : p.2 = t ∘ e.symm := hp.1
      have hp' : (Fin.cons (p.1 0) a, p.2) ∈ D := hpin.symm ▸ hD₀ _ hp.2
      have he := (H.keep _ hp').1
      rw [Fin.cons_comp_succ] at he
      rw [hto, ← hpin]
      simp only [G, headFiberMap, code, paperRawLabels, Function.comp_def]
      exact Prod.ext ((Fin.cons_self_tail _).symm.trans (congrArg (Fin.cons _) he)) rfl
    have hrv (p : Pt 1 r) (hp : p ∈ U) :
        rv O ((G p).1 0) = code (paperRawLabels (G p)) (dst H.lead) := by
      have hx := mem_image_of_mem g hp.2
      rw [J.image, hrecover p hp, hlast] at hx
      simpa only [Fin.cons_zero] using hx.2
    refine ⟨code, ?_, ?_, hrecover⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ he
      funext i
      cases i with
      | inl i => exact (hrv p hp).trans ((congrFun he _).trans (hrv q hq).symm)
      | inr j =>
        simpa only [code, Function.comp_apply, Equiv.symm_apply_apply] using congrFun he (dst j)
    · have hG := (hcert a t).mixedPred_graph I.section2.terms (paperFiberSource_mixedPred A e.symm a t)
      have hW := paperRawLabels_isRVSet (O := O) (L := L) (P := P) (mixedPred_image hG)
      apply IntegrationTCVF.Section4.isRVSet_of_mixedPred (S := paperMixedBase S a t)
      refine ((IntegrationTCVF.Section4.mixedPred_of_isRVSet (I := Empty) hW Sum.inl).and
        (MixedPred.iInter fun j : Fin s =>
          MixedPred.eq_rv (Sum.inl (Sum.inr j)) (Sum.inr (dst j)))).congr fun _ _ => ?_
      refine and_congr_right fun _ => ⟨fun he => funext fun i => ?_, fun he j => ?_⟩
      · exact he (dst.symm i) |>.trans (congrArg (_ ∘ Sum.inr) (dst.apply_symm_apply i))
      · simpa only [code, Function.comp_apply, Equiv.symm_apply_apply] using congrFun he (dst j)
  let H' : PaperProperHead A := {
    target := B
    lift := g
    old := old
    lead := dst H.lead
    fresh := by
      rintro ⟨i, hi⟩
      exact H.lead_fresh ⟨e i, dst.injective hi⟩
    oldSel := fun j => dst.symm.injective (by
      simpa only [old, Function.Embedding.coeFn_mk, Function.comp_apply, Equiv.symm_apply_apply,
        Equiv.symm_symm] using hsel j)
    newSel := hlast
    keepTail := fun p hp => (J.keep p hp).1
    keepOld := fun p hp => by
      rw [hto]
      funext i
      simpa only [old, Function.Embedding.coeFn_mk, Function.comp_apply, Equiv.symm_apply_apply]
        using congrFun (H.keep _ (hD₀ p hp)).2 (e i)
    srcArity := r
    dstArity := s
    src := e.symm
    dst := dst
    sourceProper := hA
    covariant := hnumber.symm ▸ (isProperCovariantOver_iff_isProperCovariant I pts H.graph hcont).mpr hcov
    continuous := hnumber.symm ▸ hcont
    image := hlast ▸ J.image
    special := fun a t _ => ⟨s, headFiberMap f a, .proper, hcert a t, hpres a t⟩ }
  refine ⟨H', fun a t _ => ⟨s, headFiberMap f a, hcert a t, hpres a t⟩, ⟨J⟩, ?_⟩
  intro p hp q hq h
  have htail' : p.1 ∘ Fin.succ = q.1 ∘ Fin.succ :=
    (J.keep p hp).1.symm.trans ((congrArg Prod.fst h).trans (J.keep q hq).1)
  have toNumbered (p : PreparationPoint O (Fin (n + 1)) A.tags) (hp : p ∈ A.carrier) :
      (p.1, p.2 ∘ e.symm) ∈ D := by
    change (p.1, (p.2 ∘ e.symm) ∘ e) ∈ A.carrier
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hp
  have ht : (g p).2 = (g q).2 := congrArg (fun z : PreparationPoint O (Fin n) B.tags => z.2) h
  have htags := congrArg (· ∘ dst) ht
  rw [hto p, hto q] at htags
  simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at htags
  obtain ⟨hrv, hcenter⟩ := hreads _ (toNumbered p hp) _ (toNumbered q hq) htail' htags
  refine ⟨hrv, fun j => ?_⟩
  simpa only [C, Fin.append_right, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using
    hcenter (Fin.natAdd N j)


section

local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I

private theorem exists_properFiberedFirstHead (I : CovarianceInputs (L := L) O P F)
    (Pin : PreparationInputs S) (pts : BaseVFPoints S) (A : Fam (n + 2) k)
    (hA : IsProperInvariant O A.carrier) (hdb : IsDoublyBoundedVF O (Prod.fst '' A.carrier)) :
    ∃ (head : PaperProperHead A) (_ : head.IsProperFibered)
      (H : ProperContractionHead A head.target head.lift) (d : K), d ∈ S.carrier .vf ∧ d ≠ 0 ∧
      (∀ r, IsInvariant O (fun _ : Fin (n + 2) => O.valuation d) (H.sourceFiber r)) ∧
      (∀ p ∈ head.target.carrier, O.valuation d ≤ O.valuation (p.1 0)) ∧
      ∀ a r, ∀ x ∈ H.verticalSource a r, ∀ y ∈ H.verticalSource a r, rv O x = rv O y := by
  have hn (p : Pt (n + 2) A.tags) (hp : p ∈ A.carrier) (i : Fin (n + 2)) : p.1 i ≠ 0 := by
    obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedVF_iff _).mp hdb
    have hl := (hb p.1 ⟨p,hp,rfl⟩ i).1
    intro h
    rw [h, map_zero] at hl
    exact hδ (le_antisymm hl zero_le)
  let instFiniteTags := A.finiteTags
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin A.tags
  have ha : MixedPred S (fun a t => (a,t) ∈ A.carrier) := A.definable
  obtain ⟨b, hb, hb0, hbi⟩ := exists_head_base_radius I pts
    (ha.comap id e) (numberedFamily_isProperInvariant A e.symm hA)
  have hi (t : A.tags → RV0 O) :
      IsInvariant O (fun _ : Fin (n + 2) => O.valuation b) (vfFiber A.carrier t) := by
    have he : (t ∘ e.symm) ∘ e = t := funext fun i => congrArg t (e.symm_apply_apply i)
    exact he ▸ hbi (t ∘ e.symm)
  obtain ⟨head, hhead, ⟨H⟩, lead⟩ := exists_properFiberedHead_refining I Pin pts (M := 0) A hA hb hb0 hi
    (fun p hp => head_radius_le hb0 (hi p.2) (fun a ha => hn (a,p.2) ha 0) p.1 hp)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
  obtain ⟨d, hd, hd0, hInv⟩ := H.exists_sourceFiber_radius I pts
  refine ⟨head,hhead,H,d,hd,hd0,hInv,?_,?_⟩
  · intro p hp
    obtain ⟨y, hy⟩ := (H.verticalSource_nonempty_iff p.1 p.2).mpr hp
    let T := {a : Fin (n + 1) → K | Fin.cons y a ∈ H.sourceFiber p.2}
    have hT : IsInvariant O (fun _ : Fin (n + 1) => O.valuation d) T := by
      refine isInvariant_iff.mpr fun a b hab => isInvariant_iff.mp (hInv p.2) _ _ ?_
      intro i
      refine Fin.cases (motive := fun i => SameClass O (O.valuation d)
        (Fin.cons (α := fun _ => K) y a i) (Fin.cons (α := fun _ => K) y b i)) ?_ (fun i => hab i) i
      exact sameClass_refl _ _
    exact head_radius_le hd0 hT
      (fun a ha => hn (Fin.cons y a,p.2 ∘ H.old) ha.1 (Fin.succ 0)) p.1 hy
  · intro a r x hx y hy
    let p : Pt (n + 2) A.tags := (Fin.cons x a,r ∘ H.old)
    let q : Pt (n + 2) A.tags := (Fin.cons y a,r ∘ H.old)
    have hterm (z : K) (hz : z ∈ H.verticalSource a r) :
        contractHead head.lift (Fin.cons z a,r ∘ H.old) = (a,r) :=
      Prod.ext ((H.keep _ hz.1).1.trans (Fin.cons_comp_succ _ _)) hz.2
    exact (lead p hx.1 q hy.1 ((hterm x hx).trans (hterm y hy).symm)).1

private theorem exists_properFiberedPositioningRefinement (I : CovarianceInputs (L := L) O P F)
    (Pin : PreparationInputs S) (pts : BaseVFPoints S)
    {A : Fam (n + 2) k} {B : Fam (n + 1) (k + 1)}
    {f : Pt (n + 2) A.tags → Pt (n + 2) B.tags} (H : ProperContractionHead A B f)
    {d : K} (hd : d ∈ S.carrier .vf) (hd0 : d ≠ 0)
    (hInv : ∀ r, IsInvariant O (fun _ : Fin (n + 2) => O.valuation d) (H.sourceFiber r))
    (hLo : ∀ p ∈ B.carrier, O.valuation d ≤ O.valuation (p.1 0))
    (hLead : ∀ a r, ∀ x ∈ H.verticalSource a r, ∀ y ∈ H.verticalSource a r, rv O x = rv O y)
    {J : Type} [Finite J] (label : Pt (n + 1) B.tags → J → RV0 O)
    (hLabel : MixedPred S (I := Fin (n + 1)) (R := B.tags ⊕ J)
      (fun v t => label (v, t ∘ Sum.inl) = t ∘ Sum.inr)) :
    ∃ (ρ : (Fin n → K) → Fin n → K) (head : PaperProperHead B)
      (_ : head.IsProperFibered) (_ : ProperContractionHead B head.target head.lift),
      MixedPred S (I := Fin n ⊕ Fin n) (R := Empty) (fun v _ => v ∘ Sum.inr = ρ (v ∘ Sum.inl)) ∧
      (∀ b x r, H.verticalSource (Fin.cons x b) r = H.verticalSource (Fin.cons x (ρ b)) r) ∧
      ∀ p ∈ B.carrier,
        let b : Fin n → K := p.1 ∘ Fin.succ
        let r := p.2
        let x₀ := p.1 0
        let X : Set K := {x | (Fin.cons x b, r) ∈ B.carrier ∧
          contractHead head.lift (Fin.cons x b, r) = contractHead head.lift p}
        let V (x : K) := H.verticalSource (Fin.cons x b) r
        (∃ u v : RV0 O, ∀ x ∈ X, ∀ y ∈ V x, rv O x = u ∧ rv O y = v) ∧
        ((∀ x ∈ X, V x = V x₀) ∨
          ∀ x ∈ X, label (Fin.cons x (ρ b), r) = label (Fin.cons x₀ (ρ b), r)) := by
  let instFiniteTags := B.finiteTags
  let T := B.tags ⊕ (J ⊕ Unit)
  let U := Unit ⊕ Fin n
  let Test : Set (K × (Fin n → K) × (T → RV0 O)) :=
    {q | label (Fin.cons q.1 q.2.1, q.2.2 ∘ Sum.inl) = q.2.2 ∘ Sum.inr ∘ Sum.inl ∧
      ∃ y ∈ H.verticalSource (Fin.cons q.1 q.2.1) (q.2.2 ∘ Sum.inl), rv O y = q.2.2 (.inr (.inr ()))}
  let up : Fin (n + 1) → U := Fin.cases (.inl ()) Sum.inr
  have hu (w : U → K) : w ∘ up = Fin.cons (w (.inl ())) (w ∘ Sum.inr) := by
    funext i
    exact Fin.cases (motive := fun i => (w ∘ up) i =
      Fin.cons (α := fun _ => K) (w (.inl ())) (w ∘ Sum.inr) i) rfl (fun _ => rfl) i
  have hTest : MixedPred S (I := U) (R := T) (fun v t => (v (.inl ()), v ∘ Sum.inr, t) ∈ Test) := by
    let src : Fin (n + 2) → U ⊕ Unit := Fin.cases (.inr ()) (Sum.inl ∘ up)
    have hv (v : U → K) (y : Unit → K) : Sum.elim v y ∘ src =
        Fin.cons (y ()) (Fin.cons (v (.inl ())) (v ∘ Sum.inr)) := by
      funext i
      exact Fin.cases (motive := fun i => (Sum.elim v y ∘ src) i =
        Fin.cons (α := fun _ => K) (y ()) (Fin.cons (v (.inl ())) (v ∘ Sum.inr)) i)
        rfl (fun j => congrFun (hu v) j) i
    have rvTest : MixedPred S (I := U ⊕ Unit) (R := T)
        (fun v t => rv O (v (.inr ())) = t (.inr (.inr ()))) := by
      have h : MixedPred S (I := U ⊕ Unit) (R := T)
          (fun v t => t (.inr (.inr ())) = rv O (v (.inr ()))) := by
        unfold MixedPred
        convert SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
          (Var := VRVars (U ⊕ Unit) T) .rv (.inr (.inr ()))
          (rvOfVF (.var (.inr (.inr ())))) using 1
        ext v
        simp only [mem_ofPred_eq, eval_rvOfVF]
        rfl
      exact h.congr fun _ _ => eq_comm
    have left := hLabel.comap up (Sum.map id Sum.inl) (R' := T)
    have right := ((H.sourceFiber_definable.comap src Sum.inl).and rvTest).exists_vf
    refine (left.and right).congr fun v t => and_congr (by rw [hu]; rfl) ?_
    change (∃ y : Unit → K, Sum.elim v y ∘ src ∈ H.sourceFiber (t ∘ Sum.inl) ∧
      rv O (y ()) = t (.inr (.inr ()))) ↔
      ∃ y : K, Fin.cons y (Fin.cons (v (.inl ())) (v ∘ Sum.inr)) ∈ H.sourceFiber (t ∘ Sum.inl) ∧
        rv O y = t (.inr (.inr ()))
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨y (), hv v y ▸ hy, he⟩
    · rintro ⟨y, hy, he⟩
      exact ⟨fun _ => y, (hv v _).symm ▸ hy, he⟩
  have hB : MixedPred S (I := Fin (n + 1)) (R := B.tags) (fun a r => (a, r) ∈ B.carrier) :=
    B.definable
  have hBi (r : B.tags → RV0 O) :
      IsInvariant O (fun _ : Fin (n + 1) => O.valuation d) (vfFiber B.carrier r) := by
    refine isInvariant_iff.mpr fun a b hab => ?_
    change (a, r) ∈ B.carrier ↔ (b, r) ∈ B.carrier
    rw [← H.verticalSource_nonempty_iff, ← H.verticalSource_nonempty_iff,
      H.verticalSource_eq_of_sameClass hInv hab]
  let Y := (fun p : Pt (n + 1) B.tags => p.1 ∘ Fin.succ) '' B.carrier
  have hY : MixedPred S (I := Fin n) (R := Empty) (fun v _ => v ∈ Y) := by
    let ren : Fin (n + 1) → Fin n ⊕ Unit := Fin.cases (.inr ()) Sum.inl
    have heq (v : Fin n → K) (x : Unit → K) : Sum.elim v x ∘ ren = Fin.cons (x ()) v := by
      funext i
      exact Fin.cases (motive := fun i => (Sum.elim v x ∘ ren) i =
        Fin.cons (α := fun _ => K) (x ()) v i) rfl (fun _ => rfl) i
    refine ((hB.comap ren Sum.inr).exists_mixed (Y := Unit) (Z := B.tags)).congr fun v t => ?_
    constructor
    · rintro ⟨x, r, hr⟩
      exact ⟨(Fin.cons (x ()) v, r), heq v x ▸ hr, Fin.cons_comp_succ _ _⟩
    · rintro ⟨p, hp, rfl⟩
      have eq := (heq (p.1 ∘ Fin.succ) (fun _ => p.1 0)).trans (Fin.cons_self_tail p.1)
      exact ⟨fun _ => p.1 0, p.2, eq.symm ▸ hp⟩
  have hYi : IsInvariant O (fun _ : Fin n => O.valuation d) Y := by
    refine isInvariant_iff.mpr fun a b hab => ?_
    have move {a b : Fin n → K} (h : ∀ i, SameClass O (O.valuation d) (a i) (b i))
        (ha : a ∈ Y) : b ∈ Y := by
      obtain ⟨p, hp, rfl⟩ := ha
      refine ⟨(Fin.cons (p.1 0) b, p.2), ?_, Fin.cons_comp_succ _ _⟩
      apply (isInvariant_iff.mp (hBi p.2) p.1 (Fin.cons (p.1 0) b) ?_).mp hp
      refine Fin.cases (motive := fun i => SameClass O (O.valuation d) (p.1 i)
        (Fin.cons (α := fun _ => K) (p.1 0) b i)) ?_ (fun j => ?_)
      · simpa only [Fin.cons_zero] using sameClass_refl (O := O) (O.valuation d) (p.1 0)
      · simpa only [Fin.cons_succ, Function.comp_apply] using h j
    exact ⟨move hab, move (fun j => (hab j).symm)⟩
  obtain ⟨ρ, M, c, hρ, hclose, hc, hcont, hdec⟩ :=
    exists_head_test_centers I Pin hd hd0 Test Y hTest hY hYi
  obtain ⟨head, hhead, ⟨G⟩, hread⟩ := exists_properFiberedHead_refining I Pin pts B H.targetProper
    hd hd0 hBi hLo (fun j b _ => c j b) (fun j => (hc j).comap id Empty.elim) (fun j r =>
      (hcont j).mono (by rintro b ⟨a, ha, rfl⟩; exact ⟨(a, r), ha, rfl⟩))
  have hmove (b : Fin n → K) (x : K) (r : B.tags → RV0 O) :
      H.verticalSource (Fin.cons x b) r = H.verticalSource (Fin.cons x (ρ b)) r :=
    H.verticalSource_eq_of_sameClass hInv (a := Fin.cons x b) (b := Fin.cons x (ρ b)) (Fin.cases
      (motive := fun i => SameClass O (O.valuation d)
        (Fin.cons (α := fun _ => K) x b i) (Fin.cons (α := fun _ => K) x (ρ b) i))
      (by simpa only [Fin.cons_zero] using sameClass_refl (O := O) (O.valuation d) x)
      (fun i => by simpa only [Fin.cons_succ] using hclose b i)) r
  refine ⟨ρ, head, hhead, G, hρ, hmove, ?_⟩
  intro p hp b r x₀ X V
  have hb₀ : (Fin.cons x₀ b, r) = p := Prod.ext (Fin.cons_self_tail p.1) rfl
  obtain ⟨y₀, hy₀⟩ := (H.verticalSource_nonempty_iff _ _).mpr (hb₀.symm ▸ hp)
  have hsame (x : K) (hx : x ∈ X) := hread (Fin.cons x b, r) hx.1 p hp hx.2
  have htrunc (x : K) (hx : x ∈ X) (j : Fin M) :
      truncRV O d (x - c j b) = truncRV O d (x₀ - c j b) := by
    simpa only [Fin.cons_zero, Fin.cons_comp_succ] using (hsame x hx).2 j
  have hrv (x : K) (hx : x ∈ X) : rv O x = rv O x₀ := by
    simpa only [Fin.cons_zero] using (hsame x hx).1
  by_cases hsmall : ∃ j, O.valuation (x₀ - c j b) < O.valuation d
  · obtain ⟨j, hj⟩ := hsmall
    have hv (x : K) (hx : x ∈ X) : V x = V x₀ := by
      have heq := (htrunc x hx j).trans (truncRV_of_lt hj)
      have hnear := truncRV_eq_marker_iff.mp heq
      apply H.verticalSource_eq_of_sameClass hInv (a := Fin.cons x b) (b := Fin.cons x₀ b) _ r
      refine Fin.cases (motive := fun i => SameClass O (O.valuation d)
        (Fin.cons (α := fun _ => K) x b i) (Fin.cons (α := fun _ => K) x₀ b i)) ?_ (fun i => ?_)
      · simp only [Fin.cons_zero]
        exact Or.inl (by simpa only [sub_sub_sub_cancel_right] using O.valuation.map_sub_lt hnear hj)
      · simp only [Fin.cons_succ]
        exact sameClass_refl _ _
    refine ⟨⟨rv O x₀, rv O y₀, fun x hx y hy => ⟨hrv x hx, ?_⟩⟩, Or.inl hv⟩
    have hy' : y ∈ V x₀ := hv x hx ▸ hy
    exact hLead _ _ y hy' y₀ hy₀
  · have hle (j : Fin M) : ¬ O.valuation (x₀ - c j b) < O.valuation d :=
      fun h => hsmall ⟨j, h⟩
    let t : T → RV0 O := Sum.elim r (Sum.elim (label (Fin.cons x₀ (ρ b), r)) (fun _ => rv O y₀))
    have ht : (x₀, ρ b, t) ∈ Test := ⟨rfl, y₀, hmove b x₀ r ▸ hy₀, rfl⟩
    have hmem (x : K) (hx : x ∈ X) : (x, ρ b, t) ∈ Test := by
      apply (hdec b x x₀ t ?_).mpr ht
      intro j
      rcases truncRV_eq_truncRV_iff.mp (htrunc x hx j) with h | h
      · exact (hle j h.2).elim
      · exact h.2
    refine ⟨⟨rv O x₀, rv O y₀, fun x hx y hy => ⟨hrv x hx, ?_⟩⟩,
      Or.inr fun x hx => (hmem x hx).1⟩
    obtain ⟨w, hw, he⟩ := (hmem x hx).2
    exact (hLead _ _ y hy w ((hmove b x r).symm ▸ hw)).trans he


private theorem exists_properFiberedTwoCellHeads_of_labels
    (I : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S)
    (pts : BaseVFPoints S) (A : Fam (n + 2) k)
    (hA : IsProperInvariant O A.carrier) (hdb : IsDoublyBoundedVF O (Prod.fst '' A.carrier))
    (charts : ∀ {B : Fam (n + 1) (k + 1)} {f : Pt (n + 2) A.tags → Pt (n + 2) B.tags}
      (H : ProperContractionHead A B f), HasPositioningLabels H) :
    ∃ (first : PaperProperHead A) (second : PaperProperHead first.target),
      first.IsProperFibered ∧ second.IsProperFibered ∧
      Nonempty (ProperContractionHead A first.target first.lift) ∧
      Nonempty (ProperContractionHead first.target second.target second.lift) ∧
      TwoHeadCellFibers (A := A) (B := first.target) (D := second.target) first.lift second.lift := by
  obtain ⟨first,hfirst,H,d,hd,hd0,hInv,hLo,hLead⟩ := exists_properFiberedFirstHead I Pin pts A hA hdb
  obtain ⟨l,label,hLabel,hShape⟩ := charts H
  obtain ⟨ρ,second,hsecond,J,hρ,hmove,hcell⟩ :=
    exists_properFiberedPositioningRefinement I Pin pts H hd hd0 hInv hLo hLead label hLabel
  refine ⟨first,second,hfirst,hsecond,⟨H⟩,⟨J⟩,?_⟩
  let B := first.target
  let D := second.target
  let g := second.lift
  intro q hq
  let r := q.2 ∘ J.old
  let b := q.1
  let X : Set K := {x | Fin.cons x b ∈ J.sourceFiber q.2}
  let V (x : K) := H.verticalSource (Fin.cons x b) r
  let cell : Set (K × K) := {z | z.2 ∈ X ∧ z.1 ∈ V z.2}
  let T := ((M₀).termGenerated (centerAssignment O hO.out P S b)).adjoinRV (range q.2)
  refine ⟨cell,r ∘ H.old,?_,H.twoHeadFiber_eq J q⟩
  obtain ⟨w,hw⟩ := rv_surjective O (q.2 (D.select (Fin.last (k + 1))))
  have hw0 : w ≠ 0 := by
    intro h
    exact J.selected_ne_zero hq (hw.symm.trans (h ▸ map_zero (rv O)))
  let x₀ := J.displacement q + w
  have hrad := (map_ne_zero O.valuation).mpr hw0
  have hX : X = openDisc O x₀ (O.valuation w) := by
    rw [← translatedRVFiber_eq_openDisc O (J.displacement q) w hw0]
    exact Set.ext fun x => (J.mem_sourceFiber_iff q hq x).trans (by rw [hw]; rfl)
  have hx₀ : x₀ ∈ X := hX.symm ▸ mem_openDisc_center O hrad x₀
  let p : Pt (n + 1) B.tags := (Fin.cons x₀ b,r)
  have hp : p ∈ B.carrier := hx₀.1
  have hit (x : K) (hx : x ∈ X) : contractHead g (Fin.cons x b,r) = q :=
    Prod.ext ((J.keep _ hx.1).1.trans (Fin.cons_comp_succ _ _)) hx.2
  have hq' : contractHead second.lift (Fin.cons x₀ b,r) = q := hit x₀ hx₀
  have hpart (x : K) : x ∈ X ↔
      (Fin.cons x b,r) ∈ B.carrier ∧ contractHead g (Fin.cons x b,r) = q :=
    ⟨fun h => ⟨h.1,hit x h⟩, fun ⟨h,e⟩ => ⟨h,congrArg (fun q : Pt n D.tags => q.2) e⟩⟩
  obtain ⟨⟨u,v,hpoly⟩, hcases⟩ := hcell p hp
  simp only [p, Fin.cons_comp_succ, Fin.cons_zero, hq'] at hpoly hcases
  have poly : cell ⊆ (rv O ⁻¹' {v}) ×ˢ (rv O ⁻¹' {u}) := by
    intro z hz
    have h := hpoly z.2 ((hpart _).mp hz.1) z.1 hz.2
    exact ⟨h.2,h.1⟩
  rcases hcases with hC | hL
  · have hC' : cell = V x₀ ×ˢ X := by
      ext z
      change (z.2 ∈ X ∧ z.1 ∈ V z.2) ↔ z.1 ∈ V x₀ ∧ z.2 ∈ X
      constructor
      · rintro ⟨hx,hy⟩
        have he : V z.2 = V x₀ := hC z.2 ((hpart _).mp hx)
        exact ⟨he ▸ hy,hx⟩
      · rintro ⟨hy,hx⟩
        have he : V z.2 = V x₀ := hC z.2 ((hpart _).mp hx)
        exact ⟨hx,he.symm ▸ hy⟩
    have hz : (Fin.cons x₀ b,r) ∈ B.carrier := hp
    have hV : IsPointOrOpen O (V x₀) := by
      let s := r (B.select (Fin.last k))
      have he : V x₀ = {y | rv O (y - H.displacement (Fin.cons x₀ b,r)) = s} :=
        Set.ext fun y => H.mem_sourceFiber_iff (Fin.cons x₀ b,r) hz y
      rw [he]
      exact translatedRVFiber_shape O _ s
    rw [hC'] at poly ⊢
    exact product_isTwoCell T ⟨_,_,poly⟩ hV (.inr ⟨x₀,_,hrad,hX⟩)
  · let t := r (B.select (Fin.last k))
    let ε (x : K) := H.displacement (Fin.cons x (ρ b),r)
    have hb (x : K) (hx : x ∈ X) : (Fin.cons x (ρ b),r) ∈ B.carrier := by
      have hn := (H.verticalSource_nonempty_iff _ _).mpr hx.1
      rw [hmove b x r] at hn
      exact (H.verticalSource_nonempty_iff _ _).mp hn
    have hP : cell = Prod.swap '' positionedCell O X ε t := by
      rw [image_swap_eq_preimage_swap]
      ext z
      change (z.2 ∈ X ∧ z.1 ∈ V z.2) ↔ z.2 ∈ X ∧ rv O (z.1 - ε z.2) = t
      apply and_congr_right
      intro hz
      change z.1 ∈ H.verticalSource (Fin.cons z.2 b) r ↔ _
      rw [hmove b z.2 r]
      exact H.mem_sourceFiber_iff _ (hb z.2 hz) _
    have hD := hShape (ρ b) r x₀ (hb x₀ hx₀)
    have hSub : X ⊆ {y | (Fin.cons y (ρ b),r) ∈ B.carrier ∧
        label (Fin.cons y (ρ b),r) = label (Fin.cons x₀ (ρ b),r)} :=
      fun x hx => ⟨hb x hx,hL x ((hpart _).mp hx)⟩
    have hPoly : positionedCell O X ε t ⊆ (rv O ⁻¹' {u}) ×ˢ (rv O ⁻¹' {v}) := by
      intro z hz
      have h := poly (hP.symm ▸ mem_image_of_mem Prod.swap hz)
      exact ⟨h.2,h.1⟩
    obtain ⟨hSet,hGraph⟩ := proper_positionedFiber_definable I.section2.terms H J q hρ
      (fun x y => Set.ext_iff.mp (hmove b x r) y)
    rw [hP]
    exact positionedCell_swap_isTwoCell T ⟨_,_,hPoly⟩
      (positioningShape_mono_disc hD hrad hX hSub) hSet hGraph


/-- A proper invariant planar pair with doubly bounded field coordinates admits a
contraction with two-cell terminal source fibers and descending proper chains on
the pinned fibers of both heads. -/
theorem ContractionPair.lemma_5_21_proper_paper (Pin : PreparationInputs S)
    (Icov : CovarianceInputs (L := L) O P F)
    (charts : PositioningChartHypotheses S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (pts : BaseVFPoints S) {m : ℕ} (A : ContractionPair S 2 m 0)
    (hp : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' A.carrier)) :
    ∃ (σ : Equiv.Perm (Fin 2))
      (C : {C : PaperProperStandardContraction A.graphFamily σ // C.run.IsProperFibered}),
      ∀ s ∈ C.val.terminalObject.carrier, IsTwoCell (S.adjoinRV (range s)) (C.val.planeFiber s) := by
  have hA := hp.isProperInvariant_formGraph Icov
  have hb := A.graphFamily_doublyBoundedVF hdb
  obtain ⟨first, second, hfirst, hsecond, ⟨H⟩, ⟨J⟩, cells⟩ :=
    exists_properFiberedTwoCellHeads_of_labels Icov Pin pts (A.graphFamily.permuteVF order12) hA
      (RetainedFieldFamily.doublyBoundedVF_permuteVF A.graphFamily hb order12)
      (fun H => hasPositioningLabels_zero Icov head charts H)
  let D := StandardContraction.ofTwoHeads A.graphFamily_headStart (fun _ => hA) (.proper H) (.proper J)
  let C : PaperProperStandardContraction A.graphFamily order12 :=
    ⟨A.graphFamily_headStart, hA, second.target, D.lift, .next first (.next second (.done second.target)),
      D.arity, D.tags⟩
  refine ⟨order12, ⟨C, .next first hfirst (.next second hsecond (.done second.target))⟩, ?_⟩
  exact StandardContraction.isTwoCell_planeFiber_ofTwoHeadCellFibers
    A.graphFamily_headStart (fun _ => hA) (.proper H) (.proper J) cells

/-- At the indicated stage of a proper run, two consecutive heads have two-cell
source fibers with the complementary field tuple and terminal tags fixed. -/
inductive PaperProperRun.HasTwoCellFibersAt :
    ℕ → {v k d : ℕ} → {A : Fam v k} → {T : Fam 0 d} →
      {f : Pt v A.tags → Pt v T.tags} → PaperProperRun A T f → Prop
  | here {n k d : ℕ} {A : Fam (n + 2) k} {T : Fam 0 d}
      (first : PaperProperHead A) (second : PaperProperHead first.target)
      (cells : TwoHeadCellFibers (A := A) (B := first.target) (D := second.target)
        first.lift second.lift)
      {h : Pt n second.target.tags → Pt n T.tags} (tail : PaperProperRun second.target T h) :
      HasTwoCellFibersAt 0 (.next first (.next second tail))
  | next {j v k d : ℕ} {A : Fam (v + 1) k} {T : Fam 0 d}
      (head : PaperProperHead A)
      {g : Pt v head.target.tags → Pt v T.tags} {tail : PaperProperRun head.target T g}
      (cells : HasTwoCellFibersAt j tail) : HasTwoCellFibersAt (j + 1) (.next head tail)

private theorem PaperProperHead.target_doublyBoundedVF {A : Fam (n + 1) k} (H : PaperProperHead A)
    (hA : IsDoublyBoundedVF O (Prod.fst '' A.carrier)) :
    IsDoublyBoundedVF O (Prod.fst '' H.target.carrier) := by
  obtain ⟨δ, hδ, hbound⟩ := (isDoublyBoundedVF_iff _).mp hA
  refine (isDoublyBoundedVF_iff _).mpr ⟨δ, hδ, ?_⟩
  rintro _ ⟨q, hq, rfl⟩ i
  rw [← H.contract_image] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  change δ ≤ O.valuation (((H.lift p).1 ∘ Fin.succ) i) ∧
    O.valuation (((H.lift p).1 ∘ Fin.succ) i) ≤ δ⁻¹
  rw [H.keepTail p hp]
  exact hbound _ (mem_image_of_mem Prod.fst hp) i.succ

/-- A proper run can make the two consecutive heads at a specified stage have
two-cell fibers over the complementary field tuple. All heads have proper fiber chains. -/
theorem ContractionPair.remark_5_21_proper_paper (Pin : PreparationInputs S)
    (Icov : CovarianceInputs (L := L) O P F)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (pts : BaseVFPoints S) (before : ℕ) {m : ℕ} (A : ContractionPair S (n + 2 + before) m 0)
    (hp : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' A.carrier)) :
    ∃ (σ : Equiv.Perm (Fin (n + 2 + before)))
      (C : {C : PaperProperStandardContraction A.graphFamily σ // C.run.IsProperFibered}),
      C.val.run.HasTwoCellFibersAt before := by
  have schemes : HasMixedPositioningSchemes S n := by
    intro R hR D G hD hG f hf p
    let instFiniteRV := hR
    exact exists_positioningLeafScheme_proper Icov head p hD hG (f p) (hf p)
  have build (j : ℕ) {k' : ℕ} (X : Fam (n + 2 + j) k') (hX : IsProperInvariant O X.carrier)
      (hb : IsDoublyBoundedVF O (Prod.fst '' X.carrier)) :
      ∃ (d : ℕ) (T : Fam 0 d) (f : Pt (n + 2 + j) X.tags → Pt (n + 2 + j) T.tags)
        (run : PaperProperRun X T f), run.IsProperFibered ∧ run.HasTwoCellFibersAt j := by
    induction j generalizing k' with
    | zero =>
      obtain ⟨H, J, hH, hJ, _, _, cells⟩ := exists_properFiberedTwoCellHeads_of_labels Icov Pin pts X hX hb
        (fun legacy => hasPositioningLabels_of_schemes Icov head schemes legacy)
      obtain ⟨T, f, tail, ht⟩ := exists_properFiberedRun Icov Pin pts J.target (J.targetProper Icov)
      exact ⟨_, T, _, .next H (.next J tail), .next H hH (.next J hJ ht), .here H J cells tail⟩
    | succ j ih =>
      obtain ⟨H, hH⟩ := exists_paperProperHead Icov Pin pts X hX
      obtain ⟨d, T, g, tail, ht, cells⟩ := ih H.target (H.targetProper Icov) (H.target_doublyBoundedVF hb)
      exact ⟨d, T, _, .next H tail, .next H hH ht, .next H cells⟩
  let σ : Equiv.Perm (Fin (n + 2 + before)) := Equiv.refl _
  have hA := hp.isProperInvariant_formGraph Icov
  obtain ⟨d, T, f, run, hr, cells⟩ := build before (A.graphFamily.permuteVF σ)
    (properInvariant_permuteVF _ hA σ) (RetainedFieldFamily.doublyBoundedVF_permuteVF
      A.graphFamily (A.graphFamily_doublyBoundedVF hdb) σ)
  have hd := run.selected_count
  subst d
  let instFiniteTags := T.finiteTags
  exact ⟨σ, ⟨⟨A.graphFamily_headStart, hA, T, f, run, Nat.card T.tags,
    (Finite.equivFin T.tags).symm⟩, hr⟩, cells⟩

end

end IntegrationTCVF.Section5

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section5 IntegrationTCVF.Section2
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)}
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}

set_option linter.style.haveILetI false in
/-- Over an admissible base, a proper planar pair with doubly bounded field coordinates
admits a certified proper contraction with two-cell terminal source fibers. -/
theorem TCVFModel.lemma_5_21_proper_paper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidue := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)},
      M.IsPaperBase S → ∀ {m : ℕ} (A : ContractionPair S 2 m 0),
      IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) A.carrier A.form →
      IsDoublyBoundedVF M.d.ring (Prod.fst '' A.carrier) →
      ∃ (σ : Equiv.Perm (Fin 2))
        (C : {C : PaperProperStandardContraction A.graphFamily σ // C.run.IsProperFibered}),
        ∀ s ∈ C.val.terminalObject.carrier, IsTwoCell (S.adjoinRV (range s)) (C.val.planeFiber s) := by
  letI instField := M.d.field
  letI instOrder := M.d.order
  letI instRing := M.d.orderedRing
  letI instStructure := M.d.languageStructure
  letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS m A hp hdb
  let Pin := M.preparationInputs hS
  obtain ⟨minusOne, hminus⟩ := Pin.minusOne
  obtain ⟨fieldTerms, hfield⟩ := Pin.fieldTerms
  let head : HeadPreparationHypotheses (L := L) M.d.ring M.d.convex M.d.rvPowers.pow S :=
    ⟨minusOne, hminus, fieldTerms, hfield, Pin.sat, Pin.immediate⟩
  exact A.lemma_5_21_proper_paper Pin M.toPaperModel.covarianceInputs (M.positioningCharts hS.2)
    head (M.toPaperModel.baseVFPoints hS.1) hp hdb

set_option linter.style.haveILetI false in
/-- Over an admissible base, any designated consecutive pair of heads can have
two-cell fibers in a proper run with descending proper chains. -/
theorem TCVFModel.remark_5_21_proper_paper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidue := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)},
      M.IsPaperBase S → ∀ {n m : ℕ} (before : ℕ) (A : ContractionPair S (n + 2 + before) m 0),
      IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) A.carrier A.form →
      IsDoublyBoundedVF M.d.ring (Prod.fst '' A.carrier) →
      ∃ (σ : Equiv.Perm (Fin (n + 2 + before)))
        (C : {C : PaperProperStandardContraction A.graphFamily σ // C.run.IsProperFibered}),
        C.val.run.HasTwoCellFibersAt before := by
  letI instField := M.d.field
  letI instOrder := M.d.order
  letI instRing := M.d.orderedRing
  letI instStructure := M.d.languageStructure
  letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n m before A hp hdb
  let Pin := M.preparationInputs hS
  obtain ⟨minusOne, hminus⟩ := Pin.minusOne
  obtain ⟨fieldTerms, hfield⟩ := Pin.fieldTerms
  let head : HeadPreparationHypotheses (L := L) M.d.ring M.d.convex M.d.rvPowers.pow S :=
    ⟨minusOne, hminus, fieldTerms, hfield, Pin.sat, Pin.immediate⟩
  exact A.remark_5_21_proper_paper Pin M.toPaperModel.covarianceInputs head
    (M.toPaperModel.baseVFPoints hS.1) before hp hdb

end IntegrationTCVF.Section5

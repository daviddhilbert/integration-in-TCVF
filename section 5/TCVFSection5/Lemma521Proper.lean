module

public import TCVFSection5.Lemma514Heads
public import TCVFSection5.Lemma521Pseudo
public import TCVFSection5.Lemma514Preparation
public import TCVFSection5.Lemma521Charts
import all TCVFSection5.Lemma514Heads
import all TCVFSection4.CenterPreparation
import all TCVFSection5.Lemma521Pseudo
import all Section3.AffineSlopes
import all Section5.FiniteTests

/-!
# Refinement and assembly of proper two-cell heads

Proper heads with prescribed leading terms, their fibers over final tags
and exact tails, and the construction of a two-head run from positioning labels.
-/

public section

namespace IntegrationTCVF.Section5

/-! ## Tag equality for numbered heads -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology
open scoped Topology

/-- The numbered preparation of a head gives a retained family by projecting its image. -/
theorem exists_properContractionHead_eq_numbered {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S) {n k r s : ℕ}
    (A : Fam (n + 1) k) (hA : IsProperInvariant O A.carrier) (src : Fin r ≃ A.tags)
    (f : Pt (n + 1) (Fin r) → Pt (n + 1) (Fin s)) (old : Fin r → Fin s) (lead : Fin s)
    (hkeep : ∀ p ∈ numberedFamily A src,
      (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ ∧ (f p).2 ∘ old = p.2)
    (hlead : ∀ p ∈ numberedFamily A src, rv O ((f p).1 0) = (f p).2 lead)
    (hproper : IsProperInvariant O (f '' numberedFamily A src))
    (hfull : ∀ p ∈ f '' numberedFamily A src, ∀ x : K, rv O x = p.2 lead →
      (Fin.cons x (p.1 ∘ Fin.succ), p.2) ∈ f '' numberedFamily A src)
    (hgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn (numberedFamily A src) f))
    (hcont : ∀ u v, ContinuousOn (fiberMap f u) (fiberDom (numberedFamily A src) f u v))
    (hcov : IsProperCovariant (L := L) O P (numberedFamily A src) f)
    (hspecial : ∀ a : Fin n → K,
      IsContProperSpecialCovariant (SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a))
        (headFiber (numberedFamily A src) a)
        (fun p => let q := f (Fin.cons (p.1 0) a, p.2); (fun _ => q.1 0, q.2))) :
    ∃ (B : Fam n (k + 1)) (g : Pt (n + 1) A.tags → Pt (n + 1) B.tags),
      Nonempty (ProperContractionHead A B g) ∧ ∀ p q : Pt (n + 1) A.tags, (g p).2 = (g q).2 →
          (f (p.1, p.2 ∘ src)).2 = (f (q.1, q.2 ∘ src)).2 := by
  obtain ⟨B, g, dst, hhead, hnumber, _, _, _⟩ :=
    exists_properContractionHead_numbered_data I Pin A hA src f old lead hkeep hlead
      hproper hfull hgraph hcont hcov hspecial
  refine ⟨B, g, hhead, fun p q h => ?_⟩
  have tags (x : Pt (n + 1) A.tags) :
      (f (x.1, x.2 ∘ src)).2 = (g x).2 ∘ dst := by
    have hx := congrArg Prod.snd (congrFun hnumber (x.1, x.2 ∘ src))
    simpa only [numberedMap, Function.comp_def, Equiv.apply_symm_apply] using hx.symm
  rw [tags p, tags q, h]

end

/-! ## Heads recording prescribed leading terms -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set Filter Topology

open scoped Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n r : ℕ) => PreparationPoint O (Fin n) (Fin r)
attribute [local instance] Preorder.topology

variable {n r s : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem headCenterLift_truncatedLabel [CharZero K]
    {c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K} {d e : K}
    {p q : Pt (n + 1) (1 + r)}
    (hp : p.2 (Fin.castAdd r (0 : Fin 1)) = rv O (p.1 0))
    (hq : q.2 (Fin.castAdd r (0 : Fin 1)) = rv O (q.1 0))
    (ha : p.1 ∘ Fin.succ = q.1 ∘ Fin.succ)
    (hpu : O.valuation (p.1 0) * O.valuation e < O.valuation d)
    (hqu : O.valuation (q.1 0) * O.valuation e < O.valuation d)
    (ht : (headCenterLift O c d e p).2 = (headCenterLift O c d e q).2)
    (hv : rv O ((headCenterLift O c d e p).1 0) = rv O ((headCenterLift O c d e q).1 0)) :
    truncRV O d (p.1 0 - c (p.1 ∘ Fin.succ) p.2) =
      truncRV O d (q.1 0 - c (q.1 ∘ Fin.succ) q.2) := by
  classical
  have hold : p.2 = q.2 := ((headCenterLift_keeps c d e p).2).symm.trans
    ((congrArg (· ∘ Fin.castSucc) ht).trans (headCenterLift_keeps c d e q).2)
  have hn := IntegrationTCVF.Section4.rv_two_ne_rv_one O
  have hcollapsed : headCenterCollapsed O c d e p ↔ headCenterCollapsed O c d e q := by
    have h := congrFun ht (Fin.last (1 + r))
    simp only [headCenterLift, Fin.snoc_last] at h
    by_cases h₁ : headCenterCollapsed O c d e p <;> by_cases h₂ : headCenterCollapsed O c d e q
    · exact iff_of_true h₁ h₂
    · exact (hn (by simpa only [h₁, h₂, ite_true, ite_false] using h)).elim
    · exact (hn (by simpa only [h₁, h₂, ite_true, ite_false] using h.symm)).elim
    · exact iff_of_false h₁ h₂
  by_cases hcp : headCenterCollapsed O c d e p
  · rw [truncRV_of_lt (hcp.2.trans hpu), truncRV_of_lt ((hcollapsed.mp hcp).2.trans hqu)]
  have hcq : ¬ headCenterCollapsed O c d e q := fun h => hcp (hcollapsed.mpr h)
  by_cases hap : headCenterActive O c d (p.1 ∘ Fin.succ) p.2
  · have haq : headCenterActive O c d (q.1 ∘ Fin.succ) q.2 := ha ▸ hold ▸ hap
    have hn' : (1 : RV0 O) ≠ rv O 2 := by rw [← map_one (rv O)]; exact hn.symm
    apply truncRV_eq_of_rv_eq
    simpa [headCenterLift, headCenterOffset, hcp, hcq, hap, haq, hn'] using hv
  · have hoff : O.valuation (c (p.1 ∘ Fin.succ) p.2) < O.valuation d ∨
        rv O (c (p.1 ∘ Fin.succ) p.2) ≠ rv O (p.1 0) := by
      simpa only [headCenterActive, hp, not_and_or, not_not] using hap
    have hlead : rv O (p.1 0) = rv O (q.1 0) := hp.symm.trans ((congrFun hold _).trans hq)
    exact truncRV_sub_eq_of_off hlead (by rw [ha, hold]) hoff

private theorem exists_preparedHead_refining (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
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
      ∃ (s : ℕ) (f : Pt (n + 1) r → Pt (n + 1) s), Nonempty (PreparedHead S B f) ∧
        ∀ p ∈ B, ∀ q ∈ B, p.1 ∘ Fin.succ = q.1 ∘ Fin.succ → (f p).2 = (f q).2 →
          rv O (p.1 0) = rv O (q.1 0) ∧ ∀ j,
            truncRV O d (p.1 0 - c j (p.1 ∘ Fin.succ) p.2) =
              truncRV O d (q.1 0 - c j (q.1 ∘ Fin.succ) q.2) := by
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
      unarySpecial_regularize hBp hρv hBLo⟩, ?_⟩
    · intro a
      rw [headFiber_regularizeHead_image]
      exact rvHull_regularize (Subset.antisymm ((isCenterPullback_zero_iff 0 d _ _).mp (hPB a))
        (subset_rvHull O _))
    · exact regularize_head_graphOn hB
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
    have hspecR : UnarySpecial (S := S) B R := unarySpecial_regularize hBp hρv hBLo
    have hspecT : UnarySpecial (S := S) B₀ T := fun a => (hs₁ a).1
    have hcomp : ((g ∘ T) ∘ R) '' B = g '' B₁ := by simp only [Set.image_comp, B₁, B₀]
    refine ⟨s, (g ∘ T) ∘ R, ⟨H.old ∘ Fin.castSucc ∘ Fin.natAdd 1, H.lead, ?_, ?_, hcomp.symm ▸ H.proper,
      hcomp.symm ▸ H.full, mixedPred_graph_comp hgrb (mixedPred_graph_comp hgb H.graph),
      head_fiber_components_comp
        (regularizeHead_continuousOn_fiber hu0 hu (fun p hp => nonzero hρ0 (hBLo p hp)))
        (head_fiber_components_comp (headCenterLift_continuousOn_fiber hu0 hu hd0 he0
          (fun p hp => nonzero hρ0 (hlo₀ p (hBA₀ hp))) (fun t => (hcc₀ 0 t).mono (image_mono
            (fun _ hp => hBA₀ hp)))) H.continuous),
      unarySpecial_comp (fun _ _ => rfl) hspecR
        (unarySpecial_comp (fun p _ => (headCenterLift_keeps (c₀ 0) d e p).1) hspecT H.special)⟩, ?_⟩
    · intro p hp
      obtain ⟨ht, ho⟩ := H.keep (T (R p)) (mem_image_of_mem T (mem_image_of_mem R hp))
      refine ⟨ht.trans (headCenterLift_keeps (c₀ 0) d e (R p)).1, funext fun j => ?_⟩
      exact (congrFun ho _).trans ((congrFun (headCenterLift_keeps (c₀ 0) d e (R p)).2 _).trans
        (regularizeHead_old p j))
    · exact fun p hp => H.leadingTerm (T (R p)) (mem_image_of_mem T (mem_image_of_mem R hp))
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

/-- A proper contraction head can record truncated leading terms relative to finitely many
continuous centers without changing the retained field tuple. -/
theorem exists_properContractionHead_refining (I : CovarianceInputs (L := L) O P F)
    (Pin : PreparationInputs S) (pts : BaseVFPoints S) {k M : ℕ} (A : Fam (n + 1) k)
    (hA : IsProperInvariant O A.carrier) {d : K} (hd : d ∈ S.carrier .vf) (hd0 : d ≠ 0)
    (hi : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation d) (vfFiber A.carrier t))
    (hlo : ∀ p ∈ A.carrier, O.valuation d ≤ O.valuation (p.1 0))
    (c : Fin M → (Fin n → K) → (A.tags → RV0 O) → K)
    (hc : ∀ j, MixedPred S (I := Fin n ⊕ Unit) (R := A.tags)
      (fun v t => v (.inr ()) = c j (v ∘ Sum.inl) t))
    (hcc : ∀ j t, ContinuousOn (fun a => c j a t) ((fun v => v ∘ Fin.succ) '' vfFiber A.carrier t)) :
    ∃ (B : Fam n (k + 1)) (f : PreparationPoint O (Fin (n + 1)) A.tags →
        PreparationPoint O (Fin (n + 1)) B.tags),
      Nonempty (ProperContractionHead A B f) ∧
      ∀ p ∈ A.carrier, ∀ q ∈ A.carrier, contractHead f p = contractHead f q →
        rv O (p.1 0) = rv O (q.1 0) ∧ ∀ j,
          truncRV O d (p.1 0 - c j (p.1 ∘ Fin.succ) p.2) =
            truncRV O d (q.1 0 - c j (q.1 ∘ Fin.succ) q.2) := by
  classical
  let _ := A.finiteTags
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
  obtain ⟨s, f, ⟨H⟩, hreads⟩ := exists_preparedHead_refining I pts hd hd0 (N + M) G D d C
    subset_headHull (isProperInvariant_headHull hDp hdv hDi hDlo) hDp (mixedPred_headHull hD) hD
    hd hd0 le_rfl (isInvariant_headHull hdv hDi hDlo) hDi (headHull_head_lower hDlo)
    (fun a => by rw [headFiber_headHull, rvHull_idem]) hC hCC hPull
  have hspecial (a : Fin n → K) : IsContProperSpecialCovariant
      (SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a)) (headFiber D a) (headFiberMap f a) :=
    .special (H.special a)
  have hinj := IntegrationTCVF.Section5.headwise_injective (S := S) (fun p hp => (H.keep p hp).1) hspecial
  have hcov := properCovariant_of_head_components I hDp H.proper hinj H.graph H.old
    (fun p hp => (H.keep p hp).2) H.continuous
  have hfull p (hp : p ∈ f '' D) x (hx : rv O x = p.2 H.lead) :
      (Fin.cons x (p.1 ∘ Fin.succ), p.2) ∈ f '' D := by
    obtain ⟨q, hq, rfl⟩ := hp
    exact full_head_image H.full _ (mem_image_of_mem f hq) x (hx.trans (H.leadingTerm q hq).symm)
  obtain ⟨B, g, ⟨J⟩, hagree⟩ := exists_properContractionHead_eq_numbered I Pin A hA e.symm f H.old H.lead
    H.keep H.leadingTerm H.proper hfull H.graph (fun t u => (H.continuous t).1.mono fun _ h => h.1)
    hcov hspecial
  refine ⟨B, g, ⟨J⟩, ?_⟩
  intro p hp q hq h
  have htail' : p.1 ∘ Fin.succ = q.1 ∘ Fin.succ :=
    (J.keep p hp).1.symm.trans ((congrArg Prod.fst h).trans (J.keep q hq).1)
  have toNumbered (p : PreparationPoint O (Fin (n + 1)) A.tags) (hp : p ∈ A.carrier) :
      (p.1, p.2 ∘ e.symm) ∈ D := by
    change (p.1, (p.2 ∘ e.symm) ∘ e) ∈ A.carrier
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hp
  have ht : (g p).2 = (g q).2 := congrArg (fun z : PreparationPoint O (Fin n) B.tags => z.2) h
  obtain ⟨hrv, hcenter⟩ := hreads _ (toNumbered p hp) _ (toNumbered q hq) htail' (hagree p q ht)
  refine ⟨hrv, fun j => ?_⟩
  simpa only [C, Fin.append_right, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using
    hcenter (Fin.natAdd N j)

end

/-! ## Proper head fibers -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}}
  [L.Structure K] [L.Structure (Residue O)] {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {F : OrderedFieldTerms L} {n k : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology

variable {A : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S (n + 1) k}
  {B : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S n (k + 1)}
  {f : PreparationPoint O (Fin (n + 1)) A.tags → PreparationPoint O (Fin (n + 1)) B.tags}

/-- The source field coordinates over one tuple of output tags. -/
@[expose] def ProperContractionHead.sourceFiber (H : ProperContractionHead A B f) (t : B.tags → RV0 O) :
    Set (Fin (n + 1) → K) :=
  {a | (a, t ∘ H.old) ∈ A.carrier ∧ (f (a, t ∘ H.old)).2 = t}

/-- The displacement of a head at a point of the contracted family. -/
@[expose] def ProperContractionHead.displacement (H : ProperContractionHead A B f) (q : Pt n B.tags) : K :=
  open Classical in
  if hq : q ∈ B.carrier then
    let p := ((ContractionHead.proper H).image_contractHead.2.symm ▸ hq :
      q ∈ contractHead f '' A.carrier).choose
    p.1 0 - (f p).1 0
  else 0

theorem ProperContractionHead.displacement_eq (H : ProperContractionHead A B f) {p : Pt (n + 1) A.tags}
    (hp : p ∈ A.carrier) :
    H.displacement (contractHead f p) = p.1 0 - (f p).1 0 := by
  have hq : contractHead f p ∈ B.carrier :=
    (ContractionHead.proper H).image_contractHead.2 ▸ mem_image_of_mem _ hp
  rw [ProperContractionHead.displacement, dif_pos hq]
  let ex : contractHead f p ∈ contractHead f '' A.carrier :=
    (ContractionHead.proper H).image_contractHead.2.symm ▸ hq
  have he := ex.choose_spec.2
  have ht : ex.choose.1 ∘ Fin.succ = p.1 ∘ Fin.succ :=
    (H.keep _ ex.choose_spec.1).1.symm.trans
      ((congrArg Prod.fst he).trans (H.keep p hp).1)
  have hs := (ContractionHead.proper H).head_sub_eq _ ex.choose_spec.1
    p hp ht (congrArg (fun q : Pt n B.tags => q.2) he)
  change (f ex.choose).1 0 - (f p).1 0 = ex.choose.1 0 - p.1 0 at hs
  change ex.choose.1 0 - (f ex.choose).1 0 = p.1 0 - (f p).1 0
  linear_combination -hs

/-- A head's translation is definable over its exact tail and its output tags. -/
theorem ProperContractionHead.displacement_graph (H : ProperContractionHead A B f)
    (hF : InterpretsOrderedFieldTerms (A := K) F) :
    MixedPred S (I := Fin n ⊕ Unit) (R := B.tags)
      (fun a t => (a ∘ Sum.inl, t) ∈ B.carrier ∧
        H.displacement (a ∘ Sum.inl, t) = a (.inr ())) := by
  let X := Fin n ⊕ Unit
  let Y := Fin (n + 1) ⊕ Fin (n + 1)
  let W := X ⊕ Y
  let i : W := .inr (.inl 0)
  let j : W := .inr (.inr 0)
  let z : W := .inl (.inr ())
  have hAdd : MixedPred S (I := W) (R := B.tags) (fun a _ => a i = a j + a z) := by
    let T : SortedTerm L E (WithBase S.carrier (VRVars W B.tags)) .vf :=
      vfAddTerm F (.var (.inr j)) (.var (.inr z))
    obtain ⟨φ, hφ⟩ := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
      (Var := VRVars W B.tags) .vf i T
    refine ⟨φ, fun a => ?_⟩
    simpa only [mem_ofPred_eq, T, realize_vfAddTerm O hO.out P hF, SortedTerm.realize, Sum.elim_inr]
      using hφ a
  have hTail : MixedPred S (I := W) (R := B.tags)
      (fun a _ => ∀ l : Fin n, a (.inr (.inr l.succ)) = a (.inl (.inl l))) :=
    MixedPred.iInter fun l => MixedPred.eq_vf (I := W) (R := B.tags)
      (.inr (.inr l.succ)) (.inl (.inl l))
  refine (((H.graph.comap Sum.inr (Sum.elim (H.old ∘ H.src) H.dst)).and
    hTail).and hAdd).exists_vf.congr fun a t => ?_
  have ht : (t ∘ H.old ∘ H.src) ∘ H.src.symm = t ∘ H.old :=
    funext fun l => congrArg (t ∘ H.old) (H.src.apply_symm_apply l)
  change (∃ w : Y → K,
    (((w ∘ Sum.inl, (t ∘ H.old ∘ H.src) ∘ H.src.symm) ∈ A.carrier ∧
      numberedMap H.src H.dst f (w ∘ Sum.inl, t ∘ H.old ∘ H.src) =
        (w ∘ Sum.inr, t ∘ H.dst)) ∧
      (∀ l : Fin n, w (.inr l.succ) = a (.inl l))) ∧
      w (.inl 0) = w (.inr 0) + a (.inr ())) ↔ _
  constructor
  · rintro ⟨w, ⟨⟨hw, he⟩, htail⟩, hsum⟩
    rw [ht] at hw
    let p : Pt (n + 1) A.tags := (w ∘ Sum.inl, t ∘ H.old)
    change ((f (w ∘ Sum.inl, (t ∘ H.old ∘ H.src) ∘ H.src.symm)).1,
      (f (w ∘ Sum.inl, (t ∘ H.old ∘ H.src) ∘ H.src.symm)).2 ∘ H.dst) = _ at he
    rw [ht] at he
    have htags : (f p).2 = t := by
      funext l
      obtain ⟨j, rfl⟩ := H.dst.surjective l
      exact congrFun (congrArg Prod.snd he) j
    have hFields : (f p).1 = w ∘ Sum.inr := congrArg Prod.fst he
    have hq : contractHead f p = (a ∘ Sum.inl, t) := Prod.ext
      (funext fun l => (congrFun hFields l.succ).trans (htail l)) htags
    refine ⟨hq ▸ ((ContractionHead.proper H).image_contractHead.2 ▸ mem_image_of_mem _ hw), ?_⟩
    have hd := H.displacement_eq hw
    rw [hq, hFields] at hd
    exact hd.trans (sub_eq_iff_eq_add.mpr (hsum.trans (add_comm _ _)))
  · rintro ⟨hq, hd⟩
    obtain ⟨p, hp, he⟩ := (ContractionHead.proper H).image_contractHead.2.symm ▸ hq
    have htags : (f p).2 = t := congrArg (fun q : Pt n B.tags => q.2) he
    have hold : p.2 = t ∘ H.old := (H.keep p hp).2.symm.trans (congrArg (· ∘ H.old) htags)
    have htail : (f p).1 ∘ Fin.succ = a ∘ Sum.inl := congrArg Prod.fst he
    have hd' := (H.displacement_eq hp).symm.trans (he ▸ hd)
    refine ⟨Sum.elim p.1 (f p).1, ⟨⟨?_, ?_⟩, congrFun htail⟩, ?_⟩
    · rw [ht, ← hold]
      exact hp
    · change ((f (p.1, (t ∘ H.old ∘ H.src) ∘ H.src.symm)).1,
        (f (p.1, (t ∘ H.old ∘ H.src) ∘ H.src.symm)).2 ∘ H.dst) = _
      rw [ht, ← hold]
      exact Prod.ext rfl (congrArg (· ∘ H.dst) htags)
    · exact (sub_eq_iff_eq_add.mp hd').trans (add_comm _ _)

/-- Over an exact tail and a full tag tuple, the source head coordinate is one translated
leading-term fiber. -/
theorem ProperContractionHead.mem_sourceFiber_iff (H : ProperContractionHead A B f)
    (q : Pt n B.tags) (hq : q ∈ B.carrier) (x : K) :
    Fin.cons x q.1 ∈ H.sourceFiber q.2 ↔
      rv O (x - H.displacement q) = q.2 (B.select (Fin.last k)) := by
  let p : Pt (n + 1) A.tags := (Fin.cons x q.1, q.2 ∘ H.old)
  constructor
  · rintro ⟨hp, ht⟩
    have he : contractHead f p = q :=
      Prod.ext ((H.keep p hp).1.trans (Fin.cons_comp_succ x q.1)) ht
    have hc := H.displacement_eq hp
    have hp₀ : p.1 0 = x := by simp [p]
    rw [he, hp₀] at hc
    rw [hc, sub_sub_cancel]
    have hi : f p ∈ f '' A.carrier := mem_image_of_mem _ hp
    rw [H.image] at hi
    exact hi.2.trans (congrFun ht _)
  · intro hx
    have hw : (Fin.cons (x - H.displacement q) q.1, q.2) ∈ f '' A.carrier := by
      rw [H.image]
      exact ⟨(Fin.cons_comp_succ _ _).symm ▸ hq, hx⟩
    obtain ⟨w, hw, he⟩ := hw
    have hct : contractHead f w = q :=
      Prod.ext ((congrArg (fun z : Pt (n + 1) B.tags => z.1 ∘ Fin.succ) he).trans
        (Fin.cons_comp_succ _ _)) (congrArg (fun q : Pt (n + 1) B.tags => q.2) he)
    have hd := H.displacement_eq hw
    rw [hct, he] at hd
    simp only [Fin.cons_zero] at hd
    have hxw : w.1 0 = x := by linear_combination -hd
    have htw : w.1 ∘ Fin.succ = q.1 := (H.keep _ hw).1.symm.trans (congrArg Prod.fst hct)
    have htags : w.2 = q.2 ∘ H.old := (H.keep _ hw).2.symm.trans
      (congrArg (· ∘ H.old) (congrArg Prod.snd he))
    have hwp : w = p := Prod.ext ((Fin.cons_self_tail w.1).symm.trans
      (congrArg₂ Fin.cons hxw htw)) htags
    change p ∈ A.carrier ∧ (f p).2 = q.2
    rw [← hwp]
    exact ⟨hw, congrArg Prod.snd he⟩

/-- The head coordinate of a proper fiber is nonzero in RV. -/
theorem ProperContractionHead.selected_ne_zero (H : ProperContractionHead A B f) {q : Pt n B.tags}
    (hq : q ∈ B.carrier) : q.2 (B.select (Fin.last k)) ≠ 0 := by
  obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedRV_iff _).mp H.targetProper.doublyBounded
  intro hz
  have hl := (hb q.2 ⟨q, hq, rfl⟩ (B.select (Fin.last k))).1
  rw [hz, map_zero] at hl
  exact hδ (le_antisymm hl zero_le)

/-- The domain of each head fiber is definable with its output tags as free coordinates. -/
theorem ProperContractionHead.sourceFiber_definable (H : ProperContractionHead A B f) :
    MixedPred S (I := Fin (n + 1)) (R := B.tags) (fun a t => a ∈ H.sourceFiber t) := by
  refine ((H.graph.comap id (Sum.elim (H.old ∘ H.src) H.dst)).exists_vf).congr fun a t => ?_
  have hin : (t ∘ H.old ∘ H.src) ∘ H.src.symm = t ∘ H.old :=
    funext fun i => congrArg (t ∘ H.old) (H.src.apply_symm_apply i)
  change (∃ b : Fin (n + 1) → K, (a, (t ∘ H.old ∘ H.src) ∘ H.src.symm) ∈ A.carrier ∧
    ((f (a, (t ∘ H.old ∘ H.src) ∘ H.src.symm)).1,
      (f (a, (t ∘ H.old ∘ H.src) ∘ H.src.symm)).2 ∘ H.dst) = (b, t ∘ H.dst)) ↔ _
  rw [hin]
  constructor
  · rintro ⟨_, ha, he⟩
    refine ⟨ha, funext fun i => ?_⟩
    obtain ⟨j, rfl⟩ := H.dst.surjective i
    exact congrFun (congrArg Prod.snd he) j
  · rintro ⟨ha, he⟩
    exact ⟨_, ha, Prod.ext rfl (congrArg (· ∘ H.dst) he)⟩

/-- One base radius works in all source fibers of a proper head. -/
theorem ProperContractionHead.exists_sourceFiber_radius (H : ProperContractionHead A B f)
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S) :
    ∃ d ∈ S.carrier .vf, d ≠ 0 ∧
      ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation d) (H.sourceFiber t) := by
  let D : Set (Pt (n + 1) (Fin H.dstArity)) := {p | p.1 ∈ H.sourceFiber (p.2 ∘ H.dst.symm)}
  have hD : MixedPred S (fun a t => (a, t) ∈ D) :=
    H.sourceFiber_definable.comap id H.dst.symm
  have hb : IsBoundedVF O (Prod.fst '' D) := by
    obtain ⟨δ, hδ, h⟩ := (isBoundedVF_iff _).mp H.sourceProper.bounded
    refine (isBoundedVF_iff _).mpr ⟨δ, hδ, ?_⟩
    rintro _ ⟨⟨a, t⟩, ht, rfl⟩ i
    exact h a ⟨(a, (t ∘ H.dst.symm) ∘ H.old), ht.1, rfl⟩ i
  have hdb : IsDoublyBoundedRV O (Prod.snd '' D) :=
    isDoublyBoundedRV_mono (numberedFamily_isProperInvariant B H.dst H.targetProper).doublyBounded
      (by
        rintro _ ⟨⟨a, t⟩, ha, rfl⟩
        let p : Pt (n + 1) A.tags := (a, (t ∘ H.dst.symm) ∘ H.old)
        have he : (f p).2 = t ∘ H.dst.symm := ha.2
        have hq : contractHead f p ∈ B.carrier :=
          (ContractionHead.proper H).image_contractHead.2 ▸ mem_image_of_mem _ ha.1
        refine ⟨((f p).1 ∘ Fin.succ, t), ?_, rfl⟩
        change ((f p).1 ∘ Fin.succ, t ∘ H.dst.symm) ∈ B.carrier
        rw [← he]
        exact hq)
  have hc (t : Fin H.dstArity → RV0 O) : IsClopen (vfFiber D t) := by
    let u := (t ∘ H.dst.symm) ∘ H.old ∘ H.src
    have hin : u ∘ H.src.symm = (t ∘ H.dst.symm) ∘ H.old :=
      funext fun i => congrArg ((t ∘ H.dst.symm) ∘ H.old) (H.src.apply_symm_apply i)
    have hout : (t ∘ H.dst.symm) ∘ H.dst = t :=
      funext fun i => congrArg t (H.dst.symm_apply_apply i)
    have he : vfFiber D t = fiberDom (numberedFamily A H.src)
        (numberedMap H.src H.dst f) u t := by
      ext a
      change ((a, (t ∘ H.dst.symm) ∘ H.old) ∈ A.carrier ∧
        (f (a, (t ∘ H.dst.symm) ∘ H.old)).2 = t ∘ H.dst.symm) ↔
          ((a, u ∘ H.src.symm) ∈ A.carrier ∧
            (f (a, u ∘ H.src.symm)).2 ∘ H.dst = t)
      rw [hin]
      refine and_congr_right fun _ => ⟨fun h => (congrArg (· ∘ H.dst) h).trans hout,
        fun h => funext fun i => ?_⟩
      obtain ⟨j, rfl⟩ := H.dst.surjective i
      exact congrFun (h.trans hout.symm) j
    rw [he]
    exact (diamond_fibers_clopen I H.covariant u t).1
  obtain ⟨d, hd, hd0, hi⟩ := exists_head_base_radius I pts hD
    ((isProperInvariant_iff_isClopen I (MixedPred.toTop hD) hb hdb).mpr hc)
  refine ⟨d, hd, hd0, fun t => ?_⟩
  have ht : (t ∘ H.dst) ∘ H.dst.symm = t :=
    funext fun i => congrArg t (H.dst.apply_symm_apply i)
  exact ht ▸ (show IsInvariant O (fun _ => O.valuation d)
    (H.sourceFiber ((t ∘ H.dst) ∘ H.dst.symm)) from hi (t ∘ H.dst))

section TwoHeads

variable {X : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S (n + 2) k}
  {Y : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S (n + 1) (k + 1)}
  {D : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S n (k + 2)}
  {g : PreparationPoint O (Fin (n + 2)) X.tags → PreparationPoint O (Fin (n + 2)) Y.tags}
  {j : PreparationPoint O (Fin (n + 1)) Y.tags → PreparationPoint O (Fin (n + 1)) D.tags}

/-- Restricting the two successive source fibers to the untouched coordinates gives
the composite fiber in run order. -/
theorem ProperContractionHead.twoHeadFiber_eq
    (H : ProperContractionHead X Y g) (J : ProperContractionHead Y D j) (q : Pt n D.tags) :
    X.carrier ∩ (contractHead j ∘ contractHead g) ⁻¹' {q} =
      (fun z : K × K => (Fin.cons z.1 (Fin.cons z.2 q.1), q.2 ∘ J.old ∘ H.old)) ''
      {z | Fin.cons z.2 q.1 ∈ J.sourceFiber q.2 ∧
        Fin.cons z.1 (Fin.cons z.2 q.1) ∈ H.sourceFiber (q.2 ∘ J.old)} := by
  let r := q.2 ∘ J.old
  apply Subset.antisymm
  · rintro p ⟨hp, hq⟩
    let e := contractHead g p
    have he : e ∈ Y.carrier :=
      (ContractionHead.proper H).image_contractHead.2 ▸ mem_image_of_mem _ hp
    have hqe : contractHead j e = q := hq
    have htail : e.1 ∘ Fin.succ = q.1 :=
      (J.keep e he).1.symm.trans (congrArg Prod.fst hqe)
    have htags : e.2 = r :=
      (J.keep e he).2.symm.trans (congrArg (fun a : Pt n D.tags => a.2 ∘ J.old) hqe)
    have hfirst : p.1 ∘ Fin.succ = e.1 := (H.keep p hp).1.symm
    have hold : p.2 = r ∘ H.old :=
      (H.keep p hp).2.symm.trans (congrArg (· ∘ H.old) htags)
    have he' : Fin.cons (e.1 0) q.1 = e.1 := htail ▸ Fin.cons_self_tail _
    have hp' : Fin.cons (p.1 0) (Fin.cons (e.1 0) q.1) = p.1 :=
      he'.symm ▸ hfirst ▸ Fin.cons_self_tail _
    refine ⟨(p.1 0, e.1 0), ⟨?_, ?_⟩, Prod.ext hp' hold.symm⟩
    · change Fin.cons (e.1 0) q.1 ∈ J.sourceFiber q.2
      rw [he']
      change (e.1, r) ∈ Y.carrier ∧ (j (e.1, r)).2 = q.2
      have ee : (e.1, r) = e := Prod.ext rfl htags.symm
      rw [ee]
      exact ⟨he, congrArg (fun a : Pt n D.tags => a.2) hqe⟩
    · change Fin.cons (p.1 0) (Fin.cons (e.1 0) q.1) ∈ H.sourceFiber r
      rw [hp']
      change (p.1, r ∘ H.old) ∈ X.carrier ∧ (g (p.1, r ∘ H.old)).2 = r
      rw [← hold]
      exact ⟨hp, htags⟩
  · rintro p ⟨⟨y,x⟩, ⟨hx, hy⟩, rfl⟩
    let p : Pt (n + 2) X.tags := (Fin.cons y (Fin.cons x q.1), r ∘ H.old)
    let e : Pt (n + 1) Y.tags := (Fin.cons x q.1, r)
    have hp : p ∈ X.carrier := hy.1
    have he : e ∈ Y.carrier := hx.1
    have h₁ : contractHead g p = e :=
      Prod.ext ((H.keep p hp).1.trans (Fin.cons_comp_succ _ _)) hy.2
    have h₂ : contractHead j e = q :=
      Prod.ext ((J.keep e he).1.trans (Fin.cons_comp_succ _ _)) hx.2
    exact ⟨hp, (congrArg (contractHead j) h₁).trans h₂⟩

end TwoHeads

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- An invariant fiber avoiding zero in the head cannot have a radius larger than
the value of its head coordinate. -/
theorem head_radius_le {X : Set (Fin (n + 1) → K)} {d : K} (hd : d ≠ 0)
    (hX : IsInvariant O (fun _ : Fin (n + 1) => O.valuation d) X)
    (hne : ∀ a ∈ X, a 0 ≠ 0) (a : Fin (n + 1) → K) (ha : a ∈ X) :
    O.valuation d ≤ O.valuation (a 0) := by
  have hdv := (map_ne_zero O.valuation).mpr hd
  by_contra! h
  let b : Fin (n + 1) → K := Fin.cons 0 (a ∘ Fin.succ)
  have hb : b ∈ X := (isInvariant_const_iff hdv).mp hX a ha (by
    rw [mem_openPolydisc]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [b, Fin.cons_zero, zero_sub, Valuation.map_neg] using h
    · simpa only [b, Fin.cons_succ, Function.comp_apply, sub_self, map_zero] using
        zero_lt_iff.mpr hdv)
  exact hne b hb (Fin.cons_zero _ _)

end

/-! ## Refining the second head -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}}
  [L.Structure K] [L.Structure (Residue O)] {E : Type u} {P : E → RV0 O → RV0 O}
  {F : OrderedFieldTerms L} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {n k : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I

attribute [local instance] Preorder.topology

variable {A : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S (n + 2) k}
  {B : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S (n + 1) (k + 1)}
  {f : PreparationPoint O (Fin (n + 2)) A.tags → PreparationPoint O (Fin (n + 2)) B.tags}

/-- The original first head coordinates over the specified tail and output tags. -/
@[expose] def ProperContractionHead.verticalSource (H : ProperContractionHead A B f) (a : Fin (n + 1) → K)
    (r : B.tags → RV0 O) : Set K := {y | Fin.cons y a ∈ H.sourceFiber r}

theorem ProperContractionHead.verticalSource_nonempty_iff (H : ProperContractionHead A B f) (a : Fin (n + 1) → K)
    (r : B.tags → RV0 O) : (H.verticalSource a r).Nonempty ↔ (a, r) ∈ B.carrier := by
  constructor
  · rintro ⟨y, hy⟩
    let p : Pt (n + 2) A.tags := (Fin.cons y a, r ∘ H.old)
    have hp : p ∈ A.carrier := hy.1
    have he : contractHead f p = (a, r) :=
      Prod.ext ((H.keep p hp).1.trans (Fin.cons_comp_succ y a)) hy.2
    exact he ▸ ((ContractionHead.proper H).image_contractHead.2 ▸ mem_image_of_mem _ hp)
  · intro hr
    obtain ⟨x, hx⟩ := rv_surjective O (r (B.select (Fin.last k)))
    refine ⟨x + H.displacement (a,r), (H.mem_sourceFiber_iff (a,r) hr _).mpr ?_⟩
    rwa [add_sub_cancel_right]

theorem ProperContractionHead.verticalSource_eq_of_sameClass (H : ProperContractionHead A B f) {d : K}
    (hInv : ∀ r, IsInvariant O (fun _ : Fin (n + 2) => O.valuation d) (H.sourceFiber r))
    {a b : Fin (n + 1) → K} (hab : ∀ i, SameClass O (O.valuation d) (a i) (b i))
    (r : B.tags → RV0 O) : H.verticalSource a r = H.verticalSource b r := by
  ext y
  exact isInvariant_iff.mp (hInv r) _ _ (Fin.cases
    (motive := fun i => SameClass O (O.valuation d)
      (Fin.cons (α := fun _ => K) y a i) (Fin.cons (α := fun _ => K) y b i))
    (by simp only [Fin.cons_zero]; exact sameClass_refl _ _) (fun i => by simpa only [Fin.cons_succ] using hab i))

/-- The second proper head makes both original leading terms constant on each pair fiber.
In each fiber the vertical sets are constant, or the second-coordinate disc lies in one
positioning leaf evaluated at the nearby tail. -/
theorem exists_properPositioningRefinement (I : CovarianceInputs (L := L) O P F)
    (Pin : PreparationInputs S) (pts : BaseVFPoints S) (H : ProperContractionHead A B f)
    {d : K} (hd : d ∈ S.carrier .vf) (hd0 : d ≠ 0)
    (hInv : ∀ r, IsInvariant O (fun _ : Fin (n + 2) => O.valuation d) (H.sourceFiber r))
    (hLo : ∀ p ∈ B.carrier, O.valuation d ≤ O.valuation (p.1 0))
    (hLead : ∀ a r, ∀ x ∈ H.verticalSource a r, ∀ y ∈ H.verticalSource a r, rv O x = rv O y)
    {J : Type} [Finite J] (label : Pt (n + 1) B.tags → J → RV0 O)
    (hLabel : MixedPred S (I := Fin (n + 1)) (R := B.tags ⊕ J)
      (fun v t => label (v, t ∘ Sum.inl) = t ∘ Sum.inr)) :
    ∃ (ρ : (Fin n → K) → Fin n → K) (D : Fam n (k + 2))
      (g : Pt (n + 1) B.tags → Pt (n + 1) D.tags) (_ : ProperContractionHead B D g),
      MixedPred S (I := Fin n ⊕ Fin n) (R := Empty) (fun v _ => v ∘ Sum.inr = ρ (v ∘ Sum.inl)) ∧
      (∀ b x r, H.verticalSource (Fin.cons x b) r = H.verticalSource (Fin.cons x (ρ b)) r) ∧
      ∀ p ∈ B.carrier,
        let b : Fin n → K := p.1 ∘ Fin.succ
        let r := p.2
        let x₀ := p.1 0
        let X : Set K := {x | (Fin.cons x b, r) ∈ B.carrier ∧
          contractHead g (Fin.cons x b, r) = contractHead g p}
        let V (x : K) := H.verticalSource (Fin.cons x b) r
        (∃ u v : RV0 O, ∀ x ∈ X, ∀ y ∈ V x, rv O x = u ∧ rv O y = v) ∧
        ((∀ x ∈ X, V x = V x₀) ∨
          ∀ x ∈ X, label (Fin.cons x (ρ b), r) = label (Fin.cons x₀ (ρ b), r)) := by
  let _ := B.finiteTags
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
  obtain ⟨D, g, ⟨G⟩, hread⟩ := exists_properContractionHead_refining I Pin pts B H.targetProper
    hd hd0 hBi hLo (fun j b _ => c j b) (fun j => (hc j).comap id Empty.elim) (fun j r =>
      (hcont j).mono (by rintro b ⟨a, ha, rfl⟩; exact ⟨(a, r), ha, rfl⟩))
  have hmove (b : Fin n → K) (x : K) (r : B.tags → RV0 O) :
      H.verticalSource (Fin.cons x b) r = H.verticalSource (Fin.cons x (ρ b)) r :=
    H.verticalSource_eq_of_sameClass hInv (a := Fin.cons x b) (b := Fin.cons x (ρ b)) (Fin.cases
      (motive := fun i => SameClass O (O.valuation d)
        (Fin.cons (α := fun _ => K) x b i) (Fin.cons (α := fun _ => K) x (ρ b) i))
      (by simpa only [Fin.cons_zero] using sameClass_refl (O := O) (O.valuation d) x)
      (fun i => by simpa only [Fin.cons_succ] using hclose b i)) r
  refine ⟨ρ, D, g, G, hρ, hmove, ?_⟩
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

end

/-! ## Definability of positioned fibers -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}}
  [L.Structure K] [L.Structure (Residue O)] {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Z" => CanonicalSort O
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
local notation "U" => MixedVariables 1 Empty

variable {n k : ℕ} {F : OrderedFieldTerms L}

theorem proper_positionedFiber_definable
    {A : Fam (n + 2) k} {B : Fam (n + 1) (k + 1)} {D : Fam n (k + 2)}
    {f : Pt (n + 2) A.tags → Pt (n + 2) B.tags} {g : Pt (n + 1) B.tags → Pt (n + 1) D.tags}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (H : ProperContractionHead A B f) (J : ProperContractionHead B D g) (q : Pt n D.tags)
    {ρ : (Fin n → K) → Fin n → K}
    (hρ : MixedPred S (I := Fin n ⊕ Fin n) (R := Empty)
      (fun v _ => v ∘ Sum.inr = ρ (v ∘ Sum.inl)))
    (hmove : ∀ x y, Fin.cons y (Fin.cons x q.1) ∈ H.sourceFiber (q.2 ∘ J.old) ↔
      Fin.cons y (Fin.cons x (ρ q.1)) ∈ H.sourceFiber (q.2 ∘ J.old)) :
    let X : Set K := {x | Fin.cons x q.1 ∈ J.sourceFiber q.2}
    let r := q.2 ∘ J.old
    let ε x := H.displacement (Fin.cons x (ρ q.1), r)
    let t := r (B.select (Fin.last k))
    let Q := ((M₀).termGenerated (centerAssignment O hO.out P S q.1)).adjoinRV (range q.2)
    SortedDefinableOver M₀ Q.carrier
      {a : fieldAssignment 2 Z | (a .vf 0, a .vf 1) ∈ positionedCell O X ε t} ∧
      DefinableRelation M₀ Q.carrier (fun (a b : fieldAssignment 1 Z) =>
        a .vf 0 ∈ X ∧ ε (a .vf 0) = b .vf 0) := by
  intro X r ε t Q
  let V := MixedVariables n D.tags
  let p := mixedAssignment q.1 q.2
  have inc := mixedFiberBase_le (S := S) q.1 q.2
  have htarget (x : K) (hx : x ∈ X) : (Fin.cons x (ρ q.1), r) ∈ B.carrier := by
    have hx₀ : (Fin.cons x q.1, r) ∈ B.carrier := hx.1
    obtain ⟨w, hw⟩ := rv_surjective O t
    let y := w + H.displacement (Fin.cons x q.1, r)
    have hy : Fin.cons y (Fin.cons x q.1) ∈ H.sourceFiber r :=
      (H.mem_sourceFiber_iff _ hx₀ y).mpr (by simpa only [y, add_sub_cancel_right] using hw)
    have hp := (hmove x y).mp hy
    let z : Pt (n + 2) A.tags := (Fin.cons y (Fin.cons x (ρ q.1)), r ∘ H.old)
    have hz : z ∈ A.carrier := hp.1
    have he : contractHead f z = (Fin.cons x (ρ q.1), r) :=
      Prod.ext ((H.keep z hz).1.trans (Fin.cons_comp_succ _ _)) hp.2
    exact he ▸ ((ContractionHead.proper H).image_contractHead.2 ▸ mem_image_of_mem _ hz)
  have hposition (x y : K) (hx : x ∈ X) :
      rv O (y - ε x) = t ↔ Fin.cons y (Fin.cons x q.1) ∈ H.sourceFiber r := by
    rw [hmove x y]
    exact (H.mem_sourceFiber_iff (Fin.cons x (ρ q.1), r) (htarget x hx) y).symm
  constructor
  · let W := SumVariables V (MixedVariables 2 Empty)
    let first (s : TCsort) : MixedVariables (n + 2) B.tags s → W s :=
      match s with
      | .vf => Fin.cases (.inr 1) (Fin.cases (.inr 0) Sum.inl)
      | .rv => Sum.inl ∘ J.old
    let second (s : TCsort) : MixedVariables (n + 1) D.tags s → W s :=
      match s with
      | .vf => Fin.cases (.inr 0) Sum.inl
      | .rv => Sum.inl
    have h := (J.sourceFiber_definable.pullback_relabel second).inter
      (H.sourceFiber_definable.pullback_relabel first)
    apply definable_of_iff ((definable_scheme_at_fiber p _ h).mono inc)
    intro a
    have h₁ : appendAssignments p a .vf ∘ first .vf =
        Fin.cons (a .vf 1) (Fin.cons (a .vf 0) q.1) :=
      funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
    have h₂ : appendAssignments p a .vf ∘ second .vf = Fin.cons (a .vf 0) q.1 :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    change ((appendAssignments p a .vf ∘ second .vf) ∈ J.sourceFiber q.2 ∧
      (appendAssignments p a .vf ∘ first .vf) ∈ H.sourceFiber r) ↔ _
    rw [h₁, h₂]
    exact and_congr_right fun hx => (hposition _ _ hx).symm
  · let W := Fin n ⊕ (Fin 1 ⊕ Fin 1)
    let ix : W := .inr (.inl 0)
    let iz : W := .inr (.inr 0)
    let a₀ : Fin n → W := Sum.inl
    let tail : Fin (n + 1) → W := Fin.cases ix a₀
    let displaced : Fin (n + 1) ⊕ Unit → W ⊕ Fin n :=
      Sum.elim (Fin.cases (.inl ix) Sum.inr) (fun _ => .inl iz)
    let rename : Fin n ⊕ Fin n → W ⊕ Fin n := Sum.map a₀ id
    have hj := J.sourceFiber_definable.comap tail id
    have hdisp := (H.displacement_graph hF).comap displaced J.old
    have hρ' := hρ.comap rename Empty.elim (R' := D.tags)
    have hmix : MixedPred S (I := W) (R := D.tags) (fun v u =>
        Fin.cons (v ix) (v ∘ a₀) ∈ J.sourceFiber u ∧
          (Fin.cons (v ix) (ρ (v ∘ a₀)), u ∘ J.old) ∈ B.carrier ∧
          H.displacement (Fin.cons (v ix) (ρ (v ∘ a₀)), u ∘ J.old) = v iz) := by
      refine (hj.and (hρ'.and hdisp).exists_vf).congr fun v u => ?_
      have hc (b : Fin n → K) : Sum.elim v b ∘ displaced ∘ Sum.inl = Fin.cons (v ix) b :=
        funext fun i => Fin.cases rfl (fun _ => rfl) i
      have ht : v ∘ tail = Fin.cons (v ix) (v ∘ a₀) := funext fun i => Fin.cases rfl (fun _ => rfl) i
      change ((v ∘ tail) ∈ J.sourceFiber u ∧ ∃ b : Fin n → K,
        b = ρ (v ∘ a₀) ∧ ((Sum.elim v b ∘ displaced ∘ Sum.inl, u ∘ J.old) ∈ B.carrier ∧
          H.displacement (Sum.elim v b ∘ displaced ∘ Sum.inl, u ∘ J.old) = v iz)) ↔ _
      simp only [hc, ht]
      exact and_congr_right fun _ => ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩
    let ren (s : TCsort) : VRVars W D.tags s → SumVariables V (SumVariables U U) s :=
      match s with
      | .vf => id
      | .rv => Sum.inl
    unfold DefinableRelation
    apply definable_of_iff ((definable_scheme_at_fiber p _ (hmix.pullback_relabel ren)).mono inc)
    intro a
    change (a .vf (.inl 0) ∈ X ∧ (Fin.cons (a .vf (.inl 0)) (ρ q.1), r) ∈ B.carrier ∧
      ε (a .vf (.inl 0)) = a .vf (.inr 0)) ↔ _
    exact and_congr_right fun hx => and_iff_right (htarget _ hx)

end

/-! ## Assembly from positioning leaves -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}}
  [L.Structure K] [L.Structure (Residue O)] {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {F : OrderedFieldTerms L} {n k : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
local notation "Z" => CanonicalSort O
local notation "U" => MixedVariables 1 Empty
attribute [local instance] Preorder.topology

abbrev PositioningShape (D : Set K) (f : K → K) :=
  (∃ a, D = {a}) ∨ ∃ (c : K) (r : O.ValueGroup), r ≠ 0 ∧ D = openDisc O c r ∧
    ((∀ x ∈ D, ∀ y ∈ D, f x = f y) ∨ ∃ (b : K) (s : O.ValueGroup) (u : RV O),
      s ≠ 0 ∧ f '' D = openDisc O b s ∧ RVAffineOn O D f u)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem positioningShape_mono_disc {D D' : Set K} {f : K → K}
    (hs : PositioningShape (O := O) D f) {c : K} {r : O.ValueGroup} (hr : r ≠ 0)
    (he : D' = openDisc O c r) (hsub : D' ⊆ D) : PositioningShape (O := O) D' f := by
  rcases hs with ⟨a, ha⟩ | ⟨b, s, hs, hD, hc | ⟨w, t, v, ht, hw, hf⟩⟩
  · have hn : D'.Nonempty := ⟨c, he.symm ▸ mem_openDisc_center O hr c⟩
    exact .inl ⟨a, (subset_singleton_iff_eq.mp (ha ▸ hsub)).resolve_left hn.ne_empty⟩
  · exact .inr ⟨c,r,hr,he,.inl fun x hx y hy => hc x (hsub hx) y (hsub hy)⟩
  · obtain ⟨g, hd⟩ := rvAffine_discToDisc O hs (hD ▸ hf) (hD ▸ hw)
    obtain ⟨y, β, hβ, hy⟩ := hd.2.2.1 c r hr (he ▸ hD ▸ hsub)
    exact .inr ⟨c,r,hr,he,.inr ⟨y,β,v,hβ,he.symm ▸ hy,
      fun x hx y hy => hf x (hsub hx) y (hsub hy)⟩⟩

/-- A first proper head with the original leading term recorded in every source fiber. -/
theorem exists_properFirstHead (I : CovarianceInputs (L := L) O P F)
    (Pin : PreparationInputs S) (pts : BaseVFPoints S) (A : Fam (n + 2) k)
    (hA : IsProperInvariant O A.carrier) (hdb : IsDoublyBoundedVF O (Prod.fst '' A.carrier)) :
    ∃ (B : Fam (n + 1) (k + 1)) (f : Pt (n + 2) A.tags → Pt (n + 2) B.tags)
      (H : ProperContractionHead A B f) (d : K), d ∈ S.carrier .vf ∧ d ≠ 0 ∧
      (∀ r, IsInvariant O (fun _ : Fin (n + 2) => O.valuation d) (H.sourceFiber r)) ∧
      (∀ p ∈ B.carrier, O.valuation d ≤ O.valuation (p.1 0)) ∧
      ∀ a r, ∀ x ∈ H.verticalSource a r, ∀ y ∈ H.verticalSource a r, rv O x = rv O y := by
  have hn (p : Pt (n + 2) A.tags) (hp : p ∈ A.carrier) (i : Fin (n + 2)) : p.1 i ≠ 0 := by
    obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedVF_iff _).mp hdb
    have hl := (hb p.1 ⟨p,hp,rfl⟩ i).1
    intro h
    rw [h, map_zero] at hl
    exact hδ (le_antisymm hl zero_le)
  let _ := A.finiteTags
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin A.tags
  have ha : MixedPred S (fun a t => (a,t) ∈ A.carrier) := A.definable
  obtain ⟨b, hb, hb0, hbi⟩ := exists_head_base_radius I pts
    (ha.comap id e) (numberedFamily_isProperInvariant A e.symm hA)
  have hi (t : A.tags → RV0 O) :
      IsInvariant O (fun _ : Fin (n + 2) => O.valuation b) (vfFiber A.carrier t) := by
    have he : (t ∘ e.symm) ∘ e = t := funext fun i => congrArg t (e.symm_apply_apply i)
    exact he ▸ hbi (t ∘ e.symm)
  obtain ⟨B, f, ⟨H⟩, lead⟩ := exists_properContractionHead_refining I Pin pts (M := 0) A hA hb hb0 hi
    (fun p hp => head_radius_le hb0 (hi p.2) (fun a ha => hn (a,p.2) ha 0) p.1 hp)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
  obtain ⟨d, hd, hd0, hInv⟩ := H.exists_sourceFiber_radius I pts
  refine ⟨B,f,H,d,hd,hd0,hInv,?_,?_⟩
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
        contractHead f (Fin.cons z a,r ∘ H.old) = (a,r) :=
      Prod.ext ((H.keep _ hz.1).1.trans (Fin.cons_comp_succ _ _)) hz.2
    exact (lead p hx.1 q hy.1 ((hterm x hx).trans (hterm y hy).symm)).1

/-- A finite RV label cuts each displacement function into positioning leaves. -/
@[expose] def HasPositioningLabels {A : Fam (n + 2) k} {B : Fam (n + 1) (k + 1)}
    {f : Pt (n + 2) A.tags → Pt (n + 2) B.tags} (H : ProperContractionHead A B f) : Prop :=
  ∃ (l : ℕ) (label : Pt (n + 1) B.tags → Fin l → RV0 O),
    MixedPred S (I := Fin (n + 1)) (R := B.tags ⊕ Fin l)
      (fun v t => label (v, t ∘ Sum.inl) = t ∘ Sum.inr) ∧
    ∀ b r x, (Fin.cons x b, r) ∈ B.carrier →
      PositioningShape (O := O)
        {y | (Fin.cons y b,r) ∈ B.carrier ∧ label (Fin.cons y b,r) = label (Fin.cons x b,r)}
        (fun y => H.displacement (Fin.cons y b,r))

private theorem HeadPreparationHypotheses.saturated_mixed
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (I : Type) (hI : Finite I) :
    RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (MixedVariables n I))
      (BaseAssignments S.carrier (MixedVariables n I)) := by
  classical
  let ren (s : TCsort) : WithBase S.carrier (MixedVariables n I) s →
      WithBase S.carrier (VerticalPairVariables n I) s :=
    match s with
    | .vf => Sum.map id Sum.inr
    | .rv => id
  let lift (v : ∀ s, WithBase S.carrier (MixedVariables n I) s → Z s) (s : TCsort) :
      WithBase S.carrier (VerticalPairVariables n I) s → Z s :=
    match s with
    | .vf => Sum.elim (v .vf ∘ Sum.inl) (Sum.elim (fun _ => 0) (v .vf ∘ Sum.inr))
    | .rv => fun i => v .rv i
  have hlift (v : ∀ s, WithBase S.carrier (MixedVariables n I) s → Z s) :
      (fun s => lift v s ∘ ren s) = v := by
    funext s i
    cases s <;> cases i <;> rfl
  let R (φ : SortedFormula L E (WithBase S.carrier (MixedVariables n I))) := φ.relabel ren
  unfold RealizesFinitelySatisfiableTypes
  intro Δ hΔ
  obtain ⟨v, hv, hreal⟩ := head.saturated n I hI (R '' Δ) (by
    intro T hT
    obtain ⟨T', hT', he⟩ := Finset.subset_set_image_iff.mp hT
    obtain ⟨w, hw, h⟩ := hΔ T' hT'
    refine ⟨lift w, fun s a => by cases s <;> exact hw _ a, ?_⟩
    intro φ hφ
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp (he ▸ hφ)
    change (ψ.relabel ren).realize M₀ (lift w)
    rw [SortedFormula.realize_relabel, hlift]
    exact h ψ hψ)
  refine ⟨fun s => v s ∘ ren s, fun s a => by cases s <;> exact hv _ a, fun φ hφ => ?_⟩
  rw [← SortedFormula.realize_relabel]
  exact hreal (R φ) (mem_image_of_mem _ hφ)

/-- A provider of valid unary positioning schemes after fixing the VF and RV parameters. -/
@[expose] def HasMixedPositioningSchemes (S : SortedSubstructure M₀) (n : ℕ) : Prop :=
  ∀ (I : Type), Finite I →
  ∀ (D : Set (SortedAssignment Z (SumVariables (MixedVariables n I) U)))
    (G : Set (SortedAssignment Z (SumVariables (SumVariables (MixedVariables n I) U) U))),
    SortedDefinableOver M₀ S.carrier D → SortedDefinableOver M₀ S.carrier G →
    ∀ (f : SortedAssignment Z (MixedVariables n I) → K → K),
      (∀ p (a b : fieldAssignment 1 Z), appendAssignments p a ∈ D →
        (appendAssignments (appendAssignments p a) b ∈ G ↔ f p (a .vf 0) = b .vf 0)) →
      ∀ p, ∃ W : PositioningLeafScheme M₀ S (MixedVariables n I), W.valid O hO.out P S D G p

theorem hasPositioningLabels_of_schemes
    (I : CovarianceInputs (L := L) O P F)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (schemes : HasMixedPositioningSchemes S n)
    {A : Fam (n + 2) k} {B : Fam (n + 1) (k + 1)} {f : Pt (n + 2) A.tags → Pt (n + 2) B.tags}
    (H : ProperContractionHead A B f) : HasPositioningLabels H := by
  let V := MixedVariables n B.tags
  let ren (s : TCsort) : MixedVariables (n + 1) B.tags s → SumVariables V U s :=
    match s with
    | .vf => Fin.cases (.inr 0) Sum.inl
    | .rv => Sum.inl
  let D : Set (SortedAssignment Z (SumVariables V U)) :=
    {a | (a .vf ∘ ren .vf, a .rv ∘ Sum.inl) ∈ B.carrier}
  let gmap (s : TCsort) : VRVars (Fin (n + 1) ⊕ Unit) B.tags s →
      SumVariables (SumVariables V U) U s :=
    match s with
    | .vf => Sum.elim (Sum.inl ∘ ren .vf) (fun _ => .inr 0)
    | .rv => Sum.inl ∘ Sum.inl
  let G : Set (SortedAssignment Z (SumVariables (SumVariables V U) U)) :=
    {a | (a .vf ∘ gmap .vf ∘ Sum.inl, a .rv ∘ Sum.inl ∘ Sum.inl) ∈ B.carrier ∧
      H.displacement (a .vf ∘ gmap .vf ∘ Sum.inl, a .rv ∘ Sum.inl ∘ Sum.inl) = a .vf (.inr 0)}
  let pfn (p : SortedAssignment Z V) (x : K) := H.displacement (Fin.cons x (p .vf), p .rv)
  have hD : SortedDefinableOver M₀ S.carrier D := B.definable.pullback_relabel ren
  have hG : SortedDefinableOver M₀ S.carrier G :=
    (H.displacement_graph I.section2.terms).pullback_relabel gmap
  have hdom (p : SortedAssignment Z V) (a : fieldAssignment 1 Z) :
      appendAssignments p a .vf ∘ ren .vf = Fin.cons (a .vf 0) (p .vf) :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  have hEval (p : SortedAssignment Z V) (a b : fieldAssignment 1 Z)
      (ha : appendAssignments p a ∈ D) :
      appendAssignments (appendAssignments p a) b ∈ G ↔ pfn p (a .vf 0) = b .vf 0 := by
    change ((appendAssignments p a .vf ∘ ren .vf,p .rv) ∈ B.carrier ∧
      H.displacement (appendAssignments p a .vf ∘ ren .vf,p .rv) = b .vf 0) ↔ _
    exact (and_iff_right (show (appendAssignments p a .vf ∘ ren .vf,p .rv) ∈ B.carrier from ha)).trans
      (by rw [hdom])
  obtain ⟨l,label,graph,shape⟩ := existsPositioningLeafLabel_of_schemes head
    (HeadPreparationHypotheses.saturated_mixed head B.tags B.finiteTags) D G hD hG pfn hEval
    (schemes B.tags B.finiteTags D G hD hG pfn hEval)
  let code (p : Pt (n + 1) B.tags) := label (appendAssignments
    (mixedAssignment (p.1 ∘ Fin.succ) p.2) (positioningFieldPoint (p.1 0)))
  refine ⟨l,code,?_,?_⟩
  · let rr (s : TCsort) : SumVariables (SumVariables V U) (RVVariables (Fin l)) s →
        VRVars (Fin (n + 1)) (B.tags ⊕ Fin l) s :=
      match s with
      | .vf => Sum.elim (Sum.elim Fin.succ (fun _ => 0)) PEmpty.elim
      | .rv => Sum.elim (Sum.elim Sum.inl Empty.elim) Sum.inr
    unfold DefinableRelation at graph
    apply definable_of_iff (graph.pullback_relabel rr)
    intro a
    have em : (fun s => a s ∘ rr s ∘ Sum.inl) = appendAssignments
        (mixedAssignment (a .vf ∘ Fin.succ) (a .rv ∘ Sum.inl)) (positioningFieldPoint (a .vf 0)) := by
      funext s i
      cases s
      · rcases i with i | i
        · rfl
        · rfl
      · rcases i with i | i
        · rfl
        · exact i.elim
    change label (fun s => a s ∘ rr s ∘ Sum.inl) = a .rv ∘ Sum.inr ↔ _
    rw [em]
    rfl
  · intro b r x hx
    let p := mixedAssignment b r
    have hEq (y : K) : appendAssignments p (positioningFieldPoint y) ∈ D ↔
        (Fin.cons y b,r) ∈ B.carrier := by
      change (appendAssignments p (positioningFieldPoint y) .vf ∘ ren .vf,r) ∈ B.carrier ↔ _
      rw [hdom]
      rfl
    have hl (y : K) : code (Fin.cons y b,r) = label (appendAssignments p (positioningFieldPoint y)) := by
      simp only [code, Fin.cons_comp_succ, Fin.cons_zero, p]
    have heq : {y | appendAssignments p (positioningFieldPoint y) ∈ D ∧
        label (appendAssignments p (positioningFieldPoint y)) =
          label (appendAssignments p (positioningFieldPoint x))} =
        {y | (Fin.cons y b,r) ∈ B.carrier ∧ code (Fin.cons y b,r) = code (Fin.cons x b,r)} :=
      Set.ext fun y => and_congr (hEq y) (by rw [hl, hl])
    have h := shape p x ((hEq x).mpr hx)
    change PositioningShape (O := O) _ (pfn p) at h
    rw [heq] at h
    exact h

/-- The chart hypotheses on the original base suffice when the head has one field
coordinate left and all other parameters are RV tags. -/
theorem hasPositioningLabels_zero
    (I : CovarianceInputs (L := L) O P F)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (charts : PositioningChartHypotheses S)
    {A : Fam 2 k} {B : Fam 1 (k + 1)} {f : Pt 2 A.tags → Pt 2 B.tags}
    (H : ProperContractionHead A B f) : HasPositioningLabels H := by
  let V := RVVariables B.tags
  let D : Set (SortedAssignment Z (SumVariables V U)) :=
    {a | (a .vf ∘ Sum.inr, a .rv ∘ Sum.inl) ∈ B.carrier}
  let pfn (p : SortedAssignment Z V) (x : K) :=
    H.displacement (fun _ => x, p .rv)
  let G : Set (SortedAssignment Z (SumVariables (SumVariables V U) U)) :=
    {a | (a .vf ∘ Sum.inl ∘ Sum.inr, a .rv ∘ Sum.inl ∘ Sum.inl) ∈ B.carrier ∧
      H.displacement (a .vf ∘ Sum.inl ∘ Sum.inr, a .rv ∘ Sum.inl ∘ Sum.inl) = a .vf (.inr 0)}
  let dmap (s : TCsort) : MixedVariables 1 B.tags s → SumVariables V U s :=
    match s with
    | .vf => Sum.inr
    | .rv => Sum.inl
  have hD : SortedDefinableOver M₀ S.carrier D := B.definable.pullback_relabel dmap
  let gmap (s : TCsort) : VRVars (Fin 1 ⊕ Unit) B.tags s → SumVariables (SumVariables V U) U s :=
    match s with
    | .vf => Sum.elim (Sum.inl ∘ Sum.inr) (fun _ => .inr 0)
    | .rv => Sum.inl ∘ Sum.inl
  have hG : SortedDefinableOver M₀ S.carrier G :=
    (H.displacement_graph I.section2.terms).pullback_relabel gmap
  have eta (x : K) (b : Fin 0 → K) : (fun _ : Fin 1 => x) = Fin.cons x b := by
    funext i
    rw [Fin.eq_zero i]
    rfl
  obtain ⟨eps, he, hs⟩ := I.section2.nontrivial
  obtain ⟨l, label, graph, shape⟩ := existsPositioningLeafLabel_rv B.finiteTags head charts he hs
    D G hD hG pfn (by
      intro p a b ha
      have hf : (fun _ : Fin 1 => a .vf 0) = a .vf := funext fun i => by rw [Fin.eq_zero i]
      change ((a .vf,p .rv) ∈ B.carrier ∧
        H.displacement (a .vf,p .rv) = b .vf 0) ↔
        H.displacement ((fun _ => a .vf 0),p .rv) = b .vf 0
      exact hf.symm ▸ and_iff_right (show (a .vf,p .rv) ∈ B.carrier from ha))
  let code (p : Pt 1 B.tags) := label (appendAssignments (rvAssignment p.2) (fieldTupleAssignment p.1))
  refine ⟨l,code,?_,?_⟩
  · let rr (s : TCsort) : SumVariables (SumVariables V U) (RVVariables (Fin l)) s →
        VRVars (Fin 1) (B.tags ⊕ Fin l) s :=
        match s with
        | .vf => Sum.elim (Sum.elim PEmpty.elim id) PEmpty.elim
        | .rv => Sum.elim (Sum.elim Sum.inl Empty.elim) Sum.inr
    unfold DefinableRelation at graph
    apply definable_of_iff (graph.pullback_relabel rr)
    intro a
    have em : (fun s => a s ∘ rr s ∘ Sum.inl) =
        appendAssignments (rvAssignment (a .rv ∘ Sum.inl)) (fieldTupleAssignment (a .vf)) := by
      funext s i
      cases s
      · rcases i with i | i
        · exact i.elim
        · rfl
      · rcases i with i | i
        · rfl
        · exact i.elim
    change label (fun s => a s ∘ rr s ∘ Sum.inl) = a .rv ∘ Sum.inr ↔ _
    rw [em]
    rfl
  · intro b r x hx
    have hx' : appendAssignments (rvAssignment r) (positioningFieldPoint x) ∈ D := by
      change ((fun _ : Fin 1 => x), r) ∈ B.carrier
      rwa [eta x b]
    have h := shape (rvAssignment r) x hx'
    have heq : {y | appendAssignments (rvAssignment r) (positioningFieldPoint y) ∈ D ∧
          label (appendAssignments (rvAssignment r) (positioningFieldPoint y)) =
            label (appendAssignments (rvAssignment r) (positioningFieldPoint x))} =
        {y | (Fin.cons y b,r) ∈ B.carrier ∧ code (Fin.cons y b,r) = code (Fin.cons x b,r)} := by
      ext y
      change (((fun _ : Fin 1 => y),r) ∈ B.carrier ∧ code ((fun _ => y),r) = code ((fun _ => x),r)) ↔ _
      rw [eta y b, eta x b]
      rfl
    change PositioningShape (O := O) _ (pfn (rvAssignment r)) at h
    rw [heq] at h
    have hr : (rvAssignment (X := Z) r) .rv = r := rfl
    simpa only [pfn, hr, eta _ b] using h

/-- Two proper heads with their positioning labels give 2-cells in run order. -/
theorem exists_properTwoCellHeads_of_labels
    (I : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S)
    (pts : BaseVFPoints S) (A : Fam (n + 2) k)
    (hA : IsProperInvariant O A.carrier) (hdb : IsDoublyBoundedVF O (Prod.fst '' A.carrier))
    (charts : ∀ {B : Fam (n + 1) (k + 1)} {f : Pt (n + 2) A.tags → Pt (n + 2) B.tags}
      (H : ProperContractionHead A B f), HasPositioningLabels H) :
    ∃ (B : Fam (n + 1) (k + 1)) (D : Fam n (k + 2))
      (f : Pt (n + 2) A.tags → Pt (n + 2) B.tags)
      (g : Pt (n + 1) B.tags → Pt (n + 1) D.tags),
      Nonempty (ProperContractionHead A B f) ∧ Nonempty (ProperContractionHead B D g) ∧
      TwoHeadCellFibers (A := A) (B := B) (D := D) f g := by
  obtain ⟨B,f,H,d,hd,hd0,hInv,hLo,hLead⟩ := exists_properFirstHead I Pin pts A hA hdb
  obtain ⟨l,label,hLabel,hShape⟩ := charts H
  obtain ⟨ρ,D,g,J,hρ,hmove,hcell⟩ :=
    exists_properPositioningRefinement I Pin pts H hd hd0 hInv hLo hLead label hLabel
  refine ⟨B,D,f,g,⟨H⟩,⟨J⟩,?_⟩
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
  have hq' : contractHead g p = q := hit x₀ hx₀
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

end

end IntegrationTCVF.Section5

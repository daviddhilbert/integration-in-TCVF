module

public import TCVFSection5.StandardContractions
public import TCVFSection5.Lemma514Preparation
import all TCVFSection4.DiamondPreparation
import all TCVFSection4.CenterPreparation

/-!
# Proper contraction heads

Head hulls and the construction of proper contraction heads from numbered
preparations, including the retained family and its selected coordinates.
-/

public section

namespace IntegrationTCVF.Section5

/-! ## The head hull -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder FirstOrder.Language Set Filter Topology

open scoped Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {F : OrderedFieldTerms L}

local notation "Pt" => fun (n r : ℕ) => PreparationPoint O (Fin n) (Fin r)
attribute [local instance] Preorder.topology

variable {n r : ℕ} {D : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}

variable (O) in
/-- Fill out the leading-term discs in the head without changing any tail coordinate. -/
@[expose] def headHull (D : Set (Pt (n + 1) r)) : Set (Pt (n + 1) r) :=
  {p | ∃ x : K, (Fin.cons (α := fun _ => K) x (p.1 ∘ Fin.succ), p.2) ∈ D ∧ rv O x = rv O (p.1 0)}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem subset_headHull : D ⊆ headHull O D := by
  intro p hp
  refine ⟨p.1 0, ?_, rfl⟩
  have he : Fin.cons (p.1 0) (p.1 ∘ Fin.succ) = p.1 := Fin.cons_self_tail p.1
  rwa [he, Prod.eta]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem headHull_subset_rvHull : headHull O D ⊆ rvHull O D := by
  rintro p ⟨x, hx, he⟩
  refine ⟨(Fin.cons (α := fun _ => K) x (p.1 ∘ Fin.succ), p.2), hx, Prod.ext (funext fun i => ?_) rfl⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [polydiscRVMap, Function.comp_apply, Fin.cons_zero] using he
  · simp only [polydiscRVMap, Function.comp_apply, Fin.cons_succ]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem headFiber_headHull (a : Fin n → K) :
    headFiber (headHull O D) a = rvHull O (headFiber D a) := by
  ext p
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨((fun _ => x), p.2), ?_, Prod.ext (funext fun i => ?_) rfl⟩
    · change (Fin.cons x a, p.2) ∈ D
      simpa only [Fin.cons_comp_succ] using hx
    · rw [Fin.eq_zero i]
      simpa only [polydiscRVMap, Function.comp_apply, Fin.cons_zero] using he
  · rintro ⟨q, hq, he⟩
    have ht : q.2 = p.2 := congrArg (fun y : (Fin 1 → RV0 O) × (Fin r → RV0 O) => y.2) he
    refine ⟨q.1 0, ?_, ?_⟩
    · change (Fin.cons (q.1 0) a, q.2) ∈ D at hq
      simpa only [Fin.cons_comp_succ, ht] using hq
    · simpa only [polydiscRVMap, Function.comp_apply, Fin.cons_zero] using
        congrFun (congrArg Prod.fst he) 0

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem headHull_head_lower {ρ : O.ValueGroup} (hlo : ∀ p ∈ D, ρ ≤ O.valuation (p.1 0)) :
    ∀ p ∈ headHull O D, ρ ≤ O.valuation (p.1 0) := by
  rintro p ⟨x, hx, he⟩
  rw [← unsignedValue_rv, ← he, unsignedValue_rv]
  simpa only [Fin.cons_zero] using hlo (Fin.cons (α := fun _ => K) x (p.1 ∘ Fin.succ), p.2) hx

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem isInvariant_headHull {ρ : O.ValueGroup} (hρ : ρ ≠ 0)
    (hinv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => ρ) (vfFiber D t))
    (hlo : ∀ p ∈ D, ρ ≤ O.valuation (p.1 0)) :
    ∀ t : Fin r → RV0 O, IsInvariant O (fun _ : Fin (n + 1) => ρ) (vfFiber (headHull O D) t) := by
  intro t
  refine (isInvariant_const_iff hρ).mpr ?_
  rintro a ⟨x, hx, he⟩ w hw
  change (Fin.cons (α := fun _ => K) x (a ∘ Fin.succ), t) ∈ D at hx
  have hclose (i : Fin (n + 1)) :
      O.valuation ((Fin.cons (α := fun _ => K) x (w ∘ Fin.succ) : Fin (n + 1) → K) i -
        Fin.cons (α := fun _ => K) x (a ∘ Fin.succ) i) < ρ := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero, sub_self, map_zero] using zero_lt_iff.mpr hρ
    · simpa only [Fin.cons_succ, Function.comp_apply] using hw j.succ
  have hmem := (isInvariant_const_iff hρ).mp (hinv t) _ hx (mem_openPolydisc.mpr hclose)
  have ha0 := headHull_head_lower hlo (a, t) ⟨x, hx, he⟩
  exact ⟨x, hmem, he.trans (rv_eq_of_valuation_sub_lt ((hw 0).trans_le ha0)).symm⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem isProperInvariant_headHull (hp : IsProperInvariant O D) {ρ : O.ValueGroup} (hρ : ρ ≠ 0)
    (hinv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => ρ) (vfFiber D t))
    (hlo : ∀ p ∈ D, ρ ≤ O.valuation (p.1 0)) : IsProperInvariant O (headHull O D) :=
  IsProperInvariant.subset_bounded (isProperInvariant_rvHull hp) headHull_subset_rvHull
    ⟨ρ, hρ, isInvariant_headHull hρ hinv hlo⟩

theorem mixedPred_headHull
    (hD : MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1)) (R := Fin r)
      (fun v t => (v, t) ∈ D)) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1)) (R := Fin r)
      (fun v t => (v, t) ∈ headHull O D) := by
  let e : Fin (n + 1) → Fin (n + 1) ⊕ Unit := Fin.cases (.inr ()) (Sum.inl ∘ Fin.succ)
  have hrv : MixedPred (O := O) (J := L) (P := P) S
      (I := Fin (n + 1) ⊕ Unit) (R := Fin r ⊕ Unit)
      (fun v t => t (.inr ()) = rv O (v (.inr ())) ∧ t (.inr ()) = rv O (v (.inl 0))) :=
    (mixedPred_rv_eq _ _).and (mixedPred_rv_eq _ _)
  refine (((hD.comap e Sum.inl).and hrv).exists_mixed (Y := Unit) (Z := Unit)).congr fun v t => ?_
  have he (x : Unit → K) : Sum.elim v x ∘ e = Fin.cons (α := fun _ => K) (x ()) (v ∘ Fin.succ) := by
    funext i
    exact Fin.cases (motive := fun i => (Sum.elim v x ∘ e) i = Fin.cons (α := fun _ => K) (x ()) (v ∘ Fin.succ) i)
      rfl (fun _ => rfl) i
  simp only [he, Sum.elim_inl, Sum.elim_inr, Function.comp_def]
  exact ⟨fun ⟨x, s, hx, hs, hv⟩ => ⟨x (), hx, hs.symm.trans hv⟩,
    fun ⟨x, hx, hv⟩ => ⟨fun _ => x, fun _ => rv O x, hx, rfl, hv⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem headFiber_isCenterPullback {M : ℕ} {d : K} {c : Fin M → (Fin n → K) → K}
    (hdec : ∀ (a : Fin n → K) (t : Fin r → RV0 O) (x x' : K),
      (∀ j, truncRV O d (x - c j a) = truncRV O d (x' - c j a)) →
      (((Fin.cons (α := fun _ => K) x a : Fin (n + 1) → K), t) ∈ D ↔
        ((Fin.cons (α := fun _ => K) x' a : Fin (n + 1) → K), t) ∈ D)) (a : Fin n → K) :
    IsCenterPullback 0 d (fun j _ => c j a) (headFiber D a) := by
  intro p hp q hq hlabel
  have ht : q.2 = p.2 := congrArg (fun y : (Fin 1 → RV0 O) × (Fin r → RV0 O) => y.2) hq
  change (Fin.cons (α := fun _ => K) (p.1 0) a, p.2) ∈ D at hp
  change (Fin.cons (α := fun _ => K) (q.1 0) a, q.2) ∈ D
  rw [ht]
  exact (hdec a p.2 (q.1 0) (p.1 0) hlabel).mpr hp

end

/-! ## Numbered heads and their retained families -/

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

/-- Renumbering the tags preserves all three parts of proper invariance. -/
theorem numberedFamily_isProperInvariant {n k r : ℕ} (A : Fam n k) (src : Fin r ≃ A.tags)
    (hA : IsProperInvariant O A.carrier) : IsProperInvariant O (numberedFamily A src) := by
  obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hA.bounded
  obtain ⟨δ, hδ, hd⟩ := (isDoublyBoundedRV_iff _).mp hA.doublyBounded
  obtain ⟨γ, hγ, hi⟩ := hA.radius
  refine ⟨(isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩, (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, ?_⟩,
    γ, hγ, fun t => hi (t ∘ src.symm)⟩
  · rintro _ ⟨⟨a, t⟩, ht, rfl⟩ i
    exact hb a ⟨(a, t ∘ src.symm), ht, rfl⟩ i
  · rintro _ ⟨⟨a, t⟩, ht, rfl⟩ i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      hd (t ∘ src.symm) ⟨(a, t ∘ src.symm), ht, rfl⟩ (src i)

/-- Continuity and locally constant output tags give proper covariance for a definable
injection that retains its input tags. -/
theorem properCovariant_of_head_components {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {n r s : ℕ}
    {A : Set (Pt n (Fin r))} {f : Pt n (Fin r) → Pt n (Fin s)}
    (hA : IsProperInvariant O A) (hB : IsProperInvariant O (f '' A)) (hinj : InjOn f A)
    (hgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    (old : Fin r → Fin s) (hkeep : ∀ p ∈ A, (f p).2 ∘ old = p.2)
    (hcont : ∀ u, ContinuousOn (fiberMap f u) (vfFiber A u) ∧
      ∀ a ∈ vfFiber A u, ∀ᶠ b in 𝓝[vfFiber A u] a, (f (b, u)).2 = (f (a, u)).2) :
    IsProperCovariant (L := L) O P A f := by
  classical
  let g (p : Pt n (Fin r)) : Pt n (Fin s) := if p ∈ A then f p else (0, 0)
  have he : EqOn g f A := fun _ hp => ite_eq_left hp
  have hg : MapDefinable (L := L) (P := P) g := by
    have hdef := MixedPred.toTop (mixedPred_graph_domain hgraph)
    have hv := MixedPred.iInter fun i : Fin n => MixedPred.eq_zero (S := ⊤ₛ) I.section2.terms
      (I := Fin n ⊕ Fin n) (R := Fin r ⊕ Fin s) (Sum.inr i)
    have hr := MixedPred.iInter fun i : Fin s =>
      mixedPred_rv_eq_param (S := ⊤ₛ) (I := Fin n ⊕ Fin n) (R := Fin r ⊕ Fin s)
        (Sum.inr i) (0 : RV0 O) (mem_univ _)
    refine ((MixedPred.toTop hgraph).or (((hdef.comap Sum.inl Sum.inl).not.and hv).and hr)).congr
      fun v t => ?_
    by_cases hp : (v ∘ Sum.inl, t ∘ Sum.inl) ∈ A
    · simp [g, GraphOn, hp]
    · simp only [g, GraphOn, hp, false_and, not_false_eq_true, true_and, false_or, ite_false, Prod.mk.injEq]
      exact and_congr ⟨fun h => (funext h).symm, fun h => congrFun h.symm⟩
        ⟨fun h => (funext h).symm, fun h => congrFun h.symm⟩
  have hd (u v) : fiberDom A g u v = fiberDom A f u v := by
    ext a
    constructor <;> intro ha
    · exact ⟨ha.1, (he ha.1).symm ▸ ha.2⟩
    · exact ⟨ha.1, he ha.1 ▸ ha.2⟩
  have hem (u) : EqOn (fiberMap g u) (fiberMap f u) (vfFiber A u) :=
    fun _ ha => congrArg Prod.fst (he ha)
  have hr (u v) : fiberRan A g u v = fiberRan A f u v := by
    rw [fiberRan, fiberRan, hd]
    exact (hem u |>.mono fun _ ha => ha.1).image_eq
  have hindex : fiberIndex A g = fiberIndex A f := by
    ext t
    change (fiberDom A g _ _).Nonempty ↔ (fiberDom A f _ _).Nonempty
    rw [hd]
  have hgc := prepCovariant_of_retains I (mixedPred_graph_domain hgraph) hg hA (he.image_eq.symm ▸ hB)
    (hinj.congr he.symm) (fun t => t ∘ old) (fun p hp => by rw [he hp]; exact hkeep p hp) (fun u => by
      refine ⟨(hcont u).1.congr (hem u), fun a ha => ?_⟩
      filter_upwards [self_mem_nhdsWithin, (hcont u).2 a ha] with b hb h
      rw [he hb, he ha]
      exact h)
  obtain ⟨α, β, hα, hβ, hrad⟩ := hgc.radii
  refine ⟨hA.bounded, hB.bounded, hA.doublyBounded, hB.doublyBounded,
    α, β, hindex ▸ hα, hindex ▸ hβ, fun u hu => ?_⟩
  obtain ⟨ha, hb, hc, hdom, hran⟩ := hrad u (hindex.symm ▸ hu)
  rw [hd] at hc hdom
  rw [hr] at hran
  refine ⟨ha, hb, ?_, hdom, hran⟩
  intro x hx y hy hxy j
  rw [← hem _ hx.1, ← hem _ hy.1]
  exact hc x hx y hy hxy j

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem proper_head_projection {n r : ℕ} {W : Set (Pt (n + 1) (Fin r))}
    (hW : IsProperInvariant O W) :
    IsProperInvariant O ((fun p : Pt (n + 1) (Fin r) => (p.1 ∘ Fin.succ, p.2)) '' W) := by
  obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hW.bounded
  obtain ⟨δ, hδ, hi⟩ := hW.radius
  refine ⟨(isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩, ?_, δ, hδ, fun t => ?_⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ i
    exact hb p.1 ⟨p, hp, rfl⟩ i.succ
  · rw [Set.image_image]
    exact hW.doublyBounded
  · refine (isInvariant_const_iff hδ).mpr ?_
    rintro _ ⟨p, hp, hp'⟩ a ha
    have ht : p.2 = t := congrArg Prod.snd hp'
    subst t
    have htail : p.1 ∘ Fin.succ = _ := congrArg Prod.fst hp'
    have hpa : (Fin.cons (p.1 0) a, p.2) ∈ W :=
      (isInvariant_const_iff hδ).mp (hi p.2) p.1 hp (by
        rw [mem_openPolydisc] at ha ⊢
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using zero_lt_iff.mpr hδ
        · rw [Fin.cons_succ, ← show (p.1 ∘ Fin.succ) j = p.1 j.succ from rfl, htail]
          exact ha j)
    exact ⟨(Fin.cons (p.1 0) a, p.2), hpa, Prod.ext (Fin.cons_comp_succ (p.1 0) a) rfl⟩

private theorem headwise_injective {n r s : ℕ}
    {A : Set (Pt (n + 1) (Fin r))} {f : Pt (n + 1) (Fin r) → Pt (n + 1) (Fin s)}
    (hkeep : ∀ p ∈ A, (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ)
    (hspecial : ∀ a : Fin n → K,
      IsContProperSpecialCovariant (SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a))
        (headFiber A a) (fun p => let q := f (Fin.cons (p.1 0) a, p.2); (fun _ => q.1 0, q.2))) :
    InjOn f A := by
  intro p hp q hq he
  let a := p.1 ∘ Fin.succ
  have htail : q.1 ∘ Fin.succ = a :=
    (hkeep q hq).symm.trans ((congrArg (fun y : Pt (n + 1) (Fin s) => y.1 ∘ Fin.succ) he).symm.trans
      (hkeep p hp))
  have hp' : Fin.cons (p.1 0) a = p.1 := Fin.cons_self_tail _
  have hq' : Fin.cons (q.1 0) a = q.1 := htail ▸ Fin.cons_self_tail q.1
  have h₁ : ((fun _ : Fin 1 => p.1 0), p.2) ∈ headFiber A a := by
    change (Fin.cons (p.1 0) a, p.2) ∈ A
    rwa [hp']
  have h₂ : ((fun _ : Fin 1 => q.1 0), q.2) ∈ headFiber A a := by
    change (Fin.cons (q.1 0) a, q.2) ∈ A
    rwa [hq']
  have h := (hspecial a).toProper.injOn h₁ h₂ (by simp only [hp', hq', he])
  have ht : p.2 = q.2 := congrArg (fun y : Pt 1 (Fin r) => y.2) h
  exact Prod.ext (by rw [← hp', ← hq', congrFun (congrArg Prod.fst h) 0]) ht

/-- A numbered proper preparation packages into a retained head with its exact tag
enumeration, image, and selected coordinates. -/
theorem exists_properContractionHead_numbered_data {F : OrderedFieldTerms L}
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
    ∃ (B : Fam n (k + 1)) (g : Pt (n + 1) A.tags → Pt (n + 1) B.tags) (dst : Fin s ≃ B.tags),
      Nonempty (ProperContractionHead A B g) ∧ numberedMap src dst g = f ∧
      numberedFamily B dst = contractHead f '' numberedFamily A src ∧
      dst.symm (B.select (Fin.last k)) = lead ∧
      ∀ j : Fin k, dst.symm (B.select j.castSucc) = old (src.symm (A.select j)) := by
  let D := numberedFamily A src
  let W := f '' D
  let proj (p : Pt (n + 1) (Fin s)) := (p.1 ∘ Fin.succ, p.2)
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
  have hsel (p : Pt (n + 1) (Fin s)) (v : Fin (k + 1) → RV0 O) (hv : p.2 ∘ sel = v)
      (j : Fin k) : p.2 (old (src.symm (A.select j))) = v j.castSucc := by
    simpa only [Function.comp_apply, sel, Fin.lastCases_castSucc] using congrFun hv j.castSucc
  let front : Fin (n + 1) → Fin (n + 1 + k) := Fin.castAdd k
  let back : Fin k → Fin (n + 1 + k) := Fin.natAdd (n + 1)
  let Dplus : Set (Pt (n + 1 + k) (Fin r)) :=
    {p | (p.1 ∘ front, p.2) ∈ D ∧ ∀ j, rv O (p.1 (back j)) = p.2 (src.symm (A.select j))}
  let fplus (p : Pt (n + 1 + k) (Fin r)) : Pt (n + 1 + k) (Fin s) :=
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
    have h := headwise_injective (S := S) (fun p hp => (hkeep p hp).1) hspecial hp.1 hq.1 hfront
    have ht : p.2 = q.2 := congrArg (fun z : Pt (n + 1) (Fin r) => z.2) h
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
    let qplus : Pt (n + 1 + k) (Fin r) := (Fin.append q.1 w, q.2)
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
  let g (p : Pt (n + 1) A.tags) : Pt (n + 1) B.tags := f (p.1, p.2 ∘ src)
  have hnumber : numberedMap src (Equiv.refl (Fin s)) g = f := by
    funext p
    have ht : (p.2 ∘ src.symm) ∘ src = p.2 := funext fun j =>
      congrArg p.2 (src.symm_apply_apply j)
    simp [numberedMap, g, ht]
  have hD₀ (p : Pt (n + 1) A.tags) (hp : p ∈ A.carrier) : (p.1, p.2 ∘ src) ∈ D := by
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
  refine ⟨B, g, Equiv.refl _, ⟨{
    srcArity := r
    dstArity := s
    src := src
    dst := Equiv.refl _
    old := old ∘ src.symm
    keep := ?_
    selected := fun j => by simp [B, sel]
    image := ?_
    sourceProper := hA
    targetProper := proper_head_projection hproper
    graph := hnumber.symm ▸ hgraph
    continuous := hnumber.symm ▸ hcont
    covariant := hnumber.symm ▸ hcov
    special := hnumber.symm ▸ fun a => (hspecial a).toProper
  }⟩, hnumber, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨h₁, h₂⟩ := hkeep (p.1, p.2 ∘ src) (hD₀ p hp)
    refine ⟨h₁, funext fun j => ?_⟩
    exact (congrFun h₂ (src.symm j)).trans (congrArg p.2 (src.apply_symm_apply j))
  · rw [hgW]
    have hlast : B.select (Fin.last k) = lead := by simp [B, sel]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨⟨f p, mem_image_of_mem f hp, rfl⟩, hlast.symm ▸ hlead p hp⟩
    · rintro p ⟨⟨q, hq, hq'⟩, hp⟩
      have htail : q.1 ∘ Fin.succ = p.1 ∘ Fin.succ := congrArg Prod.fst hq'
      have htag : q.2 = p.2 := congrArg (fun x : Pt n (Fin s) => x.2) hq'
      rw [hlast, ← htag] at hp
      simpa only [htail, htag, show Fin.cons (p.1 0) (p.1 ∘ Fin.succ) = p.1 from Fin.cons_self_tail p.1,
        Prod.eta] using hfull q hq (p.1 0) hp

  · change C = contractHead f '' D
    exact (image_comp proj f D).symm
  · simp [B, sel]
  · intro j
    simp [B, sel]

/-- The numbered preparation of a head gives a retained family by projecting its image. -/
theorem exists_properContractionHead_of_numbered {F : OrderedFieldTerms L}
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
      Nonempty (ProperContractionHead A B g) := by
  obtain ⟨B, g, _, hhead, _, _, _, _⟩ :=
    exists_properContractionHead_numbered_data I Pin A hA src f old lead hkeep hlead
      hproper hfull hgraph hcont hcov hspecial
  exact ⟨B, g, hhead⟩

end

/-! ## Existence of proper contraction heads -/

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

private abbrev HeadComponents (D : Set (Pt (n + 1) r)) (f : Pt (n + 1) r → Pt (n + 1) s) : Prop :=
  ∀ t, ContinuousOn (fiberMap f t) (vfFiber D t) ∧
    ∀ a ∈ vfFiber D t, ∀ᶠ b in 𝓝[vfFiber D t] a, (f (b, t)).2 = (f (a, t)).2

private abbrev UnarySpecial (D : Set (Pt (n + 1) r)) (f : Pt (n + 1) r → Pt (n + 1) s) : Prop :=
  ∀ a, IsContSpecialCovariant (SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a)) .proper
    (headFiber D a) (headFiberMap f a)

private theorem unarySpecial_comp {t : ℕ} {D : Set (Pt (n + 1) r)} {f : Pt (n + 1) r → Pt (n + 1) s}
    {g : Pt (n + 1) s → Pt (n + 1) t}
    (hkeep : ∀ p ∈ D, (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ)
    (hf : UnarySpecial (S := S) D f) (hg : UnarySpecial (S := S) (f '' D) g) :
    UnarySpecial (S := S) D (g ∘ f) := by
  intro a
  exact ((hf a).comp (by simpa only [headFiber_image_of_keep hkeep a] using hg a)).congr
    (headFiberMap_comp_of_keep hkeep a)

private theorem unarySpecial_regularize {D : Set (Pt (n + 1) r)} (hD : IsProperInvariant O D)
    {γ : O.ValueGroup} (hγ : γ ≠ 0) (hlo : ∀ p ∈ D, γ ≤ O.valuation (p.1 0)) :
    UnarySpecial (S := S) D (regularizeHead O) := by
  intro a
  have hi := headFiber_proper hD a
  exact (IsContSpecialCovariant.regularize (kind := .proper) _
    ⟨hi, headFiber_doublyBounded hD.bounded hγ hlo a, hi.doublyBounded⟩).congr
      (fun p _ => (regularizeHead_unary a p).symm)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem regularize_head_centerPullback {D : Set (Pt (n + 1) r)} {M : ℕ} {d : K}
    (c : Fin M → (Fin n → K) → (Fin r → RV0 O) → K)
    (hD : ∀ a, IsCenterPullback (0 : Fin 1) d (fun j p => c j a p.2) (headFiber D a)) (a : Fin n → K) :
    IsCenterPullback (0 : Fin 1) d (fun j p => c j a (p.2 ∘ Fin.natAdd 1))
      (headFiber (regularizeHead O '' D) a) := by
  rw [headFiber_regularizeHead_image]
  exact IntegrationTCVF.Section4.isCenterPullback_regularize (hD a)

private theorem regularize_head_graphOn {D : Set (Pt (n + 1) r)}
    (hD : MixedPred S (fun v t => (v, t) ∈ D)) : MixedPred S (GraphOn D (regularizeHead O)) :=
  (hD.comap Sum.inl Sum.inl).and (regularizeHead_graph.congr fun _ _ => by simp only [GraphOn, mem_univ, true_and])

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem full_head_image {D : Set (Pt (n + 1) r)}
    (hD : ∀ a, rvHull O (headFiber D a) = headFiber D a) :
    ∀ p ∈ D, ∀ x : K, rv O x = rv O (p.1 0) → (Fin.cons x (p.1 ∘ Fin.succ), p.2) ∈ D := by
  intro p hp x hx
  let a := p.1 ∘ Fin.succ
  have hy : ((fun _ : Fin 1 => p.1 0), p.2) ∈ headFiber D a := by
    change (Fin.cons (p.1 0) a, p.2) ∈ D
    rwa [show Fin.cons (p.1 0) a = p.1 from Fin.cons_self_tail p.1, Prod.eta]
  change ((fun _ : Fin 1 => x), p.2) ∈ headFiber D a
  apply (hD a).le
  exact ⟨((fun _ : Fin 1 => p.1 0), p.2), hy, Prod.ext (funext fun _ => hx.symm) rfl⟩

private structure PreparedHead (S : SortedSubstructure M₀) (D : Set (Pt (n + 1) r))
    (f : Pt (n + 1) r → Pt (n + 1) s) where
  old : Fin r → Fin s
  lead : Fin s
  keep : ∀ p ∈ D, (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ ∧ (f p).2 ∘ old = p.2
  leadingTerm : ∀ p ∈ D, rv O ((f p).1 0) = (f p).2 lead
  proper : IsProperInvariant O (f '' D)
  full : ∀ a, rvHull O (headFiber (f '' D) a) = headFiber (f '' D) a
  graph : MixedPred S (GraphOn D f)
  continuous : HeadComponents D f
  special : UnarySpecial (S := S) D f

private theorem exists_preparedHead (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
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
      ∃ (s : ℕ) (f : Pt (n + 1) r → Pt (n + 1) s), Nonempty (PreparedHead S B f) := by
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
      unarySpecial_regularize hBp hρv hBLo⟩⟩
    · intro a
      rw [headFiber_regularizeHead_image]
      exact rvHull_regularize (Subset.antisymm ((isCenterPullback_zero_iff 0 d _ _).mp (hPB a))
        (subset_rvHull O _))
    · exact regularize_head_graphOn hB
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
        (unarySpecial_comp (fun p _ => (headCenterLift_keeps (c₀ 0) d e p).1) hspecT H.special)⟩⟩
    · intro p hp
      obtain ⟨ht, ho⟩ := H.keep (T (R p)) (mem_image_of_mem T (mem_image_of_mem R hp))
      refine ⟨ht.trans (headCenterLift_keeps (c₀ 0) d e (R p)).1, funext fun j => ?_⟩
      exact (congrFun ho _).trans ((congrFun (headCenterLift_keeps (c₀ 0) d e (R p)).2 _).trans
        (regularizeHead_old p j))
    · exact fun p hp => H.leadingTerm (T (R p)) (mem_image_of_mem T (mem_image_of_mem R hp))

/-- A retained proper invariant family admits a proper contraction of its first coordinate. -/
theorem exists_properContractionHead (I : CovarianceInputs (L := L) O P F)
    (Pin : PreparationInputs S) (pts : BaseVFPoints S) {k : ℕ} (A : Fam (n + 1) k)
    (hA : IsProperInvariant O A.carrier) :
    ∃ (B : Fam n (k + 1)) (f : PreparationPoint O (Fin (n + 1)) A.tags →
      PreparationPoint O (Fin (n + 1)) B.tags), Nonempty (ProperContractionHead A B f) := by
  classical
  let _ := A.finiteTags
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin A.tags
  let D := numberedFamily A e.symm
  have hD : MixedPred S (fun a t => (a, t) ∈ D) := by
    have h : MixedPred S (fun a t => (a, t) ∈ A.carrier) := A.definable
    exact h.comap id e
  have hDp := numberedFamily_isProperInvariant A e.symm hA
  obtain ⟨d, hd, hd0, hDi⟩ := exists_head_base_radius I pts hD hDp
  let b := headBoundedPreparation (n := n) (r := r) O d
  let B₀ := b '' D
  let A₀ := headHull O B₀
  have hdv := (map_ne_zero O.valuation).mpr hd0
  have hbgraph := mixedPred_headBoundedPreparation_graph I.section2.terms hd hD
  have hB₀ := mixedPred_image hbgraph
  have hB₀p := isProperInvariant_headBoundedPreparation_image hd0 hDp hDi
  have hB₀i := isInvariant_headBoundedPreparation_image hd0 hDi
  have hB₀lo : ∀ p ∈ B₀, O.valuation d ≤ O.valuation (p.1 0) := by
    rintro _ ⟨p, _, rfl⟩
    exact headBoundedPreparation_head d p
  have hA₀ := mixedPred_headHull hB₀
  have hA₀p := isProperInvariant_headHull hB₀p hdv hB₀i hB₀lo
  have hA₀i := isInvariant_headHull hdv hB₀i hB₀lo
  obtain ⟨M, c, hc, hcc, hdec⟩ := exists_head_centers I Pin hB₀ hB₀i hd hd0
  let C (j : Fin M) (a : Fin n → K) (_ : Fin (r + 1) → RV0 O) := c j a
  have hCont (j) (t : Fin (r + 1) → RV0 O) : ContinuousOn (fun a => C j a t)
      ((fun v => v ∘ Fin.succ) '' vfFiber A₀ t) := by
    refine (hcc j).mono ?_
    rintro _ ⟨v, ⟨x, hx, _⟩, rfl⟩
    exact ⟨(Fin.cons x (v ∘ Fin.succ), t), hx, rfl⟩
  obtain ⟨s, g, ⟨H⟩⟩ := exists_preparedHead I pts hd hd0 M A₀ B₀ d C subset_headHull hA₀p hB₀p
    hA₀ hB₀ hd hd0 le_rfl hA₀i hB₀i (headHull_head_lower hB₀lo)
    (fun a => by rw [headFiber_headHull, rvHull_idem])
    (fun j => (hc j).comap id Empty.elim) hCont (headFiber_isCenterPullback hdec)
  let f := g ∘ b
  have himg : f '' D = g '' B₀ := image_comp _ _ _
  have hkeep p (hp : p ∈ D) : (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ ∧
      (f p).2 ∘ (H.old ∘ Fin.castAdd 1) = p.2 := by
    obtain ⟨ht, hr⟩ := H.keep (b p) (mem_image_of_mem b hp)
    exact ⟨ht.trans (headBoundedPreparation_tail d p), funext fun j =>
      (congrFun hr _).trans (congrFun (headBoundedPreparation_old d p) j)⟩
  have hlead p (hp : p ∈ D) : rv O ((f p).1 0) = (f p).2 H.lead :=
    H.leadingTerm (b p) (mem_image_of_mem b hp)
  have hprop : IsProperInvariant O (f '' D) := himg.symm ▸ H.proper
  have hfull p (hp : p ∈ f '' D) x (hx : rv O x = p.2 H.lead) :
      (Fin.cons x (p.1 ∘ Fin.succ), p.2) ∈ f '' D := by
    obtain ⟨q, hq, rfl⟩ := hp
    exact himg.symm ▸ full_head_image H.full _ (mem_image_of_mem g (mem_image_of_mem b hq)) x (hx.trans (hlead q hq).symm)
  have hgraph : MixedPred S (GraphOn D f) := mixedPred_graph_comp hbgraph H.graph
  have hcont : HeadComponents D f :=
    head_fiber_components_comp (continuousOn_headBoundedPreparation I hd0) H.continuous
  have hspecial (a : Fin n → K) : IsContProperSpecialCovariant
      (SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a)) (headFiber D a) (headFiberMap f a) := by
    have hbase : d ∈ (SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a)).carrier .vf :=
      ⟨SortedTerm.var (.inl ⟨d, hd⟩), rfl⟩
    have hs := H.special a
    rw [headFiber_headBoundedPreparation_image] at hs
    have hf : headFiberMap f a = headFiberMap g a ∘ boundedPreparation O d := by
      funext p
      have h := headFiberMap_comp_of_keep (D := (univ : Set (Pt (n + 1) r))) (g := g)
        (fun q _ => headBoundedPreparation_tail d q) a (show p ∈ headFiber univ a from mem_univ _)
      rw [← h]
      exact congrArg (headFiberMap g a) (headBoundedPreparation_unary d a p)
    rw [hf]
    exact .prepared d hbase hd0 (headFiber_proper hDp a) (isInvariant_headFiber hDi a) hs
  have hinj := IntegrationTCVF.Section5.headwise_injective (S := S) (fun p hp => (hkeep p hp).1) hspecial
  have hcov := properCovariant_of_head_components I hDp hprop hinj hgraph _ (fun p hp => (hkeep p hp).2) hcont
  exact exists_properContractionHead_of_numbered I Pin A hA e.symm f _ H.lead
    hkeep hlead hprop hfull hgraph (fun t u => (hcont t).1.mono fun _ h => h.1) hcov hspecial

end

end IntegrationTCVF.Section5

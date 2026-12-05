module

public import TCVFSection5.Lemma522Measured
public import TCVFSection5.Lemma514Preparation
public import TCVFSection5.TwoCellComparison
public import TCVFSection5.Lemma514Heads
public import TCVFSection5.Lemma521Proper
import all Section3.AffineSlopes
import all TCVFSection4.CenterPreparation
import all TCVFSection5.Lemma514Heads
import all TCVFSection4.DiamondPreparation

/-!
# Preparations for two-cell contractions

Preparations for products, singleton heads, and full RV pullbacks, together with
bounds, numbering, and common base radii for proper contraction heads.
-/

public section

noncomputable section

/-! ## Product, singleton, and RV pullback preparations -/

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology
open scoped IntegrationTCVF.Section3

variable {m n k : ℕ} {kind : SpecialKind}

/-- A pseudo head has only finitely many distinct singleton fibers over one exact VF tail,
even when the input RV tuple varies. -/
theorem finite_singleton_head_fibers [DenselyOrdered O.ValueGroup] {A : Fam (n + 1) k}
    (H : TaggedHeadContractionData A) (b : Fin n → K) :
    {x : K | ∃ t, {y : K | (y,b,t) ∈ A.verticalCarrier} = {x}}.Finite := by
  refine (H.finiteOffsets b).subset ?_
  rintro x ⟨t, ht⟩
  let Q := H.preparation b t
  have hx : (x,b,t) ∈ A.verticalCarrier := by
    have : x ∈ {y : K | (y,b,t) ∈ A.verticalCarrier} := ht ▸ mem_singleton x
    exact this
  have hsub : Q.label ⁻¹' {Q.label x} ⊆ {x} := by
    intro y hy
    have hy' := (H.constant b t x y (mem_singleton_iff.mp hy).symm).mp hx
    exact ht ▸ (show y ∈ {z : K | (z,b,t) ∈ A.verticalCarrier} from hy')
  have hz : Q.lead (Q.label x) = 0 := by
    by_contra hn
    rw [Q.label_fiber_eq_openDisc x hn] at hsub
    have hval : O.valuation (x - Q.offset (Q.label x)) ≠ 0 := by
      rw [← unsignedValue_rv, Q.leading]
      exact unsignedValue_ne_zero O hn
    obtain ⟨y, hy, z, hz, hyz⟩ := openDisc_nontrivial O x hval
    exact hyz ((mem_singleton_iff.mp (hsub hy)).trans (mem_singleton_iff.mp (hsub hz)).symm)
  exact ⟨t, Q.label x, (sub_eq_zero.mp ((rv_eq_zero_iff O).mp ((Q.leading x).trans hz))).symm⟩

private theorem proper_special_ne_zero_of_base {T : SortedSubstructure M₀} {r s : ℕ}
    {D : Set (Pt 1 (Fin r))} {g : Pt 1 (Fin r) → Pt 1 (Fin s)}
    (hg : IsProperSpecialCovariant T D g) {p : Pt 1 (Fin r)} (hp : p ∈ D)
    (hbase : ∀ c ∈ T.carrier .vf, c = 0) : p.1 0 ≠ 0 := by
  intro hzero
  cases hg with
  | special hg =>
    obtain ⟨_, hg⟩ := hg
    obtain ⟨δ, hδ, hbound⟩ := (isDoublyBoundedVF_iff _).mp hg.domain.2.1
    have h := (hbound p.1 ⟨p, hp, rfl⟩ 0).1
    rw [hzero, map_zero] at h
    exact hδ (le_antisymm h zero_le)
  | prepared c hc hc0 _ _ _ => exact hc0 (hbase c hc)

/-- A proper head over a base with no nonzero field point cannot prepare a point
whose head coordinate is zero. -/
theorem proper_head_ne_zero_of_base {A : Fam (n + 1) k} {B : Fam n (k + 1)} {f}
    (H : ProperContractionHead A B f) {p : Pt (n + 1) A.tags} (hp : p ∈ A.carrier)
    (hbase : ∀ c ∈ (SortedStructure.termGenerated M₀
      (centerAssignment O hO.out P S (p.1 ∘ Fin.succ))).carrier .vf, c = 0) : p.1 0 ≠ 0 := by
  let b := p.1 ∘ Fin.succ
  let q : Pt 1 (Fin H.srcArity) := (fun _ => p.1 0, p.2 ∘ H.src)
  have hq : q ∈ headFiber (numberedFamily A H.src) b := by
    change (Fin.cons (p.1 0) b, (p.2 ∘ H.src) ∘ H.src.symm) ∈ A.carrier
    rw [show Fin.cons (p.1 0) b = p.1 from Fin.cons_self_tail _,
      show (p.2 ∘ H.src) ∘ H.src.symm = p.2 from funext fun i => congrArg p.2 (H.src.apply_symm_apply i)]
    exact hp
  exact proper_special_ne_zero_of_base (H.special b) hq hbase

namespace ContractionPair
private def rvHeadLift {I : Type} (p : Pt (n + 1) I) : Pt (n + 1) (Fin 1 ⊕ I) :=
  (p.1, Sum.elim (fun _ => rv O (p.1 0)) p.2)

private abbrev rvHeadTarget (A : Fam (n + 1) k)
    (full : ∀ a t x, (a, t) ∈ A.carrier → rv O x = rv O (a 0) →
      (Fin.cons x (a ∘ Fin.succ), t) ∈ A.carrier) : Fam n (k + 1) where
  tags := Fin 1 ⊕ A.tags
  finiteTags := by let := A.finiteTags; infer_instance
  select := Fin.lastCases (.inl 0) (Sum.inr ∘ A.select)
  carrier := {p | ∃ x, (Fin.cons x p.1, p.2 ∘ Sum.inr) ∈ A.carrier ∧ rv O x = p.2 (.inl 0)}
  definable := by
    change MixedPred S (fun (a : Fin n → K) (t : Fin 1 ⊕ A.tags → RV0 O) =>
      ∃ x, (Fin.cons x a, t ∘ Sum.inr) ∈ A.carrier ∧ rv O x = t (.inl 0))
    let ix : Fin (n + 1) → Fin n ⊕ Fin 1 := Fin.cases (.inr 0) Sum.inl
    have hA : MixedPred S (fun a t => (a,t) ∈ A.carrier) := A.definable
    refine (((hA.comap ix Sum.inr).and (mixedPred_rv_eq (Sum.inr 0) (Sum.inl 0))).exists_vf
      (Y := Fin 1)).congr fun a t => ?_
    have h (x : Fin 1 → K) : Sum.elim a x ∘ ix = Fin.cons (x 0) a := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    exact ⟨fun ⟨x, hx, he⟩ => ⟨x 0, h x ▸ hx, he.symm⟩,
      fun ⟨x, hx, he⟩ => ⟨fun _ => x, (h (fun _ => x)).symm ▸ hx, he.symm⟩⟩
  finiteFibers a v := by
    obtain ⟨x, hx⟩ := rv_surjective O (v (Fin.last k))
    let g (t : A.tags → RV0 O) : Fin 1 ⊕ A.tags → RV0 O :=
      Sum.elim (fun _ => v (Fin.last k)) t
    refine ((A.finiteFibers (Fin.cons x a) (v ∘ Fin.castSucc)).image g).subset ?_
    rintro t ⟨⟨y, hy, ht⟩, hv⟩
    have hl : t (.inl 0) = v (Fin.last k) := by
      simpa only [Function.comp_apply, Fin.lastCases_last] using congrFun hv (Fin.last k)
    have hy' : (Fin.cons x a, t ∘ Sum.inr) ∈ A.carrier := by
      simpa only [Fin.cons_comp_succ] using full _ _ x hy (by
        rw [hx, Fin.cons_zero, ht]
        exact hl.symm)
    refine ⟨t ∘ Sum.inr, ⟨hy', funext fun i => ?_⟩, funext ?_⟩
    · simpa only [Function.comp_apply, Fin.lastCases_castSucc] using congrFun hv i.castSucc
    · rintro (i | i)
      · rw [Fin.eq_zero i]
        exact hl.symm
      · rfl

private theorem rvHeadTarget_lift_image (A : Fam (n + 1) k)
    (full : ∀ a t x, (a, t) ∈ A.carrier → rv O x = rv O (a 0) →
      (Fin.cons x (a ∘ Fin.succ), t) ∈ A.carrier) :
    rvHeadLift '' A.carrier = {q | (q.1 ∘ Fin.succ, q.2) ∈ (rvHeadTarget A full).carrier ∧
      rv O (q.1 0) = q.2 ((rvHeadTarget A full).select (Fin.last k))} := by
  ext q
  rw [show (rvHeadTarget A full).select (Fin.last k) = Sum.inl 0 by
    change Fin.lastCases (motive := fun _ => Fin 1 ⊕ A.tags) (.inl 0)
      (Sum.inr ∘ A.select) (Fin.last k) = _
    exact Fin.lastCases_last ..]
  change q ∈ rvHeadLift '' A.carrier ↔
    (∃ x, (Fin.cons x (q.1 ∘ Fin.succ), q.2 ∘ Sum.inr) ∈ A.carrier ∧
      rv O x = q.2 (.inl 0)) ∧ rv O (q.1 0) = q.2 (.inl 0)
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨p.1 0, ?_, rfl⟩, rfl⟩
    change (Fin.cons (p.1 0) (p.1 ∘ Fin.succ),p.2) ∈ A.carrier
    rw [show Fin.cons (p.1 0) (p.1 ∘ Fin.succ) = p.1 from Fin.cons_self_tail _]
    exact hp
  · rintro ⟨⟨x, hx, ht⟩, hq⟩
    refine ⟨(q.1,q.2 ∘ Sum.inr), ?_, Prod.ext rfl (funext ?_)⟩
    · have h := full _ _ (q.1 0) hx (by rw [Fin.cons_zero, ht, hq])
      rw [Fin.cons_comp_succ, show Fin.cons (q.1 0) (q.1 ∘ Fin.succ) = q.1 from
        Fin.cons_self_tail _] at h
      exact h
    · rintro (j | j)
      · rw [Fin.eq_zero j]
        exact hq
      · rfl

private theorem rvHeadTarget_invariant (A : Fam (n + 1) k)
    (full : ∀ a t x, (a, t) ∈ A.carrier → rv O x = rv O (a 0) →
      (Fin.cons x (a ∘ Fin.succ), t) ∈ A.carrier)
    (hA : IsProperInvariant O A.carrier) (hdb : IsDoublyBoundedVF O (Prod.fst '' A.carrier)) :
    IsProperInvariant O (rvHeadTarget A full).carrier := by
  obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hA.bounded
  obtain ⟨γ, hγ, hi⟩ := hA.radius
  obtain ⟨δ, hδ, hδb⟩ := (isDoublyBoundedVF_iff _).mp hdb
  obtain ⟨ε, hε, hεb⟩ := (isDoublyBoundedRV_iff _).mp hA.doublyBounded
  have hm : min δ ε ≠ 0 := (lt_min (zero_lt_iff.mpr hδ) (zero_lt_iff.mpr hε)).ne'
  refine ⟨(isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩,
    (isDoublyBoundedRV_iff _).mpr ⟨min δ ε, hm, ?_⟩, γ, hγ, fun t => ?_⟩
  · rintro _ ⟨⟨a,t⟩, ⟨x,hx,_⟩, rfl⟩ j
    exact hb _ ⟨_,hx,rfl⟩ j.succ
  · rintro _ ⟨⟨a,t⟩, ⟨x,hx,hr⟩, rfl⟩ j
    have widen {d y : O.ValueGroup} (h : d ≤ y ∧ y ≤ d⁻¹) (hd : min δ ε ≤ d) :
        min δ ε ≤ y ∧ y ≤ (min δ ε)⁻¹ :=
      ⟨hd.trans h.1, h.2.trans (inv_anti₀ (zero_lt_iff.mpr hm) hd)⟩
    rcases j with (j | j)
    · rw [Fin.eq_zero j, ← hr, unsignedValue_rv]
      exact widen (hδb _ ⟨_,hx,rfl⟩ 0) (min_le_left _ _)
    · exact widen (hεb _ ⟨_,hx,rfl⟩ j) (min_le_right _ _)
  · refine (isInvariant_const_iff hγ).mpr ?_
    rintro a ⟨x,hx,hr⟩ b hab
    refine ⟨x, (isInvariant_const_iff hγ).mp (hi (t ∘ Sum.inr)) _ hx ?_, hr⟩
    rw [mem_openPolydisc] at hab ⊢
    exact fun i => Fin.cases (by simpa using zero_lt_iff.mpr hγ) (fun j => hab j) i

private theorem rvHeadFiber_domain (A : Fam (n + 1) k) {r : ℕ} (e : Fin r ≃ A.tags)
    (hA : IsProperInvariant O A.carrier) (hdb : IsDoublyBoundedVF O (Prod.fst '' A.carrier))
    (a : Fin n → K) : SpecialKind.proper.Domain O (headFiber (numberedFamily A e) a) := by
  let D := headFiber (numberedFamily A e) a
  obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hA.bounded
  obtain ⟨γ, hγ, hi⟩ := hA.radius
  obtain ⟨δ, hδ, hδb⟩ := (isDoublyBoundedVF_iff _).mp hdb
  obtain ⟨ε, hε, hεb⟩ := (isDoublyBoundedRV_iff _).mp hA.doublyBounded
  have htags : IsDoublyBoundedRV O (Prod.snd '' D) := by
    refine (isDoublyBoundedRV_iff _).mpr ⟨ε, hε, ?_⟩
    rintro _ ⟨⟨x,t⟩, ht, rfl⟩ j
    have h := hεb (t ∘ e.symm) ⟨_,ht,rfl⟩ (e j)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h
  refine ⟨⟨(isBoundedVF_iff _).mpr ⟨β,hβ,?_⟩, htags, γ,hγ,?_⟩,
    (isDoublyBoundedVF_iff _).mpr ⟨δ,hδ,?_⟩, htags⟩
  · rintro _ ⟨⟨x,t⟩, hx, rfl⟩ i
    rw [Fin.eq_zero i]
    exact hb _ ⟨_,hx,rfl⟩ 0
  · intro t
    refine (isInvariant_const_iff hγ).mpr fun x hx y hy => ?_
    refine (isInvariant_const_iff hγ).mp (hi (t ∘ e.symm)) _ hx ?_
    rw [mem_openPolydisc] at hy ⊢
    exact fun i => Fin.cases (hy 0) (fun j => by simpa using zero_lt_iff.mpr hγ) i
  · rintro _ ⟨⟨x,t⟩, hx, rfl⟩ i
    rw [Fin.eq_zero i]
    exact hδb _ ⟨_,hx,rfl⟩ 0

private def rvProperHead (A : Fam (n + 1) k)
    (full : ∀ a t x, (a, t) ∈ A.carrier → rv O x = rv O (a 0) →
      (Fin.cons x (a ∘ Fin.succ), t) ∈ A.carrier)
    (hA : IsProperInvariant O A.carrier) (hdb : IsDoublyBoundedVF O (Prod.fst '' A.carrier)) :
    ProperContractionHead A (rvHeadTarget A full) rvHeadLift := by
  letI := A.finiteTags
  let r := Nat.card A.tags
  let e : Fin r ≃ A.tags := (Finite.equivFin _).symm
  let ef : Fin (1 + r) ≃ Fin 1 ⊕ A.tags := finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) e)
  let B := rvHeadTarget A full
  let D := numberedFamily A e
  let g (p : Pt (n + 1) (Fin r)) : Pt (n + 1) (Fin (1 + r)) :=
    (p.1, Fin.append (fun _ : Fin 1 => rv O (p.1 0)) p.2)
  have hg : numberedMap e ef rvHeadLift = g := by
    funext p
    refine Prod.ext rfl (funext fun j => ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [numberedMap, ef, rvHeadLift, g]
    · simp [numberedMap, ef, rvHeadLift, g]
  have ha : MixedPred S (fun a t => (a,t) ∈ D) := by
    have h : MixedPred S (fun a t => (a,t) ∈ A.carrier) := A.definable
    exact h.comap id e.symm
  have hgraph : MixedPred S (I := Fin (n + 1) ⊕ Fin (n + 1)) (R := Fin r ⊕ Fin (1 + r))
      (fun a t => g (a ∘ Sum.inl,t ∘ Sum.inl) = (a ∘ Sum.inr,t ∘ Sum.inr)) := by
    refine ((MixedPred.iInter fun i : Fin (n + 1) => MixedPred.eq_vf (.inl i) (.inr i)).and
      ((mixedPred_rv_eq (.inl 0) (.inr (Fin.castAdd r 0))).and
      (MixedPred.iInter fun i : Fin r => MixedPred.eq_rv (.inl i) (.inr (Fin.natAdd 1 i))))).congr
      fun a t => ?_
    constructor
    · rintro ⟨hv, hl, ht⟩
      refine Prod.ext (funext hv) (funext fun j => Fin.addCases (fun i => ?_) (fun i => ?_) j)
      · rw [Fin.eq_zero i]
        simpa [g] using hl.symm
      · simpa [g] using ht i
    · intro he
      exact ⟨congrFun (congrArg Prod.fst he), by simpa [g] using
        (congrFun (congrArg Prod.snd he) (Fin.castAdd r 0)).symm,
        fun i => by simpa [g] using congrFun (congrArg Prod.snd he) (Fin.natAdd 1 i)⟩
  have hB := rvHeadTarget_invariant A full hA hdb
  have hDgraph : MixedPred S (GraphOn D g) := (ha.comap Sum.inl Sum.inl).and hgraph
  refine {
    srcArity := r
    dstArity := 1 + r
    src := e
    dst := ef
    old := Sum.inr
    keep := fun _ _ => ⟨rfl,rfl⟩
    selected := by
      intro j
      change Fin.lastCases (motive := fun _ => Fin 1 ⊕ A.tags) (.inl 0)
        (Sum.inr ∘ A.select) j.castSucc = _
      exact Fin.lastCases_castSucc ..
    image := rvHeadTarget_lift_image A full
    sourceProper := hA
    targetProper := hB
    graph := hg.symm ▸ hDgraph
    continuous := by rw [hg]; exact fun _ _ => continuous_id.continuousOn
    covariant := ?_, special := ?_}
  · rw [hg]
    obtain ⟨β,hβ,hb⟩ := (isBoundedVF_iff _).mp hA.bounded
    obtain ⟨δ,hδ,hδb⟩ := (isDoublyBoundedVF_iff _).mp hdb
    obtain ⟨γ,hγ,hi⟩ := hA.radius
    obtain ⟨ε,hε,hεb⟩ := (isDoublyBoundedRV_iff _).mp hA.doublyBounded
    obtain ⟨η,hη,hηb⟩ := (isDoublyBoundedRV_iff _).mp hB.doublyBounded
    let ρ := min γ δ
    have hρ : ρ ≠ 0 := (lt_min (zero_lt_iff.mpr hγ) (zero_lt_iff.mpr hδ)).ne'
    have d (u : Fin r → RV0 O) (v : Fin (1 + r) → RV0 O) :
        IsInvariant O (fun _ => ρ) (fiberDom D g u v) := by
      refine (isInvariant_const_iff hρ).mpr ?_
      rintro a ⟨hda,hv⟩ b hab
      have hpa : (a,u ∘ e.symm) ∈ A.carrier := hda
      have hval := (hδb a ⟨_,hpa,rfl⟩ 0).1
      have hn : a 0 ≠ 0 := by
        intro hz
        rw [hz, map_zero] at hval
        exact hδ (le_antisymm hval zero_le)
      have hr := (rv_eq_rv_iff_valuation O hn).mpr
        (((mem_openPolydisc.mp hab) 0).trans_le ((min_le_right _ _).trans hval))
      refine ⟨(isInvariant_const_iff hγ).mp (hi (u ∘ e.symm)) _ hpa
        (openPolydisc_mono a (min_le_left _ _) hab), ?_⟩
      exact (congrArg (fun t : Fin 1 → RV0 O => Fin.append t u) (funext fun _ => hr)).trans hv
    have hgdef : MapDefinable (L := L) (P := P) g := MixedPred.toTop hgraph
    have hρdef := valueGraphDefinable_const (MixedPred.toTop ha) hgdef ρ
    refine ⟨(isBoundedVF_iff _).mpr ⟨β,hβ,?_⟩, (isBoundedVF_iff _).mpr ⟨β,hβ,?_⟩,
      (isDoublyBoundedRV_iff _).mpr ⟨ε,hε,?_⟩, (isDoublyBoundedRV_iff _).mpr ⟨η,hη,?_⟩,
      fun _ => ρ, fun _ => ρ, hρdef, hρdef, fun u _ => ?_⟩
    · rintro _ ⟨⟨a,t⟩, hp, rfl⟩ j
      exact hb a ⟨(a,t ∘ e.symm),hp,rfl⟩ j
    · rintro _ ⟨_, ⟨⟨a,t⟩, hp, rfl⟩, rfl⟩ j
      exact hb a ⟨(a,t ∘ e.symm),hp,rfl⟩ j
    · rintro _ ⟨⟨a,t⟩, hp, rfl⟩ j
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using
        hεb (t ∘ e.symm) ⟨(a,t ∘ e.symm),hp,rfl⟩ (e j)
    · rintro _ ⟨_, ⟨⟨a,t⟩, hp, rfl⟩, rfl⟩ j
      let s := (g (a,t)).2 ∘ ef.symm
      have hs : (a ∘ Fin.succ,s) ∈ B.carrier := by
        have he := congrArg Prod.snd (congrFun hg (a,t))
        have hs' : s = (rvHeadLift (a,t ∘ e.symm)).2 := by
          funext i
          exact (congrFun he (ef.symm i)).symm.trans
            (congrArg (rvHeadLift (a,t ∘ e.symm)).2 (ef.apply_symm_apply i))
        rw [hs']
        refine ⟨a 0, ?_, rfl⟩
        change (Fin.cons (a 0) (a ∘ Fin.succ),t ∘ e.symm) ∈ A.carrier
        rw [show Fin.cons (a 0) (a ∘ Fin.succ) = a from Fin.cons_self_tail _]
        exact hp
      simpa only [s, Function.comp_apply, Equiv.symm_apply_apply] using hηb s ⟨_,hs,rfl⟩ (ef j)
    · refine ⟨hρ,hρ,fun _ _ _ _ h => h,d _ _,?_⟩
      change IsInvariant O (fun _ => ρ) (id '' fiberDom D g (leftPart u) (rightPart u))
      rw [image_id]
      exact d _ _
  · rw [hg]
    intro a
    convert IsProperSpecialCovariant.special
      (IsSpecialCovariant.regularize _ (rvHeadFiber_domain A e hA hdb a)) using 1
    funext p
    exact Prod.ext (funext fun i => by rw [Fin.eq_zero i]; rfl) (by
      change Fin.append (fun _ : Fin 1 => rv O (p.1 0)) p.2 = Fin.append (rv O ∘ p.1) p.2
      rw [show (fun _ : Fin 1 => rv O (p.1 0)) = rv O ∘ p.1 from
        funext fun i => by rw [Fin.eq_zero i]; rfl])

private def reverseHistories (X Y R : Type u) : Y ⊕ (X ⊕ R) ≃ X ⊕ (Y ⊕ R) where
  toFun
    | .inl y => .inr (.inl y)
    | .inr (.inl x) => .inl x
    | .inr (.inr r) => .inr (.inr r)
  invFun
    | .inl x => .inr (.inl x)
    | .inr (.inl y) => .inl y
    | .inr (.inr r) => .inr (.inr r)
  left_inv := by rintro (y | (x | r)) <;> rfl
  right_inv := by rintro (x | (y | r)) <;> rfl

private abbrev rvProperOrder (X : Fam 2 0) (σ : Equiv.Perm (Fin 2))
    (hstart : IsRVHeadStart X) (hX : IsProperInvariant O X.carrier)
    (h : IsProperInvariant O (X.permuteVF σ).carrier)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' (X.permuteVF σ).carrier))
    (full : ∀ p ∈ (X.permuteVF σ).carrier, ∀ a, rv O ∘ a = rv O ∘ p.1 →
      (a,p.2) ∈ (X.permuteVF σ).carrier) : StandardContraction .proper X σ := by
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
  letI : Finite X.tags := X.finiteTags
  exact {
    headStart := hstart
    properDomain := fun _ => hX
    terminal := V
    lift := consLift rvHeadLift (consLift rvHeadLift id)
    run := .next (.proper (rvProperHead Y hfirst h hdb))
      (.next (.proper (rvProperHead U hsecond hU hUdb)) (.done V))
    arity := Nat.card (Fin 1 ⊕ (Fin 1 ⊕ X.tags))
    tags := (Finite.equivFin (Fin 1 ⊕ (Fin 1 ⊕ X.tags))).symm }

theorem rvProperOrder_permute (X : Fam 2 0) (σ : Equiv.Perm (Fin 2))
    (hX : IsProperInvariant O X.carrier) (hdb : IsDoublyBoundedVF O (Prod.fst '' X.carrier)) :
    IsProperInvariant O (X.permuteVF σ).carrier ∧
      IsDoublyBoundedVF O (Prod.fst '' (X.permuteVF σ).carrier) := by
  obtain ⟨γ,hγ,hγX⟩ := hX.radius
  obtain ⟨β,hβ,hb⟩ := (isBoundedVF_iff _).mp hX.bounded
  obtain ⟨δ,hδ,hd⟩ := (isDoublyBoundedVF_iff _).mp hdb
  refine ⟨⟨(isBoundedVF_iff _).mpr ⟨β,hβ,?_⟩, isDoublyBoundedRV_mono hX.doublyBounded ?_,
      γ,hγ,?_⟩, (isDoublyBoundedVF_iff _).mpr ⟨δ,hδ,?_⟩⟩
  · rintro _ ⟨⟨a,t⟩,ht,rfl⟩ i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hb _ ⟨(a ∘ σ.symm,t),ht,rfl⟩ (σ i)
  · rintro _ ⟨⟨a,t⟩,ht,rfl⟩
    exact ⟨(a ∘ σ.symm,t),ht,rfl⟩
  · intro t
    exact isInvariant_iff.mpr fun a b h => (isInvariant_iff.mp (hγX t)) _ _ (fun i => h (σ.symm i))
  · rintro _ ⟨⟨a,t⟩,ht,rfl⟩ i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hd _ ⟨(a ∘ σ.symm,t),ht,rfl⟩ (σ i)

/-- A proper full RV pullback has equal measured contraction classes in both orders. -/
theorem lemma_5_22_proper_rv_pullback_of_tags (I : RVAlgebraInputs S) (A : ContractionPair S 2 m 0)
    (hA : IsProperInvariant O A.graphFamily.carrier)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' A.graphFamily.carrier))
    (full : ∀ p ∈ A.graphFamily.carrier, ∀ a, rv O ∘ a = rv O ∘ p.1 →
      (a,p.2) ∈ A.graphFamily.carrier) : A.HasEqualMeasuredOrdersDb := by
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
  refine proper_orders_of_iso A D C (measured_iso_of_reindex_of_form I.laws I.sat A C D ix ?_ ?_ ?_)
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

theorem lemma_5_22_proper_rv_pullback (I : RVAlgebraInputs S) (A : ContractionPair S 2 m 0)
    (hA : IsProperInvariant O A.graphFamily.carrier)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' A.graphFamily.carrier))
    (full : ∀ p ∈ A.graphFamily.carrier, ∀ a, rv O ∘ a = rv O ∘ p.1 →
      (a,p.2) ∈ A.graphFamily.carrier) : A.HasEqualMeasuredOrdersDb :=
  lemma_5_22_proper_rv_pullback_of_tags I A hA hdb full

/-- Both orders on a tagged product use the same unary preparation for each factor. -/
theorem lemma_5_22_product (I : RVAlgebraInputs S) (charts : PositioningChartHypotheses S)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (A : ContractionPair S 2 m 0)
    (shape : ∀ x t, (x,t) ∈ A.graphFamily.carrier ↔
      (x 0,t) ∈ A.graphFamily.factorProjection 0 ∧ (x 1,t) ∈ A.graphFamily.factorProjection 1)
    (constant : ∃ w, ∀ p ∈ A.carrier, A.form p = w) : A.HasEqualMeasuredOrders := by
  let X := A.graphFamily
  let Y := X.permuteVF order21
  let D := X.factorProjection 0
  let E' := X.factorProjection 1
  let F := head.fieldTerms
  let neg := head.minusOne
  have hneg := head.minusOne_realizes
  have hF := head.fieldTerms_realize
  have sat := charts.saturatedCenters X.tags X.finiteTags
  obtain ⟨cs, _, _, hD, _⟩ := unary_deformation O hO.out P S neg hneg F hF sat charts.immediate D
    (X.factorProjection_mixed_definable 0)
  obtain ⟨ds, _, _, hE, _⟩ := unary_deformation O hO.out P S neg hneg F hF sat charts.immediate E'
    (X.factorProjection_mixed_definable 1)
  have rev (x : Fin 2 → K) (t : Y.tags → RV0 O) : (x,t) ∈ Y.carrier ↔ (x 0,t) ∈ E' ∧ (x 1,t) ∈ D := by
    change (x ∘ order21.symm,t) ∈ X.carrier ↔ _
    refine (shape _ _).trans ?_
    change (x (order21 0),t) ∈ D ∧ (x (order21 1),t) ∈ E' ↔ _
    rw [show order21 0 = 1 from Equiv.swap_apply_left _ _, show order21 1 = 0 from Equiv.swap_apply_right _ _]
    exact and_comm
  let U := HeadContractionData.taggedProductSecond O hO.out P S X D E' shape cs ds F neg hneg hF hD hE
  let V := HeadContractionData.taggedProductSecond O hO.out P S Y E' D rev ds cs F neg hneg hF hE hD
  let : Finite U.target.tags := U.target.finiteTags
  let : Finite V.target.tags := V.target.finiteTags
  let ia : Fin (Nat.card U.target.tags) ≃ U.target.tags := (Finite.equivFin _).symm
  let ib : Fin (Nat.card V.target.tags) ≃ V.target.tags := (Finite.equivFin _).symm
  let C : StandardContraction .pseudo X order12 := ofStandardOutput
    ⟨U.target, HeadContractionData.taggedProductRun O hO.out P S X D E' shape cs ds F neg hneg hF hD hE,
      _, ia⟩ A.graphFamily_headStart
  let B : StandardContraction .pseudo X order21 := ofStandardOutput
    ⟨V.target, HeadContractionData.taggedProductRun O hO.out P S Y E' D rev ds cs F neg hneg hF hE hD,
      _, ib⟩ A.graphFamily_headStart
  let e : U.target.tags ≃ V.target.tags := reverseHistories (HistoryIndex cs.length) (HistoryIndex ds.length) X.tags
  let ix := (ib.trans e.symm).trans ia.symm
  have htags (t : U.target.tags → RV0 O) :
      (Fin.elim0,t) ∈ U.target.carrier ↔ (Fin.elim0,t ∘ e.symm) ∈ V.target.carrier :=
    (HeadContractionData.taggedProductSecond_target_mem O hO.out P S X D E' shape cs ds F neg hneg hF hD hE t).trans
      (and_comm.trans (HeadContractionData.taggedProductSecond_target_mem O hO.out P S Y E' D rev ds cs F neg hneg hF hE hD
        (t ∘ e.symm)).symm)
  obtain ⟨w, hw⟩ := constant
  refine ⟨C, B, GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S)
    (measured_iso_of_reindex I.laws I.sat A hw C B ix ?_ ?_)⟩
  · intro t
    change (Fin.elim0,t ∘ ia.symm) ∈ U.target.carrier ↔ (Fin.elim0,(t ∘ ix) ∘ ib.symm) ∈ V.target.carrier
    have hix : (t ∘ ix) ∘ ib.symm = (t ∘ ia.symm) ∘ e.symm := by
      funext j
      change t (ia.symm (e.symm (ib (ib.symm j)))) = t (ia.symm (e.symm j))
      rw [ib.apply_symm_apply]
    rw [hix]
    exact htags (t ∘ ia.symm)
  · intro i
    have hsel : e (U.target.select i) = V.target.select (order21 i) := by
      fin_cases i <;> rfl
    have hC : C.labelIndex i = ia.symm (U.target.select i) := by fin_cases i <;> rfl
    have hB : B.labelIndex i = ib.symm (V.target.select (order21 i)) := by fin_cases i <;> rfl
    rw [hC, hB, ← hsel]
    change ia.symm (e.symm (ib (ib.symm (e (U.target.select i))))) = ia.symm (U.target.select i)
    rw [ib.apply_symm_apply, e.symm_apply_apply]

/-- Two translation heads whose first set of RV labels depends only on the original tags. -/
theorem pseudo_order_of_translation_of_oldTags
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (A : ContractionPair S 2 m 0)
    (σ : Equiv.Perm (Fin 2)) (D : Set (K × (A.graphFamily.tags → RV0 O)))
    (L₁ : (A.graphFamily.tags → RV0 O) → RV0 O → Prop)
    (f : (Fin 1 → K) → (A.graphFamily.tags → RV0 O) → K)
    (c : (A.graphFamily.tags → RV0 O) → K)
    (hf : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (MixedVariables 1 A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => f (a .vf) (a .rv) = b .vf 0))
    (hc : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (RVVariables A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => c (a .rv) = b .vf 0))
    (hfin : ∀ b, (range (f b)).Finite) (hfin' : (range c).Finite)
    (hshape : ∀ x b q, (x,b,q) ∈ (A.graphFamily.permuteVF σ).verticalCarrier ↔
      (b 0,q) ∈ D ∧ L₁ q (rv O (x - f b q)))
    (hstable : ∀ q x y, rv O (x - c q) = rv O (y - c q) → ((x,q) ∈ D ↔ (y,q) ∈ D)) :
    ∃ (C : StandardContraction .pseudo A.graphFamily σ)
      (idx : Fin C.arity ≃ Unit ⊕ (Unit ⊕ A.graphFamily.tags)),
      (∀ a, a ∈ C.terminalObject.carrier ↔
        let q := a ∘ idx.symm ∘ Sum.inr ∘ Sum.inr
        (∃ x, (x,q) ∈ D ∧ rv O (x - c q) = a (idx.symm (.inl ()))) ∧
          L₁ q (a (idx.symm (.inr (.inl ()))))) ∧
      C.labelIndex (σ 0) = idx.symm (.inr (.inl ())) ∧
      C.labelIndex (σ 1) = idx.symm (.inl ()) ∧
      ∀ p, C.contract p ∘ idx.symm ∘ Sum.inr ∘ Sum.inr = p.2 := by
  let X := A.graphFamily.permuteVF σ
  let H : TaggedTranslationHead S X := ⟨f, hf, hfin, fun b q x y h => by
    rw [hshape, hshape, h]⟩
  let Y := (H.toTagged head).target
  have hY (b : Fin 1 → K) (a : Unit ⊕ A.graphFamily.tags → RV0 O) :
      (b,a) ∈ Y.carrier ↔ (b 0,a ∘ Sum.inr) ∈ D ∧ L₁ (a ∘ Sum.inr) (a (.inl ())) := by
    refine (H.toTagged_target_mem head b a).trans ?_
    refine (exists_congr (fun x => and_congr_left' (hshape x b (a ∘ Sum.inr)))).trans ?_
    constructor
    · rintro ⟨x, ⟨hx, ht⟩, ha⟩
      exact ⟨hx, ha ▸ ht⟩
    · rintro ⟨hb, ha⟩
      obtain ⟨y, hy⟩ := rv_surjective O (a (.inl ()))
      have hy' := (congrArg (rv O) (add_sub_cancel_right y (f b (a ∘ Sum.inr)))).trans hy
      exact ⟨y + f b (a ∘ Sum.inr), ⟨hb, hy'.symm ▸ ha⟩, hy'⟩
  let J : TaggedTranslationHead S Y :=
    ⟨fun _ a => c (a ∘ Sum.inr), tag_function_mixed_graph c Sum.inr hc,
      fun _ => hfin'.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a ∘ Sum.inr, rfl⟩),
      fun b a x y h => by
        exact (hY (Fin.cons x b) a).trans
          ((and_congr_left' (hstable _ _ _ h)).trans (hY (Fin.cons y b) a).symm)⟩
  let Z := (J.toTagged head).target
  let : Finite Z.tags := Z.finiteTags
  let idx : Fin (Nat.card Z.tags) ≃ Z.tags := (Finite.equivFin _).symm
  let C : StandardContraction .pseudo A.graphFamily σ :=
    { headStart := A.graphFamily_headStart
      properDomain := by intro h; cases h
      terminal := Z
      lift := consLift (H.toTagged head).liftPoint (consLift (J.toTagged head).liftPoint id)
      run := .next (.pseudo (H.toTagged head)) (.next (.pseudo (J.toTagged head)) (.done Z))
      arity := _
      tags := idx }
  refine ⟨C, idx, fun a => ?_, ?_, ?_, ?_⟩
  · change (Fin.elim0,a ∘ idx.symm) ∈ Z.carrier ↔ _
    refine (J.toTagged_target_mem head Fin.elim0 (a ∘ idx.symm)).trans ?_
    exact ⟨fun ⟨x, hx, hz⟩ => by
      obtain ⟨hd, ht⟩ := (hY (Fin.cons x Fin.elim0) _).mp hx
      exact ⟨⟨x, hd, hz⟩, ht⟩,
      fun ⟨⟨x, hx, hz⟩, ht⟩ => ⟨x, (hY (Fin.cons x Fin.elim0) _).mpr ⟨hx, ht⟩, hz⟩⟩
  · change idx.symm (Z.select (Fin.addCases (fun i => Fin.natAdd 0 (σ.symm i)) (Fin.castAdd 2)
      (Fin.castAdd 0 (σ 0)))) = _
    rw [Fin.addCases_left, Equiv.symm_apply_apply]
    rfl
  · change idx.symm (Z.select (Fin.addCases (fun i => Fin.natAdd 0 (σ.symm i)) (Fin.castAdd 2)
      (Fin.castAdd 0 (σ 1)))) = _
    rw [Fin.addCases_left, Equiv.symm_apply_apply]
    rfl
  · intro p
    funext i
    change (C.lift (p.1 ∘ σ,p.2)).2 (idx (idx.symm (.inr (.inr i)))) = p.2 i
    let q := (p.1 ∘ σ,p.2)
    let h₁ := H.toTagged head
    let h₂ := J.toTagged head
    exact (congrArg (C.lift q).2 (idx.apply_symm_apply (.inr (.inr i)))).trans
      ((congrFun (h₂.liftPoint_tags (contractHead h₁.liftPoint q)) (.inr i)).trans
        (congrFun (h₁.liftPoint_tags q) i))

theorem pseudo_order_of_translation
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (A : ContractionPair S 2 m 0)
    (σ : Equiv.Perm (Fin 2)) (D : Set (K × (A.graphFamily.tags → RV0 O)))
    (L₁ : (A.graphFamily.tags → RV0 O) → RV0 O → Prop)
    (f : (Fin 1 → K) → (A.graphFamily.tags → RV0 O) → K)
    (c : (A.graphFamily.tags → RV0 O) → K)
    (hf : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (MixedVariables 1 A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => f (a .vf) (a .rv) = b .vf 0))
    (hc : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (RVVariables A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => c (a .rv) = b .vf 0))
    (hfin : ∀ b, (range (f b)).Finite) (hfin' : (range c).Finite)
    (hshape : ∀ x b q, (x,b,q) ∈ (A.graphFamily.permuteVF σ).verticalCarrier ↔
      (b 0,q) ∈ D ∧ L₁ q (rv O (x - f b q)))
    (hstable : ∀ q x y, rv O (x - c q) = rv O (y - c q) → ((x,q) ∈ D ↔ (y,q) ∈ D)) :
    ∃ (C : StandardContraction .pseudo A.graphFamily σ)
      (idx : Fin C.arity ≃ Unit ⊕ (Unit ⊕ A.graphFamily.tags)),
      (∀ a, a ∈ C.terminalObject.carrier ↔
        let q := a ∘ idx.symm ∘ Sum.inr ∘ Sum.inr
        (∃ x, (x,q) ∈ D ∧ rv O (x - c q) = a (idx.symm (.inl ()))) ∧
          L₁ q (a (idx.symm (.inr (.inl ()))))) ∧
      C.labelIndex (σ 0) = idx.symm (.inr (.inl ())) ∧
      C.labelIndex (σ 1) = idx.symm (.inl ()) := by
  obtain ⟨C, idx, hm, h₀, h₁, _⟩ :=
    pseudo_order_of_translation_of_oldTags head A σ D L₁ f c hf hc hfin hfin' hshape hstable
  exact ⟨C, idx, hm, h₀, h₁⟩

/-- Two translation heads on a uniformly positioned family, with both the retained
paradigm and the translated projection visible in the terminal labels. -/
theorem positioned_pseudo_order
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (A : ContractionPair S 2 m 0)
    (σ : Equiv.Perm (Fin 2)) (D : Set (K × (A.graphFamily.tags → RV0 O)))
    (t : (A.graphFamily.tags → RV0 O) → RV0 O)
    (f : (Fin 1 → K) → (A.graphFamily.tags → RV0 O) → K)
    (c : (A.graphFamily.tags → RV0 O) → K)
    (hf : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (MixedVariables 1 A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => f (a .vf) (a .rv) = b .vf 0))
    (hc : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (RVVariables A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => c (a .rv) = b .vf 0))
    (hfin : ∀ b, (range (f b)).Finite) (hfin' : (range c).Finite)
    (hshape : ∀ x b q, (x,b,q) ∈ (A.graphFamily.permuteVF σ).verticalCarrier ↔
      (b 0,q) ∈ D ∧ rv O (x - f b q) = t q)
    (hstable : ∀ q x y, rv O (x - c q) = rv O (y - c q) → ((x,q) ∈ D ↔ (y,q) ∈ D)) :
    ∃ (C : StandardContraction .pseudo A.graphFamily σ)
      (idx : Fin C.arity ≃ Unit ⊕ (Unit ⊕ A.graphFamily.tags)),
      (∀ a, a ∈ C.terminalObject.carrier ↔
        let q := a ∘ idx.symm ∘ Sum.inr ∘ Sum.inr
        (∃ x, (x,q) ∈ D ∧ rv O (x - c q) = a (idx.symm (.inl ()))) ∧
          a (idx.symm (.inr (.inl ()))) = t q) ∧
      C.labelIndex (σ 0) = idx.symm (.inr (.inl ())) ∧
      C.labelIndex (σ 1) = idx.symm (.inl ()) :=
  pseudo_order_of_translation head A σ D (fun q r => r = t q) f c hf hc hfin hfin' hshape hstable

private theorem pseudo_head_label_eq_zero_of_subsingleton {A : Fam (n + 1) k}
    (H : TaggedHeadContractionData A) {p : Pt (n + 1) A.tags} (hp : p ∈ A.carrier)
    (hs : Set.Subsingleton {x : K | (x, p.1 ∘ Fin.succ, p.2) ∈ A.verticalCarrier})
    {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1) :
    (H.liftPoint p).2 (H.target.select (Fin.last k)) = 0 := by
  let b := p.1 ∘ Fin.succ
  let Q := H.preparation b p.2
  let x := p.1 0
  have hx : (x, b, p.2) ∈ A.verticalCarrier := by
    change (Fin.cons (p.1 0) b, p.2) ∈ A.carrier
    rw [show Fin.cons (p.1 0) b = p.1 from Fin.cons_self_tail _]
    exact hp
  rw [H.target_select_last]
  change encodeHistory O H.length (Q.label x) (lastIndex H.length) = 0
  have hlead := H.finalLead b p.2 (encodeHistory O H.length (Q.label x))
  rw [decode_encode_history] at hlead
  rw [← hlead, ← Q.leading]
  by_contra hn
  let c := Q.offset (Q.label x)
  have hn' : x - c ≠ 0 := fun h => hn ((rv_eq_zero_iff O).2 h)
  let y := x + ε * (x - c)
  have hr : rv O (y - c) = rv O (x - c) := by
    apply (rv_eq_rv_iff_valuation O hn').2
    rw [show y - c - (x - c) = ε * (x - c) by dsimp [y]; ring, map_mul]
    simpa only [one_mul] using mul_lt_mul_of_pos_right small
      (pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).2 hn'))
  have hy := (H.constant b p.2 x y (Q.constant_label (hr.trans (Q.leading x))).symm).mp hx
  have hxy : y = x := hs hy hx
  exact (mul_ne_zero hε hn') (add_left_cancel (hxy.trans (add_zero x).symm))

private theorem pseudo_measured_empty_of_subsingleton_heads (A : ContractionPair S 2 m 0)
    {σ : Equiv.Perm (Fin 2)} (C : StandardContraction .pseudo A.graphFamily σ)
    (hs : ∀ b t, Set.Subsingleton {x : K | (x,b,t) ∈ (A.graphFamily.permuteVF σ).verticalCarrier})
    {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1) : (A.measured C).carrier = ∅ := by
  rcases C with ⟨hStart, hProp, T, f, run, a, e⟩
  cases run with
  | @next n k d X B T f g H tail =>
    cases H with
    | pseudo H =>
      let C' : StandardContraction .pseudo A.graphFamily σ :=
        ⟨hStart, hProp, T, consLift H.liftPoint g, .next (.pseudo H) tail, a, e⟩
      change (A.measured C').carrier = ∅
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro s h
      obtain ⟨hs', hnonzero⟩ := (mem_measured_iff A C' s).mp h
      rw [← StandardContraction.contract_image] at hs'
      obtain ⟨p, hp, rfl⟩ := hs'
      let q := (p.1 ∘ σ, p.2)
      have hq : q ∈ (A.graphFamily.permuteVF σ).carrier := by
        change ((p.1 ∘ σ) ∘ σ.symm, p.2) ∈ A.graphFamily.carrier
        simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using hp
      have hz := pseudo_head_label_eq_zero_of_subsingleton H hq (hs (q.1 ∘ Fin.succ) q.2) hε small
      have hc : contractHead H.liftPoint q ∈ H.target.carrier := by
        rw [← (ContractionHead.pseudo H).image_contractHead.2]
        exact mem_image_of_mem _ hq
      have hsel := tail.selected hc (Fin.last 0)
      have hi : Fin.addCases (m := 2) (n := 0) (motive := fun _ => Fin 2)
          (fun i => σ.symm i) (Fin.castAdd 2)
          (σ 0) = 0 := by
        change Fin.addCases (m := 2) (n := 0) (motive := fun _ => Fin 2)
          (fun i => σ.symm i) (Fin.castAdd 2)
          (Fin.castAdd 0 (σ 0)) = 0
        rw [Fin.addCases_left, Equiv.symm_apply_apply]
      apply hnonzero (σ 0)
      simpa [C', StandardContraction.contract, StandardContraction.labelIndex,
        RetainedFieldFamily.terminalSelect, consLift, contractHead, q, hi, Equiv.symm_apply_apply]
        using hsel.trans hz

/-- If every head fiber is a point or empty in both orders, the pseudo contractions
have empty degree-two components. -/
theorem lemma_5_22_of_subsingleton_heads (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (A : ContractionPair S 2 m 0)
    (hs : ∀ (σ : Equiv.Perm (Fin 2)) b t,
      Set.Subsingleton {x : K | (x,b,t) ∈ (A.graphFamily.permuteVF σ).verticalCarrier})
    {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1) : A.HasEqualMeasuredOrders := by
  obtain ⟨C⟩ := A.exists_pseudo head order12
  obtain ⟨D⟩ := A.exists_pseudo head order21
  exact ⟨C, D, GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) (isomorphic_of_empty
    (pseudo_measured_empty_of_subsingleton_heads A C (hs order12) hε small)
    (pseudo_measured_empty_of_subsingleton_heads A D (hs order21) hε small))⟩


end ContractionPair

end IntegrationTCVF.Section5

/-! ## Caps and their leading terms -/

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 IntegrationTCVF.Section4 Set

variable {K : Type*} [Field K] {O : ValuationSubring K}

/-- A positioned head fiber is a one-focus pullback at every cutoff below
the valuation of its paradigm. -/
theorem headFiber_isCenterPullback_of_positioned [CharZero K] {n r : ℕ}
    {D : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (d : K) (a : Fin n → K) (c : (Fin r → RV0 O) → K) (s : (Fin r → RV0 O) → RV0 O)
    (P : Set (Fin r → RV0 O)) (hpar : ∀ t ∈ P, O.valuation d ≤ unsignedValue O (s t))
    (hshape : ∀ x t, (Fin.cons x a, t) ∈ D ↔ t ∈ P ∧ rv O (x - c t) = s t) :
    IsCenterPullback (0 : Fin 1) d (fun (_ : Fin 1) p => c p.2) (headFiber D a) := by
  intro p hp q hr hlabel
  have ht := congrArg (fun v : (Fin 1 → RV0 O) × (Fin r → RV0 O) => v.2) hr
  change q.2 = p.2 at ht
  obtain ⟨hpP, hps⟩ := (hshape _ _).mp hp
  apply (hshape _ _).mpr
  rw [ht]
  refine ⟨hpP, ?_⟩
  have he := hlabel (0 : Fin 1)
  change truncRV O d (q.1 0 - c q.2) = truncRV O d (p.1 0 - c p.2) at he
  rw [ht] at he
  rcases truncRV_eq_truncRV_iff.mp he with ⟨_, hlt⟩ | ⟨_, hrv⟩
  · exact ((not_lt_of_ge (hpar p.2 hpP)) (by rw [← hps, unsignedValue_rv]; exact hlt)).elim
  · exact hrv.trans hps

/-- When a stable focus is outside the original RV-disc, the original leading
term is already a complete membership test for the fiber. -/
theorem stable_fiber_eq_original_rv_fiber_of_inactive {D : Set K} {c x d : K}
    (hpol : ∀ y ∈ D, rv O y = rv O x)
    (hstable : ∀ y, rv O (y - c) = rv O (x - c) → y ∈ D)
    (hd : O.valuation d ≤ O.valuation x) (hoff : O.valuation c < O.valuation d ∨ rv O c ≠ rv O x) :
    D = rv O ⁻¹' {rv O x} := by
  have hne : rv O x ≠ rv O c := by
    intro h
    have hv : O.valuation x = O.valuation c := by
      simpa only [unsignedValue_rv] using congrArg (unsignedValue O) h
    exact hoff.elim (fun hlt => (not_lt_of_ge (hv ▸ hd)) hlt) (fun hn => hn h.symm)
  ext y
  exact ⟨fun hy => hpol y hy, fun hy => hstable y (rv_sub_eq_of_same_rv hy hne)⟩

/-- A common positive lower bound on projection radii gives a finite set of
slopes, by evaluating the positioning functions at a common test displacement. -/
theorem finite_balanced_slopes_of_radius_lower_bound {J : Type*}
    (center : J → K) (radius : J → O.ValueGroup) (position : K → J → K) (slope : J → RV O)
    (hcenter : (range center).Finite) (hposition : ∀ x, (range (position x)).Finite)
    (haff : ∀ q, RVAffineOn O (openDisc O (center q) (radius q)) (fun x => position x q) (slope q))
    {γ : O.ValueGroup} (hγ : γ ≠ 0) (hr : ∀ q, γ ≤ radius q)
    {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1) : (range slope).Finite := by
  obtain ⟨z, hz⟩ := O.valuation_surjective γ
  have hz₀ : z ≠ 0 := (map_ne_zero O.valuation).mp (hz.trans_ne hγ)
  have hd : unsignedValue O (rv O (ε * z)) < γ := by
    rw [unsignedValue_rv, map_mul, hz, mul_comm]
    exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr hγ) small
  exact (ContractionPair.finite_balanced_slopes_above_value center radius position slope hcenter hposition haff
    ((rv_eq_zero_iff O).not.mpr (mul_ne_zero hε hz₀))).subset
      (by rintro _ ⟨q, rfl⟩; exact ⟨q, hd.trans_le (hr q), rfl⟩)

variable (O) in
/-- The leading term after moving the open cap at `c` of radius `v(z)` to
the open cap at `z`, and translating the complement by `-c`. -/
@[expose] def cappedDiscLead (c z x : K) : RV0 O :=
  if O.valuation (x - c) < O.valuation z then rv O z else rv O (x - c)

theorem cappedDiscLead_ne_zero {c z x : K} (hz : z ≠ 0) : cappedDiscLead O c z x ≠ 0 := by
  rw [cappedDiscLead]
  split_ifs with h
  · exact (rv_eq_zero_iff O).not.mpr hz
  · apply (rv_eq_zero_iff O).not.mpr
    intro hx
    exact h (hx ▸ map_zero O.valuation ▸ pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hz))

theorem cappedDiscLead_eq_rv_translate {c z x : K} (hz : z ≠ 0) :
    cappedDiscLead O c z x = rv O (if O.valuation (x - c) < O.valuation z then x - c + z else x - c) := by
  rw [cappedDiscLead]
  split_ifs with h
  · symm
    apply (rv_eq_rv_iff_valuation O hz).2
    rwa [add_sub_cancel_right]
  · rfl

/-- A balanced positioning map sends a suitably translated cap to the matching
cap, and multiplies the prepared leading term by the RV slope on both pieces. -/
theorem rvAffine_cappedDiscLead {D : Set K} {f : K → K} {u : RV O}
    (haff : RVAffineOn O D f u) {c x z z' : K} (hc : c ∈ D) (hx : x ∈ D)
    (hz : rv O z' = (u : RV0 O) * rv O z) :
    (O.valuation (f x - f c) < O.valuation z' ↔ O.valuation (x - c) < O.valuation z) ∧
    cappedDiscLead O (f c) z' (f x) = (u : RV0 O) * cappedDiscLead O c z x := by
  let hs := unsignedValueUnit O u
  have hs₀ : hs ≠ 0 := ((Group.isUnit u).map (unsignedValueUnit O)).ne_zero
  have hzx : O.valuation z' = hs * O.valuation z := by
    simpa only [map_mul, unsignedValue_rv, unsignedValue_coe, hs] using congrArg (unsignedValue O) hz
  have hcond : O.valuation (f x - f c) < O.valuation z' ↔ O.valuation (x - c) < O.valuation z := by
    rw [haff.toValAffine O x hx c hc, hzx]
    exact mul_lt_mul_iff_right₀ (pos_iff_ne_zero.mpr hs₀)
  refine ⟨hcond, ?_⟩
  by_cases h : O.valuation (x - c) < O.valuation z
  · simpa only [cappedDiscLead, ite_eq_left h, ite_eq_left (hcond.mpr h)] using hz
  · simpa only [cappedDiscLead, ite_eq_right h, ite_eq_right (hcond.not.mpr h)] using haff x hx c hc

/-- Sampling a positioning map at a nonzero displacement fixes the matching
apertures, with their scales measured from the two distinct foci. -/
theorem rvAffine_exists_matched_apertures {D : Set K} {f : K → K} {u : RV O}
    (haff : RVAffineOn O D f u) {c z : K} (hc : c ∈ D) (hcz : c + z ∈ D)
    (hc₀ : c ≠ 0) (hf₀ : f c ≠ 0) (hz : z ≠ 0) :
    ∃ e e' : K, e ≠ 0 ∧ e' ≠ 0 ∧ c * e = z ∧
      f c * e' = f (c + z) - f c ∧
      rv O (f c * e') = (u : RV0 O) * rv O (c * e) := by
  have he := haff _ hcz _ hc
  rw [add_sub_cancel_left] at he
  have hy : f (c + z) - f c ≠ 0 := by
    apply (rv_eq_zero_iff O).not.mp
    rw [he]
    exact mul_ne_zero WithZero.coe_ne_zero ((rv_eq_zero_iff O).not.mpr hz)
  refine ⟨z / c, (f (c + z) - f c) / f c, div_ne_zero hz hc₀, div_ne_zero hy hf₀, ?_, ?_, ?_⟩
  · exact mul_div_cancel₀ z hc₀
  · exact mul_div_cancel₀ _ hf₀
  · rwa [mul_div_cancel₀ _ hf₀, mul_div_cancel₀ z hc₀]

/-- A single test displacement gives finitely many pairs of aperture choices
when the foci and the positioning values have finite ranges. -/
theorem finite_matched_aperture_pairs {J : Type*} (center : J → K) (f : K → J → K) (z : K)
    (hc : (range center).Finite) (hf : ∀ x, (range (f x)).Finite) :
    (range fun q => (z / center q, (f (center q + z) q - f (center q) q) / f (center q) q)).Finite := by
  let choices (c : K) : Set (K × K) :=
    (fun uv : K × K => (z / c, (uv.1 - uv.2) / uv.2)) '' (range (f (c + z)) ×ˢ range (f c))
  apply (hc.biUnion fun c _ => ((hf (c + z)).prod (hf c)).image _).subset
  rintro _ ⟨q,rfl⟩
  show (z / center q, (f (center q + z) q - f (center q) q) / f (center q) q) ∈ ⋃ c ∈ range center, choices c
  exact mem_iUnion₂.mpr ⟨center q, mem_range_self q, (f (center q + z) q, f (center q) q),
    ⟨mem_range_self q, mem_range_self q⟩, rfl⟩

/-- On an active locus, the proper centripetal step uses the capped label with
displacement `c * e`, where `e` is the aperture. -/
theorem headCenterLift_cappedDiscLead [CharZero K] {n r : ℕ}
    {f : (Fin n → K) → (Fin (1 + r) → RV0 O) → K} {d e : K}
    {p : (Fin (n + 1) → K) × (Fin (1 + r) → RV0 O)}
    (hreg : p.2 (Fin.castAdd r (0 : Fin 1)) = rv O (p.1 0))
    (ha : headCenterActive O f d (p.1 ∘ Fin.succ) p.2) (hd : d ≠ 0) (he : e ≠ 0) :
    rv O ((headCenterLift O f d e p).1 0) =
      cappedDiscLead O (f (p.1 ∘ Fin.succ) p.2) (f (p.1 ∘ Fin.succ) p.2 * e) (p.1 0) := by
  let c := f (p.1 ∘ Fin.succ) p.2
  have hrv : rv O c = rv O (p.1 0) := ha.2.trans hreg
  have hv : O.valuation c = O.valuation (p.1 0) := by
    simpa only [unsignedValue_rv] using congrArg (unsignedValue O) hrv
  have hc : c ≠ 0 := by
    intro hc
    exact ha.1 (by simpa only [show f (p.1 ∘ Fin.succ) p.2 = 0 from hc, map_zero] using
      pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hd))
  rw [cappedDiscLead_eq_rv_translate (mul_ne_zero hc he), headCenterLift_head]
  have hcut : headCenterCollapsed O f d e p ↔ O.valuation (p.1 0 - c) < O.valuation (c * e) := by
    change (_ ∧ O.valuation (p.1 0 - c) < O.valuation (p.1 0) * O.valuation e) ↔ _
    rw [map_mul, hv, and_iff_right ha]
  have hn := IntegrationTCVF.Section4.rv_two_ne_rv_one O
  by_cases h : headCenterCollapsed O f d e p
  · rw [ite_eq_left (hcut.mp h)]
    congr 1
    simp only [headCenterOffset, headCenterLift, h, ite_true, Fin.init_snoc, Fin.snoc_last, c]
    ring
  · rw [ite_eq_right (hcut.not.mp h)]
    simp only [headCenterOffset, headCenterLift, h, ite_false, Fin.init_snoc, Fin.snoc_last,
      Ne.symm hn, ha, ite_true, mul_one]

end IntegrationTCVF.Section5

/-! ## Bounds on cell coordinates -/

namespace IntegrationTCVF.Section5.ContractionPair

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {m : ℕ}

/-- An invariant cell lies in a single polydisc over each tag, so no coordinate has
valuation below the common invariance radius. -/
theorem cell_invariance_radius_le (A : ContractionPair S 2 m 0)
    (cell : IsTwoCellFamily S A.planeFamily) {γ : O.ValueGroup} (hγ : γ ≠ 0)
    (hinv : ∀ t, IsInvariant O (fun _ : Fin 2 => γ) (vfFiber A.carrier t))
    {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1)
    {a : Fin 2 → K} {t : Fin m → RV0 O} (ha : (a, t) ∈ A.carrier) (i : Fin 2) :
    γ ≤ O.valuation (a i) := by
  obtain ⟨z, hz⟩ := O.valuation_surjective γ
  have hd : O.valuation (ε * z) < γ := by
    rw [map_mul, hz, mul_comm]
    exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr hγ) small
  have hn : ε * z ≠ 0 := mul_ne_zero hε ((map_ne_zero O.valuation).mp (hz.trans_ne hγ))
  by_contra! hlt
  have alter (w : K) (hw : O.valuation w < γ) : (Function.update a i w, t) ∈ A.carrier := by
    refine ((isInvariant_iff.mp (hinv t)) a (Function.update a i w) (fun j => ?_)).mp ha
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      exact Or.inl (lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt hlt hw))
    · exact Or.inr (Function.update_of_ne hj w a).symm
  have plane (v : Fin 2 → K) (hv : (v, t) ∈ A.carrier) : ((v 0, v 1), t) ∈ A.planeFamily := by
    have ev : (![v 0, v 1] : Fin 2 → K) = v := by
      funext j
      fin_cases j <;> rfl
    change (![v 0, v 1], t) ∈ A.carrier
    simpa only [ev] using hv
  obtain ⟨_, _, hcell⟩ := cell t (mem_image_of_mem Prod.snd (plane a ha))
  obtain ⟨_, _, hpoly⟩ := hcell.polydisc
  have low := hpoly (plane _ (alter 0 (by rw [map_zero]; exact pos_iff_ne_zero.mpr hγ)))
  have high := hpoly (plane _ (alter (ε * z) hd))
  apply (rv_eq_zero_iff O).not.mpr hn
  have same : rv O (Function.update a i (ε * z) i) = rv O (Function.update a i 0 i) := by
    fin_cases i
    · exact (mem_singleton_iff.mp high.1).trans (mem_singleton_iff.mp low.1).symm
    · exact (mem_singleton_iff.mp high.2).trans (mem_singleton_iff.mp low.2).symm
  simpa only [Function.update_self, map_zero] using same

/-- Proper invariance supplies the upper bound and a common invariance radius
supplies the lower bound in both coordinates. -/
theorem cell_doublyBoundedVF (A : ContractionPair S 2 m 0)
    (hA : IsProperInvariant O A.carrier) (cell : IsTwoCellFamily S A.planeFamily)
    {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1) :
    IsDoublyBoundedVF O (Prod.fst '' A.carrier) := by
  obtain ⟨γ, hγ, hinv⟩ := hA.radius
  obtain ⟨β, hβ, hupper⟩ := (isBoundedVF_iff _).mp hA.bounded
  have hδ : 0 < min γ β⁻¹ := lt_min (pos_iff_ne_zero.mpr hγ) (inv_pos.mpr (pos_iff_ne_zero.mpr hβ))
  refine (isDoublyBoundedVF_iff _).mpr ⟨min γ β⁻¹, hδ.ne', ?_⟩
  rintro a ⟨⟨a, t⟩, ha, rfl⟩ i
  exact ⟨(min_le_left _ _).trans (A.cell_invariance_radius_le cell hγ hinv hε small ha i),
    (hupper a ⟨(a, t), ha, rfl⟩ i).trans (by
    simpa only [inv_inv] using inv_anti₀ hδ (min_le_right γ β⁻¹))⟩

end IntegrationTCVF.Section5.ContractionPair

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 IntegrationTCVF.Section4 Set

variable {K : Type*} [Field K] {O : ValuationSubring K}

/-- An open-disc coordinate projection contains the projection of every
invariance polydisc, so its radius dominates the invariance radius. -/
theorem invariance_radius_le_projection {n : ℕ} {D : Set (Fin n → K)} {i : Fin n}
    {c : K} {r γ : O.ValueGroup} (hr : r ≠ 0)
    (hinv : IsInvariant O (fun _ : Fin n => γ) D)
    (hdisc : (fun v : Fin n → K => v i) '' D = openDisc O c r) : γ ≤ r := by
  by_contra! hlt
  obtain ⟨a, ha, hc⟩ : c ∈ (fun v : Fin n → K => v i) '' D :=
    hdisc.symm ▸ mem_openDisc_center O hr c
  change a i = c at hc
  obtain ⟨z, hz⟩ := O.valuation_surjective r
  let b := Function.update a i (z + c)
  have hb : b ∈ D := by
    refine (isInvariant_iff.mp hinv a b (fun j => ?_)).mp ha
    rcases eq_or_ne j i with hj | hj
    · subst j
      left
      rw [show b i = z + c from Function.update_self _ _ _, hc, show c - (z + c) = -z by ring,
        Valuation.map_neg, hz]
      exact hlt
    · exact Or.inr (Function.update_of_ne hj _ _).symm
  have h := hdisc ▸ mem_image_of_mem (fun v : Fin n → K => v i) hb
  change O.valuation (b i - c) < r at h
  rw [show b i = z + c from Function.update_self _ _ _, add_sub_cancel_right, hz] at h
  exact (lt_irrefl r h)

/-- An invariant translated RV fiber has a nonzero paradigm at or above its
invariance radius. -/
theorem invariant_head_paradigm_value {n : ℕ} {I : Type*}
    {D : Set ((Fin (n + 1) → K) × I)} {a : Fin n → K} {t : I} {c : K} {s : RV0 O}
    {γ : O.ValueGroup} (hγ : γ ≠ 0)
    (hinv : IsInvariant O (fun _ : Fin (n + 1) => γ) (vfFiber D t))
    (hshape : ∀ x : K, (Fin.cons x a, t) ∈ D ↔ rv O (x - c) = s)
    {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1) : γ ≤ unsignedValue O s := by
  obtain ⟨x, hx⟩ := rv_surjective O s
  by_contra! hlt
  have changeHead {y z : K} (hy : (Fin.cons y a, t) ∈ D) (hz : O.valuation (z - y) < γ) :
      (Fin.cons z a, t) ∈ D := by
    apply (isInvariant_const_iff hγ).mp hinv _ hy
    exact Fin.cases hz (fun j => by
      simp only [Fin.cons_succ, sub_self, map_zero]
      exact pos_iff_ne_zero.mpr hγ)
  have hmem : (Fin.cons (x + c) a, t) ∈ D := (hshape _).2 (by rwa [add_sub_cancel_right])
  have hcx : O.valuation (c - (x + c)) < γ := by
    rw [show c - (x + c) = -x by ring, Valuation.map_neg, ← unsignedValue_rv, hx]
    exact hlt
  have hc := changeHead hmem hcx
  have hs : s = 0 := by simpa only [sub_self, map_zero] using ((hshape _).1 hc).symm
  obtain ⟨b, hb⟩ := O.valuation_surjective γ
  have heb : O.valuation (ε * b) < γ := by
    rw [map_mul, hb, mul_comm]
    exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr hγ) small
  have hn : ε * b ≠ 0 := mul_ne_zero hε ((map_ne_zero O.valuation).mp (hb.trans_ne hγ))
  have hbc : O.valuation (ε * b + c - c) < γ := by simpa only [add_sub_cancel_right] using heb
  apply hn
  apply (rv_eq_zero_iff O).mp
  simpa only [add_sub_cancel_right, hs] using (hshape _).1 (changeHead hc hbc)

end IntegrationTCVF.Section5

/-! ## Numbering the histories of proper heads -/

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology
open scoped Topology

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem contractHead_numberedMap_eval {n r s : ℕ} {I J : Type}
    (src : Fin r ≃ I) (dst : Fin s ≃ J)
    (f : PreparationPoint O (Fin (n + 1)) I → PreparationPoint O (Fin (n + 1)) J)
    (p : PreparationPoint O (Fin (n + 1)) I) :
    contractHead (numberedMap src dst f) (p.1,p.2 ∘ src) =
      ((f p).1 ∘ Fin.succ,(f p).2 ∘ dst) := by
  obtain ⟨a,t⟩ := p
  have ht : (t ∘ src) ∘ src.symm = t := funext fun i => congrArg t (src.apply_symm_apply i)
  simp only [numberedMap, contractHead, ht]

end IntegrationTCVF.Section5

/-! ## Common radii for the first heads -/

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology
open scoped IntegrationTCVF.Section3

variable {F : OrderedFieldTerms L}

/-- Common invariance radius and aperture for the two initial proper heads. -/
theorem exists_two_head_base_parameters
    (Icov : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    (X : Fam 2 0) {r : ℕ} (src : Fin r ≃ X.tags)
    (hX : IsProperInvariant O X.carrier)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' X.carrier)) :
    ∃ d ∈ S.carrier .vf, d ≠ 0 ∧ ∃ e ∈ S.carrier .vf, e ≠ 0 ∧ O.valuation e ≤ 1 ∧
      ∀ σ : Equiv.Perm (Fin 2),
        let Y := X.permuteVF σ
        let D := numberedFamily Y src
        IsProperInvariant O Y.carrier ∧
        (∀ t, IsInvariant O (fun _ : Fin 2 => O.valuation d) (vfFiber D t)) ∧
        (∀ p ∈ D, O.valuation d ≤ O.valuation (p.1 0)) ∧
        ∀ p ∈ D, O.valuation (p.1 0) * O.valuation e < O.valuation d := by
  let D := numberedFamily X src
  have hD : MixedPred S (fun a t => (a,t) ∈ D) :=
    (show MixedPred S (fun a t => (a,t) ∈ X.carrier) from X.definable).comap id src.symm
  have hDp := numberedFamily_isProperInvariant X src hX
  obtain ⟨d, hd, hd0, hinv⟩ := exists_head_base_radius Icov pts hD hDp
  have hap (i : Fin 2) := IntegrationTCVF.Section4.exists_center_aperture
    Icov pts (k := i) hd hd0 hd hd0 hD hDp.bounded
  obtain ⟨e₀, h₀S, he₀, h₀, cap₀⟩ := hap 0
  obtain ⟨e₁, h₁S, he₁, h₁, cap₁⟩ := hap 1
  obtain ⟨e, heS, he0, he, hele₀, hele₁⟩ :
      ∃ e ∈ S.carrier .vf, e ≠ 0 ∧ O.valuation e ≤ 1 ∧
        O.valuation e ≤ O.valuation e₀ ∧ O.valuation e ≤ O.valuation e₁ := by
    rcases le_total (O.valuation e₀) (O.valuation e₁) with h | h
    · exact ⟨e₀, h₀S, he₀, h₀, le_rfl, h⟩
    · exact ⟨e₁, h₁S, he₁, h₁, h, le_rfl⟩
  have hb (p) (hp : p ∈ D) (i : Fin 2) : O.valuation (p.1 i) * O.valuation e < O.valuation d := by
    fin_cases i
    · exact (mul_le_mul_of_nonneg_left hele₀ zero_le).trans_lt (cap₀ p hp).1
    · exact (mul_le_mul_of_nonneg_left hele₁ zero_le).trans_lt (cap₁ p hp).1
  refine ⟨d, hd, hd0, e, heS, he0, he, fun σ => ?_⟩
  let Y := X.permuteVF σ
  let W := numberedFamily Y src
  obtain ⟨hY, hYdb⟩ := ContractionPair.rvProperOrder_permute X σ hX hdb
  have hWi (t) : IsInvariant O (fun _ : Fin 2 => O.valuation d) (vfFiber W t) :=
    isInvariant_iff.mpr fun a b hab =>
      (isInvariant_iff.mp (hinv t)) (a ∘ σ.symm) (b ∘ σ.symm) (fun i => hab (σ.symm i))
  refine ⟨hY, hWi, ?_, ?_⟩
  · intro p hp
    obtain ⟨δ, hδ, hB⟩ := (isDoublyBoundedVF_iff _).mp hYdb
    refine head_radius_le hd0 (hWi p.2) (fun a ha h => ?_) p.1 hp
    have hv := (hB a ⟨(a,p.2 ∘ src.symm),ha,rfl⟩ 0).1
    rw [h, map_zero] at hv
    exact hδ (le_antisymm hv zero_le)
  · intro p hp
    have h := hb (p.1 ∘ σ.symm,p.2) hp (σ 0)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h

end IntegrationTCVF.Section5

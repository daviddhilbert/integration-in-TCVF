module

public import TCVFSection5.TwoCellComparison
public import TCVFSection5.Lemma521Charts
public import TCVFSection5.Lemma521
public import TCVFSection5.Lemma522
import all TCVFSection5.StandardContractions
import all TCVFSection4.DiamondPreparation
import all TCVFSection4.FormGraph

/-!
# Lemma 5.23

Recoding a plane by the terminal tags of a standard contraction preserves its field coordinates
and form. For pseudo pairs the recoding gives a measured morphism, and for proper pairs it gives
a diamond step. These maps lead to preparations whose two contraction orders agree.
-/

public section

noncomputable section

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

/-! ## Plane cells and terminal tags -/

section

namespace ContractionPair

variable {m : ℕ} {kind : SpecialKind} {σ : Equiv.Perm (Fin 2)}

local notation "Pt" => fun r => PreparationPoint O (Fin 2) (Fin r)

variable {A : ContractionPair S 2 m 0} (C : StandardContraction kind A.graphFamily σ)

private theorem terminalContract_graph :
    MixedPred S (fun (a : Fin 2 → K) (v : A.graphFamily.tags ⊕ Fin C.arity → RV0 O) =>
      (a, v ∘ Sum.inl) ∈ A.graphFamily.carrier ∧ C.contract (a, v ∘ Sum.inl) = v ∘ Sum.inr) := by
  let r : A.graphFamily.tags ⊕ C.terminal.tags → A.graphFamily.tags ⊕ Fin C.arity :=
    Sum.map id C.tags.symm
  refine ((run_graph C.run).comap (Sum.map σ id) r).exists_vf.congr fun a v => ?_
  have hp : (a ∘ σ, v ∘ Sum.inl) ∈ (A.graphFamily.permuteVF σ).carrier ↔
      (a, v ∘ Sum.inl) ∈ A.graphFamily.carrier := by
    change ((a ∘ σ) ∘ σ.symm, v ∘ Sum.inl) ∈ A.graphFamily.carrier ↔ _
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  change (∃ b : Fin 2 → K, (a ∘ σ, v ∘ Sum.inl) ∈ (A.graphFamily.permuteVF σ).carrier ∧
      C.lift (a ∘ σ, v ∘ Sum.inl) = (b, v ∘ Sum.inr ∘ C.tags.symm)) ↔ _
  rw [hp]
  constructor
  · rintro ⟨b, hp, he⟩
    exact ⟨hp, funext fun j => by
      simpa only [StandardContraction.contract, Function.comp_apply, Equiv.symm_apply_apply] using
        congrFun (congrArg Prod.snd he) (C.tags j)⟩
  · rintro ⟨hp, he⟩
    refine ⟨(C.lift (a ∘ σ, v ∘ Sum.inl)).1, hp, Prod.ext rfl (funext fun j => ?_)⟩
    simpa only [StandardContraction.contract, Function.comp_apply, Equiv.apply_symm_apply] using
      congrFun he (C.tags.symm j)

abbrev terminalPoint (p : Pt (m + 1)) : Pt C.arity := (p.1, C.contract p)

private theorem mem_terminalPoint_image (a : Fin 2 → K) (s : Fin C.arity → RV0 O) :
    (a, s) ∈ terminalPoint C '' A.graphFamily.carrier ↔
      (a, s ∘ C.exists_oldTags.choose) ∈ A.graphFamily.carrier ∧
        C.contract (a, s ∘ C.exists_oldTags.choose) = s := by
  constructor
  · rintro ⟨p, hp, he⟩
    have hv : p.1 = a := congrArg Prod.fst he
    have hr : C.contract p = s := congrArg Prod.snd he
    have ht : p.2 = s ∘ C.exists_oldTags.choose :=
      (C.exists_oldTags.choose_spec p hp).symm.trans (congrArg (· ∘ C.exists_oldTags.choose) hr)
    have e : p = (a, s ∘ C.exists_oldTags.choose) := Prod.ext hv ht
    exact ⟨e ▸ hp, e ▸ hr⟩
  · rintro ⟨hp, he⟩
    exact ⟨(a, s ∘ C.exists_oldTags.choose), hp, Prod.ext rfl he⟩

theorem terminalPoint_image_pred :
    MixedPred S (fun a s => (a, s) ∈ terminalPoint C '' A.graphFamily.carrier) :=
  ((terminalContract_graph C).comap id (Sum.elim C.exists_oldTags.choose id)).congr
    fun a s => (mem_terminalPoint_image C a s).symm

/-- The same field points, with each RV tuple replaced by the full terminal tuple.
The old form value is read at its retained terminal coordinate. -/
@[expose] def terminalTagged : ContractionPair S 2 C.arity 0 where
  carrier := terminalPoint C '' A.graphFamily.carrier
  definable := (terminalPoint_image_pred C).to_set
  head := ⟨Nat.zero_le _, fun _ _ i => i.elim0, fun a v => by
    refine ((A.graphFamily.finiteFibers a v).image (fun t => C.contract (a, t))).subset ?_
    rintro s ⟨hs, _⟩
    obtain ⟨p, hp, he⟩ := hs
    have hv : p.1 = a := congrArg Prod.fst he
    have he' : p = (a, p.2) := Prod.ext hv rfl
    exact ⟨p.2, ⟨he' ▸ hp, Subsingleton.elim _ _⟩,
      (congrArg C.contract he'.symm).trans (congrArg Prod.snd he)⟩⟩
  form p := p.2 (C.exists_oldTags.choose (Fin.last m))
  nonzero := by
    rintro p ⟨q, hq, rfl⟩
    change C.contract q (C.exists_oldTags.choose (Fin.last m)) ≠ 0
    rw [show C.contract q (C.exists_oldTags.choose (Fin.last m)) = q.2 (Fin.last m) from
      congrFun (C.exists_oldTags.choose_spec q hq) (Fin.last m)]
    exact A.graphFamily_form_ne_zero hq
  graph := by
    let j := C.exists_oldTags.choose (Fin.last m)
    have hg : MixedPred S (fun (a : Fin 2 → K) (t : Fin (C.arity + 1) → RV0 O) =>
        (a, t) ∈ formGraph (fun p : Pt C.arity => p.2 j) ''
          (terminalPoint C '' A.graphFamily.carrier)) := by
      refine (((terminalPoint_image_pred C).comap id Fin.castSucc).and
        (MixedPred.eq_rv (Fin.last C.arity) j.castSucc)).congr fun a t => ?_
      change ((a, Fin.init t) ∈ terminalPoint C '' A.graphFamily.carrier ∧
        t (Fin.last C.arity) = Fin.init t j) ↔
        (a, t) ∈ formGraph (fun p : Pt C.arity => p.2 j) '' (terminalPoint C '' A.graphFamily.carrier)
      constructor
      · rintro ⟨ht, he⟩
        refine ⟨(a, Fin.init t), ht, Prod.ext rfl ?_⟩
        change Fin.snoc (α := fun _ => RV0 O) (Fin.init t) (Fin.init t j) = t
        rw [← he, Fin.snoc_init_self]
      · rintro ⟨q, hq, he⟩
        have ha : q.1 = a := congrArg Prod.fst he
        have ht : Fin.snoc (α := fun _ => RV0 O) q.2 (q.2 j) = t := congrArg Prod.snd he
        have hi : q.2 = Fin.init t := by rw [← ht, Fin.init_snoc]
        have hlast := congrFun ht (Fin.last C.arity)
        rw [Fin.snoc_last] at hlast
        exact ⟨(Prod.ext ha hi : q = (a, Fin.init t)) ▸ hq,
          hlast.symm.trans (congrFun hi j)⟩
    exact hg.to_set

theorem terminalTagged_form : ∃ w : (Fin C.arity → RV0 O) → RV0 O,
    ∀ p ∈ (terminalTagged C).carrier, (terminalTagged C).form p = w p.2 :=
  ⟨fun s => s (C.exists_oldTags.choose (Fin.last m)), fun _ _ => rfl⟩

theorem terminalTagged_isTwoCellFamily
    (cells : ∀ s ∈ C.terminalObject.carrier, IsTwoCell (S.adjoinRV (range s)) (C.planeFiber s)) :
    IsTwoCellFamily S (terminalTagged C).planeFamily := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := hs
  obtain ⟨q, hq, he⟩ := hp
  have ht : p.2 ∈ C.terminalObject.carrier := C.contract_image.subset
    ⟨q, hq, congrArg Prod.snd he⟩
  have hf : {z | (z, p.2) ∈ (terminalTagged C).planeFamily} = C.planeFiber p.2 := by
    ext z
    change (⟨![z.1, z.2], p.2⟩ : Pt C.arity) ∈ terminalPoint C '' A.graphFamily.carrier ↔
      ∃ t, (![z.1, z.2], t) ∈ A.graphFamily.carrier ∧ C.contract (![z.1, z.2], t) = p.2
    constructor
    · rintro ⟨x, hx, e⟩
      have ex : x.1 = ![z.1, z.2] := congrArg Prod.fst e
      have ex' : x = (![z.1, z.2], x.2) := Prod.ext ex rfl
      have et : C.contract x = p.2 := congrArg Prod.snd e
      exact ⟨x.2, ex' ▸ hx, (congrArg C.contract ex'.symm).trans et⟩
    · rintro ⟨t, hx, e⟩
      exact ⟨(![z.1, z.2], t), hx, Prod.ext rfl e⟩
  exact hf.symm ▸ cells p.2 ht

theorem fromSorted_sharp_eq_graphFamily (A : ContractionPair S 2 m 0) :
    fromSorted A.sharp.carrier = A.graphFamily.carrier := by
  ext p
  change ((p.1 ∘ Fin.castAdd 0, p.2) ∈ A.graphFamily.carrier ∧
    rv O ∘ p.1 ∘ Fin.natAdd 2 = p.2 ∘ A.graphFamily.select) ↔ _
  have hv : p.1 ∘ Fin.castAdd 0 = p.1 := funext fun i => congrArg p.1 (Fin.ext rfl)
  rw [hv]
  exact ⟨And.left, fun hp => ⟨hp, Subsingleton.elim _ _⟩⟩

/-- The recoding of the sharp pair preserves both field coordinates and the form. -/
@[expose] def terminalTagMap (p : Pt (m + 1)) : Pt (C.arity + 1) :=
  (p.1, Fin.snoc (C.contract p) (p.2 (Fin.last m)))

theorem terminalTagMap_fst (p : Pt (m + 1)) : (terminalTagMap C p).1 = p.1 := rfl

private theorem terminalTagMap_eq_formGraph (p : Pt (m + 1)) (hp : p ∈ A.graphFamily.carrier) :
    terminalTagMap C p = formGraph (terminalTagged C).form (terminalPoint C p) := by
  have he := congrFun (C.exists_oldTags.choose_spec p hp) (Fin.last m)
  refine Prod.ext rfl ?_
  change Fin.snoc (α := fun _ => RV0 O) (C.contract p) (p.2 (Fin.last m)) =
    Fin.snoc (α := fun _ => RV0 O) (C.contract p) (C.contract p (C.exists_oldTags.choose (Fin.last m)))
  exact congrArg (fun w : RV0 O => Fin.snoc (α := fun _ => RV0 O) (C.contract p) w) he.symm

theorem terminalTagMap_bijOn :
    BijOn (terminalTagMap C) (fromSorted A.sharp.carrier) (fromSorted (terminalTagged C).sharp.carrier) := by
  erw [fromSorted_sharp_eq_graphFamily A, fromSorted_sharp_eq_graphFamily (terminalTagged C)]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [terminalTagMap_eq_formGraph C p hp]
    exact mem_image_of_mem _ (mem_image_of_mem _ hp)
  · intro p hp q hq e
    have hv : p.1 = q.1 := congrArg (fun y : Pt (C.arity + 1) => y.1) e
    have ht : C.contract p = C.contract q := by
      have h := congrArg (fun y : Pt (C.arity + 1) => Fin.init y.2) e
      change Fin.init (Fin.snoc (α := fun _ => RV0 O) (C.contract p) _) =
        Fin.init (Fin.snoc (α := fun _ => RV0 O) (C.contract q) _) at h
      rwa [Fin.init_snoc, Fin.init_snoc] at h
    exact Prod.ext hv ((C.exists_oldTags.choose_spec p hp).symm.trans
      ((congrArg (· ∘ C.exists_oldTags.choose) ht).trans (C.exists_oldTags.choose_spec q hq)))
  · intro y hy
    obtain ⟨x, ⟨p, hp, rfl⟩, rfl⟩ := hy
    exact ⟨p, hp, terminalTagMap_eq_formGraph C p hp⟩

theorem terminalTagMap_form (p : Pt (m + 1)) (hp : p ∈ fromSorted A.sharp.carrier) :
    MuVFObject.formExt A.sharp p = MuVFObject.formExt (terminalTagged C).sharp (terminalTagMap C p) := by
  have hs := MuVFObject.formExt_of_mem A.sharp hp
  have ht := MuVFObject.formExt_of_mem (terminalTagged C).sharp ((terminalTagMap_bijOn C).mapsTo hp)
  refine hs.trans (Eq.trans ?_ ht.symm)
  change p.2 (Fin.last m) =
    Fin.snoc (α := fun _ => RV0 O) (C.contract p) (p.2 (Fin.last m)) (Fin.last C.arity)
  rw [Fin.snoc_last]

theorem terminalTagMap_graph :
    MixedPred S (GraphOn (fromSorted A.sharp.carrier) (terminalTagMap C)) := by
  rw [fromSorted_sharp_eq_graphFamily]
  let ix : Fin (m + 1) ⊕ Fin C.arity → Fin (m + 1) ⊕ Fin (C.arity + 1) :=
    Sum.map id Fin.castSucc
  have h := (terminalContract_graph C).comap (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2) ix
  have hv : MixedPred S (I := Fin 2 ⊕ Fin 2) (R := Fin (m + 1) ⊕ Fin (C.arity + 1))
      (fun v _ => ∀ i : Fin 2, v (.inl i) = v (.inr i)) :=
    MixedPred.iInter fun i => MixedPred.eq_vf (Sum.inl i) (Sum.inr i)
  refine (h.and (hv.and (MixedPred.eq_rv (Sum.inl (Fin.last m)) (Sum.inr (Fin.last C.arity))))).congr
    fun v t => ?_
  change ((v ∘ Sum.inl, t ∘ Sum.inl) ∈ A.graphFamily.carrier ∧
    C.contract (v ∘ Sum.inl, t ∘ Sum.inl) = Fin.init (t ∘ Sum.inr)) ∧
    (∀ i : Fin 2, v (.inl i) = v (.inr i)) ∧ t (.inl (Fin.last m)) = t (.inr (Fin.last C.arity)) ↔
    (v ∘ Sum.inl, t ∘ Sum.inl) ∈ A.graphFamily.carrier ∧
      terminalTagMap C (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)
  constructor
  · rintro ⟨⟨hp, ht⟩, hv, hw⟩
    refine ⟨hp, Prod.ext (funext hv) ?_⟩
    change Fin.snoc (α := fun _ => RV0 O) (C.contract (v ∘ Sum.inl, t ∘ Sum.inl))
      (t (.inl (Fin.last m))) = t ∘ Sum.inr
    rw [ht, hw]
    exact Fin.snoc_init_self _
  · rintro ⟨hp, he⟩
    refine ⟨⟨hp, ?_⟩, fun i => congrFun (congrArg Prod.fst he) i, ?_⟩
    · have h := congrArg (fun p : Pt (C.arity + 1) => Fin.init p.2) he
      change Fin.init (Fin.snoc (α := fun _ => RV0 O) (C.contract (v ∘ Sum.inl, t ∘ Sum.inl)) _) =
        Fin.init (t ∘ Sum.inr) at h
      rwa [Fin.init_snoc] at h
    · have h := congrArg (fun p : Pt (C.arity + 1) => p.2 (Fin.last C.arity)) he
      change Fin.snoc (α := fun _ => RV0 O) (C.contract (v ∘ Sum.inl, t ∘ Sum.inl))
        (t (.inl (Fin.last m))) (Fin.last C.arity) = t (.inr (Fin.last C.arity)) at h
      rwa [Fin.snoc_last] at h

end ContractionPair

end

/-! ## The measured morphism for pseudo pairs -/

section

namespace ContractionPair

open Filter Topology

local notation "Pt" => fun r => PreparationPoint O (Fin 2) (Fin r)
attribute [local instance] Preorder.topology
local instance instOrderTopologyLemma523 : OrderTopology K := ⟨rfl⟩
open scoped Topology

variable {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
include Icov

private theorem planar_mem_interior_of_cell {T : SortedSubstructure M₀}
    {D : Set (K × K)} {f : K → K} {t : RV0 O} (hD : IsTwoCellWith T D f t)
    {x y : K} (hx : x ∈ interior (Prod.fst '' D))
    (hy : y ∈ interior (GeneralizedEuler.Section5.verticalFiber D x)) :
    (![x, y] : Fin 2 → K) ∈ interior {v | (v 0, v 1) ∈ D} := by
  obtain ⟨c, hc, hcsmall⟩ := Icov.section2.nontrivial
  have hx' := interior_subset hx
  have hy' := interior_subset hy
  have hyr : rv O (y - f x) = t := by
    have h := hy'
    rwa [hD.positioned x hx'] at h
  have hy0 : y - f x ≠ 0 := by
    intro hz
    have ht : t = 0 := by simpa [hz] using hyr.symm
    rw [hD.positioned x hx', ht] at hy
    simp [sub_eq_zero, interior_singleton] at hy
  have invContinuous (B : Set K) (g : K → K) (hB : IsOpen B)
      (h : DiscToDiscOn O (Prod.fst '' D) B f g) : ContinuousAt f x := by
    rw [ContinuousAt, (nhds_hasBasis_openDisc hO.out hc hcsmall _).tendsto_right_iff]
    intro r hr
    have hfx := h.1.mapsTo hx'
    obtain ⟨s, hs, hsub⟩ := exists_openDisc_subset_of_isOpen hO.out
      (hB.inter (isOpen_openDisc hO.out hc hcsmall _ hr))
      ⟨hfx, mem_openDisc_center O hr (f x)⟩
    obtain ⟨z, w, hw, himg⟩ := h.2.2.2 (f x) s hs fun a ha => (hsub ha).1
    have hxw : x ∈ openDisc O z w := himg ▸
      ⟨f x, mem_openDisc_center O hs _, h.2.1.1 hx'⟩
    refine (Filter.mem_of_superset ((isOpen_openDisc hO.out hc hcsmall _ hw).mem_nhds hxw) ?_)
    intro a ha
    obtain ⟨b, hb, rfl⟩ := himg.symm ▸ ha
    change f (g b) ∈ openDisc O (f x) r
    rw [h.2.1.2 (hsub hb).1]
    exact (hsub hb).2
  have fcont : ContinuousWithinAt f (Prod.fst '' D) x := by
    rcases hD.kind with cst | ⟨_, _, ⟨g, h⟩, hb | hb⟩ | bal
    · exact continuousWithinAt_const.congr (fun z hz => cst z hz x hx') rfl
    · obtain ⟨b, hb⟩ := hb
      exact continuousWithinAt_const.congr (fun z hz =>
        (mem_singleton_iff.mp (hb ▸ mem_image_of_mem f hz)).trans
          (mem_singleton_iff.mp (hb ▸ mem_image_of_mem f hx')).symm) rfl
    · obtain ⟨b, s, hs, hb, _⟩ := hb
      exact (invContinuous _ g (hb.symm ▸ isOpen_openDisc hO.out hc hcsmall _ hs) h).continuousWithinAt
    · obtain ⟨a, b, r, s, g, _, _, _, _, hs, ha, _, h, _, _⟩ := bal.geometry
      rw [← ha] at h
      exact (invContinuous _ g (isOpen_openDisc hO.out hc hcsmall _ hs) h).continuousWithinAt
  have fAt : ContinuousAt f x := fcont.continuousAt (mem_interior_iff_mem_nhds.mp hx)
  have hdiff : ContinuousAt (fun v : Fin 2 → K => v 1 - f (v 0)) ![x, y] :=
    (continuous_apply 1).continuousAt.sub (fAt.comp (continuous_apply 0).continuousAt)
  have hsmall : O.valuation |c| < 1 := by rwa [valuation_abs]
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(continuous_apply (0 : Fin 2)).continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hx),
    hdiff.tendsto.eventually (eventually_rv_eq O hO.out (abs_pos.mpr hc) hsmall hy0)] with v hv ht
  change v 0 ∈ Prod.fst '' D at hv
  have h := hD.positioned (v 0) hv
  change v 1 ∈ GeneralizedEuler.Section5.verticalFiber D (v 0)
  rw [h]
  exact ht.trans hyr

private theorem interior_of_center_agreement {x : K} {C : Finset K}
    (hx : x ∉ C) {U : Set K} (h : ∀ y,
      (∀ c ∈ C, rv O (y - c) = rv O (x - c)) → y ∈ U) : x ∈ interior U := by
  obtain ⟨e, he, heO⟩ := Icov.section2.nontrivial
  have hsmall : O.valuation |e| < 1 := by rwa [valuation_abs]
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.Eventually.mono ((Filter.eventually_all_finset C).mpr ?_) (fun y hy => h y hy)
  intro c hc
  have hxc : x - c ≠ 0 := sub_ne_zero.mpr (fun heq => hx (heq.symm ▸ hc))
  exact ((continuous_id.sub continuous_const).continuousAt : ContinuousAt (fun z : K => z - c) x).tendsto.eventually
    (eventually_rv_eq O hO.out (abs_pos.mpr he) hsmall hxc)

variable {m r : ℕ}

private theorem exists_mem_interior_fiber_in_box
    (charts : PositioningChartHypotheses S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (B : ContractionPair S 2 r 0) (cells : IsTwoCellFamily S B.planeFamily)
    {l u : Fin 2 → K} (hlu : ∀ i, l i < u i) (qAt : (Fin 2 → K) → Fin r → RV0 O)
    (cover : ∀ a : Fin 2 → K, (∀ i, a i ∈ Ioo (l i) (u i)) → (a, qAt a) ∈ B.carrier) :
    ∃ a : Fin 2 → K, (∀ i, a i ∈ Ioo (l i) (u i)) ∧
      a ∈ interior {b | (b, qAt a) ∈ B.carrier} := by
  classical
  have hB : MixedPred S (fun (a : Fin 2 → K) (q : Fin r → RV0 O) => (a, q) ∈ B.carrier) :=
    MixedPred.of_set B.definable
  let proj (x : K) (q : Fin r → RV0 O) := ∃ y : K, (![x, y], q) ∈ B.carrier
  have hproj : MixedPred S (fun (v : Fin 1 → K) q => proj (v 0) q) := by
    let ren : Fin 2 → Fin 1 ⊕ Unit := Fin.cases (.inl 0) (fun _ => .inr ())
    refine ((hB.comap ren id).exists_vf).congr fun v q => ?_
    have he (y : Unit → K) : Sum.elim v y ∘ ren = ![v 0, y ()] := by
      funext i
      fin_cases i <;> rfl
    exact ⟨fun ⟨y, hy⟩ => ⟨y (), he y ▸ hy⟩, fun ⟨y, hy⟩ => ⟨fun _ => y, (he _).symm ▸ hy⟩⟩
  obtain ⟨C, hC⟩ := finite_centers_of_definable O hO.out P S head.minusOne head.minusOne_realizes
    head.fieldTerms head.fieldTerms_realize (charts.saturatedCenters _ inferInstance) charts.immediate
    {p : K × (Fin r → RV0 O) | proj p.1 p.2} hproj.to_set
  let vert : Set (K × ((Fin 1 → K) × (Fin r → RV0 O))) :=
    {p | (![p.2.1 0, p.1], p.2.2) ∈ B.carrier}
  let ren : Fin 2 → Unit ⊕ Fin 1 := Fin.cases (.inr 0) (fun _ => .inl ())
  have hvert : MixedPred S (I := Unit ⊕ Fin 1) (R := Fin r)
      (fun v q => (v (.inl ()), v ∘ Sum.inr, q) ∈ vert) := by
    refine (hB.comap ren id).congr fun v q => ?_
    have he : v ∘ ren = ![v (.inr 0), v (.inl ())] := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    rfl
  obtain ⟨V, hV⟩ := finite_vertical_centers O hO.out P S head.minusOne head.minusOne_realizes
    head.fieldTerms head.fieldTerms_realize (head.saturated 1 (Fin r) inferInstance) (head.immediate 1)
    vert hvert
  obtain ⟨x, hx, hxC⟩ := ((Ioo_infinite (hlu 0)).sdiff (C.finite_toSet.image Subtype.val)).nonempty
  let eval (z : SortedTerm L E (WithBase S.carrier (MixedVariables 1 Empty)) .vf) :=
    z.realize M₀ (centerAssignment O hO.out P S (fun _ : Fin 1 => x))
  obtain ⟨y, hy, hyV⟩ := ((Ioo_infinite (hlu 1)).sdiff (V.finite_toSet.image eval)).nonempty
  have hbox : ∀ i : Fin 2, (![x,y] : Fin 2 → K) i ∈ Ioo (l i) (u i) := by
    intro i
    fin_cases i <;> assumption
  let q := qAt ![x, y]
  have hq := cover ![x, y] hbox
  let D : Set (K × K) := {p | (p,q) ∈ B.planeFamily}
  obtain ⟨f, t, cell⟩ := cells q ⟨((x,y),q), hq, rfl⟩
  have hproj' : Prod.fst '' D = {z | proj z q} := by
    ext z
    exact ⟨fun ⟨w, hw, e⟩ => ⟨w.2, e ▸ hw⟩, fun ⟨w, hw⟩ => ⟨(z,w), hw, rfl⟩⟩
  have hD1 : x ∈ interior (Prod.fst '' D) := by
    rw [hproj']
    refine interior_of_center_agreement Icov (C := C.image Subtype.val)
      (fun hx => hxC (Finset.mem_image.mp hx)) fun z hz => ?_
    exact (hC z x q (fun c hc => hz c.val (Finset.mem_image_of_mem _ hc))).mpr ⟨y,hq⟩
  have hD2 : y ∈ interior (GeneralizedEuler.Section5.verticalFiber D x) := by
    refine interior_of_center_agreement Icov (C := V.image eval)
      (fun hy => hyV (Finset.mem_image.mp hy)) fun z hz => ?_
    exact (hV (fun _ => x) z y q (fun c hc => hz (eval c) (Finset.mem_image_of_mem _ hc))).mpr hq
  have eq : {a : Fin 2 → K | (a 0, a 1) ∈ D} = {a | (a,q) ∈ B.carrier} := by
    ext a
    change (![a 0,a 1],q) ∈ B.carrier ↔ _
    have ha : (![a 0,a 1] : Fin 2 → K) = a := by
      funext i
      fin_cases i <;> rfl
    rw [ha]
    rfl
  exact ⟨![x,y], hbox, eq ▸ planar_mem_interior_of_cell Icov cell hD1 hD2⟩

/-- A field-fixed recoding by terminal tags has Jacobian one on the interiors of its
terminal fibers. Finite unary centers ensure that the remaining locus has smaller VF dimension. -/
theorem exists_terminalTagged_hom (charts : PositioningChartHypotheses S)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) {A : ContractionPair S 2 m 0}
    {σ : Equiv.Perm (Fin 2)} (C : StandardContraction .pseudo A.graphFamily σ)
    (cells : IsTwoCellFamily S (terminalTagged C).planeFamily) :
    ∃ f : A.sharp.Hom (terminalTagged C).sharp,
      ∀ x : f.toEssential.domain,
        terminalTagMap C (mixedTuple x.val) = mixedTuple (f.toEssential.equiv x).val := by
  let B := terminalTagged C
  let g := terminalTagMap C
  have hbij := terminalTagMap_bijOn C
  have hgraph := terminalTagMap_graph C
  let e := IntegrationTCVF.Section4.EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff
    A.sharp.definable B.sharp.definable hbij.injOn hbij.image_eq hgraph
  have getOld {p : Pt (m + 1)} (hp : p ∈ fromSorted A.sharp.carrier) :
      Fin.init (g p).2 ∘ C.exists_oldTags.choose = p.2 := by
    rw [fromSorted_sharp_eq_graphFamily] at hp
    simpa only [g, terminalTagMap, Fin.init_snoc] using C.exists_oldTags.choose_spec p hp
  have carrierSharp (a : Fin 2 → K) (q : Fin (C.arity + 1) → RV0 O) :
      (a,q) ∈ fromSorted B.sharp.carrier ↔
        (a,Fin.init q) ∈ B.carrier ∧ q (Fin.last C.arity) = B.form (a,Fin.init q) := by
    rw [fromSorted_sharp_eq_graphFamily]
    change (a,q) ∈ formGraph B.form '' B.carrier ↔ _
    constructor
    · rintro ⟨p, hp, he⟩
      have hv : p.1 = a := congrArg Prod.fst he
      have ht : Fin.snoc p.2 (B.form p) = q := congrArg Prod.snd he
      have hpq : p = (a,Fin.init q) := Prod.ext hv (by rw [← ht, Fin.init_snoc])
      exact ⟨hpq ▸ hp, by simpa only [Fin.snoc_last, hpq] using congrFun ht (Fin.last _) |>.symm⟩
    · rintro ⟨hp, hf⟩
      refine ⟨(a, Fin.init q), hp, Prod.ext rfl ?_⟩
      change Fin.snoc (Fin.init q) (B.form (a, Fin.init q)) = q
      rw [← hf, Fin.snoc_init_self]
  let into (a : Fin 2 → K) (q : Fin C.arity → RV0 O) := a ∈ interior {b | (b,q) ∈ B.carrier}
  have hInto : MixedPred S into := by
    exact MixedPred.interior Icov.section2.terms (Q := fun _ b q => (b,q) ∈ B.carrier)
      ((MixedPred.of_set B.definable).comap Sum.inr id)
  let Good (a : Fin 2 → K) (t : Fin (m + 1) → RV0 O) :=
    ∃ q : Fin (C.arity + 1) → RV0 O, (a,t) ∈ fromSorted A.sharp.carrier ∧
      g (a,t) = (a,q) ∧ into a (Fin.init q)
  have hGood : MixedPred S Good := by
    have h := (hgraph.comap (Sum.elim id id) id).and (hInto.comap id (Sum.inr ∘ Fin.castSucc))
    refine ((h.comap (Sum.inl : Fin 2 → Fin 2 ⊕ Empty) id).exists_mixed (Y := Empty)).congr
      fun v t => ?_
    exact ⟨fun ⟨_, q, ⟨hp, he⟩, hi⟩ => ⟨q, hp, he, hi⟩,
      fun ⟨q, hp, he, hi⟩ => ⟨Empty.elim, q, ⟨hp, he⟩, hi⟩⟩
  let N := {x | x ∈ A.sharp.carrier ∧ ¬ Good (x .vf) (x .rv)}
  have hN := ((MixedPred.of_set A.sharp.definable).and hGood.not).to_set
  have hNk : VFDimLT N 2 := by
    refine vfDimLT_of_interior_fiber fun t => eq_empty_of_forall_notMem fun a ha => ?_
    obtain ⟨l,u,hl,sub⟩ := (GeneralizedEuler.Section3.mem_interior_iff_box _ _).mp ha
    have memN (b : Fin 2 → K) (hb : ∀ i, b i ∈ Ioo (l i) (u i)) :
        mixedPoint b t ∈ N := (IntegrationTCVF.Section4.mem_mixedTuple_image_iff b t).mp (sub b hb)
    have cover (b : Fin 2 → K) (hb : ∀ i, b i ∈ Ioo (l i) (u i)) :
        (b, Fin.init (g (b,t)).2) ∈ B.carrier := by
      have hp : (b,t) ∈ fromSorted A.sharp.carrier := (memN b hb).1
      exact ((carrierSharp b _).mp (hbij.mapsTo hp)).1
    obtain ⟨b,hb,hi⟩ := exists_mem_interior_fiber_in_box Icov charts head B cells
      (fun i => (hl i).1.trans (hl i).2) (fun b => Fin.init (g (b,t)).2) cover
    have hsrc : (b,t) ∈ fromSorted A.sharp.carrier := (memN b hb).1
    exact (memN b hb).2 ⟨(g (b,t)).2, hsrc, Prod.ext (terminalTagMap_fst C _) rfl, hi⟩
  refine ⟨⟨e, ⟨N, hN, hNk, ?_⟩⟩, fun _ => rfl⟩
  intro x hx
  have hxA := e.domain_subset x.property
  have hsrc : (x.val .vf, x.val .rv) ∈ fromSorted A.sharp.carrier := (mem_fromSorted_iff _).mp hxA
  obtain ⟨q, _, he, hq⟩ : Good (x.val .vf) (x.val .rv) :=
    Classical.byContradiction fun h => hx ⟨hxA,h⟩
  have htar : (x.val .vf, q) ∈ fromSorted B.sharp.carrier := by
    rw [← he]
    exact hbij.mapsTo hsrc
  have hqform := ((carrierSharp _ _).mp htar).2
  have hmem (b : Fin 2 → K) (hb : b ∈ interior {b | (b,Fin.init q) ∈ B.carrier}) :
      (b,q) ∈ fromSorted B.sharp.carrier := by
    have hb' : b ∈ {b | (b,Fin.init q) ∈ B.carrier} := interior_subset hb
    exact (carrierSharp _ _).mpr ⟨hb', hqform⟩
  refine ⟨1, ⟨_, id, isOpen_interior, hq, ?_, 1, ?_, Matrix.det_one⟩, ?_⟩
  · intro b hb
    obtain ⟨p, hp, hpq⟩ := hbij.surjOn (hmem b hb)
    have hv : p.1 = b := congrArg Prod.fst hpq
    have ht : p.2 = x.val .rv := (getOld hp).symm.trans (by
      rw [congrArg Prod.snd hpq, ← congrArg Prod.snd he]; exact getOld hsrc)
    have hpb : p = (b,x.val .rv) := Prod.ext hv ht
    have hba : (b,x.val .rv) ∈ fromSorted A.sharp.carrier := hpb ▸ hp
    have hfb : g (b,x.val .rv) = (b,q) := (congrArg g hpb).symm.trans hpq
    refine ⟨hba, ?_, ?_⟩
    · exact (congrArg Prod.snd hfb).trans (congrArg Prod.snd he).symm
    · exact terminalTagMap_fst C _
  · intro i j
    simpa only [id, Matrix.one_apply] using hasOrderDerivativeAt_update_coord (x.val .vf) i j
  · have h := (MuVFObject.formExt_eq A.sharp _ hxA).symm.trans
      ((terminalTagMap_form C _ hsrc).trans
        (MuVFObject.formExt_eq B.sharp _ (e.range_subset (e.equiv x).property)))
    exact h.trans ((mul_one (M := RV0 O) _).symm.trans (congrArg (_ * ·) (map_one (rv O)).symm))

end ContractionPair

end

/-! ## Proper invariance and the diamond step -/

section

variable {F : OrderedFieldTerms L}

local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)
attribute [local instance] Preorder.topology

/-- One radius works for the source fibers over the input and terminal tags. Each
proper head preserves the tail, so the next head sees field coordinates within
the same polydisc. -/
private theorem ContractionRun.uniform_terminal_tags
    (Icov : CovarianceInputs (L := L) O P F)
    {n k d : ℕ} {X : Fam n k} {Y : Fam 0 d} {f} (h : ContractionRun .proper X Y f) :
    ∃ δ : O.ValueGroup, δ ≠ 0 ∧ ∀ (a : Fin n → K) (s : X.tags → RV0 O),
      (a, s) ∈ X.carrier → ∀ b ∈ openPolydisc O a δ,
        (b, s) ∈ X.carrier ∧ (f (b, s)).2 = (f (a, s)).2 := by
  induction h with
  | done X =>
    refine ⟨1, one_ne_zero, ?_⟩
    intro a s ha b _
    rw [Subsingleton.elim b a]
    exact ⟨ha, rfl⟩
  | @next n k d X B Y f g head _ ih =>
    cases head with
    | proper H =>
      obtain ⟨γ, hγ, hhead⟩ := H.covariant.exists_uniform Icov
      obtain ⟨δ, hδ, htail⟩ := ih
      refine ⟨min γ δ, (lt_min (zero_lt_iff.mpr hγ) (zero_lt_iff.mpr hδ)).ne', ?_⟩
      intro a s ha b hb
      let t := (f (a, s)).2 ∘ H.dst
      have hs : (s ∘ H.src) ∘ H.src.symm = s :=
        funext fun i => congrArg s (H.src.apply_symm_apply i)
      have ha' : a ∈ fiberDom (numberedFamily X H.src) (numberedMap H.src H.dst f)
          (s ∘ H.src) t := by
        change (a, (s ∘ H.src) ∘ H.src.symm) ∈ X.carrier ∧
          (f (a, (s ∘ H.src) ∘ H.src.symm)).2 ∘ H.dst = t
        rw [hs]
        exact ⟨ha, rfl⟩
      obtain ⟨_, _, _, hinv, _⟩ := hhead _ _ ⟨a, ha'⟩
      have hb' := (isInvariant_const_iff hγ).mp hinv a ha'
        (openPolydisc_mono a (min_le_left _ _) hb)
      change (b, (s ∘ H.src) ∘ H.src.symm) ∈ X.carrier ∧
        (f (b, (s ∘ H.src) ∘ H.src.symm)).2 ∘ H.dst = t at hb'
      rw [hs] at hb'
      have htags : (f (b, s)).2 = (f (a, s)).2 := by
        funext i
        have hi := congrFun hb'.2 (H.dst.symm i)
        simpa only [t, Function.comp_apply, H.dst.apply_symm_apply] using hi
      have hcontract (v : Fin (n + 1) → K) (hv : (v, s) ∈ X.carrier) :
          contractHead f (v, s) = (v ∘ Fin.succ, (f (v, s)).2) :=
        Prod.ext (H.keep _ hv).1 rfl
      have hca := (ContractionHead.proper H).image_contractHead.2.subset
        (mem_image_of_mem (contractHead f) ha)
      rw [hcontract a ha] at hca
      have hclose : b ∘ Fin.succ ∈ openPolydisc O (a ∘ Fin.succ) δ :=
        fun i => (hb i.succ).trans_le (min_le_right _ _)
      refine ⟨hb'.1, ?_⟩
      change (g (contractHead f (b, s))).2 = (g (contractHead f (a, s))).2
      rw [hcontract a ha, hcontract b hb'.1, htags]
      exact (htail _ _ hca _ hclose).2

namespace ContractionPair

variable {m : ℕ} {A : ContractionPair S 2 m 0} {σ : Equiv.Perm (Fin 2)}
  (C : StandardContraction .proper A.graphFamily σ)

private theorem uniform_contract
    (Icov : CovarianceInputs (L := L) O P F) :
    ∃ δ : O.ValueGroup, δ ≠ 0 ∧ ∀ p : Pt 2 (Fin (m + 1)), p ∈ A.graphFamily.carrier →
      ∀ b ∈ openPolydisc O p.1 δ,
        (b, p.2) ∈ A.graphFamily.carrier ∧ C.contract (b, p.2) = C.contract p := by
  obtain ⟨δ, hδ, h⟩ := C.run.uniform_terminal_tags Icov
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨a, s⟩ ha b hb
  have hperm (v : Fin 2 → K) :
      (v ∘ σ, s) ∈ (A.graphFamily.permuteVF σ).carrier ↔ (v, s) ∈ A.graphFamily.carrier := by
    change ((v ∘ σ) ∘ σ.symm, s) ∈ A.graphFamily.carrier ↔ _
    rw [show (v ∘ σ) ∘ σ.symm = v from funext fun i => congrArg v (σ.apply_symm_apply i)]
  obtain ⟨hm, ht⟩ := h _ _ ((hperm a).2 ha) (b ∘ σ) (fun i => hb (σ i))
  exact ⟨(hperm b).1 hm, congrArg (fun t => t ∘ C.tags) ht⟩

private theorem terminalTagged_vf_image :
    Prod.fst '' (terminalTagged C).carrier = Prod.fst '' A.carrier := by
  ext a
  constructor
  · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨formGraph A.form p, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩

theorem terminalTagged_proper (Icov : CovarianceInputs (L := L) O P F) :
    IsProperInvariantPair (L := L) (P := P) (terminalTagged C).carrier (terminalTagged C).form := by
  let B := terminalTagged C
  obtain ⟨δ, hδ, hlocal⟩ := uniform_contract C Icov
  have hinv t : IsInvariant O (fun _ : Fin 2 => δ) (vfFiber B.carrier t) := by
    refine (isInvariant_const_iff hδ).mpr ?_
    rintro a ⟨⟨v, s⟩, hp, he⟩ b hb
    have hv : v = a := congrArg Prod.fst he
    subst v
    obtain ⟨hmem, htag⟩ := hlocal (a, s) hp b hb
    exact ⟨(b, s), hmem, Prod.ext rfl (htag.trans (congrArg Prod.snd he))⟩
  have hB : IsProperInvariant O B.carrier := by
    refine ⟨?_, ?_, δ, hδ, hinv⟩
    · rw [terminalTagged_vf_image C]
      obtain ⟨α, hα, hb⟩ := (isBoundedVF_iff _).mp (C.properDomain rfl).bounded
      exact (isBoundedVF_iff _).mpr ⟨α, hα, fun a ⟨p, hp, ha⟩ i =>
        hb a ⟨formGraph A.form p, ⟨p, hp, rfl⟩, ha⟩ i⟩
    · refine isDoublyBoundedRV_mono (A.proper_terminal_doublyBounded C) ?_
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact C.contract_image.subset (mem_image_of_mem _ hp)
  have hdef : MixedPred (O := O) (J := L) (P := P) S
      (fun v t => (v, t) ∈ B.carrier) := MixedPred.of_set B.definable
  let i := C.exists_oldTags.choose (Fin.last m)
  have hf : MapDefinable (L := L) (P := P) (formValue B.form) := by
    refine (MixedPred.toTop (MixedPred.eq_rv (S := S) (I := Fin 2 ⊕ Fin 0)
      (Sum.inl i) (Sum.inr (0 : Fin 1)))).congr fun v t => ?_
    change t (Sum.inl i) = t (Sum.inr 0) ↔
      (Fin.elim0, fun _ : Fin 1 => t (Sum.inl i)) = (v ∘ Sum.inr, t ∘ Sum.inr)
    exact ⟨fun h => Prod.ext (Subsingleton.elim _ _) (funext fun j =>
      Fin.fin_one_eq_zero j ▸ h), fun h => congrFun (congrArg Prod.snd h) 0⟩
  refine ⟨hB, isProperCovariant_formValue Icov (MixedPred.toTop hdef) hf hB B.nonzero ?_⟩
  have hδdef := valueGraphDefinable_const (MixedPred.toTop hdef) hf δ
  refine ⟨fun _ => δ, fun _ => δ, hδdef, hδdef, ?_⟩
  rintro u ⟨a, _, ht⟩
  have hdom : fiberDom B.carrier (formValue B.form) (leftPart u) (rightPart u) =
      vfFiber B.carrier (leftPart u) := by
    ext b
    exact ⟨And.left, fun hb => ⟨hb, ht⟩⟩
  refine ⟨hδ, hδ, (fun _ _ _ _ _ j => j.elim0), ?_, ?_⟩
  · rw [hdom]
    exact hinv _
  · exact isInvariant_iff.mpr fun a b _ => by rw [Subsingleton.elim a b]

/-- The terminal tag recoding is a field-fixed proper morphism. -/
theorem exists_terminalTagged_diamond (Icov : CovarianceInputs (L := L) O P F) :
    ∃ f : DiamondStep A.sharp (terminalTagged C).sharp,
      FieldFixedOn (fromSorted A.sharp.carrier) f.map := by
  classical
  let B := terminalTagged C
  let X : Set (Pt 2 (Fin (m + 1))) := fromSorted A.sharp.carrier
  let Y : Set (Pt 2 (Fin (C.arity + 1))) := fromSorted B.sharp.carrier
  let g := terminalTagMap C
  let f (p : Pt 2 (Fin (m + 1))) : Pt 2 (Fin (C.arity + 1)) :=
    (p.1, if p ∈ X then (g p).2 else 0)
  have he (p) (hp : p ∈ X) : f p = g p :=
    Prod.ext rfl (ite_eq_left hp)
  have hgraph : MixedPred S (GraphOn X f) :=
    (terminalTagMap_graph C).congr fun v t =>
      and_congr_right fun hp =>
        let eq := he (v ∘ Sum.inl, t ∘ Sum.inl) hp
        ⟨fun h => eq.trans h, fun h => eq.symm.trans h⟩
  have hX : MixedPred S (fun v t => (v, t) ∈ X) :=
    mixedPred_of_sorted mem_fromSorted_iff A.sharp.definable
  have hf : MapDefinable (L := L) (P := P) f := by
    have hv := MixedPred.iInter fun i : Fin 2 =>
      MixedPred.eq_vf (S := ⊤ₛ) (R := Fin (m + 1) ⊕ Fin (C.arity + 1))
        (Sum.inl i) (Sum.inr i)
    have hr := MixedPred.iInter fun j : Fin (C.arity + 1) =>
      mixedPred_rv_eq_param (S := ⊤ₛ) (I := Fin 2 ⊕ Fin 2)
        (R := Fin (m + 1) ⊕ Fin (C.arity + 1)) (Sum.inr j) 0 (by simp [topSubstructure])
    refine ((MixedPred.toTop hgraph).or (((MixedPred.toTop hX).comap Sum.inl Sum.inl).not.and
      (hv.and hr))).congr fun v t => ?_
    change (GraphOn X f v t ∨ ((v ∘ Sum.inl, t ∘ Sum.inl) ∉ X ∧
      (∀ i : Fin 2, v (.inl i) = v (.inr i)) ∧
      (∀ j : Fin (C.arity + 1), t (.inr j) = 0))) ↔ _
    by_cases hx : (v ∘ Sum.inl, t ∘ Sum.inl) ∈ X
    · simp only [GraphOn, hx, true_and, not_true_eq_false, false_and, or_false]
    · have hzero : f (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inl, 0) :=
        Prod.ext rfl (ite_eq_right hx)
      simp only [GraphOn, hx, false_and, false_or, not_false_eq_true, true_and, hzero,
        Prod.mk.injEq, funext_iff, Function.comp_apply, eq_comm, Pi.zero_apply]
  have hA := A.sharp_isProperInvariantObject Icov (C.properDomain rfl)
  have hB := B.sharp_isProperInvariantObject Icov
    ((terminalTagged_proper C Icov).isProperInvariant_formGraph Icov)
  have hAx : IsProperInvariant O X := hA.1
  have hBy : IsProperInvariant O Y := hB.1
  have hbij := terminalTagMap_bijOn C
  have himg : f '' X = Y := (image_congr he).trans hbij.image_eq
  have hinj : InjOn f X := hbij.injOn.congr fun p hp => (he p hp).symm
  obtain ⟨δ, hδ, hlocal⟩ := uniform_contract C Icov
  have hinv s t : IsInvariant O (fun _ : Fin 2 => δ) (fiberDom X f s t) := by
    refine (isInvariant_const_iff hδ).mpr ?_
    rintro a ⟨ha, ht⟩ b hb
    have ha' : (a, s) ∈ A.graphFamily.carrier := fromSorted_sharp_eq_graphFamily A ▸ ha
    obtain ⟨hm, htag⟩ := hlocal (a, s) ha' b hb
    have hm' : (b, s) ∈ X := by
      change (b, s) ∈ fromSorted A.sharp.carrier
      exact (fromSorted_sharp_eq_graphFamily A).symm ▸ hm
    refine ⟨hm', ?_⟩
    rw [he _ hm', ← ht, he _ ha]
    change Fin.snoc (α := fun _ => RV0 O) (C.contract (b, s)) (s (Fin.last m)) =
      Fin.snoc (α := fun _ => RV0 O) (C.contract (a, s)) (s (Fin.last m))
    exact congrArg (fun t => Fin.snoc (α := fun _ => RV0 O) t (s (Fin.last m))) htag
  have hcov : IsProperCovariant (L := L) O P X f := by
    have hδdef := valueGraphDefinable_const (MixedPred.toTop hX) hf δ
    refine ⟨hAx.bounded, himg ▸ hBy.bounded, hAx.doublyBounded, himg ▸ hBy.doublyBounded,
      fun _ => δ, fun _ => δ, hδdef, hδdef, fun u _ => ?_⟩
    have hr : fiberRan X f (leftPart u) (rightPart u) =
        fiberDom X f (leftPart u) (rightPart u) := image_id _
    rw [hr]
    exact ⟨hδ, hδ, fun _ _ _ _ h => h, hinv _ _, hinv _ _⟩
  have hform (p) (hp : p ∈ X) : MuVFObject.formExt A.sharp p =
      MuVFObject.formExt B.sharp (f p) := by
    rw [he p hp]
    exact terminalTagMap_form C p hp
  let step : DiamondStep A.sharp B.sharp :=
    diamondStepOfFieldFixed (f := f) (fun _ => rfl) hinj himg hgraph hcov hform
  exact ⟨step, fun _ _ => rfl⟩

end ContractionPair

end

/-! ## Agreement of the two plane orders -/

section

local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology

variable {m n k : ℕ} {kind : SpecialKind}

namespace ContractionPair

/-- Lemma 5.23. A morphism relatively unary in each coordinate takes the pair to a
pair whose two contraction orders have equal measured classes. The map represents
the morphism on its essential domain. -/
theorem lemma_5_23 (I : RVAlgebraInputs S)
    {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    (charts : PositioningChartHypotheses S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (pts : BaseVFPoints S) (chart : ChartsAtMixedBases S 0) (A : ContractionPair S 2 m 0) :
    ∃ (r : ℕ) (B : ContractionPair S 2 r 0) (f : A.sharp.Hom B.sharp)
      (g : Pt 2 (Fin (m + 1)) → Pt 2 (Fin (r + 1))),
      (∀ x : f.toEssential.domain, g (mixedTuple x.val) = mixedTuple (f.toEssential.equiv x).val) ∧
      (∀ i : Fin 2, RelativelyUnaryOn i (fromSorted f.toEssential.domain) g) ∧
      B.HasEqualMeasuredOrders := by
  obtain ⟨σ, C, hC⟩ := lemma_5_21 Icov head chart A
  have cells := terminalTagged_isTwoCellFamily C hC
  obtain ⟨f, hf⟩ := exists_terminalTagged_hom Icov charts head C cells
  refine ⟨C.arity, terminalTagged C, f, terminalTagMap C, hf, fun _ p _ j _ => ?_,
    lemma_5_22_tag_form I Icov charts head pts _ cells (terminalTagged_form C)⟩
  exact congrFun (terminalTagMap_fst C p) j

/-- Lemma 5.23 in the proper category, for a doubly bounded pair. The morphism is a single
diamond step, tested in both coordinates on the whole sharp source. -/
theorem lemma_5_23_proper (I : RVAlgebraInputs S) (Pin : PreparationInputs S)
    {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    (charts : PositioningChartHypotheses S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (pts : BaseVFPoints S) (A : ContractionPair S 2 m 0)
    (hp : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' A.carrier)) :
    ∃ (r : ℕ) (B : ContractionPair S 2 r 0) (f : DiamondStep A.sharp B.sharp),
      IsProperInvariantPair (L := L) (P := P) B.carrier B.form ∧
      (∀ i : Fin 2, RelativelyUnaryOn i (fromSorted A.sharp.carrier) f.map) ∧
      B.HasEqualMeasuredOrdersDb := by
  obtain ⟨σ, C, hC⟩ := lemma_5_21_proper Pin Icov charts head pts A hp hdb
  have cells := terminalTagged_isTwoCellFamily C hC
  have hB := terminalTagged_proper C Icov
  obtain ⟨f, hf⟩ := exists_terminalTagged_diamond C Icov
  exact ⟨C.arity, terminalTagged C, f, hB, fun _ p hp j _ => congrFun (hf p hp) j,
    lemma_5_22_proper_tag_form I Pin Icov charts head pts _ hB cells (terminalTagged_form C)⟩

end ContractionPair

end

end IntegrationTCVF.Section5

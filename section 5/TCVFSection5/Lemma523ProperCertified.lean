module

public import TCVFSection5.Lemma514Certified
public import TCVFSection5.PaperProperHeads
public import TCVFSection5.Lemma521
public import TCVFSection5.Lemma522
public import TCVFSection5.Lemma523
public import TCVFSection5.Lemma521ProperCertified
public import TCVFSection5.Lemma522ProperCertified
public import TCVFSection5.PaperInputsRV
import TCVFSection5.PaperProperLift
import TCVFSection4.PaperCovarianceUniform
import all TCVFSection4.DiamondPreparation
import all TCVFSection4.FormGraph

/-! Field-fixed recoding by the terminal tags of a proper contraction. -/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

section

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

variable {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)
local instance instProper523Topology : TopologicalSpace K := Preorder.topology K

private theorem PaperProperRun.terminalTags_graph {n k d : ℕ}
    {X : Fam n k} {Y : Fam 0 d} {f} (run : PaperProperRun X Y f) :
    MixedPred S (fun (a : Fin n → K) (v : X.tags ⊕ Y.tags → RV0 O) =>
      (a, v ∘ Sum.inl) ∈ X.carrier ∧ (f (a, v ∘ Sum.inl)).2 = v ∘ Sum.inr) := by
  induction run with
  | done X =>
    let instFiniteTags := X.finiteTags
    have hX : MixedPred S (fun (a : Fin 0 → K) (v : X.tags → RV0 O) =>
        (a, v) ∈ X.carrier) := X.definable
    exact ((hX.comap id Sum.inl).and (MixedPred.iInter fun i : X.tags =>
      MixedPred.eq_rv (Sum.inl i) (Sum.inr i))).congr fun _ _ =>
        and_congr_right fun _ => ⟨funext, congrFun⟩
  | @next n k d X Y H g tail ih =>
    let instFiniteTags := H.target.finiteTags
    let I := Fin (n + 1)
    let R := X.tags ⊕ Y.tags
    let rhead : X.tags ⊕ H.target.tags → R ⊕ H.target.tags :=
      Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
    let rtail : H.target.tags ⊕ Y.tags → R ⊕ H.target.tags :=
      Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
    have hh : MixedPred S (fun (a : I → K) (v : X.tags ⊕ H.target.tags → RV0 O) =>
        (a, v ∘ Sum.inl) ∈ X.carrier ∧ (H.lift (a, v ∘ Sum.inl)).2 = v ∘ Sum.inr) :=
      H.graph.exists_vf.congr fun a v => by
        change (∃ b : I → K, (a, v ∘ Sum.inl) ∈ X.carrier ∧
          H.lift (a, v ∘ Sum.inl) = (b, v ∘ Sum.inr)) ↔ _
        constructor
        · rintro ⟨b, hp, he⟩
          exact ⟨hp, congrArg Prod.snd he⟩
        · rintro ⟨hp, he⟩
          exact ⟨(H.lift (a, v ∘ Sum.inl)).1, hp, Prod.ext rfl he⟩
    have h := (hh.comap id rhead).and (ih.comap Fin.succ rtail)
    refine ((h.comap (Sum.inl : I → I ⊕ Empty) id).exists_mixed
      (Y := Empty) (Z := H.target.tags)).congr fun a v => ?_
    let p : Pt (n + 1) X.tags := (a, v ∘ Sum.inl)
    change (∃ _ : Empty → K, ∃ t : H.target.tags → RV0 O,
      (p ∈ X.carrier ∧ (H.lift p).2 = t) ∧
      ((a ∘ Fin.succ, t) ∈ H.target.carrier ∧ (g (a ∘ Fin.succ, t)).2 = v ∘ Sum.inr)) ↔
      p ∈ X.carrier ∧ (g (contractHead H.lift p)).2 = v ∘ Sum.inr
    have eq (hp : p ∈ X.carrier) :
        contractHead H.lift p = (a ∘ Fin.succ, (H.lift p).2) :=
      Prod.ext (H.keepTail _ hp) rfl
    constructor
    · rintro ⟨_, _, ⟨hp, rfl⟩, _, he⟩
      exact ⟨hp, (congrArg (fun q => (g q).2) (eq hp)).trans he⟩
    · rintro ⟨hp, he⟩
      have hmem : contractHead H.lift p ∈ H.target.carrier :=
        H.contract_image.subset (mem_image_of_mem _ hp)
      rw [eq hp] at hmem he
      exact ⟨Empty.elim, _, ⟨hp, rfl⟩, hmem, he⟩

/-- One radius works for the source fibers over the input and terminal tags. Each
proper head preserves the tail, so the next head sees field coordinates within
the same polydisc. -/
private theorem PaperProperRun.uniform_terminal_tags
    (Icov : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {n k d : ℕ} {X : Fam n k} {Y : Fam 0 d} {f} (h : PaperProperRun X Y f) :
    ∃ δ : O.ValueGroup, δ ≠ 0 ∧ ∀ (a : Fin n → K) (s : X.tags → RV0 O),
      (a, s) ∈ X.carrier → ∀ b ∈ openPolydisc O a δ,
        (b, s) ∈ X.carrier ∧ (f (b, s)).2 = (f (a, s)).2 := by
  induction h with
  | done X =>
    refine ⟨1, one_ne_zero, ?_⟩
    intro a s ha b _
    rw [Subsingleton.elim b a]
    exact ⟨ha, rfl⟩
  | @next n k d X Y H g tail ih =>
    let f := H.lift
    have hcov := (isProperCovariantOver_iff_isProperCovariant Icov pts
      H.covariant.definable H.continuous).mp H.covariant
    obtain ⟨γ, hγ, hhead⟩ := hcov.exists_uniform Icov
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
      Prod.ext (H.keepTail _ hv) rfl
    have hca := H.contract_image.subset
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
  (C : PaperProperStandardContraction A.graphFamily σ)

local notation "Plane" r => PreparationPoint O (Fin 2) (Fin r)

private theorem properTerminalContract_graph :
    MixedPred S (fun (a : Fin 2 → K) (v : A.graphFamily.tags ⊕ Fin C.arity → RV0 O) =>
      (a, v ∘ Sum.inl) ∈ A.graphFamily.carrier ∧ C.contract (a, v ∘ Sum.inl) = v ∘ Sum.inr) := by
  refine ((PaperProperRun.terminalTags_graph C.run).comap σ
    (Sum.map id C.tags.symm)).congr fun a v => ?_
  have hp : (a ∘ σ, v ∘ Sum.inl) ∈ (A.graphFamily.permuteVF σ).carrier ↔
      (a, v ∘ Sum.inl) ∈ A.graphFamily.carrier := by
    change ((a ∘ σ) ∘ σ.symm, v ∘ Sum.inl) ∈ A.graphFamily.carrier ↔ _
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  change ((a ∘ σ, v ∘ Sum.inl) ∈ (A.graphFamily.permuteVF σ).carrier ∧
      (C.lift (a ∘ σ, v ∘ Sum.inl)).2 = v ∘ Sum.inr ∘ C.tags.symm) ↔ _
  rw [hp]
  refine and_congr_right fun _ => ⟨fun h => funext fun j => ?_, fun h => funext fun j => ?_⟩
  · change C.contract (a, v ∘ Sum.inl) j = v (.inr j)
    simpa only [PaperProperStandardContraction.contract, Function.comp_apply, Equiv.symm_apply_apply]
      using congrFun h (C.tags j)
  · change (C.lift (a ∘ σ, v ∘ Sum.inl)).2 j = v (.inr (C.tags.symm j))
    have hj := congrFun h (C.tags.symm j)
    change (C.lift (a ∘ σ, v ∘ Sum.inl)).2 (C.tags (C.tags.symm j)) =
      v (.inr (C.tags.symm j)) at hj
    rwa [C.tags.apply_symm_apply] at hj

private abbrev properTerminalPoint (p : Plane (m + 1)) : Plane C.arity := (p.1, C.contract p)

private theorem mem_properTerminalPoint_image (a : Fin 2 → K) (s : Fin C.arity → RV0 O) :
    (a, s) ∈ properTerminalPoint C '' A.graphFamily.carrier ↔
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

private theorem properTerminalPoint_image_pred :
    MixedPred S (fun a s => (a, s) ∈ properTerminalPoint C '' A.graphFamily.carrier) :=
  ((properTerminalContract_graph C).comap id (Sum.elim C.exists_oldTags.choose id)).congr
    fun a s => (mem_properTerminalPoint_image C a s).symm

/-- The same field points, with each RV tuple replaced by the full terminal tuple.
The old form value is read at its retained terminal coordinate. -/
private def properTerminalTagged : ContractionPair S 2 C.arity 0 where
  carrier := properTerminalPoint C '' A.graphFamily.carrier
  definable := (properTerminalPoint_image_pred C).to_set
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
        (a, t) ∈ formGraph (fun p : Plane C.arity => p.2 j) ''
          (properTerminalPoint C '' A.graphFamily.carrier)) := by
      refine (((properTerminalPoint_image_pred C).comap id Fin.castSucc).and
        (MixedPred.eq_rv (Fin.last C.arity) j.castSucc)).congr fun a t => ?_
      change ((a, Fin.init t) ∈ properTerminalPoint C '' A.graphFamily.carrier ∧
        t (Fin.last C.arity) = Fin.init t j) ↔
        (a, t) ∈ formGraph (fun p : Plane C.arity => p.2 j) '' (properTerminalPoint C '' A.graphFamily.carrier)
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

private theorem properTerminalTagged_form : ∃ w : (Fin C.arity → RV0 O) → RV0 O,
    ∀ p ∈ (properTerminalTagged C).carrier, (properTerminalTagged C).form p = w p.2 :=
  ⟨fun s => s (C.exists_oldTags.choose (Fin.last m)), fun _ _ => rfl⟩

/-- The recoding of the sharp pair preserves both field coordinates and the form. -/
private def properTerminalTagMap (p : Plane (m + 1)) : Plane (C.arity + 1) :=
  (p.1, Fin.snoc (C.contract p) (p.2 (Fin.last m)))

private theorem properTerminalTagMap_eq_formGraph (p : Plane (m + 1)) (hp : p ∈ A.graphFamily.carrier) :
    properTerminalTagMap C p = formGraph (properTerminalTagged C).form (properTerminalPoint C p) := by
  have he := congrFun (C.exists_oldTags.choose_spec p hp) (Fin.last m)
  refine Prod.ext rfl ?_
  change Fin.snoc (α := fun _ => RV0 O) (C.contract p) (p.2 (Fin.last m)) =
    Fin.snoc (α := fun _ => RV0 O) (C.contract p) (C.contract p (C.exists_oldTags.choose (Fin.last m)))
  exact congrArg (fun w : RV0 O => Fin.snoc (α := fun _ => RV0 O) (C.contract p) w) he.symm

private theorem properTerminalTagMap_bijOn :
    BijOn (properTerminalTagMap C) (fromSorted A.sharp.carrier) (fromSorted (properTerminalTagged C).sharp.carrier) := by
  erw [fromSorted_sharp_eq_graphFamily A, fromSorted_sharp_eq_graphFamily (properTerminalTagged C)]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [properTerminalTagMap_eq_formGraph C p hp]
    exact mem_image_of_mem _ (mem_image_of_mem _ hp)
  · intro p hp q hq e
    have hv : p.1 = q.1 := congrArg (fun y : Plane (C.arity + 1) => y.1) e
    have ht : C.contract p = C.contract q := by
      have h := congrArg (fun y : Plane (C.arity + 1) => Fin.init y.2) e
      change Fin.init (Fin.snoc (α := fun _ => RV0 O) (C.contract p) _) =
        Fin.init (Fin.snoc (α := fun _ => RV0 O) (C.contract q) _) at h
      rwa [Fin.init_snoc, Fin.init_snoc] at h
    exact Prod.ext hv ((C.exists_oldTags.choose_spec p hp).symm.trans
      ((congrArg (· ∘ C.exists_oldTags.choose) ht).trans (C.exists_oldTags.choose_spec q hq)))
  · intro y hy
    obtain ⟨x, ⟨p, hp, rfl⟩, rfl⟩ := hy
    exact ⟨p, hp, properTerminalTagMap_eq_formGraph C p hp⟩

private theorem properTerminalTagMap_form (p : Plane (m + 1)) (hp : p ∈ fromSorted A.sharp.carrier) :
    MuVFObject.formExt A.sharp p = MuVFObject.formExt (properTerminalTagged C).sharp (properTerminalTagMap C p) := by
  have hs := MuVFObject.formExt_of_mem A.sharp hp
  have ht := MuVFObject.formExt_of_mem (properTerminalTagged C).sharp ((properTerminalTagMap_bijOn C).mapsTo hp)
  refine hs.trans (Eq.trans ?_ ht.symm)
  change p.2 (Fin.last m) =
    Fin.snoc (α := fun _ => RV0 O) (C.contract p) (p.2 (Fin.last m)) (Fin.last C.arity)
  rw [Fin.snoc_last]

private theorem properTerminalTagMap_graph :
    MixedPred S (GraphOn (fromSorted A.sharp.carrier) (properTerminalTagMap C)) := by
  rw [fromSorted_sharp_eq_graphFamily]
  let ix : Fin (m + 1) ⊕ Fin C.arity → Fin (m + 1) ⊕ Fin (C.arity + 1) :=
    Sum.map id Fin.castSucc
  have h := (properTerminalContract_graph C).comap (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2) ix
  have hv : MixedPred S (I := Fin 2 ⊕ Fin 2) (R := Fin (m + 1) ⊕ Fin (C.arity + 1))
      (fun v _ => ∀ i : Fin 2, v (.inl i) = v (.inr i)) :=
    MixedPred.iInter fun i => MixedPred.eq_vf (Sum.inl i) (Sum.inr i)
  refine (h.and (hv.and (MixedPred.eq_rv (Sum.inl (Fin.last m)) (Sum.inr (Fin.last C.arity))))).congr
    fun v t => ?_
  change ((v ∘ Sum.inl, t ∘ Sum.inl) ∈ A.graphFamily.carrier ∧
    C.contract (v ∘ Sum.inl, t ∘ Sum.inl) = Fin.init (t ∘ Sum.inr)) ∧
    (∀ i : Fin 2, v (.inl i) = v (.inr i)) ∧ t (.inl (Fin.last m)) = t (.inr (Fin.last C.arity)) ↔
    (v ∘ Sum.inl, t ∘ Sum.inl) ∈ A.graphFamily.carrier ∧
      properTerminalTagMap C (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)
  constructor
  · rintro ⟨⟨hp, ht⟩, hv, hw⟩
    refine ⟨hp, Prod.ext (funext hv) ?_⟩
    change Fin.snoc (α := fun _ => RV0 O) (C.contract (v ∘ Sum.inl, t ∘ Sum.inl))
      (t (.inl (Fin.last m))) = t ∘ Sum.inr
    rw [ht, hw]
    exact Fin.snoc_init_self _
  · rintro ⟨hp, he⟩
    refine ⟨⟨hp, ?_⟩, fun i => congrFun (congrArg Prod.fst he) i, ?_⟩
    · have h := congrArg (fun p : Plane (C.arity + 1) => Fin.init p.2) he
      change Fin.init (Fin.snoc (α := fun _ => RV0 O) (C.contract (v ∘ Sum.inl, t ∘ Sum.inl)) _) =
        Fin.init (t ∘ Sum.inr) at h
      rwa [Fin.init_snoc] at h
    · have h := congrArg (fun p : Plane (C.arity + 1) => p.2 (Fin.last C.arity)) he
      change Fin.snoc (α := fun _ => RV0 O) (C.contract (v ∘ Sum.inl, t ∘ Sum.inl))
        (t (.inl (Fin.last m))) (Fin.last C.arity) = t (.inr (Fin.last C.arity)) at h
      rwa [Fin.snoc_last] at h

private theorem properTerminalTagged_isTwoCellFamily
    (cells : ∀ s ∈ C.terminalObject.carrier, IsTwoCell (S.adjoinRV (range s)) (C.planeFiber s)) :
    IsTwoCellFamily S (properTerminalTagged C).planeFamily := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := hs
  obtain ⟨q, hq, he⟩ := hp
  have ht : p.2 ∈ C.terminalObject.carrier := C.contract_image.subset
    ⟨q, hq, congrArg Prod.snd he⟩
  have hf : {z | (z, p.2) ∈ (properTerminalTagged C).planeFamily} = C.planeFiber p.2 := by
    ext z
    change (⟨![z.1, z.2], p.2⟩ : Plane C.arity) ∈ properTerminalPoint C '' A.graphFamily.carrier ↔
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

private theorem uniform_contract
    (Icov : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S) :
    ∃ δ : O.ValueGroup, δ ≠ 0 ∧ ∀ p : Pt 2 (Fin (m + 1)), p ∈ A.graphFamily.carrier →
      ∀ b ∈ openPolydisc O p.1 δ,
        (b, p.2) ∈ A.graphFamily.carrier ∧ C.contract (b, p.2) = C.contract p := by
  obtain ⟨δ, hδ, h⟩ := PaperProperRun.uniform_terminal_tags Icov pts C.run
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨a, s⟩ ha b hb
  have hperm (v : Fin 2 → K) :
      (v ∘ σ, s) ∈ (A.graphFamily.permuteVF σ).carrier ↔ (v, s) ∈ A.graphFamily.carrier := by
    change ((v ∘ σ) ∘ σ.symm, s) ∈ A.graphFamily.carrier ↔ _
    rw [show (v ∘ σ) ∘ σ.symm = v from funext fun i => congrArg v (σ.apply_symm_apply i)]
  obtain ⟨hm, ht⟩ := h _ _ ((hperm a).2 ha) (b ∘ σ) (fun i => hb (σ i))
  exact ⟨(hperm b).1 hm, congrArg (fun t => t ∘ C.tags) ht⟩

private theorem properTerminalTagged_vf_image :
    Prod.fst '' (properTerminalTagged C).carrier = Prod.fst '' A.carrier := by
  ext a
  constructor
  · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨formGraph A.form p, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩

private theorem properTerminalTagged_proper (Icov : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S) :
    IsProperInvariantPair (L := L) (P := P) (properTerminalTagged C).carrier (properTerminalTagged C).form := by
  let B := properTerminalTagged C
  obtain ⟨δ, hδ, hlocal⟩ := uniform_contract C Icov pts
  have hinv t : IsInvariant O (fun _ : Fin 2 => δ) (vfFiber B.carrier t) := by
    refine (isInvariant_const_iff hδ).mpr ?_
    rintro a ⟨⟨v, s⟩, hp, he⟩ b hb
    have hv : v = a := congrArg Prod.fst he
    subst v
    obtain ⟨hmem, htag⟩ := hlocal (a, s) hp b hb
    exact ⟨(b, s), hmem, Prod.ext rfl (htag.trans (congrArg Prod.snd he))⟩
  have hB : IsProperInvariant O B.carrier := by
    refine ⟨?_, ?_, δ, hδ, hinv⟩
    · rw [properTerminalTagged_vf_image C]
      obtain ⟨α, hα, hb⟩ := (isBoundedVF_iff _).mp C.properDomain.bounded
      exact (isBoundedVF_iff _).mpr ⟨α, hα, fun a ⟨p, hp, ha⟩ i =>
        hb a ⟨formGraph A.form p, ⟨p, hp, rfl⟩, ha⟩ i⟩
    · refine isDoublyBoundedRV_mono C.terminal_doublyBounded ?_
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
private theorem exists_properTerminalTagged_diamond (Icov : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S) :
    ∃ f : DiamondStep A.sharp (properTerminalTagged C).sharp,
      FieldFixedOn (fromSorted A.sharp.carrier) f.map := by
  classical
  let B := properTerminalTagged C
  let X : Set (Pt 2 (Fin (m + 1))) := fromSorted A.sharp.carrier
  let Y : Set (Pt 2 (Fin (C.arity + 1))) := fromSorted B.sharp.carrier
  let g := properTerminalTagMap C
  let f (p : Pt 2 (Fin (m + 1))) : Pt 2 (Fin (C.arity + 1)) :=
    (p.1, if p ∈ X then (g p).2 else 0)
  have he (p) (hp : p ∈ X) : f p = g p :=
    Prod.ext rfl (ite_eq_left hp)
  have hgraph : MixedPred S (GraphOn X f) :=
    (properTerminalTagMap_graph C).congr fun v t =>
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
  have hA := A.sharp_isProperInvariantObject Icov (C.properDomain)
  have hB := B.sharp_isProperInvariantObject Icov
    ((properTerminalTagged_proper C Icov pts).isProperInvariant_formGraph Icov)
  have hAx : IsProperInvariant O X := hA.1
  have hBy : IsProperInvariant O Y := hB.1
  have hbij := properTerminalTagMap_bijOn C
  have himg : f '' X = Y := (image_congr he).trans hbij.image_eq
  have hinj : InjOn f X := hbij.injOn.congr fun p hp => (he p hp).symm
  obtain ⟨δ, hδ, hlocal⟩ := uniform_contract C Icov pts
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
    exact properTerminalTagMap_form C p hp
  let step : DiamondStep A.sharp B.sharp :=
    diamondStepOfFieldFixed (f := f) (fun _ => rfl) hinj himg hgraph hcov hform
  exact ⟨step, fun _ _ => rfl⟩

/-- A field-fixed diamond step carries a proper invariant pair with doubly bounded
field projection to a pair whose two certified contractions have equal measured
classes in degree two. -/
theorem lemma_5_23_proper_paper (I : RVAlgebraInputs S) (Pin : PreparationInputs S)
    (Icov : CovarianceInputs (L := L) O P F)
    (charts : PositioningChartHypotheses S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (pts : BaseVFPoints S) (A : ContractionPair S 2 m 0)
    (hp : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' A.carrier)) :
    ∃ (r : ℕ) (B : ContractionPair S 2 r 0) (f : DiamondStep A.sharp B.sharp),
      IsProperInvariantPair (L := L) (P := P) B.carrier B.form ∧
      (∀ i : Fin 2, RelativelyUnaryOn i (fromSorted A.sharp.carrier) f.map) ∧
      B.HasEqualMeasuredOrdersDbPaper := by
  obtain ⟨σ, C, hC⟩ := lemma_5_21_proper_paper Pin Icov charts head pts A hp hdb
  have cells := properTerminalTagged_isTwoCellFamily C.val hC
  have hB := properTerminalTagged_proper C.val Icov pts
  obtain ⟨f, hf⟩ := exists_properTerminalTagged_diamond C.val Icov pts
  exact ⟨C.val.arity, properTerminalTagged C.val, f, hB, fun _ p hp j _ => congrFun (hf p hp) j,
    lemma_5_22_proper_tag_form_paper I Pin Icov charts head pts _ hB cells
      (properTerminalTagged_form C.val)⟩

end ContractionPair

end

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {T : L.Theory} [T.IsUniversal]
  {Tv : (convexLanguage L).Theory} {powerGraph : E → L.Formula (Fin 2)}

set_option linter.style.haveILetI false in
/-- Over an admissible base, a doubly bounded proper pair admits a relatively unary diamond
step to a pair with equal measured classes for the two proper fibered contraction orders. -/
theorem TCVFModel.lemma_5_23_proper_paper (M : TCVFModel T Tv F powerGraph K) :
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
      ∃ (r : ℕ) (B : ContractionPair S 2 r 0) (f : DiamondStep A.sharp B.sharp),
        IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) B.carrier B.form ∧
        (∀ i : Fin 2, RelativelyUnaryOn i (fromSorted A.sharp.carrier) f.map) ∧
        B.HasEqualMeasuredOrdersDbPaper := by
  letI instField := M.d.field
  letI instOrder := M.d.order
  letI instRing := M.d.orderedRing
  letI instStructure := M.d.languageStructure
  letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS m A hp hdb
  obtain ⟨I, _⟩ := M.exists_rvAlgebraInputs hS
  let prep := M.preparationInputs hS
  obtain ⟨t, ht⟩ := prep.minusOne
  obtain ⟨f, hf⟩ := prep.fieldTerms
  let head : HeadPreparationHypotheses (L := L) M.d.ring M.d.convex M.d.rvPowers.pow S :=
    ⟨t, ht, f, hf, prep.sat, prep.immediate⟩
  exact ContractionPair.lemma_5_23_proper_paper I prep M.toPaperModel.covarianceInputs
    (M.positioningCharts hS.2) head (M.toPaperModel.baseVFPoints hS.1) A hp hdb

end IntegrationTCVF.Section5

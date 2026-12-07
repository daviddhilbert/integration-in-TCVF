module

public import TCVFSection5.StandardContractions
public import TCVFSection4.PaperSpecialChain
public import Section5.MixedFiniteFamilies
import TCVFSection5.PseudoLiftedChains

/-! Fiberwise pseudo special covariant heads and their measured standard contractions. -/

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
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I

variable {n k d r s m : ℕ}

/-- The base with the other field coordinates and all the original RV coordinates named. -/
@[expose] def paperMixedBase {I : Type} (S : SortedSubstructure M₀)
    (b : Fin n → K) (t : I → RV0 O) : SortedSubstructure M₀ :=
  (M₀).termGenerated (namedTuple S (mixedAssignment b t))

/-- The unary field fiber over `(b,t)`, presented with its original RV coordinates fixed. -/
@[expose] def paperFiberSource (A : Fam (n + 1) k) (e : Fin r ≃ A.tags)
    (b : Fin n → K) (t : A.tags → RV0 O) : Set (Pt 1 (Fin r)) :=
  {p | p.2 = t ∘ e ∧ (Fin.cons (p.1 0) b, t) ∈ A.carrier}

/-- The labels of a unary image point consist of its leading term and its RV tuple. -/
@[expose] def paperRawLabels (q : Pt 1 (Fin s)) : Unit ⊕ Fin s → RV0 O :=
  Sum.elim (fun _ => rv O (q.1 0)) q.2

/-- A presentation of the fiber map preserves the field map and codes the occurring raw
RV tuples by a definable injection over the named fiber base. -/
@[expose] def PaperFiberPresentation {J : Type} (A : Fam (n + 1) k) (e : Fin r ≃ A.tags)
    (b : Fin n → K) (t : A.tags → RV0 O) (lift : Pt (n + 1) A.tags → Pt (n + 1) J)
    (G : Pt 1 (Fin r) → Pt 1 (Fin s)) : Prop :=
  let W := paperRawLabels '' (G '' paperFiberSource A e b t)
  ∃ code : (Unit ⊕ Fin s → RV0 O) → (J → RV0 O),
    InjOn code W ∧
    isRVSet M₀ (paperMixedBase S b t)
      {a | a ∘ Sum.inl ∈ W ∧ code (a ∘ Sum.inl) = a ∘ Sum.inr} ∧
    ∀ p ∈ paperFiberSource A e b t,
      lift (Fin.cons (p.1 0) b, t) =
        (Fin.cons ((G p).1 0) b, code (paperRawLabels (G p)))

/-- By Convention 5.1, a special covariant transformation acts on the regularization of the
pinned fiber. Its lift, composed with that initial regularization, presents the head on the
original fiber. -/
@[expose] def PaperPseudoFiberSpecial {J : Type} (A : Fam (n + 1) k) (e : Fin r ≃ A.tags)
    (b : Fin n → K) (t : A.tags → RV0 O) (lift : Pt (n + 1) A.tags → Pt (n + 1) J) : Prop :=
  ∃ (s : ℕ) (G' : Pt 1 (Fin (1 + r)) → Pt 1 (Fin s)),
    IsPaperSpecialCovariant (paperMixedBase S b t) .pseudo
      (regularize O '' paperFiberSource A e b t) G' ∧
    PaperFiberPresentation A e b t lift (G' ∘ regularize O)

/-- Forgetting descent in the lifted chain gives an ordinary pseudo chain on the pinned
fiber, including the initial regularization. -/
theorem PaperPseudoFiberSpecial.exists_ofLength {J : Type} {A : Fam (n + 1) k}
    {e : Fin r ≃ A.tags} {b : Fin n → K} {t : A.tags → RV0 O}
    {lift : Pt (n + 1) A.tags → Pt (n + 1) J} (h : PaperPseudoFiberSpecial A e b t lift) :
    ∃ (s ℓ : ℕ) (G : Pt 1 (Fin r) → Pt 1 (Fin s)),
      IsSpecialCovariantOfLength (paperMixedBase S b t) .pseudo ℓ (paperFiberSource A e b t) G ∧
      PaperFiberPresentation A e b t lift G := by
  obtain ⟨s, G', ⟨ℓ, _, hG'⟩, present⟩ := h
  refine ⟨s, ℓ, G' ∘ regularize O, ?_, present⟩
  simpa only [Nat.zero_add] using IsSpecialCovariantOfLength.comp
    (.regularize (kind := .pseudo) _ trivial) (pseudoAlternatingChain_toOfLength hG'.toChain)

/-- The graph of a head on its source carrier. -/
abbrev paperHeadGraph {I J : Type} (X : Set (Pt n I)) (f : Pt n I → Pt n J)
    (v : Fin n ⊕ Fin n → K) (t : I ⊕ J → RV0 O) : Prop :=
  (v ∘ Sum.inl, t ∘ Sum.inl) ∈ X ∧
    f (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)

/-- A pseudo head is a definable bijection that fixes the other field coordinates and all
original RV coordinates and appends RV coordinates. On each pinned unary fiber it is
presented by a pseudo special covariant lift after initial regularization. The contracted
family records the leading term in a fresh slot and has finite fibers over its selected
coordinates. -/
structure PaperPseudoHead (A : Fam (n + 1) k) where
  target : Fam n (k + 1)
  lift : Pt (n + 1) A.tags → Pt (n + 1) target.tags
  old : A.tags ↪ target.tags
  lead : target.tags
  fresh : lead ∉ Set.range old
  oldSel : ∀ j, target.select j.castSucc = old (A.select j)
  newSel : target.select (Fin.last k) = lead
  keepTail : ∀ p ∈ A.carrier, (lift p).1 ∘ Fin.succ = p.1 ∘ Fin.succ
  keepOld : ∀ p ∈ A.carrier, (lift p).2 ∘ old = p.2
  graph : MixedPred S (paperHeadGraph A.carrier lift)
  image : lift '' A.carrier =
    {q | (q.1 ∘ Fin.succ, q.2) ∈ target.carrier ∧ rv O (q.1 0) = q.2 lead}
  srcArity : ℕ
  src : Fin srcArity ≃ A.tags
  special : ∀ b t, (paperFiberSource A src b t).Nonempty →
    PaperPseudoFiberSpecial A src b t lift

namespace PaperPseudoHead

variable {A : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S (n + 1) k}
  (H : PaperPseudoHead A)

theorem sourceInvariant (A : Fam (n + 1) k) : IsInvariantMixed O A.carrier :=
  isInvariantMixed_pseudo A.carrier

/-- The contracted family consists of the labels that occur over each tail. -/
theorem contract_image : contractHead H.lift '' A.carrier = H.target.carrier := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h := mem_image_of_mem H.lift hp
    rw [H.image] at h
    exact h.1
  · intro hz
    obtain ⟨x, hx⟩ := rv_surjective O (z.2 H.lead)
    have h : (Fin.cons x z.1, z.2) ∈ H.lift '' A.carrier := by
      rw [H.image]
      simpa only [mem_ofPred_eq, Fin.cons_zero, Fin.cons_comp_succ] using And.intro hz hx
    obtain ⟨p, hp, he⟩ := h
    exact ⟨p, hp, by simp only [contractHead, he, Fin.cons_comp_succ]⟩

/-- The retained tail and RV tags reduce injectivity to the unary special covariant maps. -/
theorem injOn : InjOn H.lift A.carrier := by
  intro p hp q hq he
  let b := p.1 ∘ Fin.succ
  have hb : b = q.1 ∘ Fin.succ := by
    change p.1 ∘ Fin.succ = q.1 ∘ Fin.succ
    rw [← H.keepTail p hp, he, H.keepTail q hq]
  have ht : p.2 = q.2 := by
    rw [← H.keepOld p hp, he, H.keepOld q hq]
  let x : Pt 1 (Fin H.srcArity) := (fun _ => p.1 0, p.2 ∘ H.src)
  let y : Pt 1 (Fin H.srcArity) := (fun _ => q.1 0, p.2 ∘ H.src)
  have ex : (Fin.cons (x.1 0) b, p.2) = p :=
    Prod.ext (Fin.cons_self_tail p.1) rfl
  have ey : (Fin.cons (y.1 0) b, p.2) = q :=
    Prod.ext (hb ▸ Fin.cons_self_tail q.1) ht
  have hx : x ∈ paperFiberSource A H.src b p.2 := ⟨rfl, ex ▸ hp⟩
  have hy : y ∈ paperFiberSource A H.src b p.2 := ⟨rfl, ey ▸ hq⟩
  obtain ⟨_, _, G, hG, code, hcode, _, present⟩ := (H.special b p.2 ⟨x, hx⟩).exists_ofLength
  have ep := present x hx
  have eq := present y hy
  rw [ex] at ep
  rw [ey] at eq
  have hout := ep.symm.trans (he.trans eq)
  have hr := hcode (mem_image_of_mem _ (mem_image_of_mem _ hx))
    (mem_image_of_mem _ (mem_image_of_mem _ hy)) (congrArg Prod.snd hout)
  have hxy : x = y := hG.injOn hx hy (Prod.ext
    (funext fun i => by
      rw [Fin.fin_one_eq_zero i]
      simpa only [Fin.cons_zero] using congrArg (fun z : Pt (n + 1) H.target.tags => z.1 0) hout)
    (funext fun j => congrFun hr (.inr j)))
  have e := congrArg (fun z : Pt 1 (Fin H.srcArity) => z.1 0) hxy
  refine ex.symm.trans ?_
  rw [e]
  exact ey

/-- Every occurring raw RV tuple in a unary image carries its full leading-term fiber. -/
theorem fiber_pullback {S : SortedSubstructure M₀} {A : RetainedFieldFamily M₀ S (n + 1) k}
    (H : PaperPseudoHead A) {b : Fin n → K} {t : A.tags → RV0 O}
    {G : Pt 1 (Fin H.srcArity) → Pt 1 (Fin s)}
    (hG : PaperFiberPresentation (O := O) (L := L) (P := P) A H.src b t H.lift G) (q : Pt 1 (Fin s)) :
    q ∈ G '' paperFiberSource A H.src b t ↔
      paperRawLabels q ∈ paperRawLabels '' (G '' paperFiberSource A H.src b t) := by
  refine ⟨fun h => mem_image_of_mem _ h, ?_⟩
  rintro ⟨_, ⟨p, hp, rfl⟩, he⟩
  obtain ⟨code, hcode, _, present⟩ := hG
  let x : Pt (n + 1) A.tags := (Fin.cons (p.1 0) b, t)
  let z : Pt (n + 1) H.target.tags := (Fin.cons (q.1 0) b, code (paperRawLabels (G p)))
  have hx : H.lift x ∈
      {y | (y.1 ∘ Fin.succ, y.2) ∈ H.target.carrier ∧ rv O (y.1 0) = y.2 H.lead} := by
    rw [← H.image]
    exact mem_image_of_mem _ hp.2
  rw [show H.lift x = _ from present p hp] at hx
  have hrv : rv O ((G p).1 0) = rv O (q.1 0) := congrFun he (.inl ())
  have hz : z ∈ H.lift '' A.carrier := by
    rw [H.image]
    simpa only [z, mem_ofPred_eq, Fin.cons_comp_succ, Fin.cons_zero, ← hrv] using hx
  obtain ⟨y, hy, hyz⟩ := hz
  have hb : y.1 ∘ Fin.succ = b := by
    rw [← H.keepTail y hy, hyz]
    exact Fin.cons_comp_succ _ _
  have ht : y.2 = t := by
    rw [← H.keepOld y hy, hyz, ← congrArg Prod.snd (present p hp), H.keepOld x hp.2]
  let p' : Pt 1 (Fin H.srcArity) := (fun _ => y.1 0, t ∘ H.src)
  have hy' : (Fin.cons (p'.1 0) b, t) = y := by
    refine Prod.ext ?_ ht.symm
    change Fin.cons (y.1 0) b = y.1
    rw [← hb]
    exact Fin.cons_self_tail y.1
  have hp' : p' ∈ paperFiberSource A H.src b t := ⟨rfl, hy' ▸ hy⟩
  have h := present p' hp'
  rw [hy', hyz] at h
  have hl := hcode (mem_image_of_mem _ (mem_image_of_mem _ hp))
    (mem_image_of_mem _ (mem_image_of_mem _ hp')) (congrArg Prod.snd h)
  refine ⟨p', hp', Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
  · rw [Fin.eq_zero i]
    exact (congrArg (fun w : Pt (n + 1) H.target.tags => w.1 0) h).symm
  · exact congrFun (hl.symm.trans he) (.inr j)

end PaperPseudoHead

/-- A run of fiberwise pseudo heads, indexed by its endpoint and its actual composite. -/
inductive PaperPseudoRun : {n k d : ℕ} → (A : Fam n k) → (B : Fam 0 d) →
    (Pt n A.tags → Pt n B.tags) → Prop
  | done {k : ℕ} (A : Fam 0 k) : PaperPseudoRun A A id
  | next {n k d : ℕ} {A : Fam (n + 1) k} {C : Fam 0 d}
      (head : PaperPseudoHead A) {g : Pt n head.target.tags → Pt n C.tags}
      (tail : PaperPseudoRun head.target C g) :
      PaperPseudoRun A C (consLift head.lift g)

namespace PaperPseudoRun

variable {A : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S n k}
  {B : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S 0 d}

/-- The terminal carrier is the RV image of the composite. -/
theorem terminal_image {f} (h : PaperPseudoRun A B f) :
    (fun p => (Fin.elim0, (f p).2)) '' A.carrier = B.carrier := by
  induction h with
  | done A =>
    have e : (fun p : Pt 0 A.tags => (Fin.elim0, p.2)) = id := by
      funext p
      exact Prod.ext (Subsingleton.elim _ _) rfl
    simp only [id_eq, e, image_id]
  | @next n k d A C head g tail ih =>
    change ((fun p => (Fin.elim0, (g p).2)) ∘ contractHead head.lift) '' A.carrier = C.carrier
    rw [Set.image_comp, head.contract_image, ih]

/-- All the source RV coordinates can be read at the terminal family. -/
theorem oldTags {f} (h : PaperPseudoRun A B f) :
    ∃ old : A.tags → B.tags, ∀ p ∈ A.carrier, (f p).2 ∘ old = p.2 := by
  induction h with
  | done A => exact ⟨id, fun _ _ => rfl⟩
  | @next n k d A C head g tail ih =>
    obtain ⟨old, hold⟩ := ih
    refine ⟨old ∘ head.old, fun p hp => ?_⟩
    have hc : contractHead head.lift p ∈ head.target.carrier := by
      rw [← head.contract_image]
      exact mem_image_of_mem _ hp
    change ((g (contractHead head.lift p)).2 ∘ old) ∘ head.old = p.2
    rw [hold _ hc]
    exact head.keepOld p hp

theorem selected_count {f} (h : PaperPseudoRun A B f) : k + n = d := by
  induction h with
  | done => simp
  | next _ _ ih => omega

/-- The first selected terminal coordinates are the input's head-start coordinates. -/
theorem selected {f} (h : PaperPseudoRun A B f) {p : Pt n A.tags} (hp : p ∈ A.carrier) (i : Fin k) :
    (f p).2 (B.select (Fin.cast h.selected_count (Fin.castAdd n i))) = p.2 (A.select i) := by
  induction h with
  | done A => rfl
  | @next n k d A C head g tail ih =>
    have hc : contractHead head.lift p ∈ head.target.carrier := by
      rw [← head.contract_image]
      exact mem_image_of_mem _ hp
    have hi : Fin.cast tail.selected_count (Fin.castAdd n i.castSucc) =
        Fin.cast (PaperPseudoRun.next head tail).selected_count (Fin.castAdd (n + 1) i) := Fin.ext rfl
    change (g (contractHead head.lift p)).2 (C.select _) = _
    rw [← hi, ih hc i.castSucc, head.oldSel]
    exact congrFun (head.keepOld p hp) (A.select i)

/-- The appended selected coordinates are the leading terms in contraction order. -/
theorem selected_lead {f} (h : PaperPseudoRun A B f) {p : Pt n A.tags} (hp : p ∈ A.carrier)
    (i : Fin n) :
    (f p).2 (B.select (Fin.cast h.selected_count (Fin.natAdd k i))) = rv O ((f p).1 i) := by
  induction h with
  | done A => exact i.elim0
  | @next n k d A C head g tail ih =>
    have hh := mem_image_of_mem head.lift hp
    rw [head.image] at hh
    have hc : contractHead head.lift p ∈ head.target.carrier := hh.1
    refine Fin.cases (motive := fun i =>
      (consLift head.lift g p).2 (C.select
        (Fin.cast (PaperPseudoRun.next head tail).selected_count (Fin.natAdd k i))) =
          rv O ((consLift head.lift g p).1 i)) ?_ (fun j => ?_) i
    · have hz : Fin.cast tail.selected_count (Fin.castAdd n (Fin.last k)) =
          Fin.cast (PaperPseudoRun.next head tail).selected_count (Fin.natAdd k 0) :=
        Fin.ext (by simp)
      change (g (contractHead head.lift p)).2 (C.select _) = rv O ((head.lift p).1 0)
      rw [← hz, tail.selected hc, head.newSel]
      exact hh.2.symm
    · have hs : Fin.cast tail.selected_count (Fin.natAdd (k + 1) j) =
          Fin.cast (PaperPseudoRun.next head tail).selected_count (Fin.natAdd k j.succ) :=
        Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega)
      change (g (contractHead head.lift p)).2 (C.select _) =
        rv O ((g (contractHead head.lift p)).1 j)
      rw [← hs]
      exact ih hc j

end PaperPseudoRun

/-- A fiberwise pseudo standard contraction in the order `σ`, with a numbered RV endpoint. -/
structure PaperStandardContractionGeneral (A : Fam n k) (σ : Equiv.Perm (Fin n)) where
  headStart : IsRVHeadStart A
  terminal : Fam 0 (k + n)
  lift : Pt n A.tags → Pt n terminal.tags
  run : PaperPseudoRun (A.permuteVF σ) terminal lift
  arity : ℕ
  tags : Fin arity ≃ terminal.tags

namespace PaperStandardContractionGeneral

variable {A : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S n k}
  {σ : Equiv.Perm (Fin n)} (C : PaperStandardContractionGeneral A σ)

/-- The numbered terminal labels, evaluated on inputs in the original coordinate order. -/
@[expose] def contract (p : Pt n A.tags) : Fin C.arity → RV0 O :=
  (C.lift (p.1 ∘ σ, p.2)).2 ∘ C.tags

/-- Read the selected labels in original field-coordinate order, followed by the head start. -/
@[expose] def labelIndex : Fin (n + k) → Fin C.arity :=
  C.terminal.terminalSelect C.tags ∘
    Fin.addCases (fun i => Fin.natAdd k (σ.symm i)) (Fin.castAdd n)

private def readingOrder (σ : Equiv.Perm (Fin n)) : Fin (n + k) ≃ Fin (k + n) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr σ.symm (Equiv.refl (Fin k)))).trans
    ((Equiv.sumComm (Fin n) (Fin k)).trans finSumFinEquiv)

private theorem readingOrder_apply (σ : Equiv.Perm (Fin n)) (i : Fin (n + k)) :
    readingOrder σ i = Fin.addCases (fun j => Fin.natAdd k (σ.symm j)) (Fin.castAdd n) i := by
  refine Fin.addCases (motive := fun j => readingOrder σ j = _) (fun j => ?_) (fun j => ?_) i <;>
    simp [readingOrder]

/-- The terminal object, including all zero patterns of the selected labels. -/
@[expose] def terminalObject : RVLeObject M₀ S (n + k) where
  arity := C.arity
  carrier := C.terminal.terminalLabels C.tags
  definable := C.terminal.terminalLabels_definable C.tags
  label x := x.val ∘ C.labelIndex
  graph := rvGraph_comp_coords (fun x : C.terminal.terminalLabels C.tags => x.val)
    (definable_identity_label M₀ S (C.terminal.terminalLabels_definable C.tags)) C.labelIndex
  finiteFibers y := by
    let r := readingOrder (k := k) σ
    apply ((C.terminal.terminalLabels_finite C.tags (y ∘ r.symm)).preimage
      (f := fun x : C.terminal.terminalLabels C.tags => x.val) Subtype.val_injective.injOn).subset
    intro x hx
    refine ⟨x.property, funext fun i => ?_⟩
    have hi : x.val (C.terminal.terminalSelect C.tags
        (Fin.addCases (fun j => Fin.natAdd k (σ.symm j)) (Fin.castAdd n) (r.symm i))) = y (r.symm i) :=
      congrFun hx (r.symm i)
    rw [← readingOrder_apply, r.apply_symm_apply] at hi
    exact hi

private theorem permute_mem {p : Pt n A.tags} (hp : p ∈ A.carrier) :
    (p.1 ∘ σ, p.2) ∈ (A.permuteVF σ).carrier := by
  change ((p.1 ∘ σ) ∘ σ.symm, p.2) ∈ A.carrier
  rw [show (p.1 ∘ σ) ∘ σ.symm = p.1 from funext fun i => congrArg p.1 (σ.apply_symm_apply i)]
  exact hp

theorem contract_image : C.contract '' A.carrier = C.terminalObject.carrier := by
  ext t
  change t ∈ C.contract '' A.carrier ↔ (Fin.elim0, t ∘ C.tags.symm) ∈ C.terminal.carrier
  rw [← C.run.terminal_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(p.1 ∘ σ, p.2), permute_mem hp, Prod.ext rfl ?_⟩
    funext i
    exact congrArg (C.lift (p.1 ∘ σ, p.2)).2 (C.tags.apply_symm_apply i).symm
  · rintro ⟨p, hp, he⟩
    refine ⟨(p.1 ∘ σ.symm, p.2), hp, ?_⟩
    have ep : ((p.1 ∘ σ.symm) ∘ σ, p.2) = p :=
      Prod.ext (funext fun i => congrArg p.1 (σ.symm_apply_apply i)) rfl
    apply (congrArg (fun z : Pt n (A.permuteVF σ).tags => (C.lift z).2 ∘ C.tags) ep).trans
    funext i
    exact (congrFun (congrArg Prod.snd he) (C.tags i)).trans (congrArg t (C.tags.symm_apply_apply i))

/-- Every original RV coordinate has a readout among the numbered terminal labels. -/
theorem exists_oldTags : ∃ old : A.tags → Fin C.arity,
    ∀ p ∈ A.carrier, C.contract p ∘ old = p.2 := by
  obtain ⟨old, hold⟩ := C.run.oldTags
  refine ⟨C.tags.symm ∘ old, fun p hp => ?_⟩
  funext i
  exact (congrArg (C.lift (p.1 ∘ σ, p.2)).2 (C.tags.apply_symm_apply (old i))).trans
    (congrFun (hold _ (permute_mem hp)) i)

theorem labelIndex_field (i : Fin n) :
    C.labelIndex (Fin.castAdd k i) = C.tags.symm (C.terminal.select (Fin.natAdd k (σ.symm i))) := by
  simp only [labelIndex, Function.comp_apply, Fin.addCases_left]
  rfl

theorem labelIndex_headStart (i : Fin k) :
    C.labelIndex (Fin.natAdd n i) = C.tags.symm (C.terminal.select (Fin.castAdd n i)) := by
  simp only [labelIndex, Function.comp_apply, Fin.addCases_right]
  rfl

end PaperStandardContractionGeneral

namespace ContractionPair

variable (A : ContractionPair S n m k) {σ : Equiv.Perm (Fin n)}
  (C : PaperStandardContractionGeneral A.graphFamily σ)

/-- The degree `n + k` endpoint, with the form read from the retained graph coordinate. -/
@[expose] def measuredGeneral : MuRVObject M₀ S (n + k) where
  toRVObject := C.terminalObject.component (n + k)
  form t := t.val (C.exists_oldTags.choose (Fin.last m))
  form_ne_zero t := by
    have ht : t.val ∈ C.terminalObject.carrier := t.property.1
    rw [← C.contract_image] at ht
    obtain ⟨p, hp, he⟩ := ht
    rw [← he, show C.contract p (C.exists_oldTags.choose (Fin.last m)) = p.2 (Fin.last m)
      from congrFun (C.exists_oldTags.choose_spec p hp) (Fin.last m)]
    exact A.graphFamily_form_ne_zero hp
  form_graph := rvGraph_comp_coords (fun x : (C.terminalObject.component (n + k)).carrier => x.val)
    (definable_identity_label M₀ S (C.terminalObject.component (n + k)).definable)
    (fun _ : Fin 1 => C.exists_oldTags.choose (Fin.last m))

theorem measuredGeneral_form (p : Pt n (Fin (m + 1))) (hp : p ∈ A.graphFamily.carrier)
    (t : (A.measuredGeneral C).carrier) (ht : C.contract p = t.val) :
    (A.measuredGeneral C).form t = p.2 (Fin.last m) := by
  change t.val (C.exists_oldTags.choose (Fin.last m)) = _
  rw [← ht]
  exact congrFun (C.exists_oldTags.choose_spec p hp) (Fin.last m)

end ContractionPair

end IntegrationTCVF.Section5

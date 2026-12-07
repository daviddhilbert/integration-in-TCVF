module

public import TCVFSection5.PaperProperHeads
public import TCVFSection5.ContractionComparison
import all TCVFSection5.ContractionRuns
import all TCVFSection5.PaperHeadsBridge
import all TCVFSection5.StandardContractions

/-! Diamond lifts of proper fiberwise standard contractions. -/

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
attribute [local instance] Preorder.topology

variable {n m k d : ℕ}

private theorem liftedUnary_tags_sub {B : SortedSubstructure M₀} {kind : SpecialKind}
    {r s ℓ : ℕ} {D : Set (Pt 1 (Fin r))} {G : Pt 1 (Fin r) → Pt 1 (Fin s)}
    (h : IsSpecialCovariantChain B kind ℓ D G) :
    ∀ p ∈ D, ∀ q ∈ D, (G p).2 = (G q).2 →
      p.2 = q.2 ∧ (G p).1 0 - (G q).1 0 = p.1 0 - q.1 0 := by
  induction h with
  | nil _ _ => exact fun _ _ _ _ he => ⟨he, rfl⟩
  | @cons _ _ s _ g _ T hT _ _ ih =>
    intro p hp q hq he
    have ht : (T.lift (g p)).2 = (T.lift (g q)).2 := funext fun j => by
      simpa only [Function.comp_apply, IntegrationTCVF.Section4.regularize, Fin.append_right]
        using congrFun he (Fin.natAdd 1 j)
    obtain ⟨hg, hd⟩ := centripetal_unary_tags_sub hT (mem_image_of_mem _ hp)
      (mem_image_of_mem _ hq) ht
    obtain ⟨hi, he'⟩ := ih p hp q hq hg
    exact ⟨hi, hd.trans he'⟩

private theorem partitionPreparation_sub {B : SortedSubstructure M₀} {r N : ℕ}
    {D : Set (Pt 1 (Fin r))} (Q : ProperPreparationPartition (S := B) D N)
    {p q : Pt 1 (Fin r)} (hp : p ∈ D) (hq : q ∈ D)
    (he : (partitionPreparation Q p).2 = (partitionPreparation Q q).2) :
    (partitionPreparation Q p).1 0 - (partitionPreparation Q q).1 0 = p.1 0 - q.1 0 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (Q.cover.symm ▸ hp)
  obtain ⟨j, hj⟩ := mem_iUnion.mp (Q.cover.symm ▸ hq)
  rw [partitionPreparation_piece_eq Q hi, partitionPreparation_piece_eq Q hj] at he ⊢
  have hpiece := congrFun he (Fin.last (r + 1))
  simp only [Fin.snoc_last] at hpiece
  have hij := Fin.ext (Nat.add_right_cancel ((natRVEmbedding O hO.out).injective hpiece))
  subst j
  have htag := congrFun he (Fin.natAdd r (0 : Fin 1)).castSucc
  simp only [Fin.snoc_castSucc, boundedPreparation, Fin.append_right] at htag ⊢
  by_cases hpv : O.valuation (p.1 0) < O.valuation (Q.point i) <;>
    by_cases hqv : O.valuation (q.1 0) < O.valuation (Q.point i)
  · simp only [hpv, hqv, ite_true, add_sub_add_right_eq_sub]
  · exact False.elim (rv_two_ne_rv_one O (by simpa [hpv, hqv] using htag))
  · exact False.elim (rv_two_ne_rv_one O (by simpa [hpv, hqv] using htag.symm))
  · simp only [hpv, hqv, ite_false]

private theorem PaperUnarySpecial.sub_eq {B : SortedSubstructure M₀} {kind : SpecialKind}
    {r s : ℕ} {D : Set (Pt 1 (Fin r))} {G : Pt 1 (Fin r) → Pt 1 (Fin s)}
    (h : PaperUnarySpecial B kind D G) {p q : Pt 1 (Fin r)} (hp : p ∈ D) (hq : q ∈ D)
    (he : (G p).2 = (G q).2) : (G p).1 0 - (G q).1 0 = p.1 0 - q.1 0 := by
  cases kind with
  | pseudo =>
    obtain ⟨_, _, hG⟩ := h
    exact (liftedUnary_tags_sub hG.toChain p hp q hq he).2
  | proper =>
    change IsPaperProperSpecialCovariant B (fun _ _ => True) D G at h
    cases h with
    | special hG =>
      exact (unarySpecial_tags_sub hG.toOfLength p hp q hq he).2
    | prepared Q hG hEq =>
      rw [← hEq hp, ← hEq hq] at he ⊢
      obtain ⟨htag, hsub⟩ := unarySpecial_tags_sub hG.toOfLength _
        (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq) he
      exact hsub.trans (partitionPreparation_sub Q hp hq htag)

namespace PaperProperHead

variable {A : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S (n + 1) k}
  (H : PaperProperHead A)

/-- The retained-tag head graph is definable over the base. -/
theorem graph : MixedPred S (paperHeadGraph A.carrier H.lift) := by
  refine (H.covariant.definable.comap id (Sum.map H.src H.dst)).congr fun v t => ?_
  have e : (t ∘ Sum.inl ∘ H.src) ∘ H.src.symm = t ∘ Sum.inl := by
    funext i
    exact congrArg (t ∘ Sum.inl) (H.src.apply_symm_apply i)
  change ((v ∘ Sum.inl, (t ∘ Sum.inl ∘ H.src) ∘ H.src.symm) ∈ A.carrier ∧
    ((H.lift (v ∘ Sum.inl, (t ∘ Sum.inl ∘ H.src) ∘ H.src.symm)).1,
      (H.lift (v ∘ Sum.inl, (t ∘ Sum.inl ∘ H.src) ∘ H.src.symm)).2 ∘ H.dst) =
      (v ∘ Sum.inr, t ∘ Sum.inr ∘ H.dst)) ↔ _
  rw [e]
  simp only [paperHeadGraph, Prod.ext_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun h => congrArg (· ∘ H.dst) h⟩
  intro h
  exact H.dst.surjective.injective_comp_right h

/-- On a fixed tail and output RV tuple, a proper head preserves differences in its moving
coordinate. -/
theorem head_sub_eq (p : Pt (n + 1) A.tags) (hp : p ∈ A.carrier)
    (q : Pt (n + 1) A.tags) (hq : q ∈ A.carrier)
    (ht : p.1 ∘ Fin.succ = q.1 ∘ Fin.succ)
    (he : (H.lift p).2 = (H.lift q).2) :
    (H.lift p).1 0 - (H.lift q).1 0 = p.1 0 - q.1 0 := by
  let b := p.1 ∘ Fin.succ
  have htags : p.2 = q.2 := by
    rw [← H.keepOld p hp, he, H.keepOld q hq]
  let x : Pt 1 (Fin H.srcArity) := (fun _ => p.1 0, p.2 ∘ H.src)
  let y : Pt 1 (Fin H.srcArity) := (fun _ => q.1 0, p.2 ∘ H.src)
  have ex : (Fin.cons (x.1 0) b, p.2) = p :=
    Prod.ext (Fin.cons_self_tail p.1) rfl
  have ey : (Fin.cons (y.1 0) b, p.2) = q := by
    refine Prod.ext ?_ htags
    change Fin.cons (q.1 0) (p.1 ∘ Fin.succ) = q.1
    rw [ht]
    exact Fin.cons_self_tail q.1
  have hx : x ∈ paperFiberSource A H.src b p.2 := ⟨rfl, ex ▸ hp⟩
  have hy : y ∈ paperFiberSource A H.src b p.2 := ⟨rfl, ey ▸ hq⟩
  obtain ⟨_, G, _, hG, code, hcode, _, present⟩ := H.special b p.2 ⟨x, hx⟩
  have ep := present x hx
  have eq := present y hy
  rw [ex] at ep
  rw [ey] at eq
  have hr := hcode (mem_image_of_mem _ (mem_image_of_mem _ hx))
    (mem_image_of_mem _ (mem_image_of_mem _ hy))
    ((congrArg Prod.snd ep).symm.trans (he.trans (congrArg Prod.snd eq)))
  have hs := hG.sub_eq hx hy (funext fun j => congrFun hr (.inr j))
  rw [ep, eq]
  simpa only [Fin.cons_zero] using hs

local notation "vfCons" => Fin.cons (α := fun _ => K)

private theorem offset_sub_eq (b : Fin n → K) (t : A.tags → RV0 O) {x z : K}
    (hx : (vfCons x b, t) ∈ A.carrier) (hz : (vfCons z b, t) ∈ A.carrier)
    (he : (H.lift (vfCons x b, t)).2 = (H.lift (vfCons z b, t)).2) :
    x - (H.lift (vfCons x b, t)).1 0 = z - (H.lift (vfCons z b, t)).1 0 := by
  have ht : vfCons x b ∘ Fin.succ = vfCons z b ∘ Fin.succ := by simp only [Fin.cons_comp_succ]
  have hs := H.head_sub_eq _ hx _ hz ht he
  simp only [Fin.cons_zero] at hs
  linear_combination -hs

/-- The offset is the translation on an occurring label fiber and is zero on unused labels. -/
def offset (b : Fin n → K) (t : A.tags → RV0 O) (q : H.target.tags → RV0 O) : K :=
  rawOffset A H.lift b t q

/-- A source point reads its label's offset as its coordinate displacement. -/
theorem offset_eq (b : Fin n → K) (t : A.tags → RV0 O) (x : K)
    (hx : (vfCons x b, t) ∈ A.carrier) :
    H.offset b t (H.lift (vfCons x b, t)).2 = x - (H.lift (vfCons x b, t)).1 0 :=
  (rawOffset_eq_iff H.offset_sub_eq _ _ _ _).2 (Or.inl ⟨x, hx, rfl, rfl⟩)

/-- An occurring label cuts out its entire translated leading-term fiber in the source line. -/
theorem labelFiber_eq (b : Fin n → K) (t : A.tags → RV0 O) (q : H.target.tags → RV0 O)
    (hq : (b, q) ∈ H.target.carrier) (ht : q ∘ H.old = t) :
    {x | (vfCons x b, t) ∈ A.carrier ∧ (H.lift (vfCons x b, t)).2 = q} =
      {x | rv O (x - H.offset b t q) = q H.lead} := by
  ext x
  change _ ↔ rv O (x - H.offset b t q) = q H.lead
  constructor
  · rintro ⟨hx, he⟩
    have hi := mem_image_of_mem H.lift hx
    rw [H.image] at hi
    rw [← he, H.offset_eq b t x hx, sub_sub_cancel]
    exact hi.2
  · intro hx
    let y := x - H.offset b t q
    have hy : (vfCons y b, q) ∈ H.lift '' A.carrier := by
      rw [H.image]
      simpa only [mem_ofPred_eq, Fin.cons_zero, Fin.cons_comp_succ] using And.intro hq hx
    obtain ⟨p, hp, he⟩ := hy
    have hb : p.1 ∘ Fin.succ = b := by
      rw [← H.keepTail p hp, he, Fin.cons_comp_succ]
    have ht' : p.2 = t := by rw [← H.keepOld p hp, he]; exact ht
    have ep : (vfCons (p.1 0) b, t) = p :=
      Prod.ext (hb ▸ Fin.cons_self_tail p.1) ht'.symm
    have hoff := H.offset_eq b t (p.1 0) (ep ▸ hp)
    rw [ep, he] at hoff
    have ex : p.1 0 = x := by
      change H.offset b t q = p.1 0 - (vfCons y b) 0 at hoff
      rw [Fin.cons_zero] at hoff
      dsimp only [y] at hoff
      linarith
    rw [ex] at ep
    exact ⟨ep ▸ hp, by rw [ep, he]⟩

/-- The offsets over a fixed field tail form a finite set as both RV tuples vary. -/
theorem finite_offsets (I : ContractionComparisonInputs S) (b : Fin n → K) :
    (Set.range (fun t : A.tags ⊕ H.target.tags → RV0 O =>
      H.offset b (t ∘ Sum.inl) (t ∘ Sum.inr))).Finite :=
  rawOffset_finite I H.target.finiteTags H.graph H.keepTail H.offset_sub_eq b

end PaperProperHead

private theorem PaperProperRun.lift_image {A : Fam n k} {B : Fam 0 d}
    {f} (h : PaperProperRun A B f) :
    f '' A.carrier = {q | (Fin.elim0, q.2) ∈ B.carrier ∧
      ∀ i : Fin n, rv O (q.1 i) = q.2 (B.select (Fin.cast h.selected_count (Fin.natAdd k i)))} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨h.terminal_image.subset (mem_image_of_mem _ hp),
      fun i => (h.selected_lead hp i).symm⟩
  · induction h with
    | done A =>
      intro q hq
      rw [image_id]
      have hq' : (Fin.elim0, q.2) = q := Prod.ext (Subsingleton.elim _ _) rfl
      exact hq' ▸ hq.1
    | @next n k d A C head g tail ih =>
      intro q hq
      have hzero : Fin.cast tail.selected_count (Fin.castAdd n (Fin.last k)) =
          Fin.cast (PaperProperRun.next head tail).selected_count (Fin.natAdd k 0) :=
        Fin.ext (by simp)
      have hsucc (i : Fin n) : Fin.cast tail.selected_count (Fin.natAdd (k + 1) i) =
          Fin.cast (PaperProperRun.next head tail).selected_count (Fin.natAdd k i.succ) :=
        Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega)
      have hg : (q.1 ∘ Fin.succ, q.2) ∈ g '' head.target.carrier :=
        ih ⟨hq.1, fun i => (hsucc i).symm ▸ hq.2 i.succ⟩
      obtain ⟨b, hb, hg⟩ := hg
      have hl : rv O (q.1 0) = b.2 head.lead := by
        have hlead := hq.2 0
        rw [← hzero, ← show (g b).2 = q.2 from congrArg Prod.snd hg, tail.selected hb,
          head.newSel] at hlead
        exact hlead
      have hf : (Fin.cons (q.1 0) b.1, b.2) ∈ head.lift '' A.carrier := by
        rw [head.image]
        simpa only [mem_ofPred_eq, Fin.cons_zero, Fin.cons_comp_succ] using And.intro hb hl
      obtain ⟨p, hp, hf⟩ := hf
      have hc : contractHead head.lift p = b := by
        unfold contractHead
        rw [hf, Fin.cons_comp_succ]
      refine ⟨p, hp, ?_⟩
      change (Fin.cons ((head.lift p).1 0) (g (contractHead head.lift p)).1,
        (g (contractHead head.lift p)).2) = q
      rw [hc, hg, hf]
      exact Prod.ext (Fin.cons_self_tail q.1) rfl

namespace ContractionPair

variable (A : ContractionPair S n m k) {σ : Equiv.Perm (Fin n)}
  (C : PaperProperStandardContraction A.graphFamily σ)

/-- The composite on the sharp source changes the original VF coordinates in the given
order, restores their positions, and carries the k head-start lifts unchanged. -/
@[expose] def sharpLiftPaperProper (p : Pt (n + k) (Fin (m + 1))) : Pt (n + k) (Fin C.arity) :=
  let x := (p.1 ∘ Fin.castAdd k, p.2)
  let q := C.lift (x.1 ∘ σ, x.2)
  (Fin.append (q.1 ∘ σ.symm) (p.1 ∘ Fin.natAdd n), q.2 ∘ C.tags)

private theorem sharpLiftPaperProper_image :
    A.sharpLiftPaperProper C '' fromSorted A.sharp.carrier =
      {q | q.2 ∈ C.terminalObject.carrier ∧ q.2 ∘ C.labelIndex = rv O ∘ q.1} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    let x : Pt n A.graphFamily.tags := (p.1 ∘ Fin.castAdd k ∘ σ, p.2)
    have hx : x ∈ (A.graphFamily.permuteVF σ).carrier := by
      change (p.1 ∘ Fin.castAdd k ∘ σ ∘ σ.symm, p.2) ∈ A.graphFamily.carrier
      simpa [Function.comp_def] using hp.1
    have h := (Set.ext_iff.mp (PaperProperRun.lift_image C.run) (C.lift x)).mp (mem_image_of_mem _ hx)
    refine ⟨C.contract_image.subset (mem_image_of_mem _ hp.1), funext fun i => ?_⟩
    refine Fin.addCases (motive := fun i =>
      (A.sharpLiftPaperProper C p).2 (C.labelIndex i) = rv O ((A.sharpLiftPaperProper C p).1 i))
      (fun i => ?_) (fun j => ?_) i
    · simpa [sharpLiftPaperProper, PaperProperStandardContraction.labelIndex, RetainedFieldFamily.terminalSelect,
        Function.comp_def, x] using (h.2 (σ.symm i)).symm
    · have e := (C.run.selected hx j).trans (congrFun hp.2 j).symm
      simpa [sharpLiftPaperProper, PaperProperStandardContraction.labelIndex, RetainedFieldFamily.terminalSelect,
        Function.comp_def, x] using e
  · rintro ⟨hq, hl⟩
    let y : Pt n C.terminal.tags := (q.1 ∘ Fin.castAdd k ∘ σ, q.2 ∘ C.tags.symm)
    have hy : y ∈ C.lift '' (A.graphFamily.permuteVF σ).carrier := by
      apply (Set.ext_iff.mp (PaperProperRun.lift_image C.run) y).mpr
      refine ⟨hq, fun i => ?_⟩
      simpa [y, PaperProperStandardContraction.labelIndex, RetainedFieldFamily.terminalSelect,
        Function.comp_def] using (congrFun hl (Fin.castAdd k (σ i))).symm
    obtain ⟨x, hx, he⟩ := hy
    let p : Pt (n + k) (Fin (m + 1)) :=
      (Fin.append (x.1 ∘ σ.symm) (q.1 ∘ Fin.natAdd n), x.2)
    have ep : p.1 ∘ Fin.castAdd k ∘ σ = x.1 := by
      funext i
      simp [p, Function.comp_def]
    refine ⟨p, ⟨?_, funext fun i => ?_⟩, ?_⟩
    · change (p.1 ∘ Fin.castAdd k, p.2) ∈ A.graphFamily.carrier
      have hx' : (x.1 ∘ σ.symm, x.2) ∈ A.graphFamily.carrier := hx
      have ep' : p.1 ∘ Fin.castAdd k = x.1 ∘ σ.symm := by
        funext i
        simp [p]
      rw [ep']
      exact hx'
    · have e := C.run.selected hx i
      rw [he] at e
      have el := congrFun hl (Fin.natAdd n i)
      simp only [Function.comp_apply, PaperProperStandardContraction.labelIndex, Fin.addCases_right] at el
      change rv O (p.1 (Fin.natAdd n i)) = p.2 (A.graphFamily.select i)
      have ei : p.1 (Fin.natAdd n i) = q.1 (Fin.natAdd n i) := by simp [p]
      rw [ei]
      exact el.symm.trans e
    · let z : Pt n A.graphFamily.tags := (p.1 ∘ Fin.castAdd k ∘ σ, p.2)
      have hz : z = x := Prod.ext ep rfl
      change (Fin.append ((C.lift z).1 ∘ σ.symm) (p.1 ∘ Fin.natAdd n),
        (C.lift z).2 ∘ C.tags) = q
      rw [hz, he]
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · refine Fin.addCases (motive := fun i => _ = q.1 i) (fun i => ?_) (fun i => ?_) i
        · simp [y, Function.comp_def]
        · simp [p, Function.comp_def]
      · simp [y, Function.comp_def]

private theorem measuredPaperProper_label (t : (A.measuredPaperProper C).carrier) :
    (A.measuredPaperProper C).label t = t.val ∘ C.labelIndex := by
  classical
  let s := RVLeObject.support (t.val ∘ C.labelIndex)
  have hcard : s.card = n + k := t.property.2
  have hs : s = Finset.univ := s.eq_univ_of_card (by simpa only [Fintype.card_fin] using hcard)
  have he := Finset.orderEmbOfFin_unique (f := id) hcard
    (fun i => by simp [hs]) strictMono_id
  exact congrArg (fun e : Fin (n + k) → Fin (n + k) => t.val ∘ C.labelIndex ∘ e) he.symm

/-- The sharp map has as image the lift of the measured terminal RV object. -/
theorem proper_sharpLiftPaperProper_image :
    A.sharpLiftPaperProper C '' fromSorted A.sharp.carrier =
      fromSorted (MuRVObject.lift (A.measuredPaperProper C)).carrier := by
  rw [A.sharpLiftPaperProper_image C]
  ext q
  refine (Iff.trans ?_ (MuRVObject.mem_lift_iff (A.measuredPaperProper C)
    (mixedPoint q.1 q.2)).symm)
  change (q.2 ∈ C.terminalObject.carrier ∧ q.2 ∘ C.labelIndex = rv O ∘ q.1) ↔
    ∃ ht : q.2 ∈ (A.measuredPaperProper C).carrier,
      (A.measuredPaperProper C).label ⟨q.2, ht⟩ = rv O ∘ q.1
  constructor
  · rintro ⟨ht, hl⟩
    let ht' : q.2 ∈ (A.measuredPaperProper C).carrier := A.measuredPaperProper_carrier C ▸ ht
    exact ⟨ht', (A.measuredPaperProper_label C ⟨q.2, ht'⟩).trans hl⟩
  · rintro ⟨ht, hl⟩
    exact ⟨ht.1, (A.measuredPaperProper_label C ⟨q.2, ht⟩).symm.trans hl⟩

private theorem measuredPaperProper_lift_isProperInvariantObject {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) :
    MuVFObject.IsProperInvariantObject (MuRVObject.lift (A.measuredPaperProper C)) :=
  MuRVObject.isProperInvariantObject_lift Icov _ (A.measuredPaperProper_doublyBounded C)
    (A.measuredPaperProper_carrier C ▸ C.terminal_doublyBounded)

end ContractionPair

open ContractionPair

private theorem paperProper_packHeadMap_active {r s : ℕ} {X : Fam (n + 1) k}
    (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (src : Fin r ≃ X.tags) (H : PaperProperHead X)
    (dst : Fin s ≃ H.target.tags)
    {p : Pt d (Fin r)} (hp : p ∈ packCarrier X e src) :
    ((packHeadMap e src dst H.lift p).1 ∘ e ∘ Sum.inl,
      (packHeadMap e src dst H.lift p).2 ∘ dst.symm) = H.lift (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm) := by
  apply Prod.ext
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Function.update_self _ _ _
    · have hne : e (.inl j.succ) ≠ e (.inl 0) :=
        fun h => Fin.succ_ne_zero j (Sum.inl.inj (e.injective h))
      have hkeep := congrFun (H.keepTail _ hp.1) j
      exact (Function.update_of_ne hne _ _).trans hkeep.symm
  · exact funext fun i => congrArg ((H.lift (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm)).2)
      (dst.apply_symm_apply i)

private theorem paperProper_packHeadMap_bij {r s : ℕ} {X : Fam (n + 1) k}
    (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (src : Fin r ≃ X.tags) (H : PaperProperHead X)
    (dst : Fin s ≃ H.target.tags) :
    BijOn (packHeadMap e src dst H.lift) (packCarrier X e src) (packCarrier H.target (carryHead e) dst) := by
  classical
  let g := packHeadMap e src dst H.lift
  have hactive (p) (hp : p ∈ packCarrier X e src) :
      (g p).1 ∘ e ∘ Sum.inl = (H.lift (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm)).1 :=
    congrArg Prod.fst (paperProper_packHeadMap_active e src H dst hp)
  have htags (p) (hp : p ∈ packCarrier X e src) :
      (g p).2 ∘ dst.symm = (H.lift (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm)).2 :=
    congrArg Prod.snd (paperProper_packHeadMap_active e src H dst hp)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    let x : Pt (n+1) X.tags := (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm)
    have hx : H.lift x ∈ H.lift '' X.carrier := mem_image_of_mem H.lift hp.1
    rw [H.image] at hx
    change ((g p).1 ∘ carryHead e ∘ Sum.inl, (g p).2 ∘ dst.symm) ∈ H.target.carrier ∧
      ∀ i : Fin (k+1), rv O ((g p).1 (carryHead e (.inr i))) =
        (g p).2 (dst.symm (H.target.select i))
    have he : (g p).1 ∘ carryHead e ∘ Sum.inl = (H.lift x).1 ∘ Fin.succ :=
      funext fun i => congrFun (hactive p hp) i.succ
    refine ⟨?_, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
    · rw [he, htags p hp]
      exact hx.1
    · rw [carryHead_last]
      exact (congrArg (rv O) (congrFun (hactive p hp) 0)).trans
        ((hx.2.trans (congrArg (H.lift x).2 H.newSel.symm)).trans
          (congrFun (htags p hp) (H.target.select (Fin.last k))).symm)
    · rw [carryHead_right, packHeadMap_frozen]
      refine (hp.2 j).trans ((?_ : _ = (H.lift x).2 (H.target.select j.castSucc)).trans
        (congrFun (htags p hp) (H.target.select j.castSucc)).symm)
      · rw [H.oldSel]
        exact (congrFun (H.keepOld x hp.1) (X.select j)).symm
  · intro p hp q hq he
    have hf : H.lift (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm) = H.lift (q.1 ∘ e ∘ Sum.inl, q.2 ∘ src.symm) :=
      (paperProper_packHeadMap_active e src H dst hp).symm.trans <|
        (congrArg (fun z : Pt d (Fin s) => (z.1 ∘ e ∘ Sum.inl, z.2 ∘ dst.symm)) he).trans
          (paperProper_packHeadMap_active e src H dst hq)
    have h := H.injOn hp.1 hq.1 hf
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · obtain ⟨z, rfl⟩ := e.surjective i
      rcases z with j | j
      · exact congrFun (congrArg Prod.fst h) j
      · exact (packHeadMap_frozen e src dst H.lift p j).symm.trans
          ((congrFun (congrArg Prod.fst he) (e (.inr j))).trans (packHeadMap_frozen e src dst H.lift q j))
    · have hi := congrFun (congrArg Prod.snd h) (src i)
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hi
  · intro q hq
    let z : Pt (n+1) H.target.tags := (q.1 ∘ e ∘ Sum.inl, q.2 ∘ dst.symm)
    have hz : z ∈ H.lift '' X.carrier := by
      rw [H.image]
      refine ⟨hq.1, ?_⟩
      rw [← H.newSel]
      exact (congrArg (fun i => rv O (q.1 i)) (carryHead_last e)).symm.trans
        (hq.2 (Fin.last k))
    obtain ⟨x, hx, hfx⟩ := hz
    let p : Pt d (Fin r) := (Sum.elim x.1 (q.1 ∘ e ∘ Sum.inr) ∘ e.symm, x.2 ∘ src)
    have hpx : (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm) = x := by
      exact Prod.ext (funext fun i => by simp [p]) (funext fun i => by simp [p])
    have hp : p ∈ packCarrier X e src := by
      refine ⟨hpx.symm ▸ hx, fun j => ?_⟩
      have hkeep := congrFun (H.keepOld x hx) (X.select j)
      have hv := hq.2 (Fin.castSucc j)
      rw [carryHead_right, H.oldSel] at hv
      have he : x.2 (X.select j) = q.2 (dst.symm (H.old (X.select j))) :=
        hkeep.symm.trans (congrFun (congrArg Prod.snd hfx) (H.old (X.select j)))
      simpa [p, he] using hv
    refine ⟨p, hp, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · obtain ⟨j, rfl⟩ := e.surjective i
      rcases j with j | j
      · exact congrFun ((hactive p hp).trans (congrArg Prod.fst ((congrArg H.lift hpx).trans hfx))) j
      · rw [packHeadMap_frozen]
        simp [p]
    · have hi := congrFun ((htags p hp).trans (congrArg Prod.snd ((congrArg H.lift hpx).trans hfx))) (dst i)
      change (g p).2 (dst.symm (dst i)) = q.2 (dst.symm (dst i)) at hi
      rwa [dst.symm_apply_apply] at hi

private theorem paperProper_packHeadMap_graph {r s : ℕ} {X : Fam (n + 1) k}
    (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (src : Fin r ≃ X.tags) (H : PaperProperHead X)
    (dst : Fin s ≃ H.target.tags) :
    MixedPred (O := O) (J := L) (P := P) S
      (GraphOn (packCarrier X e src) (packHeadMap e src dst H.lift)) := by
  let j : Fin (n+1) → Fin d := e ∘ Sum.inl
  let go (p : Pt d (Fin r)) := packHeadMap e src dst H.lift p
  let active (p : Pt d (Fin r)) : Pt (n+1) X.tags := (p.1 ∘ j, p.2 ∘ src.symm)
  let active' (p : Pt d (Fin s)) : Pt (n+1) H.target.tags := (p.1 ∘ j, p.2 ∘ dst.symm)
  have h₁ := (packCarrier_pred X e src).comap (Sum.inl : Fin d → Fin d ⊕ Fin d)
    (Sum.inl : Fin r → Fin r ⊕ Fin s)
  let α : Fin (n+1) ⊕ Fin (n+1) → Fin d ⊕ Fin d := Sum.map j j
  let β : X.tags ⊕ H.target.tags → Fin r ⊕ Fin s := Sum.map src.symm dst.symm
  have h₂ := H.graph.comap α β
  have h₃ : MixedPred (O := O) (J := L) (P := P) S
      (I := Fin d ⊕ Fin d) (R := Fin r ⊕ Fin s)
      (fun v _ => ∀ i : Fin k, v (.inl (e (.inr i))) = v (.inr (e (.inr i)))) :=
    MixedPred.iInter fun i => MixedPred.eq_vf _ _
  refine (h₁.and (h₂.and h₃)).congr fun v t => ?_
  let p : Pt d (Fin r) := (v ∘ Sum.inl, t ∘ Sum.inl)
  let q : Pt d (Fin s) := (v ∘ Sum.inr, t ∘ Sum.inr)
  change (p ∈ packCarrier X e src ∧
    ((active p ∈ X.carrier ∧ H.lift (active p) = active' q) ∧
      ∀ i : Fin k, p.1 (e (.inr i)) = q.1 (e (.inr i)))) ↔
        p ∈ packCarrier X e src ∧ go p = q
  constructor
  · rintro ⟨hp, ⟨_, hf⟩, hi⟩
    have he : active' (go p) = active' q := (paperProper_packHeadMap_active e src H dst hp).trans hf
    refine ⟨hp, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · obtain ⟨z, rfl⟩ := e.surjective i
      rcases z with z | z
      · exact congrFun (congrArg Prod.fst he) z
      · exact (packHeadMap_frozen e src dst H.lift p z).trans (hi z)
    · have he' := congrFun (congrArg Prod.snd he) (dst i)
      simpa only [active', Function.comp_apply, Equiv.symm_apply_apply] using he'
  · rintro ⟨hp, he⟩
    refine ⟨hp, ⟨hp.1, (paperProper_packHeadMap_active e src H dst hp).symm.trans
      (congrArg active' he)⟩, fun i => ?_⟩
    exact (packHeadMap_frozen e src dst H.lift p i).symm.trans
      (congrFun (congrArg Prod.fst he) (e (.inr i)))

private theorem paperProper_packHeadMap_fibers {r s : ℕ} {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) {X : Fam (n+1) k}
    (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (src : Fin r ≃ X.tags) (H : PaperProperHead X)
    (dst : Fin s ≃ H.target.tags) :
    ∀ (u : Fin r → RV0 O) (v : Fin s → RV0 O),
      IsOpen (fiberDom (packCarrier X e src) (packHeadMap e src dst H.lift) u v) ∧
      IsOpen (fiberRan (packCarrier X e src) (packHeadMap e src dst H.lift) u v) ∧
      ContinuousOn (fiberMap (packHeadMap e src dst H.lift) u)
        (fiberDom (packCarrier X e src) (packHeadMap e src dst H.lift) u v) := by
  classical
  let orderTopology : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := Icov.section2.nontrivial
  let g := packHeadMap e src dst H.lift
  let g₀ := numberedMap H.src H.dst H.lift
  let pi (a : Fin d → K) : Fin (n+1) → K := a ∘ e ∘ Sum.inl
  have hπ : Continuous pi := continuous_pi fun i => continuous_apply (e (.inl i))
  let U := packCarrier X e src
  let V := packCarrier H.target (carryHead e) dst
  have hU := packCarrier_proper X e src H.sourceProper
  have hV := packCarrier_proper H.target (carryHead e) dst (H.targetProper Icov)
  intro u v
  let u₀ := u ∘ src.symm ∘ H.src
  let v₀ := v ∘ dst.symm ∘ H.dst
  have eu : u₀ ∘ H.src.symm = u ∘ src.symm := funext fun i =>
    congrArg (u ∘ src.symm) (H.src.apply_symm_apply i)
  let D₀ := fiberDom (numberedFamily X H.src) g₀ u₀ v₀
  let D := fiberDom U g u v
  have hD : D = vfFiber U u ∩ pi ⁻¹' D₀ := by
    ext a
    change ((a, u) ∈ U ∧ (H.lift (pi a, u ∘ src.symm)).2 ∘ dst = v) ↔
      (a,u) ∈ U ∧ ((pi a, u₀ ∘ H.src.symm) ∈ X.carrier ∧
        (H.lift (pi a, u₀ ∘ H.src.symm)).2 ∘ H.dst = v₀)
    rw [eu]
    refine and_congr_right fun ha => ⟨fun he => ⟨ha.1, ?_⟩, fun ⟨_, he⟩ => ?_⟩
    · funext i
      have hi := congrFun he (dst.symm (H.dst i))
      change (H.lift (pi a, u ∘ src.symm)).2 (dst (dst.symm (H.dst i))) =
        v (dst.symm (H.dst i)) at hi
      rwa [dst.apply_symm_apply] at hi
    · funext i
      have hi := congrFun he (H.dst.symm (dst i))
      change (H.lift (pi a, u ∘ src.symm)).2 (H.dst (H.dst.symm (dst i))) =
        v (dst.symm (H.dst (H.dst.symm (dst i)))) at hi
      rwa [H.dst.apply_symm_apply, dst.symm_apply_apply] at hi
  have hvo {r : ℕ} {Z : Set (Pt d (Fin r))} (hZ : IsProperInvariant O Z) (w : Fin r → RV0 O) :
      IsOpen (vfFiber Z w) := by
    obtain ⟨γ, hγ, hZ⟩ := hZ.radius
    exact (hZ w).isOpen hO.out hc0 hc hγ
  have hD₀ : IsOpen D₀ := by
    rcases D₀.eq_empty_or_nonempty with hempty | ⟨a, ha⟩
    · exact hempty ▸ isOpen_empty
    · have hu : Fin.append u₀ v₀ ∈ fiberIndex (numberedFamily X H.src) g₀ := by
        simpa only [fiberIndex, mem_ofPred_eq, leftPart_append, rightPart_append] using
          (show D₀.Nonempty from ⟨a, ha⟩)
      obtain ⟨α, _, _, _, hα, _, _, hInv, _⟩ := H.covariant.radii _ hu
      rw [leftPart_append, rightPart_append] at hInv
      obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ α Finset.univ_nonempty
      exact (hInv.mono fun j => hi j (Finset.mem_univ j)).isOpen hO.out hc0 hc (hα i)
  have hdo : IsOpen D := hD.symm ▸ (hvo hU u).inter (hD₀.preimage hπ)
  have hcont : ContinuousOn (fiberMap g u) D := by
    have hhead : ContinuousOn (fun a => (g₀ (pi a, u₀)).1 0) D :=
      (continuous_apply 0).comp_continuousOn ((H.continuous u₀ v₀).comp hπ.continuousOn
        (fun _ ha => (show _ ∈ vfFiber U u ∩ pi ⁻¹' D₀ from hD ▸ ha).2))
    apply continuousOn_pi.mpr
    intro i
    by_cases he : i = e (.inl 0)
    · subst i
      refine hhead.congr fun a _ => ?_
      change Function.update a (e (.inl 0)) ((H.lift (pi a, u ∘ src.symm)).1 0) (e (.inl 0)) =
        (H.lift (pi a, u₀ ∘ H.src.symm)).1 0
      rw [Function.update_self, eu]
    · exact (continuous_apply i).continuousOn.congr fun _ _ => Function.update_of_ne he _ _
  have htag {w : Fin r → RV0 O} {a : Fin d → K} (ha : (a,w) ∈ U) :
      ((g (a,w)).2 ∘ dst.symm) ∘ H.old = w ∘ src.symm :=
    (congrArg (fun z : Pt (n+1) H.target.tags => z.2 ∘ H.old)
      (paperProper_packHeadMap_active e src H dst ha)).trans (H.keepOld _ ha.1)
  have hbij := paperProper_packHeadMap_bij e src H dst
  have hro : IsOpen (fiberRan U g u v) := by
    by_cases he : (v ∘ dst.symm) ∘ H.old = u ∘ src.symm
    · rw [show fiberRan U g u v = vfFiber V v from ?_]
      · exact hvo hV v
      · ext b
        constructor
        · rintro ⟨a, ⟨ha, ht⟩, hab⟩
          have h : g (a,u) = ((b,v) : Pt d (Fin s)) := Prod.ext hab ht
          change (b,v) ∈ V
          exact h ▸ hbij.mapsTo ha
        · intro hb
          obtain ⟨⟨a,u'⟩, hp, hq⟩ := hbij.surjOn hb
          have ht : u' = u := by
            have ht₀ := congrArg (fun z : Pt d (Fin s) => (z.2 ∘ dst.symm) ∘ H.old) hq
            have ht₁ := (htag hp).symm.trans (ht₀.trans he)
            funext i
            have ht₂ := congrFun ht₁ (src i)
            simpa only [Function.comp_apply, Equiv.symm_apply_apply] using ht₂
          subst u'
          exact ⟨a, ⟨hp, congrArg Prod.snd hq⟩, congrArg Prod.fst hq⟩
    · rw [show fiberRan U g u v = ∅ from ?_]
      · exact isOpen_empty
      · apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨a, ⟨ha, ht⟩, -⟩
        exact he ((congrArg (fun p => (p ∘ dst.symm) ∘ H.old) ht).symm.trans (htag ha))
  exact ⟨hdo, hro, hcont⟩

private theorem paperProper_packHead_form_ne_zero {X : Fam (n+1) k}
    (H : PaperProperHead X)
    (w : X.tags) (hnz : ∀ p ∈ X.carrier, p.2 w ≠ 0) :
    ∀ p ∈ H.target.carrier, p.2 (H.old w) ≠ 0 := by
  intro q hq
  obtain ⟨p, hp, he⟩ := H.contract_image.symm ▸ hq
  have ht := congrFun (congrArg Prod.snd he) (H.old w)
  exact (ht.symm.trans (congrFun (H.keepOld p hp) w)) ▸ hnz p hp

private theorem paperProper_packHeadMap_jacobian {r s : ℕ} {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) {X : Fam (n+1) k}
    (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (src : Fin r ≃ X.tags) (H : PaperProperHead X)
    (dst : Fin s ≃ H.target.tags)
    {g' : Pt d (Fin r) → Pt d (Fin s)}
    (he : EqOn g' (packHeadMap e src dst H.lift) (packCarrier X e src))
    (p : Pt d (Fin r)) (hp : p ∈ packCarrier X e src) {J : K}
    (hJ : HasVFJacobianAt (fun a => (g' (a, p.2)).1) p.1 J) : J = 1 := by
  classical
  let orderTopology : OrderTopology K := ⟨rfl⟩
  let g := packHeadMap e src dst H.lift
  let z := e (Sum.inl 0)
  let U := fiberDom (packCarrier X e src) g p.2 (g p).2
  let t (a : Fin d → K) := (a ∘ e ∘ Sum.inl, p.2 ∘ src.symm)
  let φ (b : Fin d → K) := if ∀ i ≠ z, b i = p.1 i then p.1 z - (g p).1 z
    else b z - (g (b, p.2)).1 z
  have hU := (paperProper_packHeadMap_fibers Icov e src H dst p.2 (g p).2).1
  have hpU : p.1 ∈ U := ⟨hp, rfl⟩
  have hφ (x : K) : φ (Function.update p.1 z x) = φ p.1 := by
    have h₁ : ∀ i ≠ z, Function.update p.1 z x i = p.1 i :=
      fun i hi => Function.update_of_ne hi _ _
    have h₂ : ∀ i ≠ z, p.1 i = p.1 i := fun _ _ => rfl
    simp only [φ, ite_eq_left h₁, ite_eq_left h₂]
  refine jacobian_eq_one_of_shear hU hpU z φ hφ (fun b hb => ?_) hJ
  have hg := he hb.1
  change g' (b, p.2) = g (b, p.2) at hg
  rw [hg]
  have hbtag : (g (b, p.2)).2 = (g p).2 := hb.2
  have hz : (g (b, p.2)).1 z = b z - φ b := by
    by_cases h : ∀ i ≠ z, b i = p.1 i
    · have ht : (t b).1 ∘ Fin.succ = (t p.1).1 ∘ Fin.succ := funext fun i =>
        h (e (.inl i.succ)) fun he => Fin.succ_ne_zero i (Sum.inl.inj (e.injective he))
      have htag : (H.lift (t b)).2 = (H.lift (t p.1)).2 :=
        (congrArg Prod.snd (paperProper_packHeadMap_active e src H dst hb.1)).symm.trans
          ((congrArg (· ∘ dst.symm) hbtag).trans
            (congrArg Prod.snd (paperProper_packHeadMap_active e src H dst hp)))
      have hs := H.head_sub_eq _ hb.1.1 _ hp.1 ht htag
      have eq (a : Fin d → K) :
          (g (a, p.2)).1 z = (H.lift (t a)).1 0 := Function.update_self _ _ _
      rw [show φ b = p.1 z - (g p).1 z from ite_eq_left h, eq b, show (g p).1 z = _ from eq p.1]
      change (H.lift (t b)).1 0 - (H.lift (t p.1)).1 0 = b z - p.1 z at hs
      linarith only [hs]
    · change _ = b z - (if _ then _ else _)
      rw [ite_eq_right h, sub_sub_cancel]
  funext i
  change (g (b, p.2)).1 i = Function.update b z (b z - φ b) i
  by_cases hi : i = z
  · subst i
    rw [Function.update_self]
    exact hz
  · rw [Function.update_of_ne hi]
    exact Function.update_of_ne hi _ _

/-- Packing the selected RV labels as field coordinates turns a proper head into a diamond
step. The Jacobian uses the head's subtraction identity on each fixed pair of RV tuples. -/
private def paperProper_packHead_diamondStep {r s : ℕ} {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) {X : Fam (n+1) k}
    (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (src : Fin r ≃ X.tags) (H : PaperProperHead X)
    (dst : Fin s ≃ H.target.tags)
    (w : X.tags) (hnz : ∀ p ∈ X.carrier, p.2 w ≠ 0) :
    DiamondStep (packObj X e src w hnz)
      (packObj H.target (carryHead e) dst (H.old w) (paperProper_packHead_form_ne_zero H w hnz)) := by
  classical
  let U := packCarrier X e src
  let V := packCarrier H.target (carryHead e) dst
  let A := packObj X e src w hnz
  let B := packObj H.target (carryHead e) dst (H.old w) (paperProper_packHead_form_ne_zero H w hnz)
  let g := packHeadMap e src dst H.lift
  let g' (p : Pt d (Fin r)) : Pt d (Fin s) := if p ∈ U then g p else (0,0)
  have he : EqOn g' g U := fun _ hp => ite_eq_left hp
  have hu : MixedPred (O := O) (J := L) (P := P) S (fun a t => (a,t) ∈ U) :=
    packCarrier_pred X e src
  have hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn U g) :=
    paperProper_packHeadMap_graph e src H dst
  have hg' : MixedPred (O := O) (J := L) (P := P) S (GraphOn U g') :=
    hg.congr fun _ _ => and_congr_right fun h => by rw [he h]
  have hdef : MapDefinable (L := L) (P := P) g' := by
    have hzv := MixedPred.iInter fun i : Fin d => MixedPred.eq_zero Icov.section2.terms (S := S)
      (I := Fin d ⊕ Fin d) (R := Fin r ⊕ Fin s) (.inr i)
    have hzr := MixedPred.iInter fun j : Fin s => mixedPred_rv_eq_param (S := S)
      (I := Fin d ⊕ Fin d) (R := Fin r ⊕ Fin s) (.inr j) 0 zero_mem_base
    refine MixedPred.toTop ((hg.or ((hu.comap Sum.inl Sum.inl).not.and (hzv.and hzr))).congr
      fun v t => ?_)
    by_cases hx : (v ∘ Sum.inl, t ∘ Sum.inl) ∈ U <;>
      simp [GraphOn, g', hx, Prod.ext_iff, funext_iff, eq_comm]
  have h₀ := paperProper_packHeadMap_bij e src H dst
  have hb : BijOn g' U V := by
    refine ⟨fun _ hp => (he hp).symm ▸ h₀.mapsTo hp,
      fun _ hp _ hq h => h₀.injOn hp hq ((he hp).symm.trans (h.trans (he hq))), ?_⟩
    intro q hq
    obtain ⟨p,hp,h⟩ := h₀.surjOn hq
    exact ⟨p, hp, (he hp).trans h⟩
  have hdom u v := (diamond_fiber_eqOn he u v).1
  have hran u v := (diamond_fiber_eqOn he u v).2.2
  have hcont u v : ContinuousOn (fiberMap g' u) (fiberDom U g' u v) :=
    hdom u v ▸ (paperProper_packHeadMap_fibers Icov e src H dst u v).2.2.congr
      (diamond_fiber_eqOn he u v).2.1
  have hcov := isProperCovariant_of_bijective Icov (MixedPred.toTop hu) hdef
    (packCarrier_proper X e src H.sourceProper) (packCarrier_proper H.target (carryHead e) dst (H.targetProper Icov))
    hb.image_eq hb.injOn hcont
    (fun u v => (hdom u v).symm ▸ (paperProper_packHeadMap_fibers Icov e src H dst u v).1)
    (fun u v => (hran u v).symm ▸ (paperProper_packHeadMap_fibers Icov e src H dst u v).2.1)
  refine diamondStepOfUnimodular (X := A) (Y := B)
    (Or.inl ⟨e (.inl 0), fun p hp i hi => ?_⟩) hb hg' hcont hcov
      (fun p hp _ => paperProper_packHeadMap_jacobian Icov e src H dst he p hp) ?_
  · exact (congrFun (congrArg Prod.fst (he hp)) i).trans (Function.update_of_ne hi _ _)
  · intro p hp
    change Pt d (Fin r) at p
    have hp' : g' p ∈ fromSorted B.carrier := hb.mapsTo hp
    have hsource : MuVFObject.formExt A p = p.2 (src.symm w) :=
      MuVFObject.formExt_of_mem A hp
    have htarget : MuVFObject.formExt B (g' p) = (g' p).2 (dst.symm (H.old w)) :=
      MuVFObject.formExt_of_mem B hp'
    have ha := congrArg (fun q : Pt (n+1) H.target.tags => q.2 (H.old w))
      (paperProper_packHeadMap_active e src H dst hp)
    have hc := congrFun (H.keepOld _ hp.1) w
    exact hsource.trans ((ha.trans hc).symm.trans
      ((congrArg (fun q : Pt d (Fin s) => q.2 (dst.symm (H.old w))) (he hp).symm).trans
        htarget.symm))

private theorem paperProper_packHead_diamondStep_map {r s : ℕ} {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) {X : Fam (n+1) k}
    (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (src : Fin r ≃ X.tags) (H : PaperProperHead X)
    (dst : Fin s ≃ H.target.tags)
    (w : X.tags) (hnz : ∀ p ∈ X.carrier, p.2 w ≠ 0) :
    EqOn (paperProper_packHead_diamondStep Icov e src H dst w hnz).map
      (packHeadMap e src dst H.lift) (packCarrier X e src) := by
  classical
  intro p hp
  change (if p ∈ packCarrier X e src then packHeadMap e src dst H.lift p else (0,0)) = _
  exact ite_eq_left hp

private theorem paperProper_packRun_diamond {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    {N j l r : ℕ} {X : Fam N j} {Y : Fam 0 d} {f}
    (h : PaperProperRun X Y f) (e : Fin N ⊕ Fin j ≃ Fin l) (src : Fin r ≃ X.tags)
    (w : X.tags) (hnz : ∀ p ∈ X.carrier, p.2 w ≠ 0) (hX : IsProperInvariant O X.carrier) :
    ∃ (r' : ℕ) (dst : Fin r' ≃ Y.tags) (E : Fin 0 ⊕ Fin d ≃ Fin l) (w' : Y.tags)
      (hnz' : ∀ p ∈ Y.carrier, p.2 w' ≠ 0),
      IsProperInvariant O Y.carrier ∧
      ∃ Φ : DiamondHom (packObj X e src w hnz) (packObj Y E dst w' hnz'),
        EqOn Φ.map (packedRunMap e src dst f) (packCarrier X e src) ∧
        ∀ p ∈ packCarrier X e src, (Φ.map p).2 (dst.symm w') = p.2 (src.symm w) := by
  induction h generalizing r with
  | done X =>
    refine ⟨r, src, e, w, hnz, hX, DiamondHom.id _ (packObj_proper Icov X e src w hnz hX),
      ?_, fun _ _ => rfl⟩
    intro p _
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · obtain ⟨u, rfl⟩ := e.surjective i
      rcases u with u | u
      · exact u.elim0
      · simp [packedRunMap, DiamondHom.id]
    · change p.2 i = p.2 (src.symm (src i))
      exact congrArg p.2 (src.symm_apply_apply i).symm
  | @next N j D X Y H g tail ih =>
      let f := H.lift
      let B := H.target
      let Q := paperProper_packHead_diamondStep Icov e src H H.dst w hnz
      let hB := paperProper_packHead_form_ne_zero H w hnz
      obtain ⟨r', dst, E, w', hnz', hY, Φ, hΦ, hw'⟩ :=
        ih (carryHead e) H.dst (H.old w) hB (H.targetProper Icov)
      let h₁ : DiamondHom (packObj X e src w hnz)
          (packObj B (carryHead e) H.dst (H.old w) hB) :=
        ⟨Q.map, .cons (packObj_proper Icov X e src w hnz hX) Q
          (.refl _ (packObj_proper Icov B (carryHead e) H.dst (H.old w) hB (H.targetProper Icov)))⟩
      refine ⟨r', dst, E, w', hnz', hY, h₁.comp Φ, ?_, ?_⟩
      · intro p hp
        let q := packHeadMap e src H.dst f p
        have hq : q ∈ packCarrier B (carryHead e) H.dst :=
          (paperProper_packHeadMap_bij e src H H.dst).mapsTo hp
        have hq₁ : q.1 ∘ e ∘ Sum.inl = (f (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm)).1 :=
          congrArg Prod.fst (paperProper_packHeadMap_active e src H H.dst hp)
        have hq₂ : q.2 ∘ H.dst.symm = (f (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm)).2 :=
          congrArg Prod.snd (paperProper_packHeadMap_active e src H H.dst hp)
        have he : q.1 ∘ carryHead e ∘ Sum.inl = (q.1 ∘ e ∘ Sum.inl) ∘ Fin.succ := rfl
        have hfold : (q.1 ∘ carryHead e ∘ Sum.inl, q.2 ∘ H.dst.symm) =
            contractHead f (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm) :=
          Prod.ext (he.trans (congrArg (· ∘ Fin.succ) hq₁)) hq₂
        change Φ.map (Q.map p) = packedRunMap e src dst (consLift f g) p
        rw [paperProper_packHead_diamondStep_map Icov e src H H.dst w hnz hp]
        change Φ.map q = _
        rw [hΦ hq]
        refine Prod.ext (funext fun i => ?_) ?_
        · obtain ⟨i, rfl⟩ := e.surjective i
          rcases i with i | i
          · refine Fin.cases ?_ (fun j => ?_) i
            · have hc : (carryHead e).symm (e (.inl 0)) = .inr (Fin.last _) :=
                (congrArg (carryHead e).symm (carryHead_last e).symm).trans
                  ((carryHead e).symm_apply_apply _)
              simp only [packedRunMap, Function.comp_apply, Equiv.symm_apply_apply,
                Sum.elim_inr, hc, carryHead_last, Sum.elim_inl, consLift, Fin.cons_zero]
              exact congrFun hq₁ 0
            · have hc : (carryHead e).symm (e (.inl j.succ)) = .inl j :=
                (congrArg (carryHead e).symm (carryHead_left e j).symm).trans
                  ((carryHead e).symm_apply_apply _)
              simp only [packedRunMap, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
                hc, consLift, Fin.cons_succ]
              exact congrArg (fun z => (g z).1 j) hfold
          · have hc : (carryHead e).symm (e (.inr i)) = .inr (Fin.castSucc i) :=
              (congrArg (carryHead e).symm (carryHead_right e i).symm).trans
                ((carryHead e).symm_apply_apply _)
            simpa only [packedRunMap, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
              hc, carryHead_right] using packHeadMap_frozen e src H.dst f p i
        · exact congrArg (fun z => (g z).2 ∘ dst) hfold
      · intro p hp
        let q := packHeadMap e src H.dst f p
        have hq : q ∈ packCarrier B (carryHead e) H.dst :=
          (paperProper_packHeadMap_bij e src H H.dst).mapsTo hp
        change (Φ.map (Q.map p)).2 (dst.symm w') = p.2 (src.symm w)
        rw [paperProper_packHead_diamondStep_map Icov e src H H.dst w hnz hp]
        change (Φ.map q).2 (dst.symm w') = _
        rw [hw' q hq]
        exact (congrFun (congrArg Prod.snd (paperProper_packHeadMap_active e src H H.dst hp)) (H.old w)).trans
          (congrFun (H.keepOld _ hp.1) w)

/-- In μVF^◇ the lift is a composite of Section 4 diamond steps on the whole carrier. -/
theorem PaperProperStandardContraction.lift_diamond
    (A : ContractionPair S n m k) {σ : Equiv.Perm (Fin n)}
    (C : PaperProperStandardContraction A.graphFamily σ) {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) (hp : IsProperInvariantPair (L := L) (P := P)
      A.carrier A.form) :
    ∃ f : DiamondHom A.sharp (MuRVObject.lift (A.measuredPaperProper C)),
      EqOn f.map (A.sharpLiftPaperProper C) (fromSorted A.sharp.carrier) := by
  let X := A.graphFamily.permuteVF σ
  let src : Fin (m + 1) ≃ X.tags := Equiv.refl _
  let e : Fin n ⊕ Fin k ≃ Fin (n + k) := (Equiv.sumCongr σ (Equiv.refl _)).trans finSumFinEquiv
  let w : X.tags := Fin.last m
  have el (i : Fin n) : e (.inl i) = Fin.castAdd k (σ i) := by simp [e]
  have er (i : Fin k) : e (.inr i) = Fin.natAdd n i := by simp [e]
  have ex (a : Fin (n + k) → K) : a ∘ e ∘ Sum.inl = a ∘ Fin.castAdd k ∘ σ :=
    funext fun i => congrArg a (el i)
  have hX : IsProperInvariant O X.carrier := by
    let q (p : Pt n X.tags) := (p.1 ∘ σ.symm, p.2)
    have h := C.properDomain
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨γ, hγ, hb⟩ := (isBoundedVF_iff _).mp h.bounded
      refine (isBoundedVF_iff _).mpr ⟨γ, hγ, ?_⟩
      rintro _ ⟨p, hp, rfl⟩ i
      have hi := hb _ ⟨q p, hp, rfl⟩ (σ i)
      change O.valuation (p.1 (σ.symm (σ i))) ≤ γ at hi
      simpa only [Equiv.symm_apply_apply] using hi
    · obtain ⟨γ, hγ, hb⟩ := (isDoublyBoundedRV_iff _).mp h.doublyBounded
      exact (isDoublyBoundedRV_iff _).mpr ⟨γ, hγ, fun t ⟨p, hp, ht⟩ =>
        hb t ⟨q p, hp, ht⟩⟩
    · obtain ⟨γ, hγ, hrad⟩ := h.radius
      exact ⟨γ, hγ, fun t => isInvariant_iff.mpr fun a b hab =>
        (isInvariant_iff.mp (hrad t)) _ _ (fun i => hab (σ.symm i))⟩
  have hnz : ∀ p ∈ X.carrier, p.2 w ≠ 0 :=
    fun p hp => A.graphFamily_form_ne_zero (p := (p.1 ∘ σ.symm, p.2)) hp
  have hsrc : fromSorted A.sharp.carrier = packCarrier X e src := by
    ext p
    change ((p.1 ∘ Fin.castAdd k, p.2) ∈ A.graphFamily.carrier ∧
      rv O ∘ p.1 ∘ Fin.natAdd n = p.2 ∘ A.graphFamily.select) ↔
      (((p.1 ∘ e ∘ Sum.inl) ∘ σ.symm, p.2 ∘ src.symm) ∈ A.graphFamily.carrier ∧
        ∀ i : Fin k, rv O (p.1 (e (.inr i))) = (p.2 ∘ src.symm) (A.graphFamily.select i))
    have hs : p.2 ∘ src.symm = p.2 := rfl
    rw [ex, hs]
    have ev : (p.1 ∘ Fin.castAdd k ∘ σ) ∘ σ.symm = p.1 ∘ Fin.castAdd k := by
      funext i
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [ev]
    refine and_congr_right fun _ => ⟨fun h i => ?_, fun h => funext fun i => ?_⟩
    · rw [er]
      exact congrFun h i
    · exact (congrArg (fun j => rv O (p.1 j)) (er i)).symm.trans (h i)
  let U := packObj X e src w hnz
  let V := MuRVObject.lift (A.measuredPaperProper C)
  have hAs := A.sharp_isProperInvariantObject Icov (hp.isProperInvariant_formGraph Icov)
  have hU := packObj_proper Icov X e src w hnz hX
  have hV := A.measuredPaperProper_lift_isProperInvariantObject C Icov
  have hstart : fromSorted A.sharp.carrier = fromSorted U.carrier := hsrc
  have hUi : IsProperInvariant O (fromSorted U.carrier) := packCarrier_proper X e src hX
  have hAi : IsProperInvariant O (fromSorted A.sharp.carrier) := hstart.symm ▸ hUi
  have hstartForm (p : Pt (n + k) (Fin (m + 1))) (hp : p ∈ fromSorted A.sharp.carrier) :
      MuVFObject.formExt A.sharp p = MuVFObject.formExt U p := by
    exact (MuVFObject.formExt_of_mem A.sharp hp).trans
      (MuVFObject.formExt_of_mem U (hstart.subset hp)).symm
  have hQmap : (fun p : Pt (n + k) (Fin (m + 1)) => (p.1, p.2 ∘ Equiv.refl _)) ''
      fromSorted A.sharp.carrier = fromSorted U.carrier := by
    have e : (fun p : Pt (n + k) (Fin (m + 1)) => (p.1, p.2 ∘ Equiv.refl _)) = id :=
      funext fun p => Prod.ext rfl (funext fun _ => rfl)
    rw [e, image_id]
    exact hstart
  let Q := recodeDiamondStep Icov hAi hUi (Equiv.refl _)
    hQmap (fun p hp => hstartForm p hp)
  let start : DiamondHom A.sharp U := ⟨Q.map, .cons hAs Q (.refl _ hU)⟩
  obtain ⟨r', dst, E, w', hnz', hY, Φ, hΦ, hw'⟩ := paperProper_packRun_diamond Icov C.run e src w hnz hX
  let W := packObj C.terminal E dst w' hnz'
  have hW := packObj_proper Icov C.terminal E dst w' hnz' hY
  let β := C.tags.trans dst.symm
  let R (q : Pt (n + k) (Fin r')) := (q.1, q.2 ∘ β)
  have heq : EqOn (R ∘ Φ.map) (A.sharpLiftPaperProper C) (fromSorted A.sharp.carrier) := by
    intro p hp
    change Pt (n + k) (Fin (m + 1)) at p
    change R (Φ.map p) = A.sharpLiftPaperProper C p
    rw [hΦ (hsrc.subset hp)]
    let x : Pt n X.tags := (p.1 ∘ Fin.castAdd k ∘ σ, p.2)
    let z : Pt n X.tags := (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm)
    have hx : z = x := Prod.ext (ex p.1) rfl
    change (Sum.elim (C.lift z).1 (p.1 ∘ e ∘ Sum.inr) ∘ e.symm,
      ((C.lift z).2 ∘ dst) ∘ β) = _
    rw [show C.lift z = C.lift x from congrArg C.lift hx]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · obtain ⟨j, rfl⟩ := e.surjective i
      rcases j with j | j
      · change Sum.elim (C.lift x).1 (p.1 ∘ e ∘ Sum.inr) (e.symm (e (.inl j))) = _
        rw [e.symm_apply_apply]
        change (C.lift x).1 j = (A.sharpLiftPaperProper C p).1 (e (.inl j))
        rw [el]
        simp [ContractionPair.sharpLiftPaperProper, x, Function.comp_def]
        rfl
      · change Sum.elim (C.lift x).1 (p.1 ∘ e ∘ Sum.inr) (e.symm (e (.inr j))) = _
        rw [e.symm_apply_apply]
        change p.1 (e (.inr j)) = (A.sharpLiftPaperProper C p).1 (e (.inr j))
        rw [er]
        simp only [ContractionPair.sharpLiftPaperProper, Fin.append_right, Function.comp_apply]
    · change (C.lift x).2 (dst (dst.symm (C.tags i))) = (A.sharpLiftPaperProper C p).2 i
      rw [dst.apply_symm_apply]
      rfl
  have hR : R '' fromSorted W.carrier = fromSorted V.carrier := by
    have hi : Φ.map '' fromSorted U.carrier = fromSorted W.carrier := Φ.bijOn.image_eq
    have hj : R '' (Φ.map '' fromSorted U.carrier) = (R ∘ Φ.map) '' fromSorted U.carrier :=
      (image_comp _ _ _).symm
    have hk : (R ∘ Φ.map) '' fromSorted U.carrier = (R ∘ Φ.map) '' fromSorted A.sharp.carrier :=
      congrArg ((R ∘ Φ.map) '' ·) hstart.symm
    exact (congrArg (R '' ·) hi.symm).trans
      (hj.trans (hk.trans (heq.image_eq.trans (A.proper_sharpLiftPaperProper_image C))))
  have hRF (q : Pt (n + k) (Fin r')) (hq : q ∈ fromSorted W.carrier) :
      MuVFObject.formExt W q = MuVFObject.formExt V (R q) := by
    obtain ⟨p, hp, rfl⟩ := Φ.bijOn.surjOn hq
    have hp' : p ∈ fromSorted A.sharp.carrier := hsrc.symm.subset hp
    have hy := hR.subset (mem_image_of_mem R hq)
    let x : Pt n (Fin (m + 1)) := (p.1 ∘ Fin.castAdd k, p.2)
    let y : V.carrier := ⟨mixedPoint (R (Φ.map p)).1 (R (Φ.map p)).2, hy⟩
    let t := ObjectLift.tag (A.measuredPaperProper C).toRVObject y
    have ht : (R (Φ.map p)).2 = t.val := (ObjectLift.tag_val (A.measuredPaperProper C).toRVObject y).symm
    have hc : C.contract x = t.val :=
      (show (A.sharpLiftPaperProper C p).2 = (R (Φ.map p)).2 from
        (congrArg Prod.snd (heq hp')).symm).trans ht
    have hWform := MuVFObject.formExt_of_mem W hq
    have hVform := MuVFObject.formExt_of_mem V hy
    exact hWform.trans ((hw' p hp).trans
      ((A.measuredPaperProper_form C x hp'.1 t hc).symm.trans hVform.symm))
  have hWi : IsProperInvariant O (fromSorted W.carrier) := packCarrier_proper _ E dst hY
  have hVi := (MuRVObject.isProperInvariant_lift (A.measuredPaperProper C)
    (A.measuredPaperProper_doublyBounded C)
    (A.measuredPaperProper_carrier C ▸ C.terminal_doublyBounded)).1
  let T := recodeDiamondStep Icov hWi hVi β hR hRF
  let finish : DiamondHom W V := ⟨T.map, .cons hW T (.refl _ hV)⟩
  exact ⟨(start.comp Φ).comp finish, fun p hp => heq hp⟩

namespace ContractionPair

/-- The diamond lift of the bounded terminal class represents the sharp source. -/
theorem diamondLiftClass_measuredPaperProperDb (A : ContractionPair S n m k)
    {σ : Equiv.Perm (Fin n)} (C : PaperProperStandardContraction A.graphFamily σ)
    (I : ContractionComparisonInputs S)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hs : MuVFObject.IsProperInvariantObject A.sharp) :
    diamondLiftClass I.algebra I.covariance (A.measuredPaperProperDb C) =
      (muVFDiamondLevels O L P S).lpcls ⟨A.sharp, hs⟩ := by
  have hc : IsDoublyBoundedRV O (A.measuredPaperProper C).carrier :=
    A.measuredPaperProper_carrier C ▸ C.terminal_doublyBounded
  obtain ⟨f, _⟩ := PaperProperStandardContraction.lift_diamond A C I.covariance hA
  exact (diamondLiftClass_eq I.algebra I.covariance I.vf I.preparation I.lift
    (A.measuredPaperProperDb C) hc).trans
      (f.lpcls_eq hs (A.measuredPaperProper_lift_isProperInvariantObject C I.covariance)).symm

end ContractionPair

end IntegrationTCVF.Section5

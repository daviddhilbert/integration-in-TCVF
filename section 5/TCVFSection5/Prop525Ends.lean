module

public import TCVFSection5.Lemma524
public import Section5.PullbackHeadContractions
public import Section5.ContractionTailOrders
import all TCVFSection5.Lemma522Preparations

/-!
# Identity contractions of lifted objects

On a field pullback, an identity contraction fixes the field coordinates and appends their
leading terms to the retained tags in contraction order. An ordinary identity run recovers
the original measured `RV` object at the endpoint of its lift. For doubly bounded labels and
coordinates, a proper identity run gives the same endpoint isomorphism in the bounded setting.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

private def packHeadLabels525 (n : ℕ) (I : Type) :
    Fin (n+1) ⊕ I ≃ Fin n ⊕ (Unit ⊕ I) where
  toFun := Sum.elim (Fin.cases (.inr (.inl ())) Sum.inl) (Sum.inr ∘ Sum.inr)
  invFun
    | .inl i => .inl i.succ
    | .inr (.inl _) => .inl 0
    | .inr (.inr i) => .inr i
  left_inv := by
    rintro (i | i)
    · exact Fin.cases rfl (fun _ => rfl) i
    · rfl
  right_inv := by rintro (i | (_ | i)) <;> rfl

private def splitLastSelected525 (k : ℕ) : Fin (k+1) ≃ Unit ⊕ Fin k where
  toFun := Fin.lastCases (.inl ()) Sum.inr
  invFun := Sum.elim (fun _ => Fin.last k) Fin.castSucc
  left_inv i := Fin.lastCases (by simp) (fun j => by simp) i
  right_inv := by rintro (_ | j) <;> simp

/-- The first paper's identity run, with the positions of the selected labels: the head start
first, then the leading term of field coordinate `j` at position `k + j`. -/
theorem identity_contraction_run_ordered
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (zero : S.carrier .vf) (hz : zero.val = 0)
    {n k : ℕ} (A : RetainedFieldFamily M₀ S n k) (pullback : A.IsFieldPullback O hO.out P S) :
    ∃ (l : ℕ) (B : RetainedFieldFamily M₀ S 0 l)
      (e : (Fin n ⊕ A.tags) ≃ B.tags) (order : Fin l ≃ (Fin n ⊕ Fin k)),
      HeadContractionRun A B ∧
      (∀ (t : B.tags → RV0 O) (x : Fin n → K), (∀ i, rv O (x i) = t (e (.inl i))) →
        ((Fin.elim0,t) ∈ B.carrier ↔ (x,t ∘ e ∘ Sum.inr) ∈ A.carrier)) ∧
      (∀ i, B.select i = e (Sum.map id A.select (order i))) ∧
      (∀ i, (order i).elim (fun j => i.val = k + j.val) (fun j => i.val = j.val)) := by
  induction n generalizing k with
  | zero =>
    let collapse (I : Type) : Fin 0 ⊕ I ≃ I :=
      { toFun := Sum.elim Fin.elim0 id
        invFun := Sum.inr
        left_inv := by rintro (j | j); exact Fin.elim0 j; rfl
        right_inv := fun _ => rfl }
    refine ⟨k, A, collapse A.tags, (collapse (Fin k)).symm, .done _, ?_, fun _ => rfl,
      fun _ => rfl⟩
    intro t x _
    rw [show x = (Fin.elim0 : Fin 0 → K) from Subsingleton.elim _ _]
    rfl
  | succ n ih =>
    let H := HeadContractionData.identityHead O hO.out P S A F minusOne hm hF zero hz pullback
    obtain ⟨l, B, e, order, tail, mem, selected, pos⟩ := ih H.target
      (HeadContractionData.identityHead_target_pullback O hO.out P S A F minusOne hm hF zero hz
        pullback)
    let pack := packHeadLabels525 n A.tags
    let ix := pack.trans e
    let read : Fin l ≃ Fin (n+1) ⊕ Fin k :=
      (order.trans (Equiv.sumCongr (Equiv.refl _) (splitLastSelected525 k))).trans
        (packHeadLabels525 n (Fin k)).symm
    refine ⟨l, B, ix, read, .next H tail, ?_, ?_, ?_⟩
    · intro t x hx
      let b : Fin n → K := x ∘ Fin.succ
      let q : H.target.tags → RV0 O := t ∘ e ∘ Sum.inr
      have split (a : K) :
          (rv O ∘ (Fin.cons a b : Fin (n+1) → K)) = rv O ∘ x ↔ rv O a = rv O (x 0) := by
        constructor
        · intro d
          exact congrFun d 0
        · intro d
          funext j
          exact Fin.cases d (fun _ => rfl) j
      have old : q ∘ Sum.inr = t ∘ ix ∘ Sum.inr := rfl
      have head : q (.inl ()) = rv O (x 0) := (hx 0).symm
      rw [mem t b (fun i => hx i.succ), HeadContractionData.identityHead_target_iff]
      change (∃ a, (Fin.cons a b, q ∘ Sum.inr) ∈ A.carrier ∧ rv O a = q (.inl ())) ↔ _
      rw [old, head]
      constructor
      · rintro ⟨a, ha, he⟩
        exact (pullback (Fin.cons a b) x _ ((split a).2 he)).1 ha
      · intro h
        refine ⟨x 0, ?_, rfl⟩
        exact (pullback (Fin.cons (x 0) b) x _ ((split (x 0)).2 rfl)).2 h
    · intro i
      rw [selected]
      change e (Sum.map id H.target.select (order i)) =
        e (pack (Sum.map id A.select ((packHeadLabels525 n (Fin k)).symm
          (Sum.map id (splitLastSelected525 k) (order i)))))
      apply congrArg e
      cases order i with
      | inl j => rfl
      | inr j =>
        refine Fin.lastCases ?_ (fun p => ?_) j
        · change Sum.inr (Fin.lastCases (.inl ()) (Sum.inr ∘ A.select) (Fin.last k)) =
            pack (Sum.map id A.select ((packHeadLabels525 n (Fin k)).symm
              (.inr (Fin.lastCases (.inl ()) Sum.inr (Fin.last k)))))
          rw [Fin.lastCases_last, Fin.lastCases_last]
          rfl
        · change Sum.inr (Fin.lastCases (.inl ()) (Sum.inr ∘ A.select) (Fin.castSucc p)) =
            pack (Sum.map id A.select ((packHeadLabels525 n (Fin k)).symm
              (.inr (Fin.lastCases (.inl ()) Sum.inr (Fin.castSucc p)))))
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          rfl
    · intro i
      have hi := pos i
      change ((packHeadLabels525 n (Fin k)).symm
        (Sum.map id (splitLastSelected525 k) (order i))).elim
          (fun j => i.val = k + j.val) (fun j => i.val = j.val)
      revert hi
      cases order i with
      | inl j =>
        intro hi
        change i.val = k + (j.succ).val
        change i.val = (k + 1) + j.val at hi
        rw [Fin.val_succ]
        omega
      | inr j =>
        intro hi
        change i.val = j.val at hi
        refine Fin.lastCases ?_ (fun p => ?_) j hi
        · intro h
          change ((packHeadLabels525 n (Fin k)).symm
            (.inr (Fin.lastCases (.inl ()) Sum.inr (Fin.last k)))).elim
              (fun j => i.val = k + j.val) (fun j => i.val = j.val)
          rw [Fin.lastCases_last]
          change i.val = k + 0
          rw [h, Fin.val_last, Nat.add_zero]
        · intro h
          change ((packHeadLabels525 n (Fin k)).symm
            (.inr (Fin.lastCases (.inl ()) Sum.inr (Fin.castSucc p)))).elim
              (fun j => i.val = k + j.val) (fun j => i.val = j.val)
          rw [Fin.lastCases_castSucc]
          change i.val = p.val
          rw [h, Fin.val_castSucc]

attribute [local instance] Preorder.topology

local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (T : Type) => PreparationPoint O (Fin n) T

variable {k : ℕ}

/-- A measured `VF` object as a pair without head start; the form is extended by zero. -/
@[expose] def vfPair (B : MuVFObject M₀ S k) : ContractionPair S k B.rvArity 0 where
  carrier := fromSorted B.carrier
  definable := (mixedPred_of_sorted (fun x => mem_fromSorted_iff x) B.definable).to_set
  head := ⟨Nat.zero_le _, fun _ _ i => i.elim0, fun a _ => by
    refine (B.finiteFibers a).subset ?_
    rintro t ⟨ht, -⟩
    exact (IntegrationTCVF.Section4.mem_mixedTuple_image_iff a t).mpr ht⟩
  form := MuVFObject.formExt B
  nonzero p hp := by
    rw [show p = (p.1, p.2) from rfl, MuVFObject.formExt_of_mem B hp]
    exact B.form_ne_zero _
  graph := (mixedPred_image (MuVFObject.mixedPred_graph_formGraph B)).to_set

/-- The form graph of the lift of `W`: the old tags are a point of `W` and the form value,
and the field coordinates have the labels of that point as leading terms. -/
theorem mem_liftGraph_iff (W : MuRVObject M₀ S k) (x : Fin k → K)
    (t : Fin (W.arity + 1) → RV0 O) :
    (x, t) ∈ (vfPair (MuRVObject.lift W)).graphFamily.carrier ↔
      ∃ h : Fin.init t ∈ W.carrier, W.label ⟨_, h⟩ = rv O ∘ x ∧
        t (Fin.last _) = W.form ⟨_, h⟩ := by
  have form_eq (v : Fin k → K) (u : Fin W.arity → RV0 O)
      (hm : mixedPoint v u ∈ (MuRVObject.lift W).carrier) (hu : u ∈ W.carrier) :
      MuVFObject.formExt (MuRVObject.lift W) (v, u) = W.form ⟨u, hu⟩ := by
    rw [MuVFObject.formExt_of_mem _ hm]
    exact congrArg W.form (Subtype.ext (ObjectLift.tag_val W.toRVObject ⟨_, hm⟩))
  constructor
  · rintro ⟨⟨v, u⟩, hp, he⟩
    have h1 : v = x := congrArg Prod.fst he
    have h2 : Fin.snoc (α := fun _ => RV0 O) u (MuVFObject.formExt (MuRVObject.lift W) (v, u)) = t :=
      congrArg Prod.snd he
    have hut : Fin.init t = u := by
      rw [← h2]
      exact Fin.init_snoc _ _
    obtain ⟨hu, hl⟩ := (MuRVObject.mem_lift_iff W (mixedPoint v u)).mp hp
    have hu' : u ∈ W.carrier := hu
    refine ⟨hut.symm ▸ hu', ?_, ?_⟩
    · have e1 : (⟨Fin.init t, hut.symm ▸ hu'⟩ : W.carrier) = ⟨u, hu'⟩ := Subtype.ext hut
      rw [e1, ← h1]
      exact hl
    · have e2 : t (Fin.last _) = MuVFObject.formExt (MuRVObject.lift W) (v, u) := by
        rw [← h2]
        exact Fin.snoc_last _ _
      rw [e2, form_eq v u hp hu']
      exact congrArg W.form (Subtype.ext hut.symm)
  · rintro ⟨hu, hl, hf⟩
    have hm : mixedPoint x (Fin.init t) ∈ (MuRVObject.lift W).carrier :=
      (MuRVObject.mem_lift_iff W _).mpr ⟨hu, hl⟩
    refine ⟨(x, Fin.init t), hm, Prod.ext rfl ?_⟩
    change Fin.snoc (α := fun _ => RV0 O) (Fin.init t)
      (MuVFObject.formExt (MuRVObject.lift W) (x, Fin.init t)) = t
    rw [form_eq x _ hm hu, ← hf, Fin.snoc_init_self]

theorem liftGraph_isFieldPullback (W : MuRVObject M₀ S k) :
    (vfPair (MuRVObject.lift W)).graphFamily.IsFieldPullback O hO.out P S := by
  intro x y t e
  refine (mem_liftGraph_iff W x t).trans (Iff.trans ?_ (mem_liftGraph_iff W y t).symm)
  rw [e]

/-- Identity heads on a field pullback: the lift fixes the field coordinates, and its `RV` part
depends only on the leading terms of the field coordinates and on the old tags. -/
theorem exists_identityRun (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (zero : S.carrier .vf) (hz : zero.val = 0) :
    ∀ {n k : ℕ} (A : Fam n k), A.IsFieldPullback O hO.out P S →
      ∃ (d : ℕ) (B : Fam 0 d) (f : PreparationPoint O (Fin n) A.tags →
          PreparationPoint O (Fin n) B.tags),
        ContractionRun .pseudo A B f ∧ (∀ p, (f p).1 = p.1) ∧
        (∀ p q : PreparationPoint O (Fin n) A.tags,
          rv O ∘ p.1 = rv O ∘ q.1 → p.2 = q.2 → (f p).2 = (f q).2)
  | 0, k, A, _ => ⟨k, A, id, .done A, fun _ => rfl, fun _ _ _ h => h⟩
  | n + 1, k, A, pullback => by
    let H := HeadContractionData.identityHead O hO.out P S A F minusOne hm hF zero hz pullback
    obtain ⟨d, B, g, run, hfst, hsnd⟩ := exists_identityRun F minusOne hm hF zero hz H.target
      (HeadContractionData.identityHead_target_pullback O hO.out P S A F minusOne hm hF zero hz
        pullback)
    have hmap (b : Fin n → K) (t : A.tags → RV0 O) (x : K) :
        (H.toTagged.preparation b t).map x = (x, ULift.up (rv O x)) := by
      change (x - zero.val, ULift.up (rv O (x - zero.val))) = _
      rw [hz, sub_zero]
    refine ⟨d, B, consLift H.toTagged.liftPoint g, .next (.pseudo H.toTagged) run, ?_, ?_⟩
    · intro p
      change Fin.cons ((H.toTagged.liftPoint p).1 0)
        (g (contractHead H.toTagged.liftPoint p)).1 = p.1
      rw [hfst]
      change Fin.cons ((H.toTagged.preparation (p.1 ∘ Fin.succ) p.2).map (p.1 0)).1
        (p.1 ∘ Fin.succ) = p.1
      rw [hmap]
      exact Fin.cons_self_tail p.1
    · intro p q hpq ht
      change (g (contractHead H.toTagged.liftPoint p)).2 =
        (g (contractHead H.toTagged.liftPoint q)).2
      apply hsnd
      · change rv O ∘ (p.1 ∘ Fin.succ) = rv O ∘ (q.1 ∘ Fin.succ)
        exact funext fun i => congrFun hpq i.succ
      · change Sum.elim (encodeHistory O H.length
            ((H.toTagged.preparation (p.1 ∘ Fin.succ) p.2).label (p.1 0))) p.2 =
          Sum.elim (encodeHistory O H.length
            ((H.toTagged.preparation (q.1 ∘ Fin.succ) q.2).label (q.1 0))) q.2
        have hl (r : PreparationPoint O (Fin (n + 1)) A.tags) :
            (H.toTagged.preparation (r.1 ∘ Fin.succ) r.2).label (r.1 0) =
              ULift.up (rv O (r.1 0)) := by
          change ULift.up (rv O (r.1 0 - zero.val)) = _
          rw [hz, sub_zero]
        have h0 : rv O (p.1 0) = rv O (q.1 0) := congrFun hpq 0
        rw [hl p, hl q, h0, ht]

private theorem exists_properIdentityRun :
    ∀ {n j : ℕ} (A : Fam n j), A.IsFieldPullback O hO.out P S →
      IsProperInvariant O A.carrier → IsDoublyBoundedVF O (Prod.fst '' A.carrier) →
      ∃ (d : ℕ) (B : Fam 0 d) (f : Pt n A.tags → Pt n B.tags),
        ContractionRun .proper A B f ∧ (∀ p, (f p).1 = p.1) ∧
        (∀ p q : Pt n A.tags, rv O ∘ p.1 = rv O ∘ q.1 → p.2 = q.2 → (f p).2 = (f q).2)
  | 0, j, A, _, _, _ => ⟨j, A, id, .done A, fun _ => rfl, fun _ _ _ ht => ht⟩
  | n + 1, j, A, pull, hA, hdb => by
    have full (a t x) (ha : (a,t) ∈ A.carrier) (hx : rv O x = rv O (a 0)) :
        (Fin.cons x (a ∘ Fin.succ),t) ∈ A.carrier :=
      (pull _ _ _ (funext fun i => Fin.cases hx (fun _ => rfl) i)).mpr ha
    let T := ContractionPair.rvHeadTarget A full
    let H := ContractionPair.rvProperHead A full hA hdb
    have pullT : T.IsFieldPullback O hO.out P S := by
      intro a b t hab
      change (∃ x, (Fin.cons x a, t ∘ Sum.inr) ∈ A.carrier ∧ rv O x = t (.inl 0)) ↔
        (∃ x, (Fin.cons x b, t ∘ Sum.inr) ∈ A.carrier ∧ rv O x = t (.inl 0))
      have h x := pull (Fin.cons x a) (Fin.cons x b) (t ∘ Sum.inr)
        (funext fun i => Fin.cases rfl (congrFun hab) i)
      exact exists_congr fun x => and_congr_left' (h x)
    have hTdb : IsDoublyBoundedVF O (Prod.fst '' T.carrier) := by
      obtain ⟨δ, hδ, hd⟩ := (isDoublyBoundedVF_iff _).mp hdb
      refine (isDoublyBoundedVF_iff _).mpr ⟨δ, hδ, ?_⟩
      rintro _ ⟨⟨a,t⟩,⟨x,hx,_⟩,rfl⟩ i
      exact hd _ ⟨_,hx,rfl⟩ i.succ
    obtain ⟨d, B, g, run, hfst, hsnd⟩ := exists_properIdentityRun T pullT H.targetProper hTdb
    refine ⟨d, B, consLift ContractionPair.rvHeadLift g, .next (.proper H) run, ?_, ?_⟩
    · intro p
      change Fin.cons (p.1 0) (g (contractHead ContractionPair.rvHeadLift p)).1 = p.1
      rw [hfst]
      exact Fin.cons_self_tail p.1
    · intro p q hpq ht
      change (g (contractHead ContractionPair.rvHeadLift p)).2 =
        (g (contractHead ContractionPair.rvHeadLift q)).2
      apply hsnd
      · exact funext fun i => congrFun hpq i.succ
      · change Sum.elim (fun _ : Fin 1 => rv O (p.1 0)) p.2 =
          Sum.elim (fun _ : Fin 1 => rv O (q.1 0)) q.2
        rw [show rv O (p.1 0) = rv O (q.1 0) from congrFun hpq 0, ht]

theorem measured_label525 {n m k : ℕ} (A : ContractionPair S n m k) {kind : SpecialKind}
    {σ : Equiv.Perm (Fin n)} (C : StandardContraction kind A.graphFamily σ)
    (t : (A.measured C).carrier) : (A.measured C).label t = t.val ∘ C.labelIndex := by
  classical
  let s := RVLeObject.support (t.val ∘ C.labelIndex)
  have hcard : s.card = n + k := t.property.2
  have hs : s = Finset.univ := s.eq_univ_of_card (by simpa only [Fintype.card_fin] using hcard)
  have he := Finset.orderEmbOfFin_unique (f := id) hcard
    (fun i => by simp [hs]) strictMono_id
  exact congrArg (fun e : Fin (n + k) → Fin (n + k) => t.val ∘ C.labelIndex ∘ e) he.symm

theorem mem_measured_iff525 {n m k : ℕ} (A : ContractionPair S n m k) {kind : SpecialKind}
    {σ : Equiv.Perm (Fin n)} (C : StandardContraction kind A.graphFamily σ)
    (t : Fin C.arity → RV0 O) :
    t ∈ (A.measured C).carrier ↔ t ∈ C.terminalObject.carrier ∧ ∀ i, t (C.labelIndex i) ≠ 0 := by
  constructor
  · intro ht
    refine ⟨ht.1, fun i hi => (A.measured C).nonzero ⟨t, ht⟩ i ?_⟩
    rwa [measured_label525 A C]
  · rintro ⟨ht, h⟩
    refine ⟨ht, ?_⟩
    change (RVLeObject.support (t ∘ C.labelIndex)).card = n + k
    rw [RVLeObject.support_eq_univ (show ∀ i, (t ∘ C.labelIndex) i ≠ 0 from h), Finset.card_univ,
      Fintype.card_fin]

/-- An identity run on a lift recovers its original measured object from the retained tags. -/
private theorem exists_liftContraction_of_identityRun {kind : SpecialKind}
    (I : RVRegularityInputs S) (W : MuRVObject M₀ S k)
    (properDomain : kind = .proper → IsProperInvariant O (vfPair (MuRVObject.lift W)).graphFamily.carrier)
    {d : ℕ} {B : Fam 0 d} {f : Pt k (Fin (W.arity + 1)) → Pt k B.tags}
    (run : ContractionRun kind
      ((vfPair (MuRVObject.lift W)).graphFamily.permuteVF (Equiv.refl _)) B f)
    (hfst : ∀ p, (f p).1 = p.1)
    (hsnd : ∀ p q, rv O ∘ p.1 = rv O ∘ q.1 → p.2 = q.2 → (f p).2 = (f q).2) :
    ∃ C : StandardContraction kind (vfPair (MuRVObject.lift W)).graphFamily (Equiv.refl _),
      ((vfPair (MuRVObject.lift W)).measured C).Isomorphic W := by
  classical
  let Pw := vfPair (MuRVObject.lift W)
  let A := Pw.graphFamily
  have hd : 0 + k = d := run.selected_count
  subst hd
  let terminalFinite : Finite B.tags := B.finiteTags
  let C : StandardContraction kind A (Equiv.refl _) :=
    { headStart := Pw.graphFamily_headStart
      properDomain := properDomain
      terminal := B
      lift := f
      run := run
      arity := Nat.card B.tags
      tags := (Finite.equivFin B.tags).symm }
  refine ⟨C, ?_⟩
  let M := Pw.measured C
  -- labels of contracted points are the leading terms of the field coordinates
  have hlab (p : PreparationPoint O (Fin k) A.tags) (hp : p ∈ A.carrier) (i : Fin (k + 0)) :
      C.contract p (C.labelIndex i) = rv O (p.1 i) := by
    have hq := (Set.ext_iff.mp run.lift_image (f p)).mp ⟨p, hp, rfl⟩
    have h2 : (f p).2 (B.select (Fin.natAdd 0 i)) = rv O (p.1 i) := by
      have h := (hq.2 i).symm
      have hc : Fin.cast run.selected_count (Fin.natAdd 0 i) = Fin.natAdd 0 i := Fin.ext rfl
      rw [hc] at h
      refine h.trans ?_
      exact congrArg (fun y => rv O (y i)) (hfst p)
    have hi : C.labelIndex i = C.tags.symm (B.select (Fin.natAdd 0 i)) := by
      change C.terminal.terminalSelect C.tags (Fin.addCases (fun i => Fin.natAdd 0
        ((Equiv.refl (Fin k)).symm i)) (Fin.castAdd k) (Fin.castAdd 0 (i : Fin k))) = _
      rw [Fin.addCases_left]
      rfl
    change (f p).2 (C.tags (C.labelIndex i)) = _
    rw [hi, Equiv.apply_symm_apply]
    exact h2
  let old := C.exists_oldTags.choose
  have hold : ∀ p ∈ A.carrier, C.contract p ∘ old = p.2 := C.exists_oldTags.choose_spec
  have himage : C.contract '' A.carrier = C.terminalObject.carrier := C.contract_image
  let rvch (a : RV0 O) : K := (rv_surjective O a).choose
  have hrvch (a : RV0 O) : rv O (rvch a) = a := (rv_surjective O a).choose_spec
  let pt (u : W.carrier) : PreparationPoint O (Fin k) A.tags :=
    (fun i => rvch (W.label u i), Fin.snoc (α := fun _ => RV0 O) u.val (W.form u))
  have hinit (u : W.carrier) : Fin.init (pt u).2 = u.val := Fin.init_snoc _ _
  have hpt (u : W.carrier) : pt u ∈ A.carrier := by
    have e : (⟨Fin.init (pt u).2, (hinit u).symm ▸ u.2⟩ : W.carrier) = u := Subtype.ext (hinit u)
    refine (mem_liftGraph_iff W _ _).mpr ⟨(hinit u).symm ▸ u.2, ?_, ?_⟩
    · exact (congrArg W.label e).trans (funext fun i => (hrvch _).symm)
    · exact (Fin.snoc_last (α := fun _ => RV0 O) _ _).trans (congrArg W.form e).symm
  have hΦmem (u : W.carrier) : C.contract (pt u) ∈ M.carrier := by
    refine (mem_measured_iff525 Pw C _).mpr ⟨himage ▸ ⟨pt u, hpt u, rfl⟩, fun i => ?_⟩
    rw [hlab (pt u) (hpt u) i]
    change rv O (rvch (W.label u i)) ≠ 0
    rw [hrvch]
    exact W.nonzero u i
  have hvals (t : M.carrier) : ∃ p ∈ A.carrier, C.contract p = t.val ∧ t.val ∘ old = p.2 := by
    have ht : t.val ∈ C.terminalObject.carrier := t.property.1
    obtain ⟨p, hp, he⟩ := himage.symm ▸ ht
    exact ⟨p, hp, he, he ▸ hold p hp⟩
  let Ψ (t : M.carrier) : W.carrier := ⟨t.val ∘ old ∘ Fin.castSucc, by
      obtain ⟨p, hp, -, h1⟩ := hvals t
      obtain ⟨hu, -, -⟩ := (mem_liftGraph_iff W p.1 p.2).mp hp
      have h : t.val ∘ old ∘ Fin.castSucc = Fin.init p.2 := by
        rw [← h1]
        rfl
      exact h ▸ hu⟩
  have hΨeq (t : M.carrier) (p : PreparationPoint O (Fin k) A.tags)
      (h1 : t.val ∘ old = p.2) (hu : Fin.init p.2 ∈ W.carrier) : Ψ t = ⟨Fin.init p.2, hu⟩ :=
    Subtype.ext (congrArg (· ∘ Fin.castSucc) h1)
  have hΨΦ (u : W.carrier) : Ψ ⟨_, hΦmem u⟩ = u := by
    apply Subtype.ext
    change (C.contract (pt u) ∘ old) ∘ Fin.castSucc = u.val
    rw [hold (pt u) (hpt u)]
    exact hinit u
  have hΦΨ (t : M.carrier) : (⟨_, hΦmem (Ψ t)⟩ : M.carrier) = t := by
    apply Subtype.ext
    change C.contract (pt (Ψ t)) = t.val
    obtain ⟨p, hp, he, h1⟩ := hvals t
    obtain ⟨hu, hl, hf⟩ := (mem_liftGraph_iff W p.1 p.2).mp hp
    have hΨ := hΨeq t p h1 hu
    have e2 : (pt (Ψ t)).2 = p.2 := by
      change Fin.snoc (α := fun _ => RV0 O) (Ψ t).val (W.form (Ψ t)) = p.2
      rw [hΨ]
      exact (congrArg (Fin.snoc (α := fun _ => RV0 O) (Fin.init p.2)) hf.symm).trans
        (Fin.snoc_init_self _)
    have e1 : rv O ∘ (pt (Ψ t)).1 = rv O ∘ p.1 := by
      funext i
      change rv O (rvch (W.label (Ψ t) i)) = _
      rw [hrvch, hΨ]
      exact congrFun hl i
    rw [← he]
    change (f (pt (Ψ t))).2 ∘ C.tags = (f p).2 ∘ C.tags
    rw [hsnd _ _ e1 e2]
  let e : M.carrier ≃ W.carrier :=
    { toFun := Ψ
      invFun := fun u => ⟨_, hΦmem u⟩
      left_inv := hΦΨ
      right_inv := hΨΦ }
  have hgraph : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : M.carrier => (e x).val) :=
    rvGraph_comp_coords (fun x : M.carrier => x.val)
      (definable_identity_label M₀ S M.definable) (old ∘ Fin.castSucc)
  refine rvHom_of_perm I.laws I.sat M W e hgraph 1 (fun t => ?_) (fun t => ?_)
  · obtain ⟨p, hp, he, h1⟩ := hvals t
    obtain ⟨hu, hl, -⟩ := (mem_liftGraph_iff W p.1 p.2).mp hp
    change W.label (Ψ t) = _
    rw [hΨeq t p h1 hu, measured_label525 Pw C t]
    refine hl.trans (funext fun i => ?_)
    change rv O (p.1 i) = t.val (C.labelIndex i)
    rw [← he, hlab p hp i]
  · obtain ⟨p, hp, he, h1⟩ := hvals t
    obtain ⟨hu, -, hf⟩ := (mem_liftGraph_iff W p.1 p.2).mp hp
    rw [residueRV_sign_one]
    refine (Pw.measured_form C p hp t he).trans (Eq.trans ?_ (mul_one (W.form (e t))).symm)
    change p.2 (Fin.last _) = W.form (Ψ t)
    rw [hΨeq t p h1 hu]
    exact hf

/-- The lift of `W`, as a pair without head start, has a standard contraction (by identity heads)
whose measured endpoint is isomorphic to `W`. -/
theorem exists_liftContraction_isomorphic (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (zero : S.carrier .vf) (hz : zero.val = 0) (I : RVRegularityInputs S) (W : MuRVObject M₀ S k) :
    ∃ C : StandardContraction .pseudo (vfPair (MuRVObject.lift W)).graphFamily (Equiv.refl _),
      ((vfPair (MuRVObject.lift W)).measured C).Isomorphic W := by
  let Pw := vfPair (MuRVObject.lift W)
  let A := Pw.graphFamily
  have pull : (A.permuteVF (Equiv.refl _)).IsFieldPullback O hO.out P S :=
    fun x y t e => liftGraph_isFieldPullback W x y t e
  obtain ⟨_, _, _, run, hfst, hsnd⟩ := exists_identityRun head.fieldTerms head.minusOne
    head.minusOne_realizes head.fieldTerms_realize zero hz (A.permuteVF (Equiv.refl _)) pull
  exact exists_liftContraction_of_identityRun I W (by intro h; cases h) run hfst hsnd

/-- The lift of a doubly bounded object with doubly bounded coordinates admits a proper
identity contraction whose measured endpoint is isomorphic to the original object. -/
theorem exists_liftContractionDb_isomorphic {k : ℕ} (I : ContractionComparisonInputs S)
    (U : (muRVdb M₀ S).Obj k) (hc : IsDoublyBoundedRV O U.1.carrier) :
    ∃ C : StandardContraction .proper (vfPair (MuRVObject.lift U.1)).graphFamily (Equiv.refl _),
      ((vfPair (MuRVObject.lift U.1)).measuredDb C).1.Isomorphic U.1 := by
  let W := U.1
  let Pw := vfPair (MuRVObject.lift W)
  let A := Pw.graphFamily
  have hp : IsProperInvariantPair (L := L) (P := P) Pw.carrier Pw.form :=
    MuRVObject.isProperInvariantObject_lift I.covariance W U.2 hc
  have hA : IsProperInvariant O A.carrier := hp.isProperInvariant_formGraph I.covariance
  have hdb : IsDoublyBoundedVF O (Prod.fst '' A.carrier) := by
    apply isDoublyBoundedVF_mono (MuRVObject.isProperInvariant_lift W U.2 hc).2
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact mem_image_of_mem Prod.fst hp
  have pull : (A.permuteVF (Equiv.refl _)).IsFieldPullback O hO.out P S :=
    fun x y t e => liftGraph_isFieldPullback W x y t e
  obtain ⟨_, _, _, run, hfst, hsnd⟩ := exists_properIdentityRun
    (A.permuteVF (Equiv.refl _)) pull hA hdb
  obtain ⟨C, hC⟩ := exists_liftContraction_of_identityRun
    I.algebra.toRVRegularityInputs W (fun _ => hA) run hfst hsnd
  exact ⟨C, hC⟩

end IntegrationTCVF.Section5

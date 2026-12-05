module

public import TCVFSection5.PaperContractionsCore
public import TCVFSection5.Prop525Ends

/-! The identity heads of Proposition 5.25 are regularizations. -/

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

local notation "Fam" => RetainedFieldFamily M₀ S

/-- Identity heads on a field pullback: the lift fixes the field coordinates, and its `RV` part
depends only on the leading terms of the field coordinates and on the old tags. -/
theorem exists_identityRun_paper (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (zero : S.carrier .vf) (hz : zero.val = 0) :
    ∀ {n k : ℕ} (A : Fam n k), A.IsFieldPullback O hO.out P S →
      ∃ (d : ℕ) (B : Fam 0 d) (f : PreparationPoint O (Fin n) A.tags →
          PreparationPoint O (Fin n) B.tags),
        PaperContractionRun A B f ∧ (∀ p, (f p).1 = p.1) ∧
        (∀ p q : PreparationPoint O (Fin n) A.tags,
          rv O ∘ p.1 = rv O ∘ q.1 → p.2 = q.2 → (f p).2 = (f q).2)
  | 0, k, A, _ => ⟨k, A, id, .done A, fun _ => rfl, fun _ _ _ h => h⟩
  | n + 1, k, A, pullback => by
    let H := HeadContractionData.identityHead O hO.out P S A F minusOne hm hF zero hz pullback
    obtain ⟨d, B, g, run, hfst, hsnd⟩ := exists_identityRun_paper F minusOne hm hF zero hz H.target
      (HeadContractionData.identityHead_target_pullback O hO.out P S A F minusOne hm hF zero hz
        pullback)
    have hmap (b : Fin n → K) (t : A.tags → RV0 O) (x : K) :
        (H.toTagged.preparation b t).map x = (x, ULift.up (rv O x)) := by
      change (x - zero.val, ULift.up (rv O (x - zero.val))) = _
      rw [hz, sub_zero]
    let r := Nat.card A.tags
    let src : Fin r ≃ A.tags := (@Finite.equivFin A.tags A.finiteTags).symm
    let dst : Fin (1 + r) ≃ H.toTagged.target.tags :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr finOneEquiv src)
    have dst_left (j : Fin 1) : dst (Fin.castAdd r j) = .inl () := by
      change (Equiv.sumCongr finOneEquiv src) (finSumFinEquiv.symm (Fin.castAdd r j)) = _
      rw [finSumFinEquiv_symm_apply_castAdd]
      rfl
    have dst_right (j : Fin r) : dst (Fin.natAdd 1 j) = .inr (src j) := by
      change (Equiv.sumCongr finOneEquiv src) (finSumFinEquiv.symm (Fin.natAdd 1 j)) = _
      rw [finSumFinEquiv_symm_apply_natAdd]
      rfl
    let head : PseudoContractionHead A := {
      toTagged := H.toTagged
      srcArity := r
      dstArity := 1 + r
      src := src
      dst := dst
      special := by
        intro a
        refine (IsSpecialCovariant.regularize (kind := .pseudo)
          (headFiber (numberedFamily A src) a) trivial).congr ?_
        intro p _
        have he := hmap a (p.2 ∘ src.symm) (p.1 0)
        apply Prod.ext
        · exact funext fun i => by
            change p.1 i = (H.toTagged.liftPoint (Fin.cons (p.1 0) a, p.2 ∘ src.symm)).1 0
            simp only [TaggedHeadContractionData.liftPoint, Fin.cons_zero, Fin.cons_comp_succ,
              Fin.eq_zero i, he]
        · have hl : (H.toTagged.preparation a (p.2 ∘ src.symm)).label (p.1 0) =
              ULift.up (rv O (p.1 0)) := congrArg Prod.snd he
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · change (Fin.append (rv O ∘ p.1) p.2) (Fin.castAdd r j) =
              (H.toTagged.liftPoint (Fin.cons (p.1 0) a, p.2 ∘ src.symm)).2 (dst (Fin.castAdd r j))
            rw [Fin.append_left, dst_left]
            simp only [TaggedHeadContractionData.liftPoint, Fin.cons_zero, Fin.cons_comp_succ,
              hl, Fin.eq_zero j]
            rfl
          · change (Fin.append (rv O ∘ p.1) p.2) (Fin.natAdd 1 j) =
              (H.toTagged.liftPoint (Fin.cons (p.1 0) a, p.2 ∘ src.symm)).2 (dst (Fin.natAdd 1 j))
            rw [Fin.append_right, dst_right]
            change p.2 j = p.2 (src.symm (src j))
            rw [Equiv.symm_apply_apply] }
    refine ⟨d, B, consLift H.toTagged.liftPoint g, .next head run, ?_, ?_⟩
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

/-- The measured endpoint of the certified identity contraction on a lift recovers
the original measured RV object. -/
theorem exists_liftContraction_isomorphic_paper {k : ℕ}
    (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (zero : S.carrier .vf) (hz : zero.val = 0) (I : RVRegularityInputs S) (W : MuRVObject M₀ S k) :
    ∃ C : PaperStandardContraction (vfPair (MuRVObject.lift W)).graphFamily (Equiv.refl _),
      ((vfPair (MuRVObject.lift W)).measured C.toStandardContraction).Isomorphic W := by
  classical
  let Pw := vfPair (MuRVObject.lift W)
  let A := Pw.graphFamily
  have pull : (A.permuteVF (Equiv.refl _)).IsFieldPullback O hO.out P S :=
    fun x y t e => liftGraph_isFieldPullback W x y t e
  obtain ⟨d, B, f, run, hfst, hsnd⟩ := exists_identityRun_paper head.fieldTerms head.minusOne
    head.minusOne_realizes head.fieldTerms_realize zero hz (A.permuteVF (Equiv.refl _)) pull
  have hd : 0 + k = d := run.toRun.selected_count
  subst d
  let cert := PaperStandardContraction.ofRun Pw.graphFamily_headStart run
  refine ⟨cert, ?_⟩
  let C := cert.toStandardContraction
  let M := Pw.measured C
  have hlab (p : PreparationPoint O (Fin k) A.tags) (hp : p ∈ A.carrier) (i : Fin (k + 0)) :
      C.contract p (C.labelIndex i) = rv O (p.1 i) := by
    have hq := (Set.ext_iff.mp run.toRun.lift_image (f p)).mp ⟨p, hp, rfl⟩
    have h2 : (f p).2 (B.select (Fin.natAdd 0 i)) = rv O (p.1 i) := by
      have h := (hq.2 i).symm
      have hc : Fin.cast run.toRun.selected_count (Fin.natAdd 0 i) = Fin.natAdd 0 i := Fin.ext rfl
      rw [hc] at h
      exact h.trans (congrArg (fun a => rv O (a i)) (hfst p))
    have hi : C.labelIndex i = C.tags.symm (B.select (Fin.natAdd 0 i)) := by
      change C.terminal.terminalSelect C.tags (Fin.addCases (fun i => Fin.natAdd 0
        ((Equiv.refl (Fin k)).symm i)) (Fin.castAdd k) (Fin.castAdd 0 (i : Fin k))) = _
      rw [Fin.addCases_left]
      rfl
    change (f p).2 (C.tags (C.labelIndex i)) = _
    rw [hi]
    exact (congrArg (f p).2 (C.tags.apply_symm_apply (B.select (Fin.natAdd 0 i)))).trans h2
  let old := C.exists_oldTags.choose
  have hold (p) (hp : p ∈ A.carrier) : C.contract p ∘ old = p.2 := C.exists_oldTags.choose_spec p hp
  have readout (t : M.carrier) : ∃ p ∈ A.carrier, C.contract p = t.val ∧ t.val ∘ old = p.2 := by
    obtain ⟨p, hp, he⟩ := C.contract_image.symm ▸ t.property.1
    exact ⟨p, hp, he, he ▸ hold p hp⟩
  let project (t : M.carrier) : W.carrier := ⟨t.val ∘ old ∘ Fin.castSucc, by
    obtain ⟨p, hp, -, h⟩ := readout t
    exact (congrArg (· ∘ Fin.castSucc) h).symm ▸ ((mem_liftGraph_iff W p.1 p.2).mp hp).1⟩
  have read (t : M.carrier) (p : PreparationPoint O (Fin k) A.tags) (hp : p ∈ A.carrier)
      (h : t.val ∘ old = p.2) :
      project t = ⟨Fin.init p.2, ((mem_liftGraph_iff W p.1 p.2).mp hp).1⟩ :=
    Subtype.ext (congrArg (· ∘ Fin.castSucc) h)
  have bij : Function.Bijective project := by
    constructor
    · intro t u h
      obtain ⟨p, hp, ep, ht⟩ := readout t
      obtain ⟨q, hq, eq, hu⟩ := readout u
      obtain ⟨_, hlp, hfp⟩ := (mem_liftGraph_iff W p.1 p.2).mp hp
      obtain ⟨_, hlq, hfq⟩ := (mem_liftGraph_iff W q.1 q.2).mp hq
      have hr := (read t p hp ht).symm.trans (h.trans (read u q hq hu))
      have hfields := hlp.symm.trans ((congrArg W.label hr).trans hlq)
      have htags : p.2 = q.2 := by
        have hlast := hfp.trans ((congrArg W.form hr).trans hfq.symm)
        exact (Fin.snoc_init_self p.2).symm.trans
          ((congrArg₂ (Fin.snoc (α := fun _ : Fin (W.arity + 1) => RV0 O))
            (congrArg Subtype.val hr) hlast).trans (Fin.snoc_init_self q.2))
      apply Subtype.ext
      rw [← ep, ← eq]
      change (f p).2 ∘ C.tags = (f q).2 ∘ C.tags
      exact congrArg (· ∘ C.tags) (hsnd p q hfields htags)
    · intro u
      choose x hx using fun i => rv_surjective O (W.label u i)
      let p : PreparationPoint O (Fin k) A.tags :=
        (x, Fin.snoc (α := fun _ => RV0 O) u.val (W.form u))
      have hinit : Fin.init p.2 = u.val := Fin.init_snoc _ _
      have hp : p ∈ A.carrier := by
        have he : (⟨Fin.init p.2, hinit.symm ▸ u.property⟩ : W.carrier) = u := Subtype.ext hinit
        refine (mem_liftGraph_iff W _ _).mpr ⟨hinit.symm ▸ u.property, ?_, ?_⟩
        · exact (congrArg W.label he).trans (funext hx).symm
        · exact (Fin.snoc_last (α := fun _ => RV0 O) _ _).trans (congrArg W.form he).symm
      have ht : C.contract p ∈ M.carrier :=
        (mem_measured_iff525 Pw C _).mpr ⟨C.contract_image ▸ ⟨p, hp, rfl⟩, fun i => by
          rw [hlab p hp i]
          exact hx i ▸ W.nonzero u i⟩
      exact ⟨⟨_, ht⟩, Subtype.ext ((congrArg (· ∘ Fin.castSucc) (hold p hp)).trans hinit)⟩
  let e : M.carrier ≃ W.carrier := Equiv.ofBijective project bij
  have hgraph : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : M.carrier => (e x).val) :=
    rvGraph_comp_coords (fun x : M.carrier => x.val)
      (definable_identity_label M₀ S M.definable) (old ∘ Fin.castSucc)
  refine rvHom_of_perm I.laws I.sat M W e hgraph 1 (fun t => ?_) (fun t => ?_)
  · obtain ⟨p, hp, he, ht⟩ := readout t
    obtain ⟨_, hlabel, _⟩ := (mem_liftGraph_iff W p.1 p.2).mp hp
    change W.label (project t) = _
    rw [read t p hp ht, measured_label525 Pw C t]
    refine hlabel.trans (funext fun i => ?_)
    change rv O (p.1 i) = t.val (C.labelIndex i)
    rw [← he, hlab p hp i]
  · obtain ⟨p, hp, he, ht⟩ := readout t
    obtain ⟨_, _, hform⟩ := (mem_liftGraph_iff W p.1 p.2).mp hp
    rw [residueRV_sign_one]
    refine (Pw.measured_form C p hp t he).trans (Eq.trans ?_ (mul_one (W.form (e t))).symm)
    change p.2 (Fin.last _) = W.form (project t)
    rw [read t p hp ht]
    exact hform

end IntegrationTCVF.Section5

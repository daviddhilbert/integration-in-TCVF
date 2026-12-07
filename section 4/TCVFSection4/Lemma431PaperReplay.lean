module

public import TCVFSection4.PaperSpecialPrepared
import all TCVFSection4.SimultaneousSpecial
import all TCVFSection4.CenterPreparation
import all TCVFSection4.Lemma431PaperTerminal

/-!
# Lemma 4.31 · Replay outside the matched discs

The translations of a unary pseudo bijection can be carried out with proper apertures
on the complement of the matched discs. The apertures are small enough that no point
of the complement is collapsed. The translations leave the other pieces fixed in the
field coordinate and retain their labels.
-/

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt[" r "]" => ((Fin 1 → K) × (Fin r → RV0 O))
local notation "Mask[" r "]" => (Pt[r] → Finset (Fin 1))
local notation "Good" => (fun {_} T D => Section4.Centripetal.FocusContinuousOn T D)
local notation "readTags" => (fun pick x => (Prod.fst x, Prod.snd x ∘ pick))

attribute [local instance] Preorder.topology

/-- **Lemma 4.31.** A proper replay of one unary pseudo translation on the designated piece
uses a small enough aperture that no point is collapsed. -/
private theorem paperReplayStep {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {r p : ℕ} {A : Set Pt[r]} {C : Set Pt[p]} {J : Mask[p]}
    (hC : MixedPred (J := L) S (fun v t => (v, t) ∈ C))
    (hCi : IsProperInvariant O C) (hCdb : IsDoublyBoundedVF O (Prod.fst '' C))
    {T : Centripetal O 0 r} (hT : T.Valid .pseudo A) (hdef : CentripetalDefinable S T)
    (lead : Fin p) (hReg : ∀ x ∈ C, x.2 lead = rv O (x.1 0))
    (pick : Fin r → Fin p) (tag : Fin p) {c : RV0 O} (hc : c ∈ S.carrier .rv)
    (hLive : ∀ x ∈ C, x.2 tag = c → 0 ∈ J x)
    (hMaps : ∀ x ∈ C, x.2 tag = c → readTags pick x ∈ A)
    (hZero : ∀ x ∈ C, x.2 tag = c → (T.lift (readTags pick x)).1 0 ≠ 0) :
    ∃ (U : Centripetal O 0 p) (J' : Mask[p + 1]),
      IsDescendingSpecialOfLength S .proper Good 1 C J U.lift J' ∧
      MixedPred (J := L) S (fun v t => (v,t) ∈ U.lift '' C) ∧
      IsProperInvariant O (U.lift '' C) ∧ IsDoublyBoundedVF O (Prod.fst '' (U.lift '' C)) ∧
      ∀ x ∈ C, J' (U.lift x) = J x ∧ (U.lift x).2 = Fin.snoc x.2 (rv O 1) ∧
        (x.2 tag = c → (U.lift x).1 = (T.lift (readTags pick x)).1) ∧
        (x.2 tag ≠ c → (U.lift x).1 = x.1) := by
  classical
  have hF := I.section2.terms
  obtain ⟨δ, hδ, hInv⟩ := hCi.radius
  obtain ⟨b₀, hb₀⟩ := O.valuation_surjective δ
  obtain ⟨b, hb, hb0, hInv⟩ := Section4.exists_base_point_ne_zero pts hF
    (Φ := fun b => ∀ t, IsInvariant O (fun _ : Fin 1 => O.valuation b) (vfFiber C t))
    (Section4.mixedPred_isInvariant_radius hF hC)
    ⟨b₀, (map_ne_zero _).mp (hb₀.trans_ne hδ), hb₀.symm ▸ hInv⟩
  obtain ⟨e, he, he0, he1, hAp⟩ :=
    Section4.exists_center_aperture I pts (k := 0) hb hb0 hb hb0 hC hCi.bounded
  let U : Centripetal O 0 p :=
    { coord := 0
      lead := lead
      locus := {u | u ∈ polydiscRVMap O '' C ∧ u.2 tag = c ∧ (u.1, u.2 ∘ pick) ∈ T.locus}
      focus := fun x => T.focus (fun _ => 0, x.2 ∘ pick)
      radiusOther := fun _ => O.valuation b
      radiusFocus := fun _ => O.valuation b
      aperture := O.valuation e
      center := rv O e
      liftPoint := e }
  have hLoc (x : Pt[p]) (hx : x ∈ C) :
      U.InLocus x ↔ x.2 tag = c ∧ T.InLocus (readTags pick x) :=
    ⟨And.right, fun h => ⟨mem_image_of_mem _ hx, h⟩⟩
  have hFocus (x : Pt[p]) : U.focus x = T.focus (readTags pick x) := by
    change T.focus (fun _ => 0, x.2 ∘ pick) = T.focus (x.1, x.2 ∘ pick)
    rw [← hT.focus_update (x.1, x.2 ∘ pick) 0, unaryUpdate]
  have hbv : O.valuation b ≠ 0 := (map_ne_zero _).mpr hb0
  have hUf (x : Pt[p]) (hx : x ∈ C) (hl : U.InLocus x) :
      rv O (U.focus x) = rv O (x.1 0) := by
    obtain ⟨ht, hs⟩ := (hLoc x hx).mp hl
    rw [hFocus x]
    simpa only [Fin.eq_zero T.coord] using hT.focus_rv (readTags pick x) (hMaps x hx ht) hs
  have hUnc (x : Pt[p]) (hx : x ∈ C) : ¬ U.Collapsed x := by
    intro h
    have hl := (hLoc x hx).mp h.1
    let z : Pt[p] := (fun _ => U.focus x, x.2)
    have hz : z ∈ C := by
      apply (Section4.isInvariant_const_iff hbv).mp (hInv x.2) x.1 hx
      intro i
      change O.valuation (U.focus x - x.1 i) < _
      rw [Fin.eq_zero i, ← neg_sub, Valuation.map_neg]
      apply lt_of_lt_of_le ((Section4.sameClass_iff
        (mul_ne_zero (by simpa only [unsignedValue_rv] using
          (map_ne_zero O.valuation).mpr (Section4.unary_nonzero_of_doublyBounded hCdb hx))
          ((map_ne_zero _).mpr he0))).mp h.2)
      simpa only [Centripetal.collapseRadius, U, unsignedValue_rv] using (hAp x hx).2
    have hlocz : T.InLocus (readTags pick z) := by
      change (rv O ∘ z.1, z.2 ∘ pick) ∈ T.locus
      rw [show rv O ∘ z.1 = rv O ∘ x.1 from Section4.unaryExt (hUf x hx h.1)]
      exact hl.2
    exact hZero z hz hl.1 ((Section4.unaryPseudoLift_center_iff hT hlocz).mpr (hFocus z))
  have hlocus : MixedPred (J := L) S (I := Empty) (R := Fin 1 ⊕ Fin p)
      (fun _ t => (t ∘ Sum.inl, t ∘ Sum.inr) ∈ U.locus) :=
    ((Section4.simultaneous_locus_definable hC).and
      ((Section4.mixedPred_rv_eq_param (.inr tag) c hc).and
        (hdef.locus.comap Empty.elim (Sum.map id pick)))).congr fun _ _ => Iff.rfl
  have hrad := Section4.mixedPred_centerStep_radius hlocus hb
  have hUdef : CentripetalDefinable S U :=
    ⟨hlocus, (hdef.focus.comap id pick).congr (fun v t => by
      change (v (.inr ()) = T.focus (v ∘ Sum.inl, t ∘ pick)) ↔ _
      rw [← hFocus (v ∘ Sum.inl, t)]), hrad, hrad, Section4.rv_mem_of_vf_mem he, he⟩
  have hU : U.Valid .proper C :=
    { regular := hReg
      locus_subset := fun _ h => h.1
      focus_update := fun _ _ => rfl
      focus_rv := hUf
      invariant := by
        rintro u ⟨⟨x, hx, rfl⟩, _⟩
        have heq : {a | (a, x.2) ∈ C ∧ rv O ∘ a = rv O ∘ x.1} = vfFiber C x.2 :=
          Set.ext fun a => ⟨And.left, fun ha =>
            ⟨ha, Section4.unaryExt ((hReg (a, x.2) ha).symm.trans (hReg x hx))⟩⟩
        simpa only [U, ite_self, polydiscRVMap, heq] using hInv x.2
      covariant := fun _ _ _ _ _ _ _ _ => Section4.sameClass_refl _ _
      aperture_le := he1
      aperture_radius := by
        rintro _ ⟨⟨x, hx, rfl⟩, _⟩
        simpa only [U, polydiscRVMap, Function.comp_apply, unsignedValue_rv] using (hAp x hx).2
      center_value := unsignedValue_rv O e
      liftPoint_rv := rfl
      kind_spec := ⟨(map_ne_zero _).mpr he0, fun _ _ => ⟨hbv, hbv⟩, hCi, hCdb⟩ }
  let J' (x : Pt[p + 1]) := J (Function.invFunOn U.lift C x)
  have hm (x : Pt[p]) (hx : x ∈ C) : J' (U.lift x) = J x :=
    congrArg J ((Section4.Centripetal.lift_injOn U hU).leftInvOn_invFunOn hx)
  obtain ⟨hUi, hUd⟩ := Section4.Centripetal.isProperInvariant_lift_image I hU hUdef
  refine ⟨U, J', .centripetal C U hU hUdef (Section4.Centripetal.Valid.domain U hU)
    (fun t => by
      change ContinuousOn (fun _ => T.focus (fun _ => 0, t ∘ pick)) _
      exact continuousOn_const) ⟨fun x hx hl => hLive x hx ((hLoc x hx).mp hl).1,
      fun x hx y hy hl hm h => by
        rw [← hm] at h
        exact congrArg (fun t => T.focus (fun _ => 0, t ∘ pick))
          (Section4.snd_eq_of_unliftPoint h)⟩
    (fun x hx => by simp only [hm x hx, ite_eq_right (hUnc x hx)]),
    Section4.mixedPred_image ((hC.comap Sum.inl Sum.inl).and
      (Section4.Centripetal.mixedPred_lift_graph hF hU hUdef)), hUi, hUd, ?_⟩
  intro x hx
  have hcoord : (U.lift x).1 0 = x.1 0 - if U.InLocus x then U.focus x else 0 := by
    simp only [Centripetal.lift, show U.coord = 0 from rfl, Function.update_self, hUnc x hx,
      ite_false]
  refine ⟨hm x hx, by simp [Centripetal.lift, hUnc x hx], fun ht => Section4.unaryExt ?_,
    fun ht => Section4.unaryExt ?_⟩
  · rw [hcoord, Section4.unaryPseudoLift_coordinates hT, hFocus, propext ((hLoc x hx).trans
        (and_iff_right ht)), Fin.eq_zero T.coord]
  · rw [hcoord, ite_eq_right (fun hl => ht ((hLoc x hx).mp hl).1), sub_zero]

/-- **Lemma 4.31.** The proper replay records the pseudo labels on the complement
and preserves the initial labels and field coordinates on the capped pieces. -/
private structure PaperUnaryReplay {S : SortedSubstructure M₀} {p r q : ℕ} (C : Set Pt[p])
    (J : Mask[p]) (pick : Fin r → Fin p) (tag : Fin p) (c : RV0 O) (f : Pt[r] → Pt[q]) where
  arity : ℕ
  length : ℕ
  map : Pt[p] → Pt[arity]
  mask : Mask[arity]
  retain : Fin p → Fin arity
  pseudo : Fin q → Fin arity
  descends : IsDescendingSpecialOfLength S .proper Good length C J map mask
  definable : MixedPred (J := L) S (fun v t => (v,t) ∈ map '' C)
  proper : IsProperInvariant O (map '' C)
  bounded : IsDoublyBoundedVF O (Prod.fst '' (map '' C))
  retains : ∀ x ∈ C, (map x).2 ∘ retain = x.2
  masks : ∀ x ∈ C, mask (map x) = J x
  simulates : ∀ x ∈ C, x.2 tag = c → readTags pseudo (map x) = f (readTags pick x)
  fixed : ∀ x ∈ C, x.2 tag ≠ c → (map x).1 = x.1
  liveLabels : ∀ x ∈ C, ∀ y ∈ C, x.2 tag = c → y.2 tag = c →
    (polydiscRVMap O (map x) = polydiscRVMap O (map y) ↔
      polydiscRVMap O (f (readTags pick x)) = polydiscRVMap O (f (readTags pick y)) ∧ x.2 = y.2)
  capLabels : ∀ x ∈ C, ∀ y ∈ C, x.2 tag ≠ c → y.2 tag ≠ c →
    (polydiscRVMap O (map x) = polydiscRVMap O (map y) ↔
      polydiscRVMap O x = polydiscRVMap O y)

/-- **Lemma 4.31.** A replay with no transformations preserves the two kinds of labels. -/
private def PaperUnaryReplay.id {S : SortedSubstructure M₀} {p r : ℕ}
    {C : Set Pt[p]} {J : Mask[p]} {pick : Fin r → Fin p} {tag : Fin p} {c : RV0 O}
    (hC : MixedPred (J := L) S (fun v t => (v,t) ∈ C))
    (hCi : IsProperInvariant O C) (hCdb : IsDoublyBoundedVF O (Prod.fst '' C)) :
    PaperUnaryReplay (S := S) C J pick tag c _root_.id :=
  ⟨p, 0, _root_.id, J, _root_.id, pick,
    .id C ⟨hCi, hCdb, hCi.doublyBounded⟩ (fun _ _ => rfl),
    (image_id (s := C)).symm ▸ hC, (image_id (s := C)).symm ▸ hCi,
    (image_id (s := C)).symm ▸ hCdb,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun x _ y _ _ _ => ⟨fun h => ⟨congrArg (readTags pick) h, Section4.unary_label_tags h⟩,
      fun ⟨h, ht⟩ => Section4.unary_label_ext (x := x) (y := y)
        (congrArg (fun z => z.1 0) h) ht⟩, fun _ _ _ _ _ _ => Iff.rfl⟩

/-- **Lemma 4.31.** Composing replays preserves the simulated labels and the capped pieces. -/
private def PaperUnaryReplay.comp {S : SortedSubstructure M₀}
    {p r q s : ℕ} {C : Set Pt[p]} {J : Mask[p]} {pick : Fin r → Fin p} {tag : Fin p} {c : RV0 O}
    {f : Pt[r] → Pt[q]} {g : Pt[q] → Pt[s]} {B : Set Pt[q]}
    (R : PaperUnaryReplay (S := S) C J pick tag c f)
    (Q : PaperUnaryReplay (S := S) (R.map '' C) R.mask R.pseudo (R.retain tag) c g)
    (hMaps : ∀ x ∈ C, x.2 tag = c → f (readTags pick x) ∈ B)
    (hRef : ∀ a ∈ B, ∀ b ∈ B, polydiscRVMap O (g a) = polydiscRVMap O (g b) →
      polydiscRVMap O a = polydiscRVMap O b) :
    PaperUnaryReplay (S := S) C J pick tag c (g ∘ f) := by
  have hm (x : Pt[p]) (hx : x ∈ C) : R.map x ∈ R.map '' C := mem_image_of_mem _ hx
  have ht (x : Pt[p]) (hx : x ∈ C) : (R.map x).2 (R.retain tag) = x.2 tag :=
    congrFun (R.retains x hx) tag
  refine ⟨Q.arity, R.length + Q.length, Q.map ∘ R.map, Q.mask, Q.retain ∘ R.retain, Q.pseudo,
    .comp R.descends Q.descends, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [image_comp] using Q.definable
  · simpa only [image_comp] using Q.proper
  · simpa only [image_comp] using Q.bounded
  · intro x hx
    exact (congrArg (· ∘ R.retain) (Q.retains _ (hm x hx))).trans (R.retains x hx)
  · exact fun x hx => (Q.masks _ (hm x hx)).trans (R.masks x hx)
  · intro x hx hl
    rw [Function.comp_apply, Q.simulates _ (hm x hx) ((ht x hx).trans hl),
      R.simulates x hx hl, Function.comp_apply]
  · exact fun x hx hl => (Q.fixed _ (hm x hx) ((ht x hx).trans_ne hl)).trans (R.fixed x hx hl)
  · intro x hx y hy hl hl'
    rw [Function.comp_apply, Function.comp_apply, Q.liveLabels _ (hm x hx) _ (hm y hy)
      ((ht x hx).trans hl) ((ht y hy).trans hl'), R.simulates x hx hl, R.simulates y hy hl']
    constructor
    · exact fun ⟨he, ht⟩ => ⟨he, (R.retains x hx).symm.trans
        ((congrArg (· ∘ R.retain) ht).trans (R.retains y hy))⟩
    · rintro ⟨he, ht⟩
      exact ⟨he, Section4.unary_label_tags ((R.liveLabels x hx y hy hl hl').mpr
        ⟨hRef _ (hMaps x hx hl) _ (hMaps y hy hl') he, ht⟩)⟩
  · exact fun x hx y hy hl hl' =>
      (Q.capLabels _ (hm x hx) _ (hm y hy) ((ht x hx).trans_ne hl)
        ((ht y hy).trans_ne hl')).trans (R.capLabels _ hx _ hy hl hl')

/-- **Lemma 4.31.** Regularizing for a proper step preserves the present pseudo coordinates.
When the pseudo chain regularizes, the new leading term is available in the replay too. -/
private def PaperUnaryReplay.regularize {S : SortedSubstructure M₀} {p r q : ℕ}
    {C : Set Pt[p]} {J : Mask[p]} {pick : Fin r → Fin p} {tag : Fin p} {c : RV0 O}
    {f : Pt[r] → Pt[q]} (pick' : Fin q → Fin (1 + p))
    (hC : MixedPred (J := L) S (fun v t => (v,t) ∈ C))
    (hCi : IsProperInvariant O C) (hCdb : IsDoublyBoundedVF O (Prod.fst '' C))
    (he : ∀ x : Pt[p], readTags pick' (Section4.regularize O x) = f (readTags pick x)) :
    PaperUnaryReplay (S := S) C J pick tag c f := by
  let J' (x : Pt[1 + p]) := J (readTags (Fin.natAdd 1) x)
  have hkeep (x : Pt[p]) : (Section4.regularize O x).2 ∘ Fin.natAdd 1 = x.2 :=
    funext fun i => Fin.append_right _ _ i
  refine ⟨1 + p, 0, Section4.regularize O, J', Fin.natAdd 1, pick',
    .regularize C ⟨hCi, hCdb, hCi.doublyBounded⟩
      (fun x _ => congrArg J (Prod.ext rfl (hkeep x))),
    Section4.mixedPred_image ((hC.comap Sum.inl Sum.inl).and
      Section4.mixedPred_regularize_graph), Section4.IsProperInvariant.regularize hCi hCdb,
    ?_, fun x _ => hkeep x, fun x _ => congrArg J (Prod.ext rfl (hkeep x)),
    fun x _ _ => he x, fun _ _ _ => rfl, ?_, fun _ _ _ _ _ _ => Section4.unaryRegularize_label_iff⟩
  · rwa [image_image]
  · intro x hx y hy hl hl'
    rw [← he x, ← he y, Section4.unaryRegularize_label_iff]
    exact ⟨fun h => ⟨congrArg (readTags pick') (Section4.unaryRegularize_label_iff.mpr h),
      Section4.unary_label_tags h⟩, fun ⟨h, ht⟩ => Section4.unary_label_ext (x := x) (y := y)
        (congrArg (fun z => z.1 0) h) ht⟩

/-- **Lemma 4.31.** The proper lift of a pseudo step on the complement retains the
preceding tags and uses the ordinary translation branch on that complement. -/
private theorem PaperUnaryReplay.step {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {r p : ℕ} {A : Set Pt[r]} {C : Set Pt[p]} {J : Mask[p]}
    (hC : MixedPred (J := L) S (fun v t => (v, t) ∈ C))
    (hCi : IsProperInvariant O C) (hCdb : IsDoublyBoundedVF O (Prod.fst '' C))
    {T : Centripetal O 0 r} (hT : T.Valid .pseudo A) (hdef : CentripetalDefinable S T)
    (pick : Fin r → Fin p) (tag : Fin p) {c : RV0 O} (hc : c ∈ S.carrier .rv)
    (hLive : ∀ x ∈ C, x.2 tag = c → 0 ∈ J x)
    (hMaps : ∀ x ∈ C, x.2 tag = c → readTags pick x ∈ A)
    (hZero : ∀ x ∈ C, x.2 tag = c → (T.lift (readTags pick x)).1 0 ≠ 0) :
    Nonempty (PaperUnaryReplay (S := S) C J pick tag c T.lift) := by
  classical
  let R := PaperUnaryReplay.regularize (pick := pick) (J := J) (tag := tag) (c := c)
    (f := _root_.id) (Fin.natAdd 1 ∘ pick) hC hCi hCdb (fun x =>
      Prod.ext rfl (funext fun j => Fin.append_right _ _ (pick j)))
  have hl (x : Pt[p]) (hx : x ∈ C) (h : (R.map x).2 (R.retain tag) = c) : x.2 tag = c :=
    (congrFun (R.retains x hx) tag).symm.trans h
  have hreg : ∀ x ∈ R.map '' C, x.2 (Fin.castAdd p 0) = rv O (x.1 0) := by
    rintro _ ⟨x, _, rfl⟩
    simp [R, PaperUnaryReplay.regularize, Section4.regularize]
  obtain ⟨U, M, hU, hUd, hUi, hUb, hM⟩ :=
    Section4.paperReplayStep I pts (J := R.mask) R.definable R.proper R.bounded hT hdef _ hreg
      R.pseudo (R.retain tag) hc
      (by rintro _ ⟨x, hx, rfl⟩ h; rw [R.masks x hx]; exact hLive x hx (hl x hx h))
      (by rintro _ ⟨x, hx, rfl⟩ h; rw [R.simulates x hx (hl x hx h)]
          exact hMaps x hx (hl x hx h))
      (by rintro _ ⟨x, hx, rfl⟩ h; rw [R.simulates x hx (hl x hx h)]
          exact hZero x hx (hl x hx h))
  let pick' : Fin (r + 1) → Fin (R.arity + 1) :=
    Fin.lastCases (Fin.last R.arity) (Fin.castSucc ∘ R.pseudo)
  have hs (x : Pt[1 + p]) (hx : x ∈ R.map '' C) (ht : x.2 (R.retain tag) = c) :
      readTags pick' (U.lift x) = T.lift (readTags R.pseudo x) := by
    obtain ⟨y, hy, rfl⟩ := hx
    have hn := hZero y hy (hl y hy ht)
    have he : readTags R.pseudo (R.map y) = readTags pick y := R.simulates y hy (hl y hy ht)
    rw [← he] at hn
    have hnc : ¬ (T.InLocus (readTags R.pseudo (R.map y)) ∧
        (R.map y).1 T.coord = T.focus (readTags R.pseudo (R.map y))) :=
      fun h => hn ((Section4.unaryPseudoLift_center_iff hT h.1).mpr h.2)
    refine Prod.ext ((hM _ (mem_image_of_mem _ hy)).2.2.1 ht) ?_
    rw [Section4.unaryPseudoLift_coordinates hT, ite_eq_right hnc]
    change (U.lift (R.map y)).2 ∘ pick' = _
    rw [(hM _ (mem_image_of_mem _ hy)).2.1]
    apply funext
    refine Fin.lastCases ?_ (fun j => ?_)
    · simp only [Function.comp_apply, pick', Fin.lastCases_last, Fin.snoc_last]
    · simp only [Function.comp_apply, pick', Fin.lastCases_castSucc, Fin.snoc_castSucc]
  have keep (x : Pt[1 + p]) (hx : x ∈ R.map '' C) :
      (U.lift x).2 ∘ Fin.castSucc = x.2 := funext fun j => by
    change (U.lift x).2 j.castSucc = _
    rw [(hM x hx).2.1, Fin.snoc_castSucc]
  have tagEq (x : Pt[1 + p]) (hx : x ∈ R.map '' C) (y : Pt[1 + p]) (hy : y ∈ R.map '' C) :
      (U.lift x).2 = (U.lift y).2 ↔ x.2 = y.2 := by
    refine ⟨fun h => (keep x hx).symm.trans ((congrArg (· ∘ Fin.castSucc) h).trans
      (keep y hy)), fun h => ?_⟩
    rw [(hM x hx).2.1, (hM y hy).2.1, h]
  let Q : PaperUnaryReplay (S := S) (R.map '' C) R.mask R.pseudo (R.retain tag) c T.lift := by
    refine ⟨_, 1, U.lift, M, Fin.castSucc, pick', hU, hUd, hUi, hUb,
      keep, fun x hx => (hM x hx).1, hs, fun x hx => (hM x hx).2.2.2, ?_, ?_⟩
    · intro x hx y hy hxl hyl
      rw [← hs x hx hxl, ← hs y hy hyl]
      exact ⟨fun h => ⟨congrArg (readTags pick') h,
        (tagEq x hx y hy).mp (Section4.unary_label_tags h)⟩,
        fun ⟨h, ht⟩ => Section4.unary_label_ext (x := U.lift x) (y := U.lift y)
          (congrArg (fun z => z.1 0) h) ((tagEq x hx y hy).mpr ht)⟩
    · intro x hx y hy hxl hyl
      simp only [polydiscRVMap, Prod.mk.injEq, (hM x hx).2.2.2 hxl, (hM y hy).2.2.2 hyl]
      exact and_congr_right fun _ => tagEq x hx y hy
  exact ⟨Section4.PaperUnaryReplay.comp R Q hMaps
    (fun _ ha _ hb => Section4.unaryPseudoLift_rv_refines hT ha hb)⟩


/-- **Lemma 4.31.** A first replay transports the input conditions for the remaining steps. -/
private theorem PaperUnaryReplay.extend {S : SortedSubstructure M₀}
    {p r q : ℕ} {C : Set Pt[p]} {J : Mask[p]} {pick : Fin r → Fin p} {tag : Fin p} {c : RV0 O}
    (hLive : ∀ x ∈ C, x.2 tag = c → 0 ∈ J x)
    {d : ℕ} {step : Pt[r] → Pt[d]} {h : Pt[d] → Pt[q]} {D : Set Pt[d]}
      (R : PaperUnaryReplay (S := S) C J pick tag c step)
      (hR : ∀ x ∈ C, x.2 tag = c → step (readTags pick x) ∈ D)
      (hZ : ∀ x ∈ C, x.2 tag = c → (h (step (readTags pick x))).1 0 ≠ 0)
      (ih : (∀ x ∈ R.map '' C, x.2 (R.retain tag) = c → 0 ∈ R.mask x) →
        (∀ x ∈ R.map '' C, x.2 (R.retain tag) = c → readTags R.pseudo x ∈ D) →
        (∀ x ∈ R.map '' C, x.2 (R.retain tag) = c → (h (readTags R.pseudo x)).1 0 ≠ 0) →
        Nonempty (PaperUnaryReplay (S := S) (R.map '' C) R.mask R.pseudo (R.retain tag) c h))
      (hRef : ∀ a ∈ D, ∀ b ∈ D, polydiscRVMap O (h a) = polydiscRVMap O (h b) →
        polydiscRVMap O a = polydiscRVMap O b) :
    Nonempty (PaperUnaryReplay (S := S) C J pick tag c (h ∘ step)) := by
  have ht (x : Pt[p]) (hx : x ∈ C) (he : (R.map x).2 (R.retain tag) = c) :
      x.2 tag = c := (congrFun (R.retains x hx) tag).symm.trans he
  obtain ⟨Q⟩ := ih
    (by rintro _ ⟨x, hx, rfl⟩ h; rw [R.masks x hx]; exact hLive x hx (ht x hx h))
    (by rintro _ ⟨x, hx, rfl⟩ h; rw [R.simulates x hx (ht x hx h)]; exact hR x hx (ht x hx h))
    (by rintro _ ⟨x, hx, rfl⟩ h; rw [R.simulates x hx (ht x hx h)]; exact hZ x hx (ht x hx h))
  exact ⟨Section4.PaperUnaryReplay.comp R Q hR hRef⟩

/-- **Lemma 4.31.** A unary pseudo chain whose complement never reaches zero can be
replayed by descending proper centripetal translations with continuous foci. -/
private theorem UnaryPseudoSequence.paperReplay {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {r q : ℕ} {A : Set Pt[r]} {f : Pt[r] → Pt[q]} (seq : UnaryPseudoSequence S A f)
    {p : ℕ} {C : Set Pt[p]} {J : Mask[p]}
    (hC : MixedPred (J := L) S (fun v t => (v,t) ∈ C))
    (hCi : IsProperInvariant O C) (hCdb : IsDoublyBoundedVF O (Prod.fst '' C))
    (pick : Fin r → Fin p) (tag : Fin p) (c : RV0 O) (hc : c ∈ S.carrier .rv)
    (hLive : ∀ x ∈ C, x.2 tag = c → 0 ∈ J x)
    (hMaps : ∀ x ∈ C, x.2 tag = c → readTags pick x ∈ A)
    (hZero : ∀ x ∈ C, x.2 tag = c → (f (readTags pick x)).1 0 ≠ 0) :
    Nonempty (PaperUnaryReplay (S := S) C J pick tag c f) := by
  induction seq generalizing p with
  | nil => exact ⟨PaperUnaryReplay.id hC hCi hCdb⟩
  | reg tail ih =>
    let R := PaperUnaryReplay.regularize (pick := pick) (J := J) (tag := tag) (c := c)
        (f := Section4.regularize O) (Fin.addCases (Fin.castAdd p) (Fin.natAdd 1 ∘ pick))
        hC hCi hCdb (fun x => Prod.ext rfl (funext (Fin.addCases
          (fun j => by simp [Section4.regularize]) (fun j => by simp [Section4.regularize]))))
    exact Section4.PaperUnaryReplay.extend hLive R
      (fun x hx ht => mem_image_of_mem _ (hMaps x hx ht)) hZero
      (ih (J := R.mask) R.definable R.proper R.bounded R.pseudo (R.retain tag))
      (fun _ ha _ hb => Section4.UnaryPseudoSequence.refinesLabel tail ha hb)
  | step T hT hdef tail ih =>
    obtain ⟨R⟩ := Section4.PaperUnaryReplay.step I pts hC hCi hCdb hT hdef pick tag hc hLive hMaps
      (fun x hx ht hz => hZero x hx ht
        (Section4.UnaryPseudoSequence.preservesZero tail (mem_image_of_mem _ (hMaps x hx ht)) hz))
    exact Section4.PaperUnaryReplay.extend hLive R
      (fun x hx ht => mem_image_of_mem _ (hMaps x hx ht)) hZero
      (ih (J := R.mask) R.definable R.proper R.bounded R.pseudo (R.retain tag))
      (fun _ ha _ hb => Section4.UnaryPseudoSequence.refinesLabel tail ha hb)

end IntegrationTCVF.Section4

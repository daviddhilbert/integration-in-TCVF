module

public import TCVFSection4.PaperSpecialPrepared
import all TCVFSection4.CenterPreparation
import all TCVFSection4.SimultaneousSpecial

/-!
# Lemma 4.31 · Freezing labelled unary discs

A labelled piece that is a disc can be sent to a full RV-disc by one proper
centripetal step. A finite sequence of such steps preserves the label
partition and leaves the field coordinates of the other pieces unchanged.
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
local notation:max "Pt" r:arg => (Fin 1 → K) × (Fin r → RV0 O)
local notation:max "Mask" r:arg => Pt r → Finset (Fin 1)
local notation "Fibre[" x "]" => Set.ofPred (fun y => polydiscRVMap O y = polydiscRVMap O x)

attribute [local instance] Preorder.topology

private theorem unaryFreezeDisc {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F)
    {r : ℕ} {A : Set (Pt r)} {J : Mask r} {p : Pt r} (hp : p ∈ A) {b : K}
    (hb : b ∈ S.carrier .vf) (hb0 : b ≠ 0)
    (hpS : p.1 0 ∈ S.carrier .vf) (htS : ∀ j, p.2 j ∈ S.carrier .rv)
    (hbp : O.valuation b ≤ O.valuation (p.1 0))
    (hdisc : A ∩ Fibre[p] = Section4.unaryDiscAt p (O.valuation b))
    (hA : SpecialKind.Domain O .proper A) (hJ : ∀ x ∈ A ∩ Fibre[p], 0 ∈ J x) :
    ∃ (g : Pt r → Pt ((1 + r) + 1)) (J' : Mask ((1 + r) + 1)),
      IsDescendingSpecialOfLength S .proper
        (fun {_} T B => Section4.Centripetal.FocusContinuousOn T B) 1 A J g J' ∧
      SpecialKind.Domain O .proper (g '' A) ∧
      (∀ x ∈ A, ∀ y ∈ A, polydiscRVMap O (g x) = polydiscRVMap O (g y) ↔
        polydiscRVMap O x = polydiscRVMap O y) ∧
      (∀ x ∈ A, x ∉ Fibre[p] → (g x).1 = x.1 ∧ J' (g x) = J x) ∧
      (∀ x ∈ A, (Fibre[x] ⊆ A ∨ x ∈ Fibre[p]) → Fibre[g x] ⊆ g '' A) ∧
      ∀ x ∈ A, x.1 0 ∈ S.carrier .vf → (∀ j, x.2 j ∈ S.carrier .rv) →
        (g x).1 0 ∈ S.carrier .vf ∧ ∀ j, (g x).2 j ∈ S.carrier .rv := by
  classical
  let R := Section4.regularize O (n := 1) (r := r)
  let p' := R p
  have hbv : O.valuation b ≠ 0 := (map_ne_zero _).mpr hb0
  have hp0 : p.1 0 ≠ 0 := Section4.unary_nonzero_of_bound hbv hbp
  let e := b / p.1 0
  have he : e ∈ S.carrier .vf := Section4.unaryBase_div_mem I.section2.terms hb hpS
  have he0 : e ≠ 0 := div_ne_zero hb0 hp0
  have hmul : p.1 0 * e = b := by simp [e, mul_div_cancel₀, hp0]
  have he1 : O.valuation e ≤ 1 := by
    have hpv : 0 < O.valuation (p.1 0) := zero_lt_iff.mpr ((map_ne_zero _).mpr hp0)
    rw [← mul_le_mul_iff_right₀ hpv, mul_one, ← map_mul, hmul]
    exact hbp
  let T₀ := Section4.unaryProperStep (Fin.castAdd r 0) p' e
  let T : Centripetal O 0 (1 + r) := { T₀ with radiusFocus := fun _ => O.valuation b }
  let g := Section4.unaryProperLift p e
  have hg : g = T.lift ∘ R := by
    funext x
    rfl
  have hloc (x : Pt r) : T.InLocus (R x) ↔ x ∈ Fibre[p] := Section4.unaryRegularize_label_iff
  have hcap (x : Pt r) (hx : x ∈ A) : Section4.unaryCap p e x ↔ x ∈ Fibre[p] := by
    rw [Section4.unaryCap_mem_disc, hmul, ← hdisc, mem_inter_iff]
    exact and_iff_right hx
  have hcol (x : Pt r) (hx : x ∈ A) : T.Collapsed (R x) ↔ x ∈ Fibre[p] :=
    (Section4.unaryProperLift_collapsed_iff hp0 he0 he1).trans (hcap x hx)
  have hdR : SpecialKind.Domain O .proper (R '' A) := Section4.SpecialKind.Domain.regularize hA
  have hd' : R '' A ∩ Fibre[p'] = Section4.unaryDiscAt p' (O.valuation b) := by
    rw [← Section4.unaryRegularize_disc hbv hbp, ← hdisc]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hl⟩
      exact ⟨x, ⟨hx, (hloc x).1 hl⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hl⟩, rfl⟩
      exact ⟨mem_image_of_mem R hx, (hloc x).2 hl⟩
  have hT : T.Valid .proper (R '' A) := by
    refine
      { regular := ?_
        locus_subset := singleton_subset_iff.mpr (mem_image_of_mem _ (mem_image_of_mem R hp))
        focus_update := fun _ _ => rfl
        focus_rv := fun _ _ hl => (Section4.unary_label_vf hl).symm
        invariant := ?_
        covariant := fun _ _ _ _ _ _ _ _ => Section4.sameClass_refl _ _
        aperture_le := he1
        aperture_radius := ?_
        center_value := unsignedValue_rv O e
        liftPoint_rv := rfl
        kind_spec := ⟨(map_ne_zero _).mpr he0,
          fun _ _ => ⟨(map_ne_zero _).mpr hp0, hbv⟩, hdR.1, hdR.2.1⟩ }
    · rintro _ ⟨x, _, rfl⟩
      exact Fin.append_left (rv O ∘ x.1) x.2 0
    · rintro _ (rfl : _ = polydiscRVMap O p')
      have hf (v : Fin 1 → K) :
          (v, p'.2) ∈ R '' A ∩ Fibre[p'] ↔ O.valuation (v 0 - p.1 0) < O.valuation b := by
        rw [hd', Section4.unaryDiscAt_mem]
        exact ⟨And.right, fun h => ⟨rfl, h⟩⟩
      simp only [T, T₀, Section4.unaryProperStep, Fin.fin_one_eq_zero, ite_true]
      refine (Section4.isInvariant_const_iff hbv).mpr fun a ha w hw => ?_
      have hac := (hf a).1 ⟨ha.1, Prod.ext ha.2 rfl⟩
      have hwa : O.valuation (w 0 - a 0) < O.valuation b := hw 0
      have hwc := (Section4.SameClass.trans (Or.inl hwa) (Or.inl hac))
      obtain ⟨hwA, hwF⟩ := (hf w).2 ((Section4.sameClass_iff hbv).mp hwc)
      exact ⟨hwA, congrArg Prod.fst hwF⟩
    · rintro _ (rfl : _ = polydiscRVMap O p')
      change unsignedValue O (rv O (p.1 0)) * O.valuation e ≤ O.valuation b
      rw [unsignedValue_rv, ← map_mul, hmul]
  have hd₀ := Section4.unaryProperStep_definable (lead := Fin.castAdd r 0) (p := p') hpS
    (Section4.unary_regularize_base hpS htS) he
  have hd : CentripetalDefinable S T :=
    ⟨hd₀.locus, hd₀.focus, hd₀.radiusOther,
      Section4.mixedPred_centerStep_radius hd₀.locus hb, hd₀.center, hd₀.liftPoint⟩
  have hinj : InjOn g A := hg.symm ▸
    (Section4.Centripetal.lift_injOn _ hT).comp
      (Section4.regularize_injective (O := O)).injOn (mapsTo_image _ _)
  let J₀ (x : Pt (1 + r)) := J (x.1, fun j => x.2 (Fin.natAdd 1 j))
  have hJ₀ (x : Pt r) : J₀ (R x) = J x :=
    congrArg J (Prod.ext rfl (funext fun j => Fin.append_right _ _ j))
  let J' (z : Pt ((1 + r) + 1)) : Finset (Fin 1) :=
    let x := Function.invFunOn g A z
    if x ∈ Fibre[p] then ∅ else J x
  have hmask (x : Pt r) (hx : x ∈ A) :
      J' (g x) = if x ∈ Fibre[p] then ∅ else J x := by
    simp only [J', hinj.leftInvOn_invFunOn hx]
  have hG : IsDescendingSpecialOfLength S .proper
      (fun {_} T B => Section4.Centripetal.FocusContinuousOn T B) 1 A J g J' := by
    rw [hg]
    refine .comp (.regularize A hA (J' := J₀) (fun x _ => hJ₀ x))
      (.centripetal _ T hT hd hdR (fun _ => continuousOn_const)
        ⟨?_, fun _ _ _ _ _ _ _ => rfl⟩ ?_)
    · rintro _ ⟨x, hx, rfl⟩ hl
      exact (hJ₀ x).symm ▸ hJ x ⟨hx, (hloc x).1 hl⟩
    · rintro _ ⟨x, hx, rfl⟩
      change J' ((T.lift ∘ R) x) = _
      rw [← hg, hmask x hx, hJ₀ x, propext (hcol x hx)]
      by_cases hl : x ∈ Fibre[p]
      · rw [ite_eq_left hl, ite_eq_left hl]
        symm
        change (J x).erase 0 = ∅
        exact Finset.eq_empty_iff_forall_notMem.mpr fun i => by
          simp [Fin.fin_one_eq_zero i]
      · simp [hl]
  have hLabels (x : Pt r) (hx : x ∈ A) (y : Pt r) (hy : y ∈ A) :
      polydiscRVMap O (g x) = polydiscRVMap O (g y) ↔
        polydiscRVMap O x = polydiscRVMap O y := by
    rw [Section4.unaryProperLift_label_iff hp0 he0 he1, hcap x hx, hcap y hy]
    exact ⟨And.left, fun h =>
      ⟨h, by simp only [mem_ofPred_eq, h], fun hl hn => (hn hl).elim⟩⟩
  have hField (x : Pt r) (hx : x ∈ A) (hl : x ∉ Fibre[p]) : (g x).1 = x.1 := by
    change polydiscRVMap O x ≠ polydiscRVMap O p at hl
    exact Section4.unaryExt (by simp only [g, Section4.unaryProperLift_outside hp0 he0 he1
      (mt (hcap x hx).mp hl), ite_eq_right hl, sub_zero])
  have hBounds := Section4.Centripetal.isProperInvariant_lift_image I hT hd
  have hProper : SpecialKind.Domain O .proper (g '' A) := by
    rw [hg, image_comp]
    exact ⟨hBounds.1, hBounds.2, hBounds.1.doublyBounded⟩
  have hClosed : Fibre[g p] ⊆ g '' A := by
    have hShift {z : Pt r} (hc : T.Collapsed (R z)) :
        (g z).1 0 = z.1 0 - p.1 0 * (1 - e) := by
      rw [hg]
      change (Function.update z.1 0 (z.1 0 - (if T.Collapsed (R z) then p.1 0 * (1 - e)
        else if T.InLocus (R z) then p.1 0 else 0))) 0 = _
      rw [Function.update_self, ite_eq_left hc]
    have hTranslation (a : K) (ha : a ∈ openDisc O (p.1 0) (O.valuation b)) :
        g ((fun _ => a), p.2) = ((fun _ => (g p).1 0 + (a - p.1 0)), (g p).2) := by
      let y : Pt r := ((fun _ => a), p.2)
      have hmem : y ∈ A ∩ Fibre[p] := hdisc ▸ Section4.unaryDiscAt_mem.mpr ⟨rfl, ha⟩
      have hY : T.Collapsed (R y) := (hcol y hmem.1).2 hmem.2
      have hP : T.Collapsed (R p) := (hcol p hp).2 rfl
      have ht : (g y).2 = (g p).2 := Section4.unary_label_tags ((hLabels y hmem.1 p hp).2 hmem.2)
      refine Section4.unaryProd_ext ?_ ht
      change (g y).1 0 = _
      rw [hShift hY, hShift hP]
      dsimp only [y]
      ring
    have hpG : (g p).1 0 = b := by
      have hP := (hcol p hp).2 (show p ∈ Fibre[p] from rfl)
      rw [hShift hP, show p.1 0 - p.1 0 * (1 - e) = p.1 0 * e by ring, hmul]
    have hFull : Fibre[g p] = Section4.unaryDiscAt (g p) (O.valuation b) := by
      ext z
      rw [Section4.unaryDiscAt_mem, ← hpG, ← rv_eq_rv_iff_valuation O (hpG.symm ▸ hb0)]
      exact ⟨fun h => ⟨Section4.unary_label_tags h, Section4.unary_label_vf h⟩,
        fun h => Section4.unary_label_ext h.2 h.1⟩
    rw [hFull, ← Section4.imageUnaryDiscOfTranslation hTranslation, ← hdisc]
    exact image_mono inter_subset_left
  refine ⟨g, J', hG, hProper, hLabels, fun x hx hl =>
    ⟨hField x hx hl, (hmask x hx).trans (ite_eq_right hl)⟩, ?_,
    fun x _ hx ht => Section4.unaryProperLift_base_mem I.section2.terms hpS he hx ht⟩
  intro x hx hfull z hz
  by_cases hl : x ∈ Fibre[p]
  · exact hClosed (hz.trans ((hLabels x hx p hp).2 hl))
  · let y : Pt r := (z.1, x.2)
    have hxy : y ∈ Fibre[x] := Section4.unary_label_ext (by
      rw [← hField x hx hl]
      exact Section4.unary_label_vf hz) rfl
    have hy : y ∈ A := (hfull.resolve_right hl) hxy
    have hyl : y ∉ Fibre[p] := fun h => hl (hxy.symm.trans h)
    exact ⟨y, hy, Prod.ext (hField y hy hyl)
      (Section4.unary_label_tags (((hLabels y hy x hx).2 hxy).trans hz.symm))⟩

/-- **Lemma 4.31.** A finite family of separate labelled discs can be collapsed while
preserving the label partition, the existing full fibres, and all other field coordinates. -/
private theorem unaryFreezeDiscs {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F)
    {r : ℕ} {A : Set (Pt r)} {J : Mask r}
    (hA : SpecialKind.Domain O .proper A) {ι : Type u} (U : Finset ι)
    (p : ι → Pt r) (b : ι → K)
    (hp : ∀ i ∈ U, p i ∈ A)
    (hb : ∀ i ∈ U, b i ∈ S.carrier .vf ∧ b i ≠ 0)
    (hbase : ∀ i ∈ U, (p i).1 0 ∈ S.carrier .vf ∧ ∀ j, (p i).2 j ∈ S.carrier .rv)
    (hbp : ∀ i ∈ U, O.valuation (b i) ≤ O.valuation ((p i).1 0))
    (hdisc : ∀ i ∈ U, A ∩ Fibre[p i] = Section4.unaryDiscAt (p i) (O.valuation (b i)))
    (hsep : InjOn (polydiscRVMap O ∘ p) (↑U : Set ι))
    (hJ : ∀ i ∈ U, ∀ x ∈ A ∩ Fibre[p i], 0 ∈ J x) :
    ∃ (s m : ℕ) (g : Pt r → Pt s) (J' : Mask s),
      IsDescendingSpecialOfLength S .proper
        (fun {_} T B => Section4.Centripetal.FocusContinuousOn T B) m A J g J' ∧
      SpecialKind.Domain O .proper (g '' A) ∧
      (∀ x ∈ A, ∀ y ∈ A, polydiscRVMap O (g x) = polydiscRVMap O (g y) ↔
        polydiscRVMap O x = polydiscRVMap O y) ∧
      (∀ x ∈ A, (∀ i ∈ U, x ∉ Fibre[p i]) → (g x).1 = x.1 ∧ J' (g x) = J x) ∧
      (∀ x ∈ A, (Fibre[x] ⊆ A ∨ ∃ i ∈ U, x ∈ Fibre[p i]) →
        Fibre[g x] ⊆ g '' A) ∧
      ∀ x ∈ A, x.1 0 ∈ S.carrier .vf → (∀ j, x.2 j ∈ S.carrier .rv) →
        (g x).1 0 ∈ S.carrier .vf ∧ ∀ j, (g x).2 j ∈ S.carrier .rv := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨r, 0, id, J, .id A hA (fun _ _ => rfl), (image_id (s := A)).symm ▸ hA,
      fun _ _ _ _ => Iff.rfl, fun _ _ _ => ⟨rfl, rfl⟩,
      fun x _ hf => (image_id (s := A)).symm ▸ hf.resolve_right (by simp),
      fun _ _ hv ht => ⟨hv, ht⟩⟩
  | @insert i W hi ih =>
    have hW : W ⊆ insert i W := Finset.subset_insert _ _
    have hii := Finset.mem_insert_self i W
    obtain ⟨s, m, g, Jg, hg, hAg, hl, hoff, hfull, hBg⟩ := ih
      (fun j hj => hp j (hW hj)) (fun j hj => hb j (hW hj))
      (fun j hj => hbase j (hW hj)) (fun j hj => hbp j (hW hj))
      (fun j hj => hdisc j (hW hj)) (hsep.mono (Finset.coe_subset.mpr hW))
      (fun j hj => hJ j (hW hj))
    have hmiss {x : Pt r} (hx : x ∈ Fibre[p i]) : ∀ j ∈ W, x ∉ Fibre[p j] :=
      fun j hj h => hi (hsep hii (hW hj) (hx.symm.trans h) ▸ hj)
    have hsame := fun x (hx : x ∈ A) (h : x ∈ Fibre[p i]) => hoff x hx (hmiss h)
    have hpG := mem_image_of_mem g (hp i hii)
    have hdiscG : g '' A ∩ Fibre[g (p i)] =
        Section4.unaryDiscAt (g (p i)) (O.valuation (b i)) := by
      have hTrans (a : K) (ha : a ∈ openDisc O ((p i).1 0) (O.valuation (b i))) :
          g ((fun _ => a), (p i).2) =
            ((fun _ => (g (p i)).1 0 + (a - (p i).1 0)), (g (p i)).2) := by
        let x : Pt r := ((fun _ => a), (p i).2)
        have hx : x ∈ A ∩ Fibre[p i] :=
          hdisc i hii ▸ Section4.unaryDiscAt_mem.mpr ⟨rfl, ha⟩
        have ht : (g x).2 = (g (p i)).2 :=
          Section4.unary_label_tags ((hl x hx.1 (p i) (hp i hii)).2 hx.2)
        refine Section4.unaryProd_ext ?_ ht
        rw [(hsame x hx.1 hx.2).1, (hsame (p i) (hp i hii) rfl).1, add_sub_cancel]
      rw [← Section4.imageUnaryDiscOfTranslation hTrans, ← hdisc i hii]
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, h⟩
        exact ⟨x, ⟨hx, (hl x hx (p i) (hp i hii)).1 h⟩, rfl⟩
      · rintro ⟨x, ⟨hx, he⟩, rfl⟩
        exact ⟨mem_image_of_mem _ hx, (hl x hx (p i) (hp i hii)).2 he⟩
    obtain ⟨h, Jh, hh, hAh, hhl, hhoff, hhfull, hBh⟩ := Section4.unaryFreezeDisc (J := Jg) I hpG
      (hb i hii).1 (hb i hii).2 (hBg _ (hp i hii) (hbase i hii).1 (hbase i hii).2).1
      (hBg _ (hp i hii) (hbase i hii).1 (hbase i hii).2).2
      (show O.valuation (b i) ≤ O.valuation ((g (p i)).1 0) by
        rw [(hsame (p i) (hp i hii) rfl).1]; exact hbp i hii)
      hdiscG hAg (by
        rintro _ ⟨⟨x, hx, rfl⟩, hlx⟩
        have hx' := (hl x hx (p i) (hp i hii)).1 hlx
        rw [(hsame x hx hx').2]
        exact hJ i hii x ⟨hx, hx'⟩)
    refine ⟨_, m + 1, h ∘ g, Jh, .comp hg hh, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [image_comp]
    · intro x hx y hy
      exact (hhl _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)).trans (hl x hx y hy)
    · intro x hx hxU
      obtain ⟨hxf, hxJ⟩ := hoff x hx (fun j hj => hxU j (hW hj))
      obtain ⟨hxf', hxJ'⟩ := hhoff _ (mem_image_of_mem _ hx) (fun h =>
        hxU i hii ((hl x hx (p i) (hp i hii)).1 h))
      exact ⟨hxf'.trans hxf, hxJ'.trans hxJ⟩
    · intro x hx hf
      rw [image_comp]
      refine hhfull _ (mem_image_of_mem _ hx) ?_
      rcases hf with hf | ⟨j, hj, hjx⟩
      · exact Or.inl (hfull x hx (Or.inl hf))
      rcases Finset.mem_insert.mp hj with hj | hjW
      · exact Or.inr ((hl x hx (p i) (hp i hii)).2 (hj ▸ hjx))
      · exact Or.inl (hfull x hx (Or.inr ⟨j, hjW, hjx⟩))
    · intro x hx hv ht
      exact hBh _ (mem_image_of_mem _ hx) (hBg x hx hv ht).1 (hBg x hx hv ht).2

end IntegrationTCVF.Section4

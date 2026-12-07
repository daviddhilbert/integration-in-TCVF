module

public import TCVFSection4.Lemma431PaperTerminal
public import TCVFSection4.Lemma431PaperPartition
public import TCVFSection4.Lemma431PaperReplay
public import TCVFSection4.Lemma431PaperFreeze

import all TCVFSection4.SimultaneousSpecial
import all TCVFSection4.Lemma431PaperTerminal
import all TCVFSection4.Lemma431PaperPartition
import all TCVFSection4.Lemma431PaperReplay
import all TCVFSection4.Lemma431PaperFreeze

/-!
# Proper preparation of a matched partition in Lemma 4.31

On the complement of the matched discs the proper chain retains the field coordinates
and labels of the pseudo image. Each matched disc contributes one whole RV-polydisc.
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
local notation "readTags" => (fun pick x => (Prod.fst x, Prod.snd x ∘ pick))
local notation "Fibre[" x "]" => Set.ofPred (fun y => polydiscRVMap O y = polydiscRVMap O x)

attribute [local instance] Preorder.topology

/-- Lemma 4.31. A unary map that has the same field coordinate and label classes as a
preparation with pullback image also has pullback image. -/
private theorem unary_simulated_pullback {_S : SortedSubstructure M₀}
    {r q s : ℕ} {A : Set (Pt r)} {f : Pt r → Pt q} {g : Pt r → Pt s}
    (hpb : rvHull O (f '' A) = f '' A)
    (hfield : ∀ x ∈ A, (g x).1 = (f x).1)
    (hlabel : ∀ x ∈ A, ∀ y ∈ A, polydiscRVMap O (g x) = polydiscRVMap O (g y) ↔
      polydiscRVMap O (f x) = polydiscRVMap O (f y)) :
    rvHull O (g '' A) = g '' A := by
  refine subset_antisymm ?_ (subset_rvHull _ _)
  rintro z ⟨_, ⟨x, hx, rfl⟩, he⟩
  let w := (z.1, (f x).2)
  have hrv : rv O ∘ (f x).1 = rv O ∘ z.1 := hfield x hx ▸ congrArg Prod.fst he
  have hfw : polydiscRVMap O (f x) = polydiscRVMap O w := Prod.ext hrv rfl
  have hw : w ∈ f '' A := hpb ▸ ⟨f x, mem_image_of_mem _ hx, hfw⟩
  obtain ⟨y, hy, ey⟩ := hw
  have hxy : polydiscRVMap O (g x) = polydiscRVMap O (g y) := by
    apply (hlabel x hx y hy).mpr
    exact ey.symm ▸ hfw
  exact ⟨y, hy, Prod.ext ((hfield y hy).trans (congrArg Prod.fst ey))
    (Section4.unary_label_tags (hxy.symm.trans he))⟩

open Classical in
/-- Lemma 4.31. A guarded family at the terminal zero seeds yields a proper special
covariant preparation, with each matched disc contributing one label and with the
complement labelled by the pseudo preparation. -/
private theorem preparePaperCapPartition {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {r q : ℕ} {A : Set (Pt r)} {f : Pt r → Pt q} (seq : UnaryPseudoSequence S A f)
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) (hAi : IsProperInvariant O A)
    {ι : Type u} [Finite ι] (C : UnaryCapFamily (S := S) A ι)
    (hbase : ∀ i, (C.seed i).val.1 0 ∈ S.carrier .vf ∧
      ∀ j, (C.seed i).val.2 j ∈ S.carrier .rv)
    (hCaps : ∀ i, Subtype.val '' {x : A | C.key x = some i} =
      unaryDiscAt (C.seed i).val (O.valuation (C.radiusPoint i)))
    (hpull : rvHull O (f '' A) = f '' A) (hzero : ∀ i, (f (C.seed i).val).1 0 = 0)
    (hseeds : ∀ x : A, (f x.val).1 0 = 0 → ∃ i, C.seed i = x)
    (hguard : ∀ i a, a ∈ seq.prefixFields (C.seed i).val → a ≠ 0 →
      O.valuation (C.radiusPoint i) ≤ O.valuation a) :
    ∃ (p : ℕ) (T : Pt r → Pt p),
      IsPaperProperSpecialCovariant S
        (fun {_} U B => Section4.Centripetal.FocusContinuousOn U B) A T ∧
      SpecialKind.Domain O .proper (T '' A) ∧ rvHull O (T '' A) = T '' A ∧
      FreezesCaps (polydiscRVMap O ∘ f ∘ Subtype.val)
        (polydiscRVMap O ∘ T ∘ Subtype.val) C.key (range some) := by
  have hF := I.section2.terms
  have havoid (x : A) (hx : C.key x = none) : (f x.val).1 0 ≠ 0 := by
    intro h
    obtain ⟨i, rfl⟩ := hseeds x h
    exact Option.some_ne_none i ((C.seed_key i).symm.trans hx)
  obtain ⟨D⟩ := Section4.PaperUnaryCapPartition.exists hF pts hA hAi C hbase hCaps
    (fun x hx hk => havoid x hk (Section4.UnaryPseudoSequence.preservesZero seq x.property hx))
  let pre := Section4.partitionPreparation D.prep
  let B := pre '' A
  let pos := Fin.last (r + 1)
  let pick : Fin r → Fin (r + 1 + 1) := fun i => (Fin.castAdd 1 i).castSucc
  have hpre (x : A) : pre x.val ∈ B := mem_image_of_mem _ x.property
  have htag (x : A) : (pre x.val).2 pos = D.tag (C.key x) :=
    Section4.PaperUnaryCapPartition.piece_tag D x
  have hchoose (x : A) : (pre x.val).2 pos = D.tag none ↔ C.key x = none :=
    ⟨fun h => Section4.PaperUnaryCapPartition.tag_injective D ((htag x).symm.trans h),
      fun h => (htag x).trans (congrArg D.tag h)⟩
  have hlive (x : A) (hx : C.key x = none) :=
    Section4.PaperUnaryCapPartition.prepared_live D x hx (D.complement_live x hx)
  have hread (x : A) (hx : C.key x = none) : readTags pick (pre x.val) = x.val := by
    change readTags pick (Section4.partitionPreparation D.prep x.val) = x.val
    rw [(hlive x hx).1]
    exact Prod.ext rfl (funext fun i => by simp [pick])
  have hpreGraph := Section4.mixedPred_partitionPreparation_graph hF D.prep
  obtain ⟨hBi, hBdb⟩ := Section4.partitionPreparation_image_bounds D.prep
  obtain ⟨R⟩ := Section4.UnaryPseudoSequence.paperReplay I pts seq
    (J := Section4.partitionPreparationMask D.prep)
    (Section4.mixedPred_image hpreGraph) hBi hBdb pick pos (D.tag none)
    (Section4.PaperUnaryCapPartition.tag_mem hF D none)
    (by rintro _ ⟨x, hx, rfl⟩ h
        rw [(hlive ⟨x, hx⟩ ((hchoose ⟨x, hx⟩).mp h)).2]
        exact Finset.mem_univ _)
    (by rintro _ ⟨x, hx, rfl⟩ h
        exact hread ⟨x, hx⟩ ((hchoose ⟨x, hx⟩).mp h) ▸ hx)
    (by rintro _ ⟨x, hx, rfl⟩ h
        rw [hread ⟨x, hx⟩ ((hchoose ⟨x, hx⟩).mp h)]
        exact havoid ⟨x, hx⟩ ((hchoose ⟨x, hx⟩).mp h))
  let g := R.map ∘ pre
  have hgB (x : A) : g x.val ∈ R.map '' B := mem_image_of_mem _ (hpre x)
  have hgimg : g '' A = R.map '' B := image_comp _ _ _
  have hpiece (x : A) : (g x.val).2 (R.retain pos) = D.tag (C.key x) :=
    (congrFun (R.retains _ (hpre x)) pos).trans (htag x)
  have hsep (x y : A) (he : polydiscRVMap O (g x.val) = polydiscRVMap O (g y.val)) :
      C.key x = C.key y :=
    Section4.PaperUnaryCapPartition.tag_injective D
      ((hpiece x).symm.trans ((congrFun (Section4.unary_label_tags he) _).trans (hpiece y)))
  have hlab (x y : A) (hx : C.key x = none) (hy : C.key y = none) :
      polydiscRVMap O (g x.val) = polydiscRVMap O (g y.val) ↔
      polydiscRVMap O (f x.val) = polydiscRVMap O (f y.val) := by
    change polydiscRVMap O (R.map (pre x.val)) =
      polydiscRVMap O (R.map (pre y.val)) ↔ _
    rw [R.liveLabels _ (hpre x) _ (hpre y) ((hchoose x).mpr hx) ((hchoose y).mpr hy),
      hread x hx, hread y hy]
    apply and_iff_left_of_imp
    intro he
    have ht := Section4.unary_label_tags
      (Section4.UnaryPseudoSequence.refinesLabel seq x.property y.property he)
    change (Section4.partitionPreparation D.prep x.val).2 =
      (Section4.partitionPreparation D.prep y.val).2
    rw [(hlive x hx).1, (hlive y hy).1, ht]
  have hcomp : let D₀ := Subtype.val '' {x : A | C.key x = none}
      rvHull O (g '' D₀) = g '' D₀ := by
    apply unary_simulated_pullback (_S := S)
      (Section4.UnaryPseudoSequence.complement_pullback seq C hpull hCaps hzero hguard)
    · rintro _ ⟨x, hx, rfl⟩
      have he := R.simulates _ (hpre x) ((hchoose x).mpr hx)
      rw [hread x hx] at he
      exact congrArg Prod.fst he
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact hlab x y hx hy
  let p (i : ι) := g (C.seed i).val
  let b := C.radiusPoint
  have hfix (x : A) (hx : C.key x ≠ none) : (g x.val).1 = (pre x.val).1 :=
    R.fixed _ (hpre x) (fun ht => hx ((hchoose x).mp ht))
  have hseedFix (i : ι) := hfix (C.seed i) (fun hk =>
    Option.some_ne_none i ((C.seed_key i).symm.trans hk))
  have hprep (i : ι) : O.valuation (b i) ≤ O.valuation ((pre (C.seed i).val).1 0) := by
    dsimp only [pre]
    by_cases hz : (C.seed i).val.1 0 = 0
    · have hz' : O.valuation ((C.seed i).val.1 0) < O.valuation (b i) := by
        rw [hz, map_zero]
        exact zero_lt_iff.mpr ((map_ne_zero _).mpr (C.radius_ne i))
      rw [(Section4.PaperUnaryCapPartition.prepared_collapsed D (C.seed i)
        (C.seed_key i) hz').1]
      simp [hz, b]
    · have hle := hguard i _ (Section4.UnaryPseudoSequence.mem_prefixFields seq _) hz
      rw [(Section4.PaperUnaryCapPartition.prepared_live D (C.seed i)
        (C.seed_key i) ((D.capPoint i).symm ▸ hle)).1]
      exact hle
  have hcapLbl (x : A) (i : ι) :
      polydiscRVMap O (g x.val) = polydiscRVMap O (p i) ↔ C.key x = some i := by
    refine ⟨fun h => (hsep x (C.seed i) h).trans (C.seed_key i), fun hx => ?_⟩
    have hc := Section4.PaperUnaryCapPartition.cap_image D hCaps i
    have hd := hc ▸ mem_image_of_mem pre (mem_image_of_mem Subtype.val hx)
    apply (R.capLabels _ (hpre x) _ (hpre (C.seed i)) ?_ ?_).2
      ((Section4.unaryDiscAt_label
        (Section4.unary_nonzero_of_bound ((map_ne_zero _).mpr (C.radius_ne i)) (hprep i))
        (hprep i)).mp hd).1
    · exact fun h => Option.some_ne_none i (hx.symm.trans ((hchoose x).mp h))
    · exact fun h => Option.some_ne_none i
        ((C.seed_key i).symm.trans ((hchoose (C.seed i)).mp h))
  have hfib (i : ι) : (R.map '' B) ∩ Fibre[p i] = unaryDiscAt (p i) (O.valuation (b i)) := by
    have hi : (R.map '' B) ∩ Fibre[p i] =
        g '' (Subtype.val '' {x : A | C.key x = some i}) := by
      rw [← hgimg]
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hl⟩
        exact ⟨x, ⟨⟨x, hx⟩, (hcapLbl ⟨x, hx⟩ i).mp hl, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨mem_image_of_mem _ x.property, (hcapLbl x i).mpr hx⟩
    rw [hi, show g = R.map ∘ pre from rfl, image_comp,
      Section4.PaperUnaryCapPartition.cap_image D hCaps i]
    apply Section4.imageUnaryDiscOfTranslation
    intro a ha
    have hm : ((fun _ : Fin 1 => a), (pre (C.seed i).val).2) ∈
        unaryDiscAt (pre (C.seed i).val) (O.valuation (b i)) :=
      Section4.unaryDiscAt_mem.mpr ⟨rfl, ha⟩
    rw [← Section4.PaperUnaryCapPartition.cap_image D hCaps i] at hm
    obtain ⟨_, ⟨x, hx, rfl⟩, ex⟩ := hm
    change C.key x = some i at hx
    rw [← ex]
    have ht : (R.map (pre x.val)).2 = (p i).2 :=
      Section4.unary_label_tags ((hcapLbl x i).mpr hx)
    refine Section4.unaryProd_ext ?_ ht
    change (g x.val).1 0 = (g (C.seed i).val).1 0 + (a - (pre (C.seed i).val).1 0)
    rw [hfix x (fun h => Option.some_ne_none i (hx.symm.trans h)), hseedFix i, add_sub_cancel]
    exact congrArg (fun z : Pt (r + 1 + 1) => z.1 0) ex
  let _ : Fintype ι := Fintype.ofFinite ι
  let U : Finset ι := Finset.univ.filter (fun i => (C.seed i).val.1 0 ≠ 0)
  have hgp : MixedPred (J := L) S (GraphOn A g) := Section4.mixedPred_graph_comp hpreGraph
    (Section4.IsSpecialCovariant.mixedPred_graph hF
      ⟨_, Section4.IsDescendingSpecialOfLength.toOfLength R.descends⟩
      (Section4.mixedPred_image hpreGraph))
  obtain ⟨s, _, G, _, hG, hGdom, hGlab, _, hGfull, _⟩ :=
    Section4.unaryFreezeDiscs I (J := R.mask) ⟨R.proper, R.bounded, R.proper.doublyBounded⟩ U p b
      (fun i _ => hgB (C.seed i)) (fun i _ => ⟨C.radius_mem i, C.radius_ne i⟩)
      (fun i _ => Section4.unaryBasePoint_image_mem pts hgp (C.seed i).property
        (hbase i).1 (hbase i).2)
      (fun i _ => hseedFix i ▸ hprep i) (fun i _ => hfib i)
      (fun i _ j _ he => Option.some.inj ((C.seed_key i).symm.trans
        ((hsep (C.seed i) (C.seed j) he).trans (C.seed_key j))))
      (by
        rintro i hi _ ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hl⟩
        have hxC := (hcapLbl ⟨x, hx⟩ i).mp hl
        have hd := (hCaps i) ▸ mem_image_of_mem Subtype.val hxC
        have hn := (Finset.mem_filter.mp hi).2
        have hb := hguard i _ (Section4.UnaryPseudoSequence.mem_prefixFields seq _) hn
        have hval := congrArg (unsignedValue O) (Section4.unary_label_vf
          ((Section4.unaryDiscAt_label hn hb).mp hd).1)
        simp only [unsignedValue_rv] at hval
        change 0 ∈ R.mask (R.map (pre x))
        rw [R.masks _ (hpre ⟨x, hx⟩),
          (Section4.PaperUnaryCapPartition.prepared_live D ⟨x, hx⟩ hxC
            ((D.capPoint i).symm ▸ hval.symm ▸ hb)).2]
        exact Finset.mem_univ _)
  let T := G ∘ g
  have hTimg : T '' A = G '' (R.map '' B) := (image_comp _ _ _).trans (congrArg _ hgimg)
  refine ⟨s, T, .prepared D.prep (.comp R.descends hG) (fun _ _ => rfl),
    hTimg.symm ▸ hGdom, ?_, ?_⟩
  · refine subset_antisymm ?_ (subset_rvHull _ _)
    rintro z ⟨_, ⟨x, hx, rfl⟩, he⟩
    let a : A := ⟨x, hx⟩
    apply hTimg.symm ▸ hGfull _ (hgB a) ?_ he.symm
    cases hk : C.key a with
    | none =>
      left
      intro y hy
      have hm : y ∈ rvHull O (g '' (Subtype.val '' {x : A | C.key x = none})) :=
        ⟨g a.val, mem_image_of_mem _ (mem_image_of_mem Subtype.val hk), hy.symm⟩
      obtain ⟨_, ⟨w, _, rfl⟩, hw⟩ := hcomp ▸ hm
      exact hw ▸ hgB w
    | some i =>
      have hl := (hcapLbl a i).mpr hk
      by_cases hz : (C.seed i).val.1 0 = 0
      · left
        intro y hy
        have hz' : O.valuation ((C.seed i).val.1 0) < O.valuation (b i) := by
          rw [hz, map_zero]
          exact zero_lt_iff.mpr ((map_ne_zero _).mpr (C.radius_ne i))
        have heq : (p i).1 0 = b i := by
          rw [show (p i).1 = (pre (C.seed i).val).1 from hseedFix i]
          dsimp only [pre]
          rw [(Section4.PaperUnaryCapPartition.prepared_collapsed D (C.seed i)
              (C.seed_key i) hz').1]
          simp [hz, b]
        have hp0 : (p i).1 0 ≠ 0 := heq.symm ▸ C.radius_ne i
        have hdist := (rv_eq_rv_iff_valuation O hp0).mp
          (Section4.unary_label_vf (hy.trans hl))
        have hd : y ∈ unaryDiscAt (p i) (O.valuation (b i)) :=
          Section4.unaryDiscAt_mem.mpr
            ⟨Section4.unary_label_tags (hy.trans hl), by rwa [← heq]⟩
        exact ((hfib i).symm ▸ hd).1
      · exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, hl⟩
  · intro x y
    change polydiscRVMap O (G (g x.val)) = polydiscRVMap O (G (g y.val)) ↔ _
    rw [hGlab _ (hgB x) _ (hgB y)]
    cases hx : C.key x with
    | none =>
      cases hy : C.key y with
      | none => simpa [hx, hy] using hlab x y hx hy
      | some j =>
        have hn : polydiscRVMap O (g x.val) ≠ polydiscRVMap O (g y.val) := fun he =>
          Option.some_ne_none j (hy.symm.trans ((hsep x y he).symm.trans hx))
        simp [hn]
    | some i =>
      have hy (h : C.key y = some i) := (hcapLbl y i).mpr h
      simpa [hx] using (show polydiscRVMap O (g x.val) = polydiscRVMap O (g y.val) ↔
        some i = C.key y from
        ⟨fun he => hx.symm.trans (hsep x y he),
          fun he => ((hcapLbl x i).mpr hx).trans (hy he.symm).symm⟩)

end IntegrationTCVF.Section4

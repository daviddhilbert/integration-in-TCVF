module

public import TCVFSection4.Proposition413Paper
public import TCVFSection4.Remark412Paper
public import TCVFSection4.DiamondPreparation

import all TCVFSection4.DiamondPreparation
import all TCVFSection4.PaperSpecialPrepared
import all TCVFSection4.PaperCovarianceUniform
import all TCVFSection4.RelativeProperSpecial
import all TCVFSection4.Remark412Paper

/-!
# Lemma 4.18 with paper special covariance

One map on the RV-hull of the volume-form graph induces the measured lift morphisms.
In the proper case the graph pieces have doubly bounded RV-pullback images and the
morphisms preserve their diamond classes.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Point[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)
local notation "Pairs[" k ", " r "]" => Set Point[k, r]
local notation:max "projectTags[" p "]" => Prod.map id (· ∘ p)

attribute [local instance] Preorder.topology

private theorem descending_continuous {S : SortedSubstructure M₀} {n r s len : ℕ}
    {A : Pairs[n + 1, r]} {f : Point[n + 1, r] → Point[n + 1, s]} {J J'}
    (h : IsDescendingSpecialOfLength S .proper
      (fun {_} T B => Section4.Centripetal.FocusContinuousOn T B) len A J f J') :
    IsContSpecialCovariantOfLength S .proper len A f := by
  induction h with
  | id A hA _ => exact .id A hA
  | regularize A hA _ => exact .regularize A hA
  | centripetal A T hT hdef hA hc _ _ => exact .centripetal A T hT hdef hc hA
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | congr _ he _ ih => exact .congr ih he

private theorem prepCovariant_on_graph {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) {k r q : ℕ} {A : Pairs[k, r]}
    {f : Point[k, r] → Point[k, q]}
    (hg : MixedPred (J := L) S (Section4.GraphOn A f))
    (hAi : Section4.IsProperInvariant O A) (hBi : Section4.IsProperInvariant O (f '' A))
    (hinj : InjOn f A) (π : (Fin q → RV0 O) → Fin r → RV0 O)
    (hkeep : ∀ x ∈ A, π (f x).2 = x.2)
    (hcont : ∀ s, ContinuousOn (fun a => (f (a, s)).1) (Section4.vfFiber A s) ∧
      ∀ a ∈ Section4.vfFiber A s, ∀ᶠ w in 𝓝[Section4.vfFiber A s] a,
        (f (w, s)).2 = (f (a, s)).2) :
    Section4.IsProperCovariant (L := L) O P A f := by
  obtain ⟨g, he, hg'⟩ := Section4.totalize_covariance_graph I.section2.terms hg
  have hcov := Section4.prepCovariant_of_retains I (Section4.mixedPred_graph_domain hg)
    (Section4.MixedPred.toTop hg') hAi (he.image_eq.symm ▸ hBi) (hinj.congr he.symm) π
    (fun x hx => he hx ▸ hkeep x hx) (fun s => ⟨(hcont s).1.congr
      (fun a ha => congrArg Prod.fst (he ha)), fun a ha => by
      filter_upwards [self_mem_nhdsWithin, (hcont s).2 a ha] with w hw h
      rw [he hw, he ha, h]⟩)
  have hfiber := Section4.diamond_fiber_eqOn he
  have hidx : Section4.fiberIndex A g = Section4.fiberIndex A f := by
    ext u
    simp only [Section4.fiberIndex, (hfiber _ _).1]
  obtain ⟨α, β, hα, hβ, hr⟩ := hcov.radii
  refine ⟨hAi.bounded, hBi.bounded, hAi.doublyBounded, hBi.doublyBounded,
    α, β, hidx ▸ hα, hidx ▸ hβ, fun u hu => ?_⟩
  obtain ⟨hα0, hβ0, hcov', hdom, hran⟩ := hr u (hidx.symm ▸ hu)
  obtain ⟨hd, hm, hR⟩ := hfiber (leftPart u) (rightPart u)
  rw [hd] at hcov' hdom
  rw [hR] at hran
  refine ⟨hα0, hβ0, ?_, hdom, hran⟩
  intro a ha b hb hab
  simpa only [hm ha, hm hb] using hcov' a ha b hb hab

section Partition

variable {k r N : ℕ}

private def paperPrepTags {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    (D : ProperPreparationPartition (S := S) A N) (x : Point[k, r]) :
    Point[k, r + k + 1] :=
  (x.1, (Section4.partitionPreparation D x).2)

private theorem paperPrepTags_piece {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    (D : ProperPreparationPartition (S := S) A N) {i : Fin N} {x : Point[k, r]}
    (hx : x ∈ D.piece i) :
    paperPrepTags D x =
      (x.1, Fin.snoc (Section4.prepTags (D.point i) x).2
        (natRVEmbedding O hO.out (i.val + 1))) := by
  simp only [paperPrepTags, Section4.partitionPreparation_piece_eq D hx, Section4.prepTags]

private theorem paperPrepTags_keep {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    (D : ProperPreparationPartition (S := S) A N) {x : Point[k, r]} (hx : x ∈ A) (j : Fin r) :
    (paperPrepTags D x).2 (Fin.castAdd k j).castSucc = x.2 j := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (D.cover.symm ▸ hx)
  simp only [paperPrepTags_piece D hi, Fin.snoc_castSucc, Section4.prepTags,
    Section4.boundedPreparation, Fin.append_left]

private theorem paperPrepTags_graph {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (D : ProperPreparationPartition (S := S) A N) :
    MixedPred (J := L) S (Section4.GraphOn A (paperPrepTags D)) := by
  have hg := (Section4.mixedPred_partitionPreparation_graph hF D).comap
    (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr :
      Fin k ⊕ Fin k → (Fin k ⊕ Fin k) ⊕ Fin k) id
  refine (hg.exists_vf.and (MixedPred.iInter fun i : Fin k =>
    MixedPred.eq_vf (.inl i) (.inr i))).congr fun v t => ?_
  change ((∃ w, (v ∘ Sum.inl, t ∘ Sum.inl) ∈ A ∧
      Section4.partitionPreparation D (v ∘ Sum.inl, t ∘ Sum.inl) = (w, t ∘ Sum.inr)) ∧
        (∀ i : Fin k, v (.inl i) = v (.inr i))) ↔
      (v ∘ Sum.inl, t ∘ Sum.inl) ∈ A ∧
        paperPrepTags D (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)
  constructor
  · rintro ⟨⟨w, hx, hw⟩, he⟩
    have ht := congrArg Prod.snd hw
    exact ⟨hx, Prod.ext (funext he) ht⟩
  · rintro ⟨hx, he⟩
    have ht := congrArg Prod.snd he
    exact ⟨⟨_, hx, Prod.ext rfl ht⟩, congrFun (congrArg Prod.fst he)⟩

private theorem paperPrepTags_proper {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    (D : ProperPreparationPartition (S := S) A N) :
    Section4.IsProperInvariant O (paperPrepTags D '' A) := by
  have he : paperPrepTags D '' A = ⋃ i, paperPrepTags D '' D.piece i :=
    (congrArg (fun B => paperPrepTags D '' B) D.cover.symm).trans image_iUnion
  rw [he]
  refine Section4.properInvariant_iUnion fun i => ?_
  have hγ := (map_ne_zero O.valuation).mpr (D.point_ne_zero i)
  have hp := (Section4.partitionPreparation_piece_bounds D i).1
  refine ⟨?_, ?_, _, hγ, fun t => (Section4.isInvariant_const_iff hγ).mpr ?_⟩
  · rw [image_image]
    exact (D.proper i).bounded
  · have h := hp.doublyBounded
    rw [image_image] at h ⊢
    exact h
  · rintro a ⟨⟨w, s⟩, hw, he⟩ z hz
    have ha : w = a := congrArg Prod.fst he
    subst w
    have q := (Section4.isInvariant_const_iff hγ).mp
      (Section4.prepTags_invariant (D.point_ne_zero i) (D.invariant i) s
        (Section4.prepTags (D.point i) (a, s)).2) a ⟨hw, rfl⟩ hz
    refine ⟨(z, s), q.1, Prod.ext rfl ?_⟩
    have hs := congrArg Prod.snd he
    simp only [paperPrepTags_piece D hw] at hs
    simp only [paperPrepTags_piece D q.1, q.2, hs]

private theorem paperPrepTags_locallyConstant {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    (I : CovarianceInputs (L := L) O P F) (D : ProperPreparationPartition (S := S) A N)
    (s : Fin r → RV0 O) (a : Fin k → K) (ha : a ∈ Section4.vfFiber A s) :
    ∀ᶠ w in 𝓝 a, (paperPrepTags D (w, s)).2 = (paperPrepTags D (a, s)).2 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (D.cover.symm ▸ ha)
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  have : OrderTopology K := ⟨rfl⟩
  have ho := (D.invariant i s).isOpen hO.out hc0 hc
    ((map_ne_zero O.valuation).mpr (D.point_ne_zero i))
  have h := (Section4.continuousOn_boundedPreparation_fiber hc0 hc
    (D.point_ne_zero i) (D.piece i) s).2 a hi
  rw [ho.nhdsWithin_eq hi] at h
  filter_upwards [ho.mem_nhds hi, h] with w hw he
  simp only [paperPrepTags_piece D hw, paperPrepTags_piece D hi, Section4.prepTags, he]

private def partitionShift {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    (D : ProperPreparationPartition (S := S) A N) (p : Finset (Fin k))
    (t : Fin (r + k + 1) → RV0 O) : Fin k → K := by
  classical
  exact if h : ∃ i : Fin N, t (Fin.last (r + k)) = natRVEmbedding O hO.out (i.val + 1)
    then Section4.prepShift (D.point h.choose) p (Fin.init t) else 0

private theorem partitionShift_eq {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    (D : ProperPreparationPartition (S := S) A N) (p : Finset (Fin k))
    {i : Fin N} {t : Fin (r + k + 1) → RV0 O}
    (ht : t (Fin.last (r + k)) = natRVEmbedding O hO.out (i.val + 1)) :
    partitionShift D p t = Section4.prepShift (D.point i) p (Fin.init t) := by
  have h : ∃ j : Fin N, t (Fin.last (r + k)) = natRVEmbedding O hO.out (j.val + 1) :=
    ⟨i, ht⟩
  have hi : h.choose = i :=
    Fin.ext (Nat.add_right_cancel
      ((natRVEmbedding O hO.out).injective (h.choose_spec.symm.trans ht)))
  simp only [partitionShift, dite_eq_left h, hi]

private theorem partitionShift_insert {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    (D : ProperPreparationPartition (S := S) A N) {p : Finset (Fin k)} {j : Fin k}
    (hj : j ∉ p) :
    Section4.prepTranslate (partitionShift D (insert j p)) =
      Section4.prepTranslate (partitionShift D {j}) ∘
        Section4.prepTranslate (partitionShift D p) := by
  classical
  funext x
  refine Prod.ext ?_ rfl
  change x.1 + partitionShift D (insert j p) x.2 =
    (x.1 + partitionShift D p x.2) + partitionShift D {j} x.2
  by_cases h : ∃ i : Fin N, x.2 (Fin.last (r + k)) = natRVEmbedding O hO.out (i.val + 1)
  · have he := congrFun (Section4.prepTranslate_insert (O := O) (r := r) (D.point h.choose) hj)
      (x.1, Fin.init x.2)
    simp only [partitionShift, dite_eq_left h]
    exact congrArg Prod.fst he
  · simp only [partitionShift, dite_eq_right h, add_zero]

private theorem partitionShift_univ {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    (D : ProperPreparationPartition (S := S) A N) :
    EqOn (Section4.prepTranslate (partitionShift D Finset.univ) ∘ paperPrepTags D)
      (Section4.partitionPreparation D) A := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (D.cover.symm ▸ hx)
  have ht : (paperPrepTags D x).2 (Fin.last (r + k)) =
      natRVEmbedding O hO.out (i.val + 1) := by
    simp only [paperPrepTags_piece D hi, Fin.snoc_last]
  refine Prod.ext ?_ rfl
  change x.1 + partitionShift D Finset.univ (paperPrepTags D x).2 =
    (Section4.partitionPreparation D x).1
  rw [partitionShift_eq D _ ht]
  simp only [paperPrepTags_piece D hi, Section4.partitionPreparation_piece_eq D hi, Fin.init_snoc]
  exact congrArg Prod.fst (congrFun (Section4.prepTranslate_univ (O := O) (r := r) (D.point i)) x)

private theorem partitionShift_proper {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    (D : ProperPreparationPartition (S := S) A N) (p : Finset (Fin k))
    {B : Pairs[k, r + k + 1]} (hB : Section4.IsProperInvariant O B) :
    Section4.IsProperInvariant O (Section4.prepTranslate (partitionShift D p) '' B) := by
  obtain ⟨γ, hγ, hinv⟩ := hB.radius
  refine ⟨?_, ?_, γ, hγ, fun t => Section4.prepTranslate_invariant _ (hinv t)⟩
  · classical
    let δ₁ := Finset.univ.sup (fun i : Fin N => O.valuation (D.point i))
    obtain ⟨δ, hδ, hb⟩ := (isBoundedVF_iff _).mp hB.bounded
    refine (isBoundedVF_iff _).mpr ⟨max δ δ₁,
      ((zero_lt_iff.mpr hδ).trans_le (le_max_left _ _)).ne', ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ j
    change O.valuation (x.1 j + partitionShift D p x.2 j) ≤ _
    refine (Valuation.map_add _ _ _).trans (max_le
      ((hb _ ⟨x, hx, rfl⟩ j).trans (le_max_left _ _)) ((show _ ≤ δ₁ from ?_).trans
      (le_max_right _ _)))
    unfold partitionShift
    split_ifs with hi
    · unfold Section4.prepShift
      split_ifs
      · exact Finset.le_sup (f := fun i => O.valuation (D.point i)) (Finset.mem_univ hi.choose)
      · simp
    · simp
  · rw [image_image]
    exact hB.doublyBounded

private theorem partitionShift_graph {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (D : ProperPreparationPartition (S := S) A N) (j : Fin k)
    {B : Pairs[k, r + k + 1]}
    (hB : MixedPred (J := L) S (fun v t => (v, t) ∈ B))
    (hlabels : ∀ x ∈ B, ∃ i : Fin N,
      x.2 (Fin.last (r + k)) = natRVEmbedding O hO.out (i.val + 1)) :
    MixedPred (J := L) S (Section4.GraphOn B (Section4.prepTranslate (partitionShift D {j}))) := by
  let q := r + k
  have hbase (i : Fin N) : natRVEmbedding O hO.out (i.val + 1) ∈ S.carrier .rv := by
    let C := subfieldOfFieldSubstructure F hF (vfReductOfSortedSubstructure O hO.out P S)
    exact natRVEmbedding_mem_base O hO.out P S (fun l =>
      (mem_subfieldOfFieldSubstructure F hF _ _).mp (natCast_mem C l)) _
  let tag (i : Fin N) := Section4.mixedPred_rv_eq_param (I := Fin k ⊕ Fin k)
    (R := Fin (q + 1) ⊕ Fin (q + 1)) (Sum.inl (Fin.last q)) _ (hbase i)
  let shift (i : Fin N) := (Section4.prepShift_graph (k := k) (r := r) hF
    (D.point_mem i) j).comap id (Sum.map Fin.castSucc Fin.castSucc)
  have htags := MixedPred.iInter (S := S) (O := O) (J := L) (P := P)
    (I := Fin k ⊕ Fin k) (R := Fin (q + 1) ⊕ Fin (q + 1)) fun l : Fin (q + 1) =>
      MixedPred.eq_rv (Sum.inl l) (Sum.inr l)
  classical
  refine ((hB.comap Sum.inl Sum.inl).and (htags.and
    (MixedPred.iInter fun i => ((tag i).and (shift i)).not).not)).congr fun v t => ?_
  simp only [not_forall, not_not]
  let x : Point[k, q + 1] := (v ∘ Sum.inl, t ∘ Sum.inl)
  let y : Point[k, q + 1] := (v ∘ Sum.inr, t ∘ Sum.inr)
  change (x ∈ B ∧ (∀ l, x.2 l = y.2 l) ∧
    ∃ i : Fin N, x.2 (Fin.last q) = natRVEmbedding O hO.out (i.val + 1) ∧
      Section4.prepTranslate (Section4.prepShift (D.point i) {j}) (x.1, Fin.init x.2) =
        (y.1, Fin.init y.2)) ↔ _
  constructor
  · rintro ⟨hx, hs, i, ht, he⟩
    refine ⟨hx, Prod.ext ?_ (funext hs)⟩
    change x.1 + partitionShift D {j} x.2 = y.1
    rw [partitionShift_eq D _ ht]
    exact congrArg Prod.fst he
  · rintro ⟨hx, he⟩
    obtain ⟨i, ht⟩ := hlabels x hx
    have hs := congrArg Prod.snd he
    have hv := congrArg Prod.fst he
    change x.1 + partitionShift D {j} x.2 = y.1 at hv
    rw [partitionShift_eq D _ ht] at hv
    exact ⟨hx, congrFun hs, i, ht, Prod.ext hv (congrArg Fin.init hs)⟩

end Partition

-- Attach all the preparation tags before translating each field coordinate.
private theorem paperPrep_diamond {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) {k r N : ℕ} {A : Pairs[k, r]}
    (D : ProperPreparationPartition (S := S) A N)
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A))
    (hAi : Section4.IsProperInvariant O A)
    (hfin : ∀ a, {t | (a, t) ∈ A}.Finite) (j : Fin r) (hnz : ∀ x ∈ A, x.2 j ≠ 0) :
    let f := Section4.partitionPreparation D
    let j' := (Fin.castAdd k j).castSucc
    ∃ (hB : MixedPred (J := L) S (fun v t => (v, t) ∈ f '' A))
      (hBi : Section4.IsProperInvariant O (f '' A))
      (hBfin : ∀ a, {t | (a, t) ∈ f '' A}.Finite) (hBnz : ∀ x ∈ f '' A, x.2 j' ≠ 0),
      IsUnimodularOn S A f ∧
      (muVFDiamondLevels O L P S).lpcls
        ⟨Section4.prepFormedObject hA hfin j hnz,
          Section4.prepFormedObject_proper I hA hfin j hnz hAi⟩ =
      (muVFDiamondLevels O L P S).lpcls
        ⟨Section4.prepFormedObject hB hBfin j' hBnz,
          Section4.prepFormedObject_proper I hB hBfin j' hBnz hBi⟩ := by
  classical
  let j' := (Fin.castAdd k j).castSucc
  let T := paperPrepTags D
  have hTg := paperPrepTags_graph I.section2.terms D
  have hTi := paperPrepTags_proper D
  let π (t : Fin (r + k + 1) → RV0 O) (l : Fin r) := t (Fin.castAdd k l).castSucc
  have hkeepT : ∀ x ∈ A, π (T x).2 = x.2 :=
    fun _ hx => funext (paperPrepTags_keep D hx)
  have hTinj : InjOn T A := by
    intro x hx y hy h
    have hv := congrArg Prod.fst h
    exact Prod.ext hv
      ((hkeepT x hx).symm.trans ((congrArg (π ∘ Prod.snd) h).trans (hkeepT y hy)))
  have hTcov := prepCovariant_on_graph I hTg
    hAi hTi hTinj π hkeepT
    (fun s => ⟨continuous_id.continuousOn, fun a ha =>
      (paperPrepTags_locallyConstant I D s a ha).filter_mono nhdsWithin_le_nhds⟩)
  obtain ⟨hT, hTfin, hTnz, hTcls⟩ := Section4.prepFormed_class_step I Pin hA hAi hfin j hnz j'
    (fun _ hx => paperPrepTags_keep D hx j) hTi (Or.inr fun _ _ => rfl) hTinj hTg
    (fun _ _ => continuous_id.continuousOn) hTcov
    (fun x _ _ hJ => Section4.jacobian_eq_one_of_eqOn_id isOpen_univ (mem_univ x.1)
      (fun _ _ => rfl) hJ)
  let B (p : Finset (Fin k)) := Section4.prepTranslate (partitionShift D p) '' (T '' A)
  have hstage (p : Finset (Fin k)) :
      ∃ (hC : MixedPred (J := L) S (fun v t => (v, t) ∈ B p))
        (hCi : Section4.IsProperInvariant O (B p)) (hCfin : ∀ a, {t | (a, t) ∈ B p}.Finite)
        (hCnz : ∀ x ∈ B p, x.2 j' ≠ 0),
        (muVFDiamondLevels O L P S).lpcls
          ⟨Section4.prepFormedObject hT hTfin j' hTnz,
            Section4.prepFormedObject_proper I hT hTfin j' hTnz hTi⟩ =
        (muVFDiamondLevels O L P S).lpcls
          ⟨Section4.prepFormedObject hC hCfin j' hCnz,
            Section4.prepFormedObject_proper I hC hCfin j' hCnz hCi⟩ := by
    induction p using Finset.induction_on with
    | empty =>
      have he : Section4.prepTranslate (partitionShift D (∅ : Finset (Fin k))) = id := by
        funext x
        refine Prod.ext ?_ rfl
        change x.1 + partitionShift D ∅ x.2 = x.1
        unfold partitionShift
        split_ifs with h
        · have hz : Section4.prepShift (D.point h.choose) (∅ : Finset (Fin k))
              (Fin.init x.2) = 0 := by
            funext j
            simp [Section4.prepShift]
          rw [hz, add_zero]
        · rw [add_zero]
      simp only [B, he, image_id]
      exact ⟨hT, hTi, hTfin, hTnz, trivial⟩
    | @insert l p hl ih =>
      let c := partitionShift D {l}
      have he : B (insert l p) = Section4.prepTranslate c '' B p := by
        change Section4.prepTranslate (partitionShift D (insert l p)) '' (T '' A) = _
        rw [partitionShift_insert D hl, image_comp]
      rw [he]
      obtain ⟨hC, hCi, hCfin, hCnz, hcls⟩ := ih
      have hlabels : ∀ x ∈ B p, ∃ i : Fin N,
          x.2 (Fin.last (r + k)) = natRVEmbedding O hO.out (i.val + 1) := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp (D.cover.symm ▸ hx)
        exact ⟨i, by simp only [Section4.prepTranslate, T, paperPrepTags_piece D hi,
          Fin.snoc_last]⟩
      have hg := partitionShift_graph I.section2.terms D l hC hlabels
      have hC'i := partitionShift_proper D {l} hCi
      have hunary : Section4.IsUnaryStepOn (B p) (Section4.prepTranslate c) :=
        Or.inl ⟨l, fun x _ i hi => by
          change x.1 i + c x.2 i = x.1 i
          unfold c partitionShift
          split_ifs <;> simp [Section4.prepShift, hi]⟩
      obtain ⟨hC', hC'fin, hC'nz, hcls'⟩ := Section4.prepFormed_class_step I Pin
        hC hCi hCfin j' hCnz j' (f := Section4.prepTranslate c) (fun _ _ => rfl)
        hC'i hunary (Section4.prepTranslate_injective c).injOn hg
        (fun s _ => (Section4.prepTranslate_continuous c s).continuousOn)
        (prepCovariant_on_graph I hg hCi hC'i (Section4.prepTranslate_injective c).injOn id
          (fun _ _ => rfl) (fun s => ⟨(Section4.prepTranslate_continuous c s).continuousOn,
            fun _ _ => .of_forall fun _ => rfl⟩))
        (fun x _ _ hJ => Section4.jacobian_eq_one_of_translation isOpen_univ (mem_univ x.1)
          (c x.2) (fun _ _ => rfl) hJ)
      exact ⟨hC', hC'i, hC'fin, hC'nz, hcls.trans hcls'⟩
  have he : B Finset.univ = Section4.partitionPreparation D '' A :=
    (image_comp _ _ _).symm.trans (partitionShift_univ D).image_eq
  have hfinal := hstage Finset.univ
  rw [he] at hfinal
  obtain ⟨hB, hBi, hBfin, hBnz, hcls⟩ := hfinal
  refine ⟨hB, hBi, hBfin, hBnz, ?_, hTcls.trans hcls⟩
  have hg := Section4.mixedPred_partitionPreparation_graph I.section2.terms D
  have hinj := Section4.partitionPreparation_injOn D
  refine Section4.isUnimodularOn_of_jacobianOne (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    hA.to_set hB.to_set hinj rfl hg
    (Section4.EssentialBijection.ofInjOn_jacobianOne Idim.toVFDimensionInputs Idim.reg
      _ _ _ _ _ _ _ sortedDefinableOver_empty (vfDimLT_empty k) ?_)
  intro a t _ _ U hU haU hUc J hJ
  refine Section4.jacobian_eq_one_of_translation hU haU (partitionShift D Finset.univ (T (a, t)).2)
    (fun w hw => ?_) hJ
  have hw' := hUc w hw
  rw [← partitionShift_univ D hw'.1]
  change w + partitionShift D Finset.univ (T (w, t)).2 = _
  exact congrArg (fun tag => w + partitionShift D Finset.univ tag) hw'.2

private theorem paperProper_diamond {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S)
    {n r q : ℕ} {A : Pairs[n + 1, r]} {f : Point[n + 1, r] → Point[n + 1, q]}
    (hf : IsPaperProperSpecialCovariant S
      (fun {_} T B => Section4.Centripetal.FocusContinuousOn T B) A f)
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A))
    (hAi : Section4.IsProperInvariant O A)
    (hfin : ∀ a, {t | (a, t) ∈ A}.Finite) (j : Fin r) (hnz : ∀ x ∈ A, x.2 j ≠ 0) :
    ∃ (j' : Fin q) (hB : MixedPred (J := L) S (fun v t => (v, t) ∈ f '' A))
      (hBi : Section4.IsProperInvariant O (f '' A)) (hBfin : ∀ a, {t | (a, t) ∈ f '' A}.Finite)
      (hBnz : ∀ x ∈ f '' A, x.2 j' ≠ 0),
      IsUnimodularOn S A f ∧ (∀ x ∈ A, (f x).2 j' = x.2 j) ∧
      (muVFDiamondLevels O L P S).lpcls
        ⟨Section4.prepFormedObject hA hfin j hnz,
          Section4.prepFormedObject_proper I hA hfin j hnz hAi⟩ =
      (muVFDiamondLevels O L P S).lpcls
        ⟨Section4.prepFormedObject hB hBfin j' hBnz,
          Section4.prepFormedObject_proper I hB hBfin j' hBnz hBi⟩ := by
  cases hf with
  | special hd =>
    have hc : IsContSpecialCovariant S .proper A f := ⟨_, descending_continuous hd⟩
    have hs := Section4.IsContSpecialCovariant.toSpecial hc
    obtain ⟨j', hB, hBi, hBfin, hBnz, hkeep, hcls⟩ :=
      Section4.prepSpecial_diamond I Pin hc hA hAi (Section4.IsSpecialCovariant.domain hs).2.1
        hfin j hnz
    exact ⟨j', hB, hBi, hBfin, hBnz,
      Section4.IsSpecialCovariant.isUnimodularOn I.section2.terms
        Idim.toVFDimensionInputs Idim.reg hs hA, hkeep, hcls⟩
  | @prepared N len D g J' hd he =>
    have hc : IsContSpecialCovariant S .proper (Section4.partitionPreparation D '' A) g :=
      ⟨len, descending_continuous hd⟩
    have hs := Section4.IsContSpecialCovariant.toSpecial hc
    obtain ⟨hC, hCi, hCfin, hCnz, hPu, hcls⟩ := paperPrep_diamond I Idim Pin D hA hAi hfin j hnz
    have hCdb := (Section4.partitionPreparation_image_bounds D).2
    obtain ⟨j', hB, hBi, hBfin, hBnz, hkeep, hcls'⟩ :=
      Section4.prepSpecial_diamond I Pin hc hC hCi hCdb hCfin _ hCnz
    have hgu := Section4.IsSpecialCovariant.isUnimodularOn I.section2.terms
      Idim.toVFDimensionInputs Idim.reg hs hC
    rw [← he.image_eq, image_comp]
    refine ⟨j', hB, hBi, hBfin, hBnz, Section4.IsUnimodularOn.congr
      (Section4.IsUnimodularOn.comp Idim.toVFDimensionInputs Idim.reg hPu hgu) he,
      fun x hx => ?_, hcls.trans hcls'⟩
    rw [← he hx]
    exact (hkeep _ ⟨x, hx, rfl⟩).trans (paperPrepTags_keep D hx j)

/-- Lemma 4.18 in positive degree. One descending pseudo special covariant bijection on the
form-graph hull induces morphisms from the given definable pieces to measured RV lifts.
The induced field map is the field part of the common bijection and the induced RV map
factors through its final RV-polydisc label. -/
theorem MuVFObject.exists_pseudo_lift_pieces_hull_paper {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) {n : ℕ} (𝒜 : MuVFObject M₀ S (n + 1))
    {ι : Type} [Finite ι]
    (D : ι → Set (SortedAssignment (CanonicalSort O)
      (MixedVariables (n + 1) (Fin 𝒜.rvArity))))
    (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i)) (hDA : ∀ i, D i ⊆ 𝒜.carrier) :
    let H := rvHull O
      (fromSorted (IntegrationTCVF.Section4.MuVFObject.formGraphObject 𝒜).carrier)
    ∃ (r len : ℕ) (T : Point[n + 1, 𝒜.rvArity + 1] → Point[n + 1, r])
      (J : Point[n + 1, r] → Finset (Fin (n + 1))),
      IsDescendingSpecialOfLength S .pseudo (fun {_} _ _ => True) len H
        (fun _ => Finset.univ) T J ∧ IsUnimodularOn S H T ∧
      ∀ i, ∃ (U : MuRVObject M₀ S (n + 1))
        (Φ : (IntegrationTCVF.Section4.MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)).Hom
          (IntegrationTCVF.Section4.MuRVObject.lift U))
        (g : (Fin (n + 1) → RV0 O) × (Fin r → RV0 O) → (Fin U.arity → RV0 O)),
        ∀ x (hx : x ∈ Φ.toEssential.domain),
          (Φ.toEssential.equiv ⟨x, hx⟩).val .vf =
            (T (formGraph (IntegrationTCVF.Section4.MuVFObject.formExt 𝒜) (x .vf, x .rv))).1 ∧
          (Φ.toEssential.equiv ⟨x, hx⟩).val .rv =
            g (preparationLabel
              (T (formGraph (IntegrationTCVF.Section4.MuVFObject.formExt 𝒜)
                (x .vf, x .rv)))) := by
  classical
  let G := IntegrationTCVF.Section4.MuVFObject.formGraphObject 𝒜
  let H := rvHull O (fromSorted G.carrier)
  obtain ⟨τ, hτ, f, _, ⟨len, hsteps⟩, _, hpieces⟩ :=
    IntegrationTCVF.Section4.MuVFObject.exists_lift_pieces_hull hF Idim Pin 𝒜 D hD hDA
  have hG' : MixedPred (O := O) (J := L) (P := P) S
      (fun v t => (v, t) ∈ fromSorted G.carrier) :=
    IntegrationTCVF.Section4.mixedPred_of_sorted
      IntegrationTCVF.Section4.mem_fromSorted_iff G.definable
  have hH : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ H) :=
    IntegrationTCVF.Section4.mixedPred_rvHull hG'
  obtain ⟨m, hm⟩ := Pin.minusOne
  obtain ⟨F₀, hF₀⟩ := Pin.fieldTerms
  have hz := Section4.pseudo_zero_mem F₀ m hm hF₀ (S := S)
  have hmaps : MapsTo (projectTags[id]) H H := fun _ hx => hx
  obtain ⟨r, T, p, J, hT, he, _, _, _⟩ :=
    Section4.pseudoDescendingChain hF F₀ m hm hF₀ hz hsteps
      (live := fun _ => Finset.univ) id hH hmaps
      (fun _ _ i hi => (hi (Finset.mem_univ i)).elim)
      (fun _ _ _ _ h => congrArg (fun q => q.2) h)
  refine ⟨r, len, T, J, hT,
    IntegrationTCVF.Section4.IsSpecialCovariant.isUnimodularOn hF
      Idim.toVFDimensionInputs Idim.reg
        ⟨len, Section4.IsDescendingSpecialOfLength.toOfLength hT⟩ hH, fun i => ?_⟩
  obtain ⟨U, Φ, g, hΦ⟩ := hpieces i
  refine ⟨U, Φ, fun y => g (y.1, y.2 ∘ p), fun x hx => ?_⟩
  let q := formGraph (IntegrationTCVF.Section4.MuVFObject.formExt 𝒜) (x .vf, x .rv)
  have hxD : x ∈ D i := Φ.toEssential.domain_subset hx
  have hq : q ∈ H := by
    apply subset_rvHull O (fromSorted G.carrier)
    exact ⟨(x .vf, x .rv), (IntegrationTCVF.Section4.mem_fromSorted_iff x).mp (hDA i hxD),
      rfl⟩
  have heq : projectTags[p] (T q) = f q := he hq
  have h₁ := congrArg Prod.fst heq
  have h₂ := congrArg preparationLabel heq
  exact ⟨(hΦ x hx).1.trans h₁.symm, (hΦ x hx).2.trans (congrArg g h₂.symm)⟩

/-- **Lemma 4.18, proper part.** One proper special covariant bijection on the RV-hull
of the union of the form-graph pieces has continuous foci and continuous field fibers.
Its restrictions are proper special covariant bijections onto doubly bounded RV-pullbacks.
The same map induces the measured lift morphisms and preserves the diamond classes. -/
theorem MuVFObject.exists_proper_lift_pieces_map_paper (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S) (Pin : PreparationInputs (L := L) (P := P) S)
    (pts : BaseVFPoints S) {n : ℕ} (𝒜 : MuVFObject M₀ S (n + 1)) {ι : Type} [Finite ι]
    (D : ι → Set (SortedAssignment (CanonicalSort O) (MixedVariables (n + 1) (Fin 𝒜.rvArity))))
    (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i)) (hDA : ∀ i, D i ⊆ 𝒜.carrier)
    (_hdisj : Pairwise (Function.onFun Disjoint D))
    (hprop : ∀ i, Section4.MuVFObject.IsProperInvariantObject
      (Section3.MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i))) :
    let H := rvHull O (⋃ i, formGraph (Section4.MuVFObject.formExt 𝒜) '' fromSorted (D i))
    let graph := formGraph (Section4.MuVFObject.formExt 𝒜)
    ∃ (r : ℕ) (T : Point[n + 1, 𝒜.rvArity + 1] → Point[n + 1, r]),
      IsPaperProperSpecialCovariant S
        (fun {_} t B => Section4.Centripetal.FocusContinuousOn t B) H T ∧
      (∀ s t, ContinuousOn (Section4.fiberMap T s) (Section4.fiberDom H T s t)) ∧
      ∀ i, let Ai := graph '' fromSorted (D i)
        IsPaperProperSpecialCovariant S
          (fun {_} t B => Section4.Centripetal.FocusContinuousOn t B) Ai T ∧
        rvHull O (T '' Ai) = T '' Ai ∧
        IsDoublyBoundedVF O (Prod.fst '' (T '' Ai)) ∧ IsDoublyBoundedRV O (Prod.snd '' (T '' Ai)) ∧
        ∃ (U : MuRVObject M₀ S (n + 1)) (hU : MuRVObject.IsDoublyBounded U)
          (hc : IsDoublyBoundedRV O U.carrier)
          (Φ : (Section3.MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)).Hom
            (Section4.MuRVObject.lift U))
          (g : (Fin (n + 1) → RV0 O) × (Fin r → RV0 O) → (Fin U.arity → RV0 O)),
          (∀ x (hx : x ∈ Φ.toEssential.domain),
            let y := T (graph (x .vf, x .rv))
            (Φ.toEssential.equiv ⟨x, hx⟩).val .vf = y.1 ∧
            (Φ.toEssential.equiv ⟨x, hx⟩).val .rv = g (preparationLabel y)) ∧
          (muVFDiamondLevels O L P S).lpcls ⟨_, hprop i⟩ =
            (muVFDiamondLevels O L P S).lpcls
              ⟨Section4.MuRVObject.lift U,
                Section4.MuRVObject.isProperInvariantObject_lift I U hU hc⟩ := by
  let A (i : ι) := Section3.MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)
  let G (i : ι) := Section4.MuVFObject.formGraphObject (A i)
  let B (i : ι) : Pairs[n + 1, 𝒜.rvArity + 1] := fromSorted (G i).carrier
  let j : Fin (𝒜.rvArity + 1) := Fin.last 𝒜.rvArity
  have hBdef (i : ι) : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ B i) :=
    mixedPred_of_sorted Section4.mem_fromSorted_iff (G i).definable
  have hBi (i : ι) : IsProperInvariant O (B i) :=
    Section4.IsProperInvariantPair.isProperInvariant_formGraph I (hprop i)
  have hBfin (i : ι) : ∀ a, {t | (a, t) ∈ B i}.Finite :=
    IntegrationTCVF.Section4.finiteTagFibers_fromSorted (G i).finiteFibers
  have hBnz (i : ι) : ∀ x ∈ B i, x.2 j ≠ 0 := fun x hx =>
    (G i).form_ne_zero ⟨mixedPoint x.1 x.2, hx⟩
  have hclass (i : ι) : (muVFDiamondLevels O L P S).lpcls ⟨A i, hprop i⟩ =
      (muVFDiamondLevels O L P S).lpcls ⟨Section4.prepFormedObject (hBdef i) (hBfin i) j (hBnz i),
        Section4.prepFormedObject_proper I (hBdef i) (hBfin i) j (hBnz i) (hBi i)⟩ :=
    GradedScissors.lpcls_eq_of_iso (C := muVFDiamondLevels O L P S)
      ⟨Section4.formGraphDiamond I (A i) (hprop i)⟩
  have hgraph (i : ι) (x : (Fin (n + 1) → K) × (Fin 𝒜.rvArity → RV0 O))
      (hx : x ∈ fromSorted (D i)) :
      formGraph (Section4.MuVFObject.formExt (A i)) x =
        formGraph (Section4.MuVFObject.formExt 𝒜) x := by
    obtain ⟨a, t⟩ := x
    have hform : Section4.MuVFObject.formExt (A i) (a, t) = Section4.MuVFObject.formExt 𝒜 (a, t) :=
      (Section4.MuVFObject.formExt_of_mem (A i) hx).trans
        (Section4.MuVFObject.formExt_of_mem 𝒜 (hDA i hx)).symm
    have he := congrArg (fun w => (a, Fin.snoc (α := fun _ => RV0 O) t w)) hform
    exact he
  have hB (i : ι) : B i = formGraph (Section4.MuVFObject.formExt 𝒜) '' fromSorted (D i) := by
    change formGraph (Section4.MuVFObject.formExt (A i)) '' fromSorted (D i) = _
    exact image_congr (hgraph i)
  let V := ⋃ i, B i
  let H := rvHull O V
  let C : Option ι → Pairs[n + 1, 𝒜.rvArity + 1] := fun i => i.elim (H \ V) B
  have hVdef := Section4.mixedPred_iUnion hBdef
  have hVi := Section4.properInvariant_iUnion hBi
  have hC : ∀ i, MixedPred (J := L) S (fun v t => (v, t) ∈ C i)
    | none => (Section4.mixedPred_rvHull hVdef).and hVdef.not
    | some i => hBdef i
  have hCi : ∀ i, Section4.IsProperInvariant O (C i)
    | none => Section4.IsProperInvariant.rvHull_diff hVi
    | some i => hBi i
  have hcover : ⋃ i, C i = H := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      cases i with
      | none => exact hi.1
      | some i => exact subset_rvHull O V (mem_iUnion.mpr ⟨i, hi⟩)
    · intro hx
      by_cases hv : x ∈ V
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hv
        exact mem_iUnion.mpr ⟨some i, hi⟩
      · exact mem_iUnion.mpr ⟨none, hx, hv⟩
  obtain ⟨r, T, hT, hcont, hf, htarget⟩ :=
    Section4.proposition_4_13_paper I Pin pts (rvHull_idem O V) C hC hCi hcover
  have hv : V = ⋃ i, formGraph (Section4.MuVFObject.formExt 𝒜) '' fromSorted (D i) :=
    congrArg iUnion (funext hB)
  refine ⟨r, T, by simpa only [H, hv] using hT, by simpa only [H, hv] using hcont,
    fun i => ?_⟩
  dsimp only
  rw [← hB i]
  obtain ⟨hpb, hdb, hrv⟩ := htarget (some i)
  refine ⟨hf (some i), hpb, hdb, hrv, ?_⟩
  obtain ⟨j', hC, hCi, hCfin, hCnz, huni, hkeep, hcls⟩ :=
    paperProper_diamond I Idim Pin (hf (some i)) (hBdef i) (hBi i) (hBfin i) j (hBnz i)
  obtain ⟨U, hU, hc, iso, g, hiso, hcls'⟩ :=
    Section4.prepFormedObject_lift I Idim hC hCfin j' hCnz hCi hpb hdb
  let C := Section4.prepFormedObject hC hCfin j' hCnz
  let hm : (G i).Hom C := Section4.IsUnimodularOn.toHom huni rfl (by
    intro x hx y hy he
    subst y
    have hx' : (x .vf, x .rv) ∈ B i := (Section4.mem_fromSorted_iff x).mp hx
    exact (Section4.MuVFObject.formExt_eq (G i) x hx).symm.trans
      ((Section4.formGraphObject_read (A i) hx').trans (hkeep _ hx').symm))
  let Φ := Section3.MuVFObject.Hom.comp Idim (Section4.MuVFObject.formGraphHom Idim (A i))
    (Section3.MuVFObject.Hom.comp Idim hm iso)
  refine ⟨U, hU, hc, Φ, g, ?_, (hclass i).trans (hcls.trans hcls')⟩
  intro x hx
  let y := T (formGraph (Section4.MuVFObject.formExt (A i)) (x .vf, x .rv))
  have hy : mixedPoint y.1 y.2 ∈ iso.toEssential.domain := hx.2.2
  have he : (Φ.toEssential.equiv ⟨x, hx⟩).val =
      mixedPoint y.1 (g (preparationLabel y)) := hiso _ hy
  have hx' : (x .vf, x .rv) ∈ fromSorted (D i) :=
    (Section4.mem_fromSorted_iff x).mp (Φ.toEssential.domain_subset hx)
  have hy' : y = T (formGraph (Section4.MuVFObject.formExt 𝒜) (x .vf, x .rv)) :=
    congrArg T (hgraph i _ hx')
  rw [he, hy']
  exact ⟨rfl, rfl⟩

end IntegrationTCVF.Section4

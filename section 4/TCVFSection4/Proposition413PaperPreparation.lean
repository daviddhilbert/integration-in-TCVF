module

public import TCVFSection4.PaperSpecialPrepared

import all TCVFSection4.PaperSpecialPrepared

/-!
# The initial preparation for Proposition 4.13

A common radius gives the same translation and coordinate tags on a definable cover and on each
of its members. On each prepared fiber, the forgotten coordinates range over full RV-discs.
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
local notation "Pt[" k ", " r "]" => ((Fin k → K) × (Fin r → RV0 O))

attribute [local instance] Preorder.topology

/-- **Proposition 4.13.** A nonzero base point supplies a common radius of invariance for the
ambient set and all members of the finite family. -/
theorem exists_paper_preparation_point {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (pts : BaseVFPoints S)
    {k r : ℕ} {ι : Type*} [Finite ι] {H : Set Pt[k, r]}
    (hH : MixedPred (J := L) S (fun v t => (v, t) ∈ H)) (hHi : Section4.IsProperInvariant O H)
    (A : ι → Set Pt[k, r]) (hA : ∀ i, MixedPred (J := L) S (fun v t => (v, t) ∈ A i))
    (hAi : ∀ i, Section4.IsProperInvariant O (A i)) :
    ∃ b ∈ S.carrier .vf, b ≠ 0 ∧
      (∀ t, Section4.IsInvariant O (fun _ : Fin k => O.valuation b) (Section4.vfFiber H t)) ∧
      ∀ i t, Section4.IsInvariant O (fun _ : Fin k => O.valuation b)
        (Section4.vfFiber (A i) t) := by
  refine Section4.exists_base_point_ne_zero pts hF
    ((Section4.mixedPred_isInvariant_radius hF hH).and
      (MixedPred.iInter fun i => Section4.mixedPred_isInvariant_radius hF (hA i))) ?_
  obtain ⟨γH, hγH, hinvH⟩ := hHi.radius
  choose γ hγ hinv using fun i => (hAi i).radius
  obtain ⟨δ, hδ, hδγ⟩ := Section4.exists_common_radius γ hγ
  obtain ⟨b, hb⟩ := O.valuation_surjective (min δ γH)
  have hm : min δ γH ≠ 0 := (lt_min (zero_lt_iff.mpr hδ) (zero_lt_iff.mpr hγH)).ne'
  refine ⟨b, (map_ne_zero _).mp (hb.trans_ne hm), ?_, ?_⟩
  · exact fun t => Section4.IsInvariant.mono (hinvH t) fun _ => hb.symm ▸ min_le_right _ _
  · exact fun i t => Section4.IsInvariant.mono (hinv i t) fun _ =>
      hb.symm ▸ (min_le_left _ _).trans (hδγ i)

/-- **Remark 4.9.** A definable proper invariant set with a chosen base radius admits a
one-piece preparation partition at that radius. -/
@[expose]
def paperPreparationSingleton {S : SortedSubstructure M₀} {k r : ℕ} {A : Set Pt[k, r]} {b : K}
    (hdef : MixedPred (J := L) S (fun v t => (v, t) ∈ A))
    (hproper : Section4.IsProperInvariant O A) (hb : b ∈ S.carrier .vf) (hb0 : b ≠ 0)
    (hinv : ∀ t, Section4.IsInvariant O (fun _ : Fin k => O.valuation b)
      (Section4.vfFiber A t)) : ProperPreparationPartition (S := S) A 1 where
  piece := fun _ => A
  point := fun _ => b
  definable := fun _ => hdef
  disjoint := fun _ _ hij => (hij (Subsingleton.elim _ _)).elim
  cover := by
    ext x
    exact ⟨fun hx => (mem_iUnion.mp hx).choose_spec, fun hx => mem_iUnion.mpr ⟨0, hx⟩⟩
  proper := fun _ => hproper
  point_mem := fun _ => hb
  point_ne_zero := fun _ => hb0
  invariant := fun _ => hinv

private theorem singleton_piece {S : SortedSubstructure M₀} {k r : ℕ} {A : Set Pt[k, r]}
    (D : ProperPreparationPartition (S := S) A 1) : D.piece 0 = A := by
  ext y
  exact ⟨fun hy => D.cover ▸ mem_iUnion.mpr ⟨0, hy⟩, fun hy => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (D.cover.symm ▸ hy)
    simpa only [show i = 0 from Subsingleton.elim _ _] using hi⟩

/-- **Remark 4.9.** For one piece the preparation is the translation preparation with a
constant extra RV tag. -/
theorem partitionPreparation_singleton_eq {S : SortedSubstructure M₀}
    {k r : ℕ} {A : Set Pt[k, r]} (D : ProperPreparationPartition (S := S) A 1)
    {y : Pt[k, r]} (hy : y ∈ A) :
    let z := Section4.boundedPreparation O (D.point 0) y
    Section4.partitionPreparation D y = (z.1, Fin.snoc z.2 (natRVEmbedding O hO.out 1)) :=
  Section4.partitionPreparation_piece_eq D ((singleton_piece D).symm ▸ hy)

/-- **Proposition 4.13.** The singleton preparations for a set and a subset agree on the
subset when they use the same point of the base. -/
theorem partitionPreparation_singleton_congr {S : SortedSubstructure M₀}
    {k r : ℕ} {A B : Set Pt[k, r]} (D : ProperPreparationPartition (S := S) A 1)
    (D' : ProperPreparationPartition (S := S) B 1) (hBA : B ⊆ A)
    (hb : D.point 0 = D'.point 0) :
    EqOn (Section4.partitionPreparation D) (Section4.partitionPreparation D') B := by
  intro y hy
  rw [Section4.partitionPreparation_singleton_eq D (hBA hy),
    Section4.partitionPreparation_singleton_eq D' hy, hb]

/-- **Remark 4.9.** The singleton preparation preserves invariance at its chosen radius. -/
theorem partitionPreparation_singleton_invariant {S : SortedSubstructure M₀}
    {k r : ℕ} {A : Set Pt[k, r]} (D : ProperPreparationPartition (S := S) A 1) :
    ∀ t, Section4.IsInvariant O (fun _ : Fin k => O.valuation (D.point 0))
      (Section4.vfFiber (Section4.partitionPreparation D '' A) t) := by
  simpa only [singleton_piece D] using Section4.partitionPreparation_piece_invariant D 0

/-- **Proposition 4.13.** The singleton preparation sends an RV-pullback to an RV-pullback. -/
theorem partitionPreparation_singleton_rvHull {S : SortedSubstructure M₀}
    {k r : ℕ} {A : Set Pt[k, r]} (D : ProperPreparationPartition (S := S) A 1)
    (hA : rvHull O A = A) :
    rvHull O (Section4.partitionPreparation D '' A) = Section4.partitionPreparation D '' A := by
  let addTag (z : Pt[k, r + k]) : Pt[k, r + k + 1] :=
    (z.1, Fin.snoc z.2 (natRVEmbedding O hO.out 1))
  let B := Section4.boundedPreparation O (D.point 0) '' A
  have himg : Section4.partitionPreparation D '' A = addTag '' B := by
    rw [image_image]
    exact image_congr fun y hy => Section4.partitionPreparation_singleton_eq D hy
  have hB : rvHull O B = B := Section4.rvHull_boundedPreparation_image (D.point_ne_zero 0) hA
    (by simpa only [singleton_piece D] using D.invariant 0)
  rw [himg]
  refine Subset.antisymm ?_ (subset_rvHull O _)
  rintro z ⟨_, ⟨y, hy, rfl⟩, he⟩
  have ht := congrArg Prod.snd he
  change (addTag y).2 = z.2 at ht
  have hv : rv O ∘ y.1 = rv O ∘ z.1 := congrArg Prod.fst he
  have hz : (z.1, y.2) ∈ B := hB.le ⟨y, hy, Prod.ext hv rfl⟩
  exact ⟨(z.1, y.2), hz, Prod.ext rfl ht⟩

/-- **Remark 4.9.** Every prepared coordinate has value at least the preparation radius. -/
theorem partitionPreparation_singleton_valuation_le {S : SortedSubstructure M₀}
    {k r : ℕ} {A : Set Pt[k, r]} (D : ProperPreparationPartition (S := S) A 1)
    {y : Pt[k, r + k + 1]} (hy : y ∈ Section4.partitionPreparation D '' A) (i : Fin k) :
    O.valuation (D.point 0) ≤ O.valuation (y.1 i) := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [Section4.partitionPreparation_singleton_eq D hx]
  exact Section4.le_valuation_boundedPreparation (D.point 0) x i

/-- **Remark 4.9.** A forgotten prepared coordinate belongs to the RV-disc of the base point. -/
theorem partitionPreparation_singleton_forgotten_rv {S : SortedSubstructure M₀}
    {k r : ℕ} {A : Set Pt[k, r]} (D : ProperPreparationPartition (S := S) A 1)
    {y : Pt[k, r + k + 1]} (hy : y ∈ Section4.partitionPreparation D '' A) {i : Fin k}
    (hi : i ∉ Section4.partitionPreparationMask D y) : rv O (y.1 i) = rv O (D.point 0) := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hm := not_not.mp ((Section4.mem_partitionPreparationMask D
    ((singleton_piece D).symm ▸ hx) i).not.mp hi)
  rw [Section4.partitionPreparation_singleton_eq D hx]
  change rv O (if _ then _ else _) = _
  rw [ite_eq_left hm]
  exact Section4.rv_eq_of_valuation_sub_lt (by simpa only [add_sub_cancel_right] using hm)

/-- **Remark 4.9.** The prepared image contains every point obtained by varying only the
forgotten field coordinates within their RV-discs. -/
theorem partitionPreparation_singleton_saturated {S : SortedSubstructure M₀}
    {k r : ℕ} {A : Set Pt[k, r]} (D : ProperPreparationPartition (S := S) A 1)
    {y z : Pt[k, r + k + 1]} (hy : y ∈ Section4.partitionPreparation D '' A)
    (ht : z.2 = y.2)
    (hv : ∀ i ∈ Section4.partitionPreparationMask D y, z.1 i = y.1 i)
    (hr : ∀ i ∉ Section4.partitionPreparationMask D y, rv O (z.1 i) = rv O (y.1 i)) :
    z ∈ Section4.partitionPreparation D '' A := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hx' := (singleton_piece D).symm ▸ hx
  have he := Section4.partitionPreparation_piece_fiber_image D 0 x hx'
  dsimp only at he
  apply Set.image_mono (show {w ∈ D.piece 0 | w.2 = x.2 ∧ ∀ j,
    if O.valuation (x.1 j) < O.valuation (D.point 0) then
      O.valuation (w.1 j) < O.valuation (D.point 0) else w.1 j = x.1 j} ⊆ A from
    fun _ hw => singleton_piece D ▸ hw.1)
  rw [he]
  refine ⟨ht, fun i => ?_⟩
  have hm := Section4.mem_partitionPreparationMask D hx' i
  split_ifs with hi
  · have hnot := fun h => (hm.mp h) hi
    exact (hr i hnot).trans (Section4.partitionPreparation_singleton_forgotten_rv D
      (mem_image_of_mem _ hx) hnot)
  · rw [hv i (hm.mpr hi), Section4.partitionPreparation_singleton_eq D hx]
    simp only [Section4.boundedPreparation, ite_eq_right hi]

/-- **Proposition 4.13.** On a field fiber the singleton preparation is continuous in the
field coordinates, with locally constant RV coordinates. -/
theorem partitionPreparation_singleton_continuousOn_fiber {S : SortedSubstructure M₀}
    {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1) {k r : ℕ} {A : Set Pt[k, r]}
    (D : ProperPreparationPartition (S := S) A 1) (s : Fin r → RV0 O) :
    ContinuousOn (fun a => (Section4.partitionPreparation D (a, s)).1) (Section4.vfFiber A s) ∧
      ∀ a ∈ Section4.vfFiber A s, ∀ᶠ a' in 𝓝[Section4.vfFiber A s] a,
        (Section4.partitionPreparation D (a', s)).2 =
          (Section4.partitionPreparation D (a, s)).2 := by
  obtain ⟨hcont, hlocal⟩ := Section4.continuousOn_boundedPreparation_fiber hc0 hc
    (D.point_ne_zero 0) A s
  refine ⟨hcont.congr ?_, fun a ha => ?_⟩
  · intro a ha
    change (Section4.partitionPreparation D (a, s)).1 = _
    rw [Section4.partitionPreparation_singleton_eq D ha]
  · filter_upwards [self_mem_nhdsWithin, hlocal a ha] with a' ha' hh
    rw [Section4.partitionPreparation_singleton_eq D ha',
      Section4.partitionPreparation_singleton_eq D ha, hh]

end IntegrationTCVF.Section4

module

public import TCVFSection4.Lemma431PaperMatched
public import TCVFSection4.PaperSpecialPrepared

import all TCVFSection4.SimultaneousSpecial

/-!
# Preparation of matched discs for Lemma 4.31

The partition for Remark 4.9 consists of the matched discs and their complement.
The preparation translates a zero-centred disc and leaves the field coordinate on
the complement unchanged.
-/

public section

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

private structure PaperUnaryCapPartition {S : SortedSubstructure M₀} {r : ℕ}
    {A : Set (Pt r)} {ι : Type u} (C : UnaryCapFamily (S := S) A ι) where
  N : ℕ
  prep : ProperPreparationPartition (S := S) A N
  index : Option ι ≃ Fin N
  piece_eq : ∀ k, prep.piece (index k) = Subtype.val '' {x : A | C.key x = k}
  capPoint : ∀ i, prep.point (index (some i)) = C.radiusPoint i
  complement_live : ∀ x : A, C.key x = none →
    O.valuation (prep.point (index none)) ≤ O.valuation (x.val.1 0)

private theorem mixedPred_unaryDiscAt {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {r : ℕ} {p : Pt r} {b : K}
    (hp : p.1 0 ∈ S.carrier .vf) (ht : ∀ i, p.2 i ∈ S.carrier .rv)
    (hb : b ∈ S.carrier .vf) :
    MixedPred (J := L) S (fun v t => (v, t) ∈ unaryDiscAt p (O.valuation b)) := by
  let Q : Set K := {p.1 0, b}
  let a : (convexLanguage L).Term (Q ⊕ Fin 1) := .var (.inl ⟨p.1 0, by simp [Q]⟩)
  let c : (convexLanguage L).Term (Q ⊕ Fin 1) := .var (.inl ⟨b, by simp [Q]⟩)
  have hQ : Q ⊆ S.carrier .vf := insert_subset hp (singleton_subset_iff.mpr hb)
  have htag : MixedPred (J := L) S (I := Fin 1) (fun _ t => t = p.2) :=
    (MixedPred.iInter fun i => Section4.mixedPred_rv_eq_param i (p.2 i) (ht i)).congr
      (fun _ _ => ⟨fun h => funext h, congrFun⟩)
  refine (htag.and (Section4.mixedPredS_val_le hF hQ c
    (cSub F.toFieldTerms (.var (.inr 0)) a) ![0]).not).congr fun v t => ?_
  rw [Section4.unaryDiscAt_mem]
  simp [a, c, realize_cSub hF.toInterpretsFieldTerms]

private theorem unaryDiscAt_invariant {_S : SortedSubstructure M₀} {r : ℕ}
    (p : Pt r) {ρ : O.ValueGroup} (hρ : ρ ≠ 0) (t : Fin r → RV0 O) :
    IsInvariant O (fun _ => ρ) (vfFiber (unaryDiscAt p ρ) t) := by
  refine (Section4.isInvariant_iff).mpr fun a b hab => ?_
  change (a, t) ∈ unaryDiscAt p ρ ↔ (b, t) ∈ unaryDiscAt p ρ
  simp only [Section4.unaryDiscAt_mem, Section4.sameClass_iff hρ |>.symm]
  exact and_congr Iff.rfl ⟨fun h => (hab 0).symm.trans h, fun h => (hab 0).trans h⟩

/-- **Lemma 4.31 and Remark 4.9.** The matched discs and their complement form a preparation
partition. If the discs cover the points at zero, the complement remains live. -/
private theorem PaperUnaryCapPartition.exists {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (pts : BaseVFPoints S)
    {r : ℕ} {A : Set (Pt r)} {ι : Type u} [Finite ι]
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) (hAi : IsProperInvariant O A)
    (C : UnaryCapFamily (S := S) A ι)
    (hbase : ∀ i, (C.seed i).val.1 0 ∈ S.carrier .vf ∧
      ∀ j, (C.seed i).val.2 j ∈ S.carrier .rv)
    (hCaps : ∀ i, Subtype.val '' {x : A | C.key x = some i} =
      unaryDiscAt (C.seed i).val (O.valuation (C.radiusPoint i)))
    (hzero : ∀ x : A, x.val.1 0 = 0 → C.key x ≠ none) :
    Nonempty (PaperUnaryCapPartition C) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨B⟩ := Section4.ProperPreparationPartition.nonempty_of_baseVFPoints hF pts hAi hA
  have hB : A = B.piece 0 := B.cover.symm.trans (Set.ext fun x =>
    ⟨fun hx => let ⟨i, hi⟩ := mem_iUnion.mp hx; Fin.eq_zero i ▸ hi,
      fun hx => mem_iUnion.mpr ⟨0, hx⟩⟩)
  let b : Option ι → K := fun k => k.elim (B.point 0) C.radiusPoint
  have hb (k : Option ι) : b k ∈ S.carrier .vf ∧ b k ≠ 0 := by
    cases k with
    | none => exact ⟨B.point_mem 0, B.point_ne_zero 0⟩
    | some i => exact ⟨C.radius_mem i, C.radius_ne i⟩
  obtain ⟨k₀, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Option ι))
    (fun k => O.valuation (b k)) ⟨none, Finset.mem_univ _⟩
  let d := b k₀
  have hd (k : Option ι) : O.valuation d ≤ O.valuation (b k) := hmin k (Finset.mem_univ _)
  let point : Option ι → K := fun k => k.elim d C.radiusPoint
  have hp (k : Option ι) : point k ∈ S.carrier .vf ∧ point k ≠ 0 := by
    cases k with
    | none => exact hb k₀
    | some i => exact hb (some i)
  let piece (k : Option ι) := Subtype.val '' {x : A | C.key x = k}
  let cap (i : ι) := unaryDiscAt (C.seed i).val (O.valuation (C.radiusPoint i))
  have mem_piece {x : Pt r} {k : Option ι} : x ∈ piece k ↔ ∃ hx : x ∈ A, C.key ⟨x, hx⟩ = k :=
    ⟨fun ⟨⟨_, h⟩, hk, rfl⟩ => ⟨h, hk⟩, fun ⟨h, hk⟩ => ⟨⟨x, h⟩, hk, rfl⟩⟩
  have hc (i : ι) : piece (some i) = cap i := hCaps i
  have hnone {x : Pt r} : x ∈ piece none ↔ x ∈ A ∧ ∀ i, x ∉ cap i := by
    rw [mem_piece]
    refine ⟨fun ⟨h, hk⟩ => ⟨h, fun i hi => ?_⟩, fun ⟨h, hn⟩ => ⟨h, ?_⟩⟩
    · obtain ⟨_, hi⟩ := mem_piece.mp ((hc i).symm ▸ hi)
      exact Option.some_ne_none i (hi.symm.trans hk)
    · cases hkey : C.key ⟨x, h⟩ with
      | none => rfl
      | some i => exact (hn i (hc i ▸ mem_piece.mpr ⟨h, hkey⟩)).elim
  have hdef (i : ι) : MixedPred (J := L) S (fun v t => (v, t) ∈ cap i) :=
    Section4.mixedPred_unaryDiscAt hF (hbase i).1 (hbase i).2 (C.radius_mem i)
  have def_piece (k : Option ι) : MixedPred (J := L) S (fun v t => (v, t) ∈ piece k) := by
    cases k with
    | none => exact (hA.and (MixedPred.iInter fun i => (hdef i).not)).congr fun _ _ => hnone.symm
    | some i => rw [hc i]; exact hdef i
  have hinv (k : Option ι) (t : Fin r → RV0 O) :
      IsInvariant O (fun _ => O.valuation (point k)) (vfFiber (piece k) t) := by
    cases k with
    | some i =>
      rw [hc i]
      exact Section4.unaryDiscAt_invariant (_S := S) _ ((map_ne_zero _).mpr (C.radius_ne i)) t
    | none =>
      refine (Section4.isInvariant_iff).mpr fun a b hab => ?_
      change (a, t) ∈ piece none ↔ (b, t) ∈ piece none
      simp only [hnone]
      have hA' := (B.invariant 0 t).mono (fun _ => hd none)
      refine and_congr (hB ▸ (Section4.isInvariant_iff.mp hA' a b hab)) (forall_congr' fun i => ?_)
      have hc' := (Section4.unaryDiscAt_invariant (_S := S) (C.seed i).val
        ((map_ne_zero _).mpr (C.radius_ne i)) t).mono (fun _ => hd (some i))
      exact not_congr (Section4.isInvariant_iff.mp hc' a b hab)
  let e := Fintype.equivFin (Option ι)
  let D : ProperPreparationPartition (S := S) A _ :=
    { piece := fun i => piece (e.symm i)
      point := fun i => point (e.symm i)
      definable := fun i => def_piece (e.symm i)
      disjoint := fun i j hij => Set.disjoint_left.mpr fun x hi hj => by
        obtain ⟨hx, hk⟩ := mem_piece.mp hi
        obtain ⟨_, hl⟩ := mem_piece.mp hj
        exact hij (e.symm.injective (hk.symm.trans hl))
      cover := by
        ext x
        exact ⟨fun hx => let ⟨i, hi⟩ := mem_iUnion.mp hx; (mem_piece.mp hi).1,
          fun hx => mem_iUnion.mpr ⟨e (C.key ⟨x, hx⟩),
            by simpa only [Equiv.symm_apply_apply] using
              (mem_piece.mpr ⟨hx, rfl⟩ : x ∈ piece (C.key ⟨x, hx⟩))⟩⟩
      proper := fun i => Section4.IsProperInvariant.subset_bounded hAi
        (fun _ hx => (mem_piece.mp hx).1)
        ⟨_, (map_ne_zero _).mpr (hp (e.symm i)).2, hinv (e.symm i)⟩
      point_mem := fun i => (hp (e.symm i)).1
      point_ne_zero := fun i => (hp (e.symm i)).2
      invariant := fun i => hinv (e.symm i) }
  refine ⟨⟨_, D, e, fun k => by simp [D, piece], fun i => by simp [D, point], ?_⟩⟩
  intro x hx
  simp only [D, Equiv.symm_apply_apply, point, Option.elim_none]
  by_contra! hlt
  have hz := (Section4.isInvariant_const_iff ((map_ne_zero _).mpr (hb k₀).2)).mp
    (hinv none x.val.2) x.val.1 (mem_piece.mpr ⟨x.property, hx⟩)
    (show (fun _ : Fin 1 => 0) ∈ openPolydisc O x.val.1 (O.valuation d) from
      mem_openPolydisc.mpr fun i => by simpa [Fin.eq_zero i, Valuation.map_neg] using hlt)
  obtain ⟨hzA, hzkey⟩ := mem_piece.mp hz
  exact hzero ⟨_, hzA⟩ rfl hzkey

private def PaperUnaryCapPartition.tag {S : SortedSubstructure M₀} {r : ℕ}
    {A : Set (Pt r)} {ι : Type u} {C : UnaryCapFamily (S := S) A ι}
    (D : PaperUnaryCapPartition C) (k : Option ι) : RV0 O :=
  natRVEmbedding O hO.out ((D.index k).val + 1)

private theorem PaperUnaryCapPartition.tag_injective {S : SortedSubstructure M₀} {r : ℕ}
    {A : Set (Pt r)} {ι : Type u} {C : UnaryCapFamily (S := S) A ι}
    (D : PaperUnaryCapPartition C) : Function.Injective D.tag :=
  fun _ _ h => D.index.injective (Fin.ext (Nat.add_right_cancel
    ((natRVEmbedding O hO.out).injective h)))

private theorem PaperUnaryCapPartition.tag_mem {S : SortedSubstructure M₀} {r : ℕ}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : Set (Pt r)} {ι : Type u} {C : UnaryCapFamily (S := S) A ι}
    (D : PaperUnaryCapPartition C) (k : Option ι) : D.tag k ∈ S.carrier .rv := by
  let B := subfieldOfFieldSubstructure F hF (vfReductOfSortedSubstructure O hO.out P S)
  exact natRVEmbedding_mem_base O hO.out P S (fun j =>
    (mem_subfieldOfFieldSubstructure F hF _ _).mp (natCast_mem B j)) _

private theorem PaperUnaryCapPartition.mem_piece {S : SortedSubstructure M₀} {r : ℕ}
    {A : Set (Pt r)} {ι : Type u} {C : UnaryCapFamily (S := S) A ι}
    (D : PaperUnaryCapPartition C) (x : A) {k : Option ι} (hx : C.key x = k) :
    x.val ∈ D.prep.piece (D.index k) := by
  rw [D.piece_eq]
  exact ⟨x, hx, rfl⟩

private theorem PaperUnaryCapPartition.prepared_piece {S : SortedSubstructure M₀} {r : ℕ}
    {A : Set (Pt r)} {ι : Type u} {C : UnaryCapFamily (S := S) A ι}
    (D : PaperUnaryCapPartition C) (x : A) {k : Option ι} (hx : C.key x = k) :
    let z := Section4.boundedPreparation O (D.prep.point (D.index k)) x.val
    partitionPreparation D.prep x.val = (z.1, Fin.snoc z.2 (D.tag k)) :=
  Section4.partitionPreparation_piece_eq D.prep (D.mem_piece x hx)

private theorem PaperUnaryCapPartition.piece_tag {S : SortedSubstructure M₀} {r : ℕ}
    {A : Set (Pt r)} {ι : Type u} {C : UnaryCapFamily (S := S) A ι}
    (D : PaperUnaryCapPartition C) (x : A) :
    (partitionPreparation D.prep x.val).2 (Fin.last (r + 1)) = D.tag (C.key x) := by
  rw [D.prepared_piece x rfl]
  let z := Section4.boundedPreparation O (D.prep.point (D.index (C.key x))) x.val
  change (Fin.snoc z.2 (D.tag (C.key x)) : Fin (r + 1 + 1) → RV0 O) _ = _
  simp

private theorem PaperUnaryCapPartition.cap_image {S : SortedSubstructure M₀} {r : ℕ}
    {A : Set (Pt r)} {ι : Type u} {C : UnaryCapFamily (S := S) A ι}
    (D : PaperUnaryCapPartition C)
    (hCaps : ∀ i, Subtype.val '' {x : A | C.key x = some i} =
      unaryDiscAt (C.seed i).val (O.valuation (C.radiusPoint i))) (i : ι) :
    partitionPreparation D.prep '' (Subtype.val '' {x : A | C.key x = some i}) =
      unaryDiscAt (partitionPreparation D.prep (C.seed i).val) (O.valuation (C.radiusPoint i)) := by
  rw [hCaps i]
  refine Section4.imageUnaryDiscOfTranslation fun a ha => ?_
  let p := C.seed i
  let b := C.radiusPoint i
  have hmem : ((fun _ : Fin 1 => a), p.val.2) ∈ unaryDiscAt p.val (O.valuation b) :=
    ⟨a, ha, rfl⟩
  obtain ⟨w, hw, he⟩ := (hCaps i).symm ▸ hmem
  rw [← he, D.prepared_piece w hw, D.prepared_piece (C.seed i) (C.seed_key i), D.capPoint i]
  rw [he]
  let c := p.val.1 0
  have hmove : O.valuation a < O.valuation b ↔ O.valuation c < O.valuation b :=
    Section4.moved_iff_of_close ha
  apply Prod.ext
  · funext j
    simp only [Section4.boundedPreparation, Fin.eq_zero j]
    change (if O.valuation a < O.valuation b then a + b else a) =
      (if O.valuation c < O.valuation b then c + b else c) + (a - c)
    simp only [hmove]
    split_ifs <;> ring
  · have hb := Section4.boundedPreparation_of_moved_iff (b := b) (y := p.val)
      (w := fun _ => a) (fun j => Fin.eq_zero j ▸ hmove)
    have ht := congrArg (Prod.snd : Pt (r + 1) → _) hb
    exact congrArg (fun t : Fin (r + 1) → RV0 O =>
      (Fin.snoc t (D.tag (some i)) : Fin (r + 1 + 1) → RV0 O)) ht

private theorem PaperUnaryCapPartition.prepared_live {S : SortedSubstructure M₀} {r : ℕ}
    {A : Set (Pt r)} {ι : Type u} {C : UnaryCapFamily (S := S) A ι}
    (D : PaperUnaryCapPartition C) (x : A) {k : Option ι} (hx : C.key x = k)
    (h : O.valuation (D.prep.point (D.index k)) ≤ O.valuation (x.val.1 0)) :
    partitionPreparation D.prep x.val =
      (x.val.1, Fin.snoc (Fin.append x.val.2 (fun _ => rv O 1)) (D.tag k)) ∧
    partitionPreparationMask D.prep (partitionPreparation D.prep x.val) = Finset.univ := by
  have hle (i : Fin 1) := Fin.eq_zero i ▸ h
  refine ⟨?_, Finset.eq_univ_of_forall fun i => ?_⟩
  · rw [D.prepared_piece x hx]
    simp [Section4.boundedPreparation, fun i => not_lt.mpr (hle i)]
  · exact (Section4.mem_partitionPreparationMask D.prep (D.mem_piece x hx) i).mpr
      (not_lt.mpr (hle i))

private theorem PaperUnaryCapPartition.prepared_collapsed {S : SortedSubstructure M₀} {r : ℕ}
    {A : Set (Pt r)} {ι : Type u} {C : UnaryCapFamily (S := S) A ι}
    (D : PaperUnaryCapPartition C) (x : A) {i : ι} (hx : C.key x = some i)
    (h : O.valuation (x.val.1 0) < O.valuation (C.radiusPoint i)) :
    partitionPreparation D.prep x.val =
      (fun j => x.val.1 j + C.radiusPoint i,
        Fin.snoc (Fin.append x.val.2 (fun _ => rv O 2)) (D.tag (some i))) ∧
    partitionPreparationMask D.prep (partitionPreparation D.prep x.val) = ∅ := by
  have hlt (j : Fin 1) : O.valuation (x.val.1 j) < O.valuation (C.radiusPoint i) :=
    Fin.eq_zero j ▸ h
  refine ⟨?_, ?_⟩
  · rw [D.prepared_piece x hx, D.capPoint i]
    simp [Section4.boundedPreparation, hlt]
  · ext j
    rw [Section4.mem_partitionPreparationMask D.prep (D.mem_piece x hx) j, D.capPoint i]
    simp [hlt j]

end IntegrationTCVF.Section4

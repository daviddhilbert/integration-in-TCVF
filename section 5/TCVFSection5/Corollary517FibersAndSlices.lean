module

public import TCVFSection5.ContractionComparison
public import TCVFSection5.Lemma514Preparation
public import TCVFSection5.Lemma516ProperSlice
public import TCVFSection5.Lemma516Terminals
public import TCVFSection5.Lemma515
public import TCVFSection5.Lemma516Unary
public import TCVFSection5.Lemma524SlicesAndTags
public import Mathlib.Logic.Equiv.Fin.Rotate
import all TCVFSection4.GammaDiamond
import all TCVFSection5.Lemma516ProperSlice
import all TCVFSection5.Lemma516Slices
import all TCVFSection5.Lemma516Unary
import all TCVFSection5.Lemma516Bookends

/-!
# Thin field fibers and ordered head slices

Thin definable loci have thin unary sections over generic tails. In a specified field order,
unary head slices inherit the graph and covariance properties used to compare pseudo and proper
contractions.
-/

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
attribute [local instance] Preorder.topology

private theorem fieldProjection_definable {n r : ℕ} {T : SortedSubstructure M₀}
    {N : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin r)))}
    (hN : SortedDefinableOver M₀ T.carrier N) :
    MixedPred T (I := Fin n) (R := Empty) (fun a _ => ∃ t, mixedPoint a t ∈ N) := by
  refine (((MixedPred.of_set hN).comap (Sum.inl : Fin n → Fin n ⊕ Empty)
    (Sum.inr : Fin r → Empty ⊕ Fin r)).exists_mixed (Y := Empty) (Z := Fin r)).congr fun a _ => ?_
  exact ⟨fun ⟨_, t, ht⟩ => ⟨t, ht⟩, fun ⟨t, ht⟩ => ⟨Empty.elim, t, ht⟩⟩

/-- The field projection of a definable mixed set of less than full field dimension has empty
interior. Naming RV coordinates leaves the field rank unchanged. -/
theorem corollary517_interior_fieldProjection {n r : ℕ} (I : VFDimensionInputs S)
    {N : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin r)))}
    (hN : SortedDefinableOver M₀ S.carrier N) (hDim : VFDimLT N n) :
    interior {a : Fin n → K | ∃ t, mixedPoint a t ∈ N} = ∅ := by
  let D := {a : Fin n → K | ∃ t, mixedPoint a t ∈ N}
  let V := {v : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) | v .vf ∈ D}
  have hDef : SortedDefinableOver M₀ S.carrier V :=
    ((fieldProjection_definable hN).comap id Empty.elim).to_set
  let y : Fin 0 → RV0 O := Fin.elim0
  have hFiber : sortedFiber (mixedTuple '' V) y = D := by
    ext a
    constructor
    · rintro ⟨v, hv, he⟩
      have hvf : v .vf = a := congrArg Prod.fst he
      exact hvf ▸ hv
    · exact fun ha => ⟨mixedPoint a y, ha, rfl⟩
  by_contra hEmpty
  have hInt : (interior D).Nonempty := nonempty_iff_ne_empty.mpr hEmpty
  have hRank : n ≤ projectionDimension D := by
    apply le_projectionDimension
    refine ⟨Function.Embedding.refl _, ?_⟩
    have hId : coordinateProjection (Function.Embedding.refl (Fin n)) =
        (id : (Fin n → K) → Fin n → K) := rfl
    rwa [hId, image_id]
  obtain ⟨a, ha, hEq⟩ := (vf_fiber_projection_rank S I.recovery I.rank hDef y (I.sat n 0 y)).2
    (hFiber.symm ▸ hInt.mono interior_subset)
  obtain ⟨t, ht⟩ : a ∈ D := hFiber ▸ ha
  have hDim' := hDim
  unfold VFDimLT at hDim'
  have hNe : (mixedTuple '' N).Nonempty := ⟨_, mixedPoint a t, ht, rfl⟩
  rw [vfDimensionWithBot, dimensionWithBot_of_nonempty hNe] at hDim'
  have hLe := (vf_fiber_projection_rank S I.recovery I.rank hN t (I.sat n r t)).1 a
    ⟨mixedPoint a t, ht, rfl⟩
  rw [hEq, hFiber] at hLe
  exact (WithBot.coe_lt_coe.mp hDim').not_ge
    (hRank.trans (hLe.trans (projectionDimension_fiber_le_vfDimension _ t)))

private theorem exists_tail_with_thin_section {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {γ : O.ValueGroup} (hγ : γ ≠ 0) :
    ∀ {n : ℕ} {T : SortedSubstructure M₀} {D : Set (Fin (n + 1) → K)},
      MixedPred T (I := Fin (n + 1)) (R := Empty) (fun a _ => a ∈ D) → interior D = ∅ →
      ∀ a : Fin n → K, ∃ b ∈ openPolydisc O a γ,
        interior {v : Fin 1 → K | Fin.snoc b (v 0) ∈ D} = ∅ := by
  intro n
  induction n with
  | zero =>
    intro T D _ hD a
    refine ⟨a, mem_openPolydisc_self hγ _, ?_⟩
    have he : {v : Fin 1 → K | Fin.snoc a (v 0) ∈ D} = D := by
      ext v
      have hv : Fin.snoc a (v 0) = v :=
        funext fun i => by rw [Fin.eq_zero i]; exact Fin.snoc_last _ _
      rw [mem_ofPred_eq, hv]
    rwa [he]
  | succ n ih =>
    intro T D hD hEmpty a
    let Bad : Set K := {x | (interior {z : Fin (n + 1) → K | Fin.cons x z ∈ D}).Nonempty}
    have hConv : letI convexFieldStructure := convexStructure O L; Def (convexLanguage L) D :=
      def_fixFiberParams I (Y := fun (_ : Empty → K) (_ : Empty → RV0 O) => D)
        (hD.comap Sum.inr id) Empty.elim Empty.elim
    have hBad : Bad.Finite := gammaDiamond_finite_interior_slices I hConv hEmpty
    haveI corollary517Order : OrderTopology K := ⟨rfl⟩
    obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
    have hOpen := isOpen_openDisc hO.out hc0 hc (a 0) hγ
    obtain ⟨lo, hi, ⟨hlo, hhi⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hOpen.mem_nhds (mem_openDisc_center O hγ (a 0)))
    obtain ⟨x, hx, hxBad⟩ := ((Set.Ioo_infinite (hlo.trans hhi)).sdiff hBad).nonempty
    let D' : Set (Fin (n + 1) → K) := {z | Fin.cons x z ∈ D}
    let ρ : Fin (n + 2) → Fin (n + 1) ⊕ Fin 1 := Fin.cons (.inr 0) Sum.inl
    let T' := (M₀).termGenerated (centerAssignment O hO.out P T (fun _ : Fin 1 => x))
    have hD' : MixedPred T' (I := Fin (n + 1)) (R := Empty) (fun z _ => z ∈ D') := by
      refine (mixedPred_fixTail (hD.comap ρ id) (fun _ => x)).congr fun v _ => ?_
      have hv : Sum.elim v (fun _ : Fin 1 => x) ∘ ρ = Fin.cons x v := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rw [hv]
      rfl
    obtain ⟨b, hb, hThin⟩ := ih hD' (not_nonempty_iff_eq_empty.mp hxBad) (Fin.tail a)
    refine ⟨Fin.cons x b, ?_, ?_⟩
    · rw [← Fin.cons_self_tail a]
      exact cons_mem_openPolydisc (hsub hx) hb
    · have h : {v : Fin 1 → K | Fin.snoc (Fin.cons x b) (v 0) ∈ D} =
          {v : Fin 1 → K | Fin.snoc b (v 0) ∈ D'} := by
        ext v
        change Fin.snoc (Fin.cons x b) (v 0) ∈ D ↔ Fin.cons x (Fin.snoc b (v 0)) ∈ D
        rw [Fin.cons_snoc_eq_snoc_cons]
      rw [h]
      exact hThin

/-- The nearby tail can be named over the original tail if the radius is named over the original
base. -/
theorem corollary517_exists_named_tail {n r : ℕ} (I : ContractionComparisonInputs S)
    {N : Set (SortedAssignment (CanonicalSort O) (MixedVariables (n + 1) (Fin r)))}
    (hN : SortedDefinableOver M₀ S.carrier N) (hDim : VFDimLT N (n + 1))
    {d : K} (hd : d ∈ S.carrier .vf) (hd₀ : d ≠ 0) (a : Fin n → K)
    (Ia : ContractionComparisonInputs (baseAt S a)) (σ : Equiv.Perm (Fin (n + 1))) :
    ∃ b ∈ openPolydisc O a (O.valuation d), (∀ i, b i ∈ (baseAt S a).carrier .vf) ∧
      interior {v : Fin 1 → K | ∃ t, mixedPoint (Fin.snoc b (v 0) ∘ σ) t ∈ N} = ∅ := by
  let T := baseAt S a
  let good (b : Fin n → K) := interior {v : Fin 1 → K | ∃ t,
    mixedPoint (Fin.snoc b (v 0) ∘ σ) t ∈ N} = ∅
  let ρ : Fin (n + 1) → Fin n ⊕ Fin 1 := Fin.lastCases (.inr 0) Sum.inl
  have hGood : MixedPred T (I := Fin n) (R := Empty) (fun b _ => good b) := by
    have hp := (fieldProjection_definable (hN.mono (le_baseAt a))).comap σ id
    refine (gammaDiamond_mixedPred_nonempty_interior Ia.covariance.section2.terms
      (hp.comap ρ id)).not.congr fun b _ => ?_
    have hρ (v : Fin 1 → K) : Sum.elim b v ∘ ρ = Fin.snoc b (v 0) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [ρ, Fin.snoc_last]
      · simp [ρ, Fin.snoc_castSucc]
    change (¬ (interior {v : Fin 1 → K | ∃ t,
      mixedPoint ((Sum.elim b v ∘ ρ) ∘ σ) t ∈ N}).Nonempty) ↔ good b
    simp only [hρ, not_nonempty_iff_eq_empty, good]
  have hNear : MixedPred T (I := Fin n) (R := Empty)
      (fun b _ => b ∈ openPolydisc O a (O.valuation d)) := by
    have h := MixedPred.iInter fun i : Fin n =>
      mixedPred_mem_openDisc_param (S := S) (R := Empty) I.covariance.section2.terms hd
        (.inr i : Fin n ⊕ Fin n) (.inl i)
    have he : (M₀).termGenerated (centerAssignment O hO.out P S a) = T := by
      rw [show centerAssignment O hO.out P S a = namedTuple S (fieldTupleAssignment a) by
        funext s x
        cases s <;> rfl]
    exact he ▸ (mixedPred_fixTail h a).congr (fun _ _ => Iff.rfl)
  let D := {z : Fin (n + 1) → K | ∃ t, mixedPoint z t ∈ N}
  let e := (Homeomorph.piCongrLeft (Y := fun _ => K) σ).symm
  have hInt : interior (e ⁻¹' D) = ∅ := by
    rw [← e.preimage_interior, corollary517_interior_fieldProjection I.vf.toVFDimensionInputs hN hDim,
      preimage_empty]
  have hD : MixedPred S (I := Fin (n + 1)) (R := Empty) (fun z _ => z ∈ e ⁻¹' D) :=
    (fieldProjection_definable hN).comap σ id
  obtain ⟨b, hb, hg⟩ := exists_tail_with_thin_section I.covariance
    ((map_ne_zero O.valuation).mpr hd₀) hD hInt a
  let X : Set (fieldAssignment n (CanonicalSort O)) :=
    {v | v .vf ∈ openPolydisc O a (O.valuation d) ∧ good (v .vf)}
  have hX : SortedDefinableOver M₀ T.carrier X := by
    exact hNear.and hGood
  obtain ⟨c, hc, hcT⟩ := Ia.points X hX ⟨fieldTupleAssignment b, hb, hg⟩
  exact ⟨c .vf, hc.1, hcT, hc.2⟩

/-- The union of two definable field loci with empty interior has empty interior. -/
theorem corollary517_interior_union {n : ℕ} (I : VFDimensionInputs S)
    {D F : Set (Fin n → K)}
    (dD : MixedPred S (I := Fin n) (R := Empty) (fun a _ => a ∈ D))
    (dF : MixedPred S (I := Fin n) (R := Empty) (fun a _ => a ∈ F))
    (hD : interior D = ∅) (hF : interior F = ∅) : interior (D ∪ F) = ∅ := by
  let X := {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) | x .vf ∈ D}
  let Y := {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) | x .vf ∈ F}
  have dX : SortedDefinableOver M₀ S.carrier X := (dD.comap id (Empty.elim : Empty → Fin 0)).to_set
  have dY : SortedDefinableOver M₀ S.carrier Y := (dF.comap id (Empty.elim : Empty → Fin 0)).to_set
  have small {D : Set (Fin n → K)} (hD : interior D = ∅) : VFDimLT
      {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) | x .vf ∈ D} n := by
    apply vfDimLT_of_interior_fiber
    intro _
    refine Set.eq_empty_of_subset_empty (hD ▸ interior_mono ?_)
    rintro a ⟨p, hp, he⟩
    have hv : p .vf = a := congrArg Prod.fst he
    exact hv ▸ hp
  have h := corollary517_interior_fieldProjection I (dX.union dY) (I.union dX dY (small hD) (small hF))
  have he : {a : Fin n → K | ∃ t, mixedPoint a t ∈ X ∪ Y} = D ∪ F := by
    ext a
    exact ⟨fun ⟨_, ha⟩ => ha, fun ha => ⟨Fin.elim0, ha⟩⟩
  rwa [he] at h

/-- The field tails at which a thin mixed locus has a thick unary section form a
definable field set of empty interior. -/
theorem corollary517_badTail {n r : ℕ} (I : ContractionComparisonInputs S)
    {N : Set (SortedAssignment (CanonicalSort O) (MixedVariables (n + 1) (Fin r)))}
    (hN : SortedDefinableOver M₀ S.carrier N) (hDim : VFDimLT N (n + 1))
    (σ : Equiv.Perm (Fin (n + 1))) :
    let Bad : Set (Fin n → K) := {a | (interior {v : Fin 1 → K | ∃ t,
      mixedPoint (Fin.cons (v 0) a ∘ σ.symm) t ∈ N}).Nonempty}
    MixedPred S (I := Fin n) (R := Empty) (fun a _ => a ∈ Bad) ∧ interior Bad = ∅ := by
  let τ := σ.symm.trans (finRotate (n + 1)).symm
  let D := {z : Fin (n + 1) → K | ∃ t, mixedPoint z t ∈ N}
  let e := (Homeomorph.piCongrLeft (Y := fun _ => K) τ).symm
  have hD : MixedPred S (I := Fin (n + 1)) (R := Empty) (fun z _ => z ∈ e ⁻¹' D) :=
    (fieldProjection_definable hN).comap τ id
  have hInt : interior (e ⁻¹' D) = ∅ := by
    rw [← e.preimage_interior, corollary517_interior_fieldProjection I.vf.toVFDimensionInputs hN hDim,
      preimage_empty]
  have he (a : Fin n → K) (x : K) : Fin.snoc a x ∘ τ = Fin.cons x a ∘ σ.symm := by
    rw [Fin.snoc_eq_cons_rotate]
    funext j
    change Fin.cons (α := fun _ => K) x a (finRotate (n + 1) (τ j)) =
      Fin.cons (α := fun _ => K) x a (σ.symm j)
    simp [τ]
  refine ⟨?_, ?_⟩
  · let ρ : Fin (n + 1) → Fin n ⊕ Fin 1 := Fin.lastCases (.inr 0) Sum.inl
    refine (gammaDiamond_mixedPred_nonempty_interior I.covariance.section2.terms
      (hD.comap ρ id)).congr fun b _ => ?_
    have hρ (v : Fin 1 → K) : Sum.elim b v ∘ ρ = Fin.snoc b (v 0) := by
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [ρ, Fin.snoc_last]
      · simp [ρ, Fin.snoc_castSucc]
    change (interior {v : Fin 1 → K | ∃ t, mixedPoint ((Sum.elim b v ∘ ρ) ∘ τ) t ∈ N}).Nonempty ↔ _
    simp only [hρ, he, mem_ofPred_eq]
  · apply not_nonempty_iff_eq_empty.mp
    rintro ⟨a, ha⟩
    haveI corollary517BadOrder : OrderTopology K := ⟨rfl⟩
    obtain ⟨c, hc0, hc⟩ := I.covariance.section2.nontrivial
    obtain ⟨γ, hγ, hsub⟩ := exists_openPolydisc_subset_of_mem_nhds hc0 hc
      (mem_interior_iff_mem_nhds.mp ha)
    obtain ⟨b, hb, hbThin⟩ := exists_tail_with_thin_section I.covariance hγ hD hInt a
    have hSet : {v : Fin 1 → K | Fin.snoc b (v 0) ∈ e ⁻¹' D} = {v : Fin 1 → K | ∃ t,
        mixedPoint (Fin.cons (v 0) b ∘ σ.symm) t ∈ N} := by
      ext v
      change (∃ t, mixedPoint (Fin.snoc b (v 0) ∘ τ) t ∈ N) ↔ _
      rw [he]
      rfl
    rw [hSet] at hbThin
    exact (hsub hb : (interior {v : Fin 1 → K | ∃ t,
      mixedPoint (Fin.cons (v 0) b ∘ σ.symm) t ∈ N}).Nonempty).ne_empty hbThin

section OrderedHeadSlices

local notation "Point[" n ", " r "]" => PreparationPoint O (Fin n) (Fin r)
variable {n m l k : ℕ}

namespace ContractionPair

private theorem inFieldOrder_formGraph (A : ContractionPair S n m k) (σ : Equiv.Perm (Fin n)) :
    IntegrationTCVF.Section4.formGraph (fun p : Point[n, m] => A.form (p.1 ∘ σ.symm, p.2)) ''
      ((A.head.family A.definable).permuteVF σ).carrier = (A.graphFamily.permuteVF σ).carrier := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(q.1 ∘ σ.symm, q.2), hq, rfl⟩
  · rintro ⟨q, hq, hEq⟩
    have hv : q.1 = p.1 ∘ σ.symm := congrArg Prod.fst hEq
    have ht : Fin.snoc q.2 (A.form q) = p.2 := congrArg Prod.snd hEq
    refine ⟨(p.1, q.2), ?_, Prod.ext rfl ?_⟩
    · change (p.1 ∘ σ.symm, q.2) ∈ A.carrier
      simpa only [← hv, Prod.eta] using hq
    · change Fin.snoc q.2 (A.form (p.1 ∘ σ.symm, q.2)) = p.2
      simpa only [← hv, Prod.eta] using ht

/-- Present the field coordinates in the specified contraction order. -/
@[expose] def inFieldOrder (A : ContractionPair S n m k) (σ : Equiv.Perm (Fin n)) :
    ContractionPair S n m k where
  carrier := ((A.head.family A.definable).permuteVF σ).carrier
  definable := ((A.head.family A.definable).permuteVF σ).definable
  head := ⟨A.head.le, fun p hp i => A.head.nonzero (p.1 ∘ σ.symm, p.2) hp i,
    fun a t => A.head.finite (a ∘ σ.symm) t⟩
  form p := A.form (p.1 ∘ σ.symm, p.2)
  nonzero p hp := A.nonzero (p.1 ∘ σ.symm, p.2) hp
  graph := by
    rw [inFieldOrder_formGraph]
    exact (A.graphFamily.permuteVF σ).definable

theorem inFieldOrder_graphFamily (A : ContractionPair S n m k) (σ : Equiv.Perm (Fin n)) :
    (A.inFieldOrder σ).graphFamily = A.graphFamily.permuteVF σ := by
  have h := A.inFieldOrder_formGraph σ
  unfold graphFamily RetainedFieldFamily.permuteVF at h ⊢
  congr

private theorem fromSorted_sharp (A : ContractionPair S n m 0) :
    fromSorted A.sharp.carrier = A.graphFamily.carrier :=
  Set.ext fun x => A.sharp_zero_mem (mixedPoint x.1 x.2)

/-- Restrict to the line in the first coordinate of `σ` over the given tail. -/
@[expose] def orderedHeadSlice (A : ContractionPair S (n + 1) m k)
    (σ : Equiv.Perm (Fin (n + 1))) (a : Fin n → K) : ContractionPair (baseAt S a) 1 m k :=
  (A.inFieldOrder σ).fieldTailSlice a

theorem orderedHeadSlice_graphFamily (A : ContractionPair S (n + 1) m k)
    (σ : Equiv.Perm (Fin (n + 1))) (a : Fin n → K) :
    (A.orderedHeadSlice σ a).graphFamily = (A.graphFamily.permuteVF σ).fieldTailSlice
      (fieldTupleAssignment a) := by
  rw [orderedHeadSlice, fieldTailSlice_graphFamily, inFieldOrder_graphFamily]

theorem orderedHeadSlice_sharp (A : ContractionPair S (n + 1) m 0)
    (σ : Equiv.Perm (Fin (n + 1))) (a : Fin n → K) :
    fromSorted (A.orderedHeadSlice σ a).sharp.carrier =
      {p : Point[1, (m + 1)] | (Fin.cons (p.1 0) a ∘ σ.symm, p.2) ∈ fromSorted A.sharp.carrier} := by
  rw [fromSorted_sharp, fromSorted_sharp]
  change IntegrationTCVF.Section4.formGraph (fun p : Point[1, m] =>
    (A.inFieldOrder σ).form (Fin.cons (p.1 0) a, p.2)) '' headFiber (A.inFieldOrder σ).carrier a = _
  rw [(A.inFieldOrder σ).slice_formGraph a]
  change headFiber (IntegrationTCVF.Section4.formGraph (fun p : Point[(n + 1), m] => A.form (p.1 ∘ σ.symm, p.2)) ''
    ((A.head.family A.definable).permuteVF σ).carrier) a = _
  rw [A.inFieldOrder_formGraph σ]
  rfl

end ContractionPair

/-- Reindex the field coordinates in the source and target in the same order. -/
@[expose] def orderedPointEquiv (σ : Equiv.Perm (Fin (n + 1))) (r : ℕ) : Point[(n + 1), r] ≃ Point[(n + 1), r] where
  toFun p := (p.1 ∘ σ, p.2)
  invFun p := (p.1 ∘ σ.symm, p.2)
  left_inv p := Prod.ext (funext fun i => congrArg p.1 (σ.apply_symm_apply i)) rfl
  right_inv p := Prod.ext (funext fun i => congrArg p.1 (σ.symm_apply_apply i)) rfl

@[expose] def orderedMap {r s : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (f : Point[(n + 1), r] → Point[(n + 1), s]) : Point[(n + 1), r] → Point[(n + 1), s] :=
  orderedPointEquiv (O := O) σ s ∘ f ∘ (orderedPointEquiv (O := O) σ r).symm

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem orderedMap_bijOn {r s : ℕ} {A : Set (Point[n + 1, r])} {B : Set (Point[n + 1, s])}
    {f : Point[n + 1, r] → Point[n + 1, s]} (σ : Equiv.Perm (Fin (n + 1))) (h : BijOn f A B) :
    BijOn (orderedMap (O := O) σ f) ((orderedPointEquiv (O := O) σ r).symm ⁻¹' A)
      ((orderedPointEquiv (O := O) σ s).symm ⁻¹' B) := by
  let er := orderedPointEquiv (O := O) σ r
  let es := orderedPointEquiv (O := O) σ s
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change es.symm (es (f (er.symm x))) ∈ B
    rw [es.symm_apply_apply]
    exact h.mapsTo hx
  · intro x hx y hy he
    exact er.symm.injective (h.injOn hx hy (es.injective he))
  · intro y hy
    obtain ⟨x, hx, he⟩ := h.surjOn hy
    refine ⟨er x, ?_, ?_⟩
    · change er.symm (er x) ∈ A
      simpa only [Equiv.symm_apply_apply] using hx
    · change es (f (er.symm (er x))) = y
      rw [er.symm_apply_apply, he, es.apply_symm_apply]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem orderedMap_keep {r s : ℕ} {A : Set (Point[n + 1, r])}
    {f : Point[n + 1, r] → Point[n + 1, s]} (σ : Equiv.Perm (Fin (n + 1)))
    (h : RelativelyUnaryOn (σ 0) A f) :
    ∀ p ∈ (orderedPointEquiv (O := O) σ r).symm ⁻¹' A,
      (orderedMap (O := O) σ f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ := by
  intro p hp
  funext i
  change (f ((orderedPointEquiv (O := O) σ r).symm p)).1 (σ i.succ) = p.1 i.succ
  exact (h _ hp _ (σ.injective.ne (Fin.succ_ne_zero i))).trans
    (congrArg p.1 (σ.symm_apply_apply i.succ))

theorem orderedMap_graph {r s : ℕ} {A : Set (Point[n + 1, r])}
    {f : Point[n + 1, r] → Point[n + 1, s]} (σ : Equiv.Perm (Fin (n + 1)))
    (h : MixedPred S (GraphOn A f)) :
    MixedPred S (GraphOn ((orderedPointEquiv (O := O) σ r).symm ⁻¹' A) (orderedMap (O := O) σ f)) := by
  refine (h.comap (Sum.map σ.symm σ.symm) id).congr fun v t => ?_
  let p : Point[(n + 1), r] := (v ∘ Sum.inl, t ∘ Sum.inl)
  let q : Point[(n + 1), s] := (v ∘ Sum.inr, t ∘ Sum.inr)
  change ((orderedPointEquiv (O := O) σ r).symm p ∈ A ∧
    f ((orderedPointEquiv (O := O) σ r).symm p) = (orderedPointEquiv (O := O) σ s).symm q) ↔
    ((orderedPointEquiv (O := O) σ r).symm p ∈ A ∧ orderedMap (O := O) σ f p = q)
  refine and_congr_right fun _ => ?_
  exact ⟨fun he => (congrArg (orderedPointEquiv (O := O) σ s) he).trans (Equiv.apply_symm_apply _ _),
    fun he => (Equiv.symm_apply_apply _ _).symm.trans
      (congrArg (orderedPointEquiv (O := O) σ s).symm he)⟩

private theorem orderedSet_bounded {q : ℕ} {X : Set (Point[n + 1, q])}
    (σ : Equiv.Perm (Fin (n + 1)))
    (h : IsBoundedVF O (Prod.fst '' X)) :
    IsBoundedVF O (Prod.fst '' ((orderedPointEquiv (O := O) σ q).symm ⁻¹' X)) := by
  obtain ⟨γ, hγ, hb⟩ := (isBoundedVF_iff _).mp h
  refine (isBoundedVF_iff _).mpr ⟨γ, hγ, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ j
  let p' := (orderedPointEquiv (O := O) σ q).symm p
  have he := hb p'.1 ⟨p', hp, rfl⟩ (σ j)
  change O.valuation (p.1 (σ.symm (σ j))) ≤ γ at he
  simpa only [Equiv.symm_apply_apply] using he

private theorem orderedSet_doublyBounded {q : ℕ} {X : Set (Point[n + 1, q])}
    (σ : Equiv.Perm (Fin (n + 1)))
    (h : IsDoublyBoundedRV O (Prod.snd '' X)) :
    IsDoublyBoundedRV O (Prod.snd '' ((orderedPointEquiv (O := O) σ q).symm ⁻¹' X)) :=
  isDoublyBoundedRV_mono h (by
    rintro t ⟨p, hp, rfl⟩
    exact ⟨(orderedPointEquiv (O := O) σ q).symm p, hp, rfl⟩)

theorem orderedMap_properCovariant {r s : ℕ} {A : Set (Point[n + 1, r])}
    {f : Point[n + 1, r] → Point[n + 1, s]} (σ : Equiv.Perm (Fin (n + 1)))
    (h : IsProperCovariant (L := L) O P A f)
    (hinj : InjOn f A) :
    IsProperCovariant (L := L) O P ((orderedPointEquiv (O := O) σ r).symm ⁻¹' A) (orderedMap σ f) := by
  let D := (orderedPointEquiv (O := O) σ r).symm ⁻¹' A
  let g := orderedMap σ f
  let π (a : Fin (n + 1) → K) := a ∘ σ.symm
  have hπ (a : Fin (n + 1) → K) : π (a ∘ σ) = a :=
    funext fun i => congrArg a (σ.apply_symm_apply i)
  have hπ' (a : Fin (n + 1) → K) : π a ∘ σ = a :=
    funext fun i => congrArg a (σ.symm_apply_apply i)
  have dom (u : Fin r → RV0 O) (v : Fin s → RV0 O) : fiberDom D g u v = π ⁻¹' fiberDom A f u v := rfl
  have ran (u : Fin r → RV0 O) (v : Fin s → RV0 O) : fiberRan D g u v = π ⁻¹' fiberRan A f u v := by
    ext y
    constructor
    · rintro ⟨x, hx, he⟩
      refine ⟨π x, hx, ?_⟩
      rw [← he]
      exact (hπ (f (π x, u)).1).symm
    · rintro ⟨x, hx, he⟩
      refine ⟨x ∘ σ, ?_, ?_⟩
      · rw [dom, mem_preimage, hπ]
        exact hx
      · change (f (π (x ∘ σ), u)).1 ∘ σ = y
        change (f (x, u)).1 = π y at he
        rw [hπ, he, hπ']
  have hIndex : fiberIndex D g = fiberIndex A f := by
    ext u
    change (fiberDom D g (leftPart u) (rightPart u)).Nonempty ↔ _
    rw [dom]
    refine ⟨fun ⟨x, hx⟩ => ⟨π x, hx⟩, fun ⟨x, hx⟩ => ⟨x ∘ σ, ?_⟩⟩
    change π (x ∘ σ) ∈ fiberDom A f (leftPart u) (rightPart u)
    rwa [hπ]
  have hImage : g '' D = (orderedPointEquiv (O := O) σ s).symm ⁻¹' (f '' A) :=
    (orderedMap_bijOn σ ⟨mapsTo_image f A, hinj, surjOn_image f A⟩).image_eq
  obtain ⟨α, β, hα, hβ, hr⟩ := h.radii
  refine ⟨orderedSet_bounded σ h.bounded_dom, hImage.symm ▸ orderedSet_bounded σ h.bounded_ran,
    orderedSet_doublyBounded σ h.doublyBounded_dom, hImage.symm ▸ orderedSet_doublyBounded σ h.doublyBounded_ran,
    α, β, hIndex.symm ▸ hα, hIndex.symm ▸ hβ, ?_⟩
  intro u hu
  obtain ⟨ha, hb, hc, hd, he⟩ := hr u (hIndex ▸ hu)
  refine ⟨ha, hb, fun x hx y hy near j => hc (π x) hx (π y) hy (fun i => near (σ.symm i)) (σ j), ?_, ?_⟩
  · rw [dom]
    exact isInvariant_iff.mpr fun x y near => (isInvariant_iff.mp hd) _ _ (fun i => near (σ.symm i))
  · rw [ran]
    exact isInvariant_iff.mpr fun x y near => (isInvariant_iff.mp he) _ _ (fun i => near (σ.symm i))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Restrict a map that fixes the tail to the unary slice in a named fiber. -/
theorem headFiberMap_bijOn_of_keep {r s : ℕ} {A : Set (Point[n + 1, r])}
    {B : Set (Point[n + 1, s])} {f : Point[n + 1, r] → Point[n + 1, s]}
    (h : BijOn f A B)
    (keep : ∀ p ∈ A, (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ) (a : Fin n → K) :
    BijOn (headFiberMap f a) (headFiber A a) (headFiber B a) := by
  let emb (p : Point[1, r]) : Point[(n + 1), r] := (Fin.cons (p.1 0) a, p.2)
  let emb' (p : Point[1, s]) : Point[(n + 1), s] := (Fin.cons (p.1 0) a, p.2)
  have hLift (p : Point[1, r]) (hp : p ∈ headFiber A a) : emb' (headFiberMap f a p) = f (emb p) := by
    change (Fin.cons ((f (emb p)).1 0) a, (f (emb p)).2) = f (emb p)
    have ha : (f (emb p)).1 ∘ Fin.succ = a := (keep _ hp).trans (Fin.cons_comp_succ _ _)
    exact Prod.ext (ha ▸ Fin.cons_self_tail _) rfl
  refine ⟨fun p hp => ?_, fun p hp q hq he => ?_, ?_⟩
  · change emb' (headFiberMap f a p) ∈ B
    rw [hLift p hp]
    exact h.mapsTo hp
  · have hEq : f (emb p) = f (emb q) := (hLift p hp).symm.trans ((congrArg emb' he).trans (hLift q hq))
    have hEmb := h.injOn hp hq hEq
    exact Prod.ext (funext fun i => by rw [Fin.eq_zero i]; exact congrFun (congrArg Prod.fst hEmb) 0)
      (congrArg (fun z : Point[n + 1, r] => z.2) hEmb)
  · intro q hq
    obtain ⟨p, hp, he⟩ := h.surjOn hq
    have ht : p.1 ∘ Fin.succ = a := (keep p hp).symm.trans
      ((congrArg (fun y : Point[(n + 1), s] => y.1 ∘ Fin.succ) he).trans (Fin.cons_comp_succ _ _))
    let x : Point[1, r] := (fun _ => p.1 0, p.2)
    have hx : emb x = p := Prod.ext (by
      change Fin.cons (p.1 0) a = p.1
      rw [← ht]
      exact Fin.cons_self_tail p.1) rfl
    have hxA : x ∈ headFiber A a := by
      change emb x ∈ A
      rwa [hx]
    refine ⟨x, hxA, Prod.ext ?_ ?_⟩
    · funext i
      change (f (emb x)).1 0 = q.1 i
      rw [hx, he, Fin.eq_zero i]
      rfl
    · change (f (emb x)).2 = q.2
      rw [hx, he]

theorem headFiberMap_graph_of_keep {r s : ℕ} {A : Set (Point[n + 1, r])}
    {f : Point[n + 1, r] → Point[n + 1, s]} (h : MixedPred S (GraphOn A f))
    (keep : ∀ p ∈ A, (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ) (a : Fin n → K) :
    MixedPred (baseAt S a) (GraphOn (headFiber A a) (headFiberMap f a)) := by
  let ρ : Fin (n + 1) ⊕ Fin (n + 1) → (Fin 1 ⊕ Fin 1) ⊕ Fin n :=
    Sum.elim (Fin.cases (.inl (.inl 0)) Sum.inr) (Fin.cases (.inl (.inr 0)) Sum.inr)
  have hg : (M₀).termGenerated (centerAssignment O hO.out P S a) = baseAt S a := by
    rw [show centerAssignment O hO.out P S a = namedTuple S (fieldTupleAssignment a) by
      funext t x
      cases t <;> rfl]
  have hh : MixedPred (baseAt S a) (fun v t => GraphOn A f (Sum.elim v a ∘ ρ) t) :=
    hg ▸ mixedPred_fixTail (h.comap ρ id) a
  refine hh.congr fun v t => ?_
  have hL : (Sum.elim v a ∘ ρ) ∘ Sum.inl = Fin.cons (v (.inl 0)) a :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  have hR : (Sum.elim v a ∘ ρ) ∘ Sum.inr = Fin.cons (v (.inr 0)) a :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  unfold GraphOn
  rw [hL, hR]
  refine and_congr_right fun hp => ?_
  constructor
  · intro he
    refine Prod.ext ?_ (congrArg (fun z : Point[n + 1, s] => z.2) he)
    funext i
    rw [Fin.eq_zero i]
    exact congrFun (congrArg Prod.fst he) 0
  · intro he
    refine Prod.ext (funext fun i => Fin.cases ?_ (fun j => ?_) i)
      (congrArg (fun z : Point[1, s] => z.2) he)
    · exact congrFun (congrArg Prod.fst he) 0
    · exact congrFun (keep _ hp) j


/-- Each regular tail of a relatively unary diamond step inherits a unary diamond step. -/
theorem ContractionPair.exists_orderedHeadSlice_diamond (I : ContractionComparisonInputs S)
    (A : ContractionPair S (n + 1) m 0) (B : ContractionPair S (n + 1) l 0)
    (σ : Equiv.Perm (Fin (n + 1))) (f : DiamondStep A.sharp B.sharp)
    (unary : RelativelyUnaryOn (σ 0) (fromSorted A.sharp.carrier) f.map)
    (hA : IsProperInvariant O (fromSorted A.sharp.carrier)) :
    ∃ N : Set (SortedAssignment (CanonicalSort O) (MixedVariables (n + 1) (Fin (m + 1)))),
      SortedDefinableOver M₀ S.carrier N ∧ VFDimLT N (n + 1) ∧
      ∀ a : Fin n → K,
        interior {v : Fin 1 → K | ∃ t, mixedPoint (Fin.cons (v 0) a ∘ σ.symm) t ∈ N} = ∅ →
        Nonempty (DiamondStep (A.orderedHeadSlice σ a).sharp (B.orderedHeadSlice σ a).sharp) := by
  obtain ⟨N, hN, hDim, hLaw⟩ := diamond_regular_jacobian I.vf (rv O)
    A.sharp.definable B.sharp.definable f.injOn f.image f.graph f.jacobian
  refine ⟨N, hN, hDim, ?_⟩
  intro a ha
  let X := fromSorted A.sharp.carrier
  let Y := fromSorted B.sharp.carrier
  let X' := (orderedPointEquiv (O := O) σ (m + 1)).symm ⁻¹' X
  let Y' := (orderedPointEquiv (O := O) σ (l + 1)).symm ⁻¹' Y
  let F := orderedMap σ f.map
  let g := headFiberMap F a
  let A' := (A.orderedHeadSlice σ a).sharp
  let B' := (B.orderedHeadSlice σ a).sharp
  have hA' : fromSorted A'.carrier = headFiber X' a := A.orderedHeadSlice_sharp σ a
  have hB' : fromSorted B'.carrier = headFiber Y' a := B.orderedHeadSlice_sharp σ a
  have keep : ∀ p ∈ X', (F p).1 ∘ Fin.succ = p.1 ∘ Fin.succ := orderedMap_keep σ unary
  have hb : BijOn f.map X Y := by
    change BijOn f.map (fromSorted A.sharp.carrier) (fromSorted B.sharp.carrier)
    rw [← f.image]
    exact ⟨mapsTo_image _ _, f.injOn, surjOn_image _ _⟩
  have hbij : BijOn g (headFiber X' a) (headFiber Y' a) :=
    headFiberMap_bijOn_of_keep (orderedMap_bijOn σ hb) keep a
  have hg : MixedPred (baseAt S a) (GraphOn (headFiber X' a) g) :=
    headFiberMap_graph_of_keep (orderedMap_graph σ f.graph) keep a
  have hCov : IsProperCovariant (L := L) O P (headFiber X' a) g :=
    headFiberMap_properCovariant (orderedMap_properCovariant σ f.covariant f.injOn) keep a hg
  have hBij : BijOn g (fromSorted A'.carrier) (fromSorted B'.carrier) :=
    (congrArg₂ (BijOn g) hA'.symm hB'.symm).mp hbij
  have hGraph : MixedPred (baseAt S a) (GraphOn (fromSorted A'.carrier) g) :=
    (congrArg (fun C => MixedPred (baseAt S a) (GraphOn C g)) hA'.symm).mp hg
  have hCov' : IsProperCovariant (L := L) O P (fromSorted A'.carrier) g :=
    (congrArg (fun C => IsProperCovariant (L := L) O P C g) hA'.symm).mp hCov
  let emb (v : Fin 1 → K) : Fin (n + 1) → K := Fin.cons (v 0) a ∘ σ.symm
  let N' := {p : SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin (m + 1))) |
    mixedPoint (emb (p .vf)) (p .rv) ∈ N}
  have hN' : SortedDefinableOver M₀ (baseAt S a).carrier N' := by
    let W : Set (Point[n + 1, m + 1]) := {p | mixedPoint (p.1 ∘ σ.symm) p.2 ∈ N}
    have hN0 : MixedPred S (fun v t => (v, t) ∈ W) := (MixedPred.of_set hN).comap σ.symm id
    have hh := headFiber_mixedPred hN0 a
    have hbase : (M₀).termGenerated (centerAssignment O hO.out P S a) = baseAt S a := by
      rw [show centerAssignment O hO.out P S a = namedTuple S (fieldTupleAssignment a) by
        funext z j
        cases z <;> rfl]
    exact (hbase ▸ hh : MixedPred (baseAt S a)
      (fun v t => mixedPoint (emb v) t ∈ N)).to_set
  have hDim' : VFDimLT N' 1 := by
    apply vfDimLT_of_interior_fiber
    intro t
    refine Set.eq_empty_of_subset_empty (ha ▸ interior_mono ?_)
    rintro v ⟨p, hp, he⟩
    have h1 : p .vf = v := congrArg Prod.fst he
    have h2 : p .rv = t := congrArg Prod.snd he
    refine ⟨t, ?_⟩
    change mixedPoint (emb (p .vf)) (p .rv) ∈ N at hp
    rw [h1, h2] at hp
    exact hp
  refine ⟨⟨g, Or.inl ⟨0, fun _ _ j hj => (hj (Fin.eq_zero j)).elim⟩,
    hBij.injOn, hBij.image_eq, hGraph, ?_, hCov', N', hN', hDim', ?_⟩⟩
  · intro s t
    have hEmb : Continuous emb := by
      apply continuous_pi
      intro j
      change Continuous fun v : Fin 1 → K => Fin.cons (α := fun _ => K) (v 0) a (σ.symm j)
      refine Fin.cases (continuous_apply 0) (fun _ => continuous_const) (σ.symm j)
    have hProj : Continuous (fun v : Fin (n + 1) → K => fun _ : Fin 1 => v (σ 0)) :=
      continuous_pi fun _ => continuous_apply _
    apply hProj.comp_continuousOn ((f.cont s t).comp hEmb.continuousOn ?_)
    intro v hv
    exact ⟨Set.ext_iff.mp hA' (v, s) |>.mp hv.1, hv.2⟩
  · intro x hx hxN J hJ
    have hxX : (emb (x .vf), x .rv) ∈ X :=
      (Set.ext_iff.mp hA' _).mp ((mem_fromSorted_iff x).mp hx)
    let u := mixedPoint (emb (x .vf)) (x .rv)
    have hu : u ∈ A.sharp.carrier := (mem_fromSorted_iff u).mpr hxX
    obtain ⟨J₀, -, hJ₀, hForm⟩ := hLaw ⟨u, hu⟩ hxN
    obtain ⟨γ, hγ, hInv⟩ := hA.radius
    obtain ⟨c, hc0, hc⟩ := I.covariance.section2.nontrivial
    haveI corollary517SliceOrder : OrderTopology K := ⟨rfl⟩
    have hOpen := (hInv (x .rv)).isOpen hO.out hc0 hc hγ
    have hPart := gammaDiamond_relUnary_jacobian (i := σ 0) hOpen hxX
      (fun b hb j hn => unary (b, x .rv) hb j hn) hJ₀
    obtain ⟨M, hM, hdet⟩ := hJ
    have hLocal : HasOrderDerivativeAt (fun z => (g (Function.update (x .vf) 0 z, x .rv)).1 0)
        (x .vf 0) J := by
      have hJval : M 0 0 = J := (Matrix.det_fin_one M).symm.trans hdet
      exact hJval ▸ hM 0 0
    have hEq : (fun z => (g (Function.update (x .vf) 0 z, x .rv)).1 0) =
        fun z => (f.map (Function.update (emb (x .vf)) (σ 0) z, x .rv)).1 (σ 0) := by
      funext z
      change (f.map (Fin.cons ((Function.update (x .vf) 0 z) 0) a ∘ σ.symm, x .rv)).1 (σ 0) = _
      rw [Function.update_self]
      apply congrArg (fun b : Fin (n + 1) → K => (f.map (b, x .rv)).1 (σ 0))
      funext j
      by_cases hj : j = σ 0
      · subst j
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Fin.cons_zero, Function.update_self]
      · rw [Function.update_of_ne hj]
        have hn : σ.symm j ≠ 0 := fun h => hj ((σ.apply_symm_apply j).symm.trans (congrArg σ h))
        obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero hn
        simp only [Function.comp_apply, ← hi, emb, Fin.cons_succ]
    have hAt : (emb (x .vf)) (σ 0) = x .vf 0 := by simp [emb]
    have hJ' : J = J₀ := hLocal.unique (hEq.symm ▸ hAt ▸ hPart)
    rw [hJ']
    have hy := hBij.mapsTo ((mem_fromSorted_iff x).mp hx)
    have hyY : f.map (emb (x .vf), x .rv) ∈ Y := by
      change f.map (emb (x .vf), x .rv) ∈ fromSorted B.sharp.carrier
      rw [← f.image]
      exact mem_image_of_mem _ hxX
    have hformA : MuVFObject.formExt A' (x .vf, x .rv) =
        MuVFObject.formExt A.sharp (emb (x .vf), x .rv) := by
      rw [MuVFObject.formExt_of_mem A' ((mem_fromSorted_iff x).mp hx),
        MuVFObject.formExt_of_mem A.sharp hxX]
      rfl
    have hformB : MuVFObject.formExt B' (g (x .vf, x .rv)) =
        MuVFObject.formExt B.sharp (f.map (emb (x .vf), x .rv)) := by
      calc
        _ = (g (x .vf, x .rv)).2 (Fin.last l) := MuVFObject.formExt_of_mem B' hy
        _ = (f.map (emb (x .vf), x .rv)).2 (Fin.last l) := rfl
        _ = _ := (MuVFObject.formExt_of_mem B.sharp hyY).symm
    exact hformA.trans (hForm.trans (congrArg (· * rv O J₀) hformB.symm))


section Reading

local notation "Fam" => RetainedFieldFamily M₀ S

private theorem unaryContraction_read {kind : SpecialKind} (I : RVAlgebraInputs S)
    (A : ContractionPair S 1 m 0) {X : Fam 1 0} (hX : X = A.graphFamily)
    {V : Fam 0 1} {f : PreparationPoint O (Fin 1) X.tags → PreparationPoint O (Fin 1) V.tags}
    (H : ContractionHead kind X V f) (hProp : kind = .proper → IsProperInvariant O X.carrier)
    {r : ℕ} (e : Fin r ≃ V.tags) (j : V.tags) (hz : ∀ p ∈ V.carrier, p.2 j ≠ 0)
    (hw : ∀ p ∈ X.carrier, (f p).2 j = p.2 (cast (congrArg (·.tags) hX.symm) (Fin.last m))) :
    ∃ C : StandardContraction kind A.graphFamily (Equiv.refl _),
      (retainedTerminalComponent V e j hz).Isomorphic (A.measured C) := by
  subst X
  let C := H.toUnaryContraction A.graphFamily_headStart hProp e
  have h := A.measured_isomorphic_relabel_terminalComponent C I j hz (fun p hp => hw p hp)
  have hFin (ρ : Equiv.Perm (Fin 1)) : ρ = Equiv.refl _ := Subsingleton.elim _ _
  have hCast : (finCongr (Nat.add_comm 0 1) : Fin 1 ≃ Fin 1) = Equiv.refl _ := hFin _
  have hPerm : terminalRelabelPermutation (k := 0) (Equiv.refl (Fin 1)) = Equiv.refl _ := hFin _
  simp only [hCast, hPerm] at h
  exact ⟨C, h⟩

lemma ContractionPair.orderedHeadSlice_measured {kind : SpecialKind} (A : ContractionPair S (n + 1) m 0)
    (σ : Equiv.Perm (Fin (n + 1))) {U : Fam n 1} {f}
    (H : ContractionHead kind (A.graphFamily.permuteVF σ) U f) (a : Fin n → K)
    (I : RVAlgebraInputs (baseAt S a)) {r : ℕ} (e : Fin r ≃ U.tags) (j : U.tags)
    (hz : ∀ p ∈ U.carrier, p.2 j ≠ 0)
    (hw : ∀ p ∈ (A.graphFamily.permuteVF σ).carrier, (f p).2 j = p.2 (Fin.last m)) :
    ∃ C : StandardContraction kind (A.orderedHeadSlice σ a).graphFamily (Equiv.refl _),
      (retainedFiberComponent U a e j hz 1).Isomorphic ((A.orderedHeadSlice σ a).measured C) := by
  let Q := A.orderedHeadSlice σ a
  let X := (A.graphFamily.permuteVF σ).fieldTailSlice (fieldTupleAssignment a)
  let V := U.atFieldTuple (fieldTupleAssignment a)
  have hX : X = Q.graphFamily := (A.orderedHeadSlice_graphFamily σ a).symm
  have hs : HasHeadTailSlice H a := by
    cases kind with
    | pseudo => exact H.hasHeadTailSlice_pseudo a
    | proper => exact H.hasHeadTailSlice_proper a
  obtain ⟨g, hg, hEq⟩ := hs
  have hp : kind = .proper → IsProperInvariant O X.carrier := by
    rintro rfl
    cases hg with
    | proper hh => exact hh.sourceProper
  have hLabel : cast (congrArg (·.tags) hX.symm) (Fin.last m) = (Fin.last m : Fin (m + 1)) := by
    have hArity : congrArg (·.tags) hX.symm = (rfl : Fin (m + 1) = Fin (m + 1)) := Subsingleton.elim _ _
    rw [hArity]
    rfl
  have hKeep (p) (hp : p ∈ X.carrier) : (g p).2 j = p.2 (cast (congrArg (·.tags) hX.symm) (Fin.last m)) := by
    exact (congrFun (hEq p hp) j).trans ((hw (Fin.cons (p.1 0) a, p.2) hp).trans
      (congrArg p.2 hLabel.symm))
  exact unaryContraction_read I Q hX (V := V) hg hp e j (fun p hp => hz (a, p.2) hp) hKeep

end Reading

end OrderedHeadSlices

section RelativelyUnarySlices

local notation "Pts[" n ", " r "]" =>
  SortedAssignment (CanonicalSort O) (MixedVariables n (Fin r))
variable {n m l : ℕ}

@[expose] def orderedFieldLine (σ : Equiv.Perm (Fin (n + 1))) (a : Fin n → K)
    (v : Fin 1 → K) : Fin (n + 1) → K := Fin.cons (v 0) a ∘ σ.symm

private theorem orderedFieldLine_apply (σ : Equiv.Perm (Fin (n + 1))) (a : Fin n → K)
    (v : Fin 1 → K) : orderedFieldLine σ a v (σ 0) = v 0 := by simp [orderedFieldLine]

private theorem orderedFieldLine_update (σ : Equiv.Perm (Fin (n + 1))) (a : Fin n → K)
    (v : Fin 1 → K) (z : K) :
    orderedFieldLine σ a (Function.update v 0 z) = Function.update (orderedFieldLine σ a v) (σ 0) z := by
  funext j
  by_cases hj : j = σ 0
  · subst j
    simp [orderedFieldLine_apply]
  · rw [Function.update_of_ne hj]
    have hn : σ.symm j ≠ 0 := fun h => hj ((σ.apply_symm_apply j).symm.trans (congrArg σ h))
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero hn
    simp only [orderedFieldLine, Function.comp_apply, ← hi, Fin.cons_succ]

private theorem orderedFieldLine_continuous (σ : Equiv.Perm (Fin (n + 1))) (a : Fin n → K) :
    Continuous (orderedFieldLine σ a) := by
  apply continuous_pi
  intro i
  change Continuous fun v : Fin 1 → K => Fin.cons (α := fun _ => K) (v 0) a (σ.symm i)
  refine Fin.cases (continuous_apply 0) (fun _ => continuous_const) (σ.symm i)

@[expose] def orderedLinePoint {r : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (a : Fin n → K)
    (p : Pts[1, r]) : Pts[n + 1, r] := mixedPoint (orderedFieldLine σ a (p .vf)) (p .rv)

private def orderedLineRead {r : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (p : Pts[n + 1, r]) :
    Pts[1, r] := mixedPoint (fun _ => p .vf (σ 0)) (p .rv)

private theorem orderedLineRead_point {r : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (a : Fin n → K)
    (p : Pts[1, r]) : orderedLineRead σ (orderedLinePoint σ a p) = p := by
  funext z j
  cases z with
  | vf => exact (orderedFieldLine_apply σ a _).trans (congrArg (p .vf) (Fin.eq_zero j).symm)
  | rv => rfl

private theorem orderedLinePoint_read {r : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (a : Fin n → K)
    (p : Pts[n + 1, r]) (hp : p .vf ∘ σ ∘ Fin.succ = a) :
    orderedLinePoint σ a (orderedLineRead σ p) = p := by
  funext z j
  cases z with
  | vf =>
    change Fin.cons (α := fun _ => K) (p .vf (σ 0)) a (σ.symm j) = p .vf j
    have he : Fin.cons (p .vf (σ 0)) a = p .vf ∘ σ := hp ▸ Fin.cons_self_tail (p .vf ∘ σ)
    rw [he, Function.comp_apply, σ.apply_symm_apply]
  | rv => rfl

private theorem orderedLinePoint_tail {r : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (a : Fin n → K)
    (p : Pts[1, r]) : (orderedLinePoint σ a p) .vf ∘ σ ∘ Fin.succ = a := by
  funext j
  change Fin.cons (α := fun _ => K) (p .vf 0) a (σ.symm (σ j.succ)) = a j
  rw [σ.symm_apply_apply, Fin.cons_succ]

private theorem orderedLinePoint_preimage_definable {r : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (a : Fin n → K)
    {D : Set Pts[n + 1, r]} (hD : SortedDefinableOver M₀ S.carrier D) :
    SortedDefinableOver M₀ (baseAt S a).carrier (orderedLinePoint σ a ⁻¹' D) := by
  let e : Fin (n + 1) → Fin 1 ⊕ Fin n := Fin.cases (.inl 0) Sum.inr
  have he (v : Fin 1 → K) : Sum.elim v a ∘ e = Fin.cons (v 0) a :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  have h := mixedPred_fixTail ((MixedPred.of_set hD).comap (e ∘ σ.symm) id) a
  have hbase : (M₀).termGenerated (centerAssignment O hO.out P S a) = baseAt S a := by
    rw [show centerAssignment O hO.out P S a = namedTuple S (fieldTupleAssignment a) by
      funext z j
      cases z <;> rfl]
  apply MixedPred.to_set (Q := fun v t => mixedPoint (orderedFieldLine σ a v) t ∈ D)
  refine (hbase ▸ h).congr fun v t => ?_
  change mixedPoint (Sum.elim v a ∘ (e ∘ σ.symm)) t ∈ D ↔ mixedPoint (orderedFieldLine σ a v) t ∈ D
  rw [← Function.comp_assoc, he]
  rfl

private theorem orderedLinePoint_preimage_small {r : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (a : Fin n → K)
    {D : Set Pts[n + 1, r]}
    (hThin : interior {v : Fin 1 → K | ∃ t, mixedPoint (orderedFieldLine σ a v) t ∈ D} = ∅) :
    VFDimLT (orderedLinePoint σ a ⁻¹' D) 1 := by
  apply vfDimLT_of_interior_fiber
  intro t
  refine Set.eq_empty_of_subset_empty (hThin ▸ interior_mono ?_)
  rintro v ⟨p, hp, he⟩
  have h1 : p .vf = v := congrArg Prod.fst he
  have h2 : p .rv = t := congrArg Prod.snd he
  refine ⟨t, ?_⟩
  change mixedPoint (orderedFieldLine σ a (p .vf)) (p .rv) ∈ D at hp
  rwa [h1, h2] at hp

private theorem orderedLinePoint_sharp {r : ℕ} (A : ContractionPair S (n + 1) r 0)
    (σ : Equiv.Perm (Fin (n + 1))) (a : Fin n → K) :
    orderedLinePoint σ a ⁻¹' A.sharp.carrier = (A.orderedHeadSlice σ a).sharp.carrier := by
  ext p
  change (orderedFieldLine σ a (p .vf), p .rv) ∈ fromSorted A.sharp.carrier ↔ p ∈ _
  exact ((Set.ext_iff.mp (A.orderedHeadSlice_sharp σ a) (p .vf, p .rv)).symm).trans
    (mem_fromSorted_iff p).symm

/-- Outside the field tails on which an exceptional locus has a thick slice, the restriction
of a relatively unary essential morphism is a unary measured morphism. -/
theorem ContractionPair.exists_orderedHeadSlice_hom
    (A : ContractionPair S (n + 1) m 0) (B : ContractionPair S (n + 1) l 0)
    (σ : Equiv.Perm (Fin (n + 1))) (f : A.sharp.Hom B.sharp) (unary : IsRelativelyUnaryIn (σ 0) f) :
    ∃ N : Set Pts[n + 1, m + 1], SortedDefinableOver M₀ S.carrier N ∧ VFDimLT N (n + 1) ∧
      ∀ a : Fin n → K,
        (interior {v : Fin 1 → K | ∃ t, mixedPoint (orderedFieldLine σ a v) t ∈ N} = ∅) →
        (interior {v : Fin 1 → K | ∃ t, mixedPoint (orderedFieldLine σ a v) t ∈
          A.sharp.carrier \ f.toEssential.domain} = ∅) →
        (interior {v : Fin 1 → K | ∃ t, mixedPoint (orderedFieldLine σ a v) t ∈
          B.sharp.carrier \ f.toEssential.range} = ∅) →
        (A.orderedHeadSlice σ a).sharp.Isomorphic (B.orderedHeadSlice σ a).sharp := by
  let F := f.toEssential
  obtain ⟨N, hN, hNk, hPres⟩ := f.generic
  refine ⟨N, hN, hNk, ?_⟩
  intro a hThin hDom hRan
  let Q := (A.orderedHeadSlice σ a).sharp
  let R := (B.orderedHeadSlice σ a).sharp
  let D := orderedLinePoint σ a ⁻¹' F.domain
  let W := orderedLinePoint σ a ⁻¹' F.range
  let toD (p : D) : F.domain := ⟨orderedLinePoint σ a p.val, p.property⟩
  let toW (p : W) : F.range := ⟨orderedLinePoint σ a p.val, p.property⟩
  have hKeep (p : F.domain) : (F.equiv p).val .vf ∘ σ ∘ Fin.succ = p.val .vf ∘ σ ∘ Fin.succ :=
    funext fun j => unary p (σ j.succ) (σ.injective.ne (Fin.succ_ne_zero j))
  have hForward (p : D) : orderedLinePoint σ a (orderedLineRead σ (F.equiv (toD p)).val) =
      (F.equiv (toD p)).val := orderedLinePoint_read σ a _
        ((hKeep (toD p)).trans (orderedLinePoint_tail σ a p.val))
  have hBackward (p : W) : orderedLinePoint σ a (orderedLineRead σ (F.equiv.symm (toW p)).val) =
      (F.equiv.symm (toW p)).val := by
    apply orderedLinePoint_read
    have h := hKeep (F.equiv.symm (toW p))
    rw [F.equiv.apply_symm_apply] at h
    exact h.symm.trans (orderedLinePoint_tail σ a p.val)
  let forward (p : D) : W := ⟨orderedLineRead σ (F.equiv (toD p)).val, by
    change orderedLinePoint σ a (orderedLineRead σ (F.equiv (toD p)).val) ∈ F.range
    rw [hForward p]
    exact (F.equiv (toD p)).property⟩
  let backward (p : W) : D := ⟨orderedLineRead σ (F.equiv.symm (toW p)).val, by
    change orderedLinePoint σ a (orderedLineRead σ (F.equiv.symm (toW p)).val) ∈ F.domain
    rw [hBackward p]
    exact (F.equiv.symm (toW p)).property⟩
  have hForD (p : D) : toW (forward p) = F.equiv (toD p) := Subtype.ext (hForward p)
  have hBackW (p : W) : toD (backward p) = F.equiv.symm (toW p) := Subtype.ext (hBackward p)
  let e : D ≃ W :=
    { toFun := forward
      invFun := backward
      left_inv p := by
        apply Subtype.ext
        change orderedLineRead σ (F.equiv.symm (toW (forward p))).val = p.val
        rw [hForD, F.equiv.symm_apply_apply]
        exact orderedLineRead_point σ a p.val
      right_inv p := by
        apply Subtype.ext
        change orderedLineRead σ (F.equiv (toD (backward p))).val = p.val
        rw [hBackW, F.equiv.apply_symm_apply]
        exact orderedLineRead_point σ a p.val }
  have dD : SortedDefinableOver M₀ (baseAt S a).carrier D := orderedLinePoint_preimage_definable σ a F.domain_definable
  have dW : SortedDefinableOver M₀ (baseAt S a).carrier W := orderedLinePoint_preimage_definable σ a F.range_definable
  have hGraph : DefinableRelation M₀ (baseAt S a).carrier
      (fun p q => ∃ h : p ∈ D, (e ⟨p, h⟩).val = q) := by
    let i : Fin (n + 1) → (Fin 1 ⊕ Fin 1) ⊕ Fin n :=
      Fin.cases (.inl (.inl 0)) Sum.inr ∘ σ.symm
    let j : Fin (n + 1) → (Fin 1 ⊕ Fin 1) ⊕ Fin n :=
      Fin.cases (.inl (.inr 0)) Sum.inr ∘ σ.symm
    have hq := mixedPred_fixTail ((MixedPred.of_relation F.definable).comap (Sum.elim i j) id) a
    have hbase : (M₀).termGenerated (centerAssignment O hO.out P S a) = baseAt S a := by
      rw [show centerAssignment O hO.out P S a = namedTuple S (fieldTupleAssignment a) by
        funext z j
        cases z <;> rfl]
    apply MixedPred.to_relation
    refine (hbase ▸ hq).congr fun v t => ?_
    let p := mixedPoint (v ∘ Sum.inl) (t ∘ Sum.inl)
    let q := mixedPoint (v ∘ Sum.inr) (t ∘ Sum.inr)
    have hi : Sum.elim v a ∘ Sum.elim i j ∘ Sum.inl = orderedFieldLine σ a (v ∘ Sum.inl) := by
      funext z
      change Sum.elim v a (Fin.cases (.inl (.inl 0)) Sum.inr (σ.symm z)) =
        Fin.cons (α := fun _ => K) (v (.inl 0)) a (σ.symm z)
      refine Fin.cases (motive := fun w => Sum.elim v a (Fin.cases (.inl (.inl 0)) Sum.inr w) =
        Fin.cons (α := fun _ => K) (v (.inl 0)) a w) rfl (fun _ => rfl) (σ.symm z)
    have hj : Sum.elim v a ∘ Sum.elim i j ∘ Sum.inr = orderedFieldLine σ a (v ∘ Sum.inr) := by
      funext z
      change Sum.elim v a (Fin.cases (.inl (.inr 0)) Sum.inr (σ.symm z)) =
        Fin.cons (α := fun _ => K) (v (.inr 0)) a (σ.symm z)
      refine Fin.cases (motive := fun w => Sum.elim v a (Fin.cases (.inl (.inr 0)) Sum.inr w) =
        Fin.cons (α := fun _ => K) (v (.inr 0)) a w) rfl (fun _ => rfl) (σ.symm z)
    change (∃ h : mixedPoint (Sum.elim v a ∘ Sum.elim i j ∘ Sum.inl) (t ∘ Sum.inl) ∈ F.domain,
      (F.equiv ⟨_, h⟩).val = mixedPoint (Sum.elim v a ∘ Sum.elim i j ∘ Sum.inr) (t ∘ Sum.inr)) ↔ _
    rw [hi, hj]
    change (∃ h : p ∈ D, (F.equiv (toD ⟨p, h⟩)).val = orderedLinePoint σ a q) ↔
      ∃ h : p ∈ D, (e ⟨p, h⟩).val = q
    refine exists_congr fun hp => ?_
    refine ⟨fun h => ?_, fun h => ?_⟩
    · change orderedLineRead σ (F.equiv (toD ⟨p, hp⟩)).val = q
      rw [h, orderedLineRead_point]
    · change (forward ⟨p, hp⟩).val = q at h
      rw [← h, hForward]
  have hDSub : D ⊆ Q.carrier := (orderedLinePoint_sharp A σ a) ▸ preimage_mono F.domain_subset
  have hWSub : W ⊆ R.carrier := (orderedLinePoint_sharp B σ a) ▸ preimage_mono F.range_subset
  let G : EssentialBijection (M := M₀) (S := baseAt S a) 1 Q.carrier R.carrier :=
    ⟨D, W, hDSub, hWSub, dD, dW,
      by
        rw [← orderedLinePoint_sharp A σ a]
        exact orderedLinePoint_preimage_small σ a hDom,
      by
        rw [← orderedLinePoint_sharp B σ a]
        exact orderedLinePoint_preimage_small σ a hRan,
      e, hGraph⟩
  refine ⟨⟨G, orderedLinePoint σ a ⁻¹' N, orderedLinePoint_preimage_definable σ a hN,
    orderedLinePoint_preimage_small σ a hThin, ?_⟩⟩
  intro p hp
  obtain ⟨J, hJac, hForm⟩ := hPres (toD p) hp
  obtain ⟨U, ψ, hU, hpU, hψ, hJ⟩ := hJac
  let line := orderedFieldLine σ a
  let ψ' (v : Fin 1 → K) : Fin 1 → K := fun _ => ψ (line v) (σ 0)
  have hFix (b : Fin (n + 1) → K) (hb : b ∈ U) (j) (hj : j ≠ σ 0) : ψ b j = b j := by
    obtain ⟨hm, _, hψ'⟩ := hψ b hb
    exact (congrFun hψ' j).symm.trans (unary ⟨_, hm⟩ j hj)
  have hd := gammaDiamond_relUnary_jacobian hU hpU hFix hJ
  refine ⟨J, ⟨line ⁻¹' U, ψ', hU.preimage (orderedFieldLine_continuous σ a), hpU,
    ?_, ?_⟩, ?_⟩
  · intro v hv
    obtain ⟨hm, hr, hs⟩ := hψ (line v) hv
    have hm' : mixedPoint v (p.val .rv) ∈ G.domain := hm
    refine ⟨hm', hr, ?_⟩
    exact funext fun i => congrFun hs (σ 0)
  · let M : Matrix (Fin 1) (Fin 1) K := fun _ _ => J
    refine ⟨M, fun i j => ?_, Matrix.det_fin_one M⟩
    rw [Fin.eq_zero i, Fin.eq_zero j]
    change HasOrderDerivativeAt (fun z => ψ (line (Function.update (p.val .vf) 0 z)) (σ 0))
      (p.val .vf 0) J
    change HasOrderDerivativeAt (fun z => ψ (Function.update (orderedFieldLine σ a (p.val .vf))
      (σ 0) z) (σ 0)) (orderedFieldLine σ a (p.val .vf) (σ 0)) J at hd
    simpa only [line, orderedFieldLine_update, orderedFieldLine_apply] using hd
  · exact hForm

end RelativelyUnarySlices

section ProperHeadComparison

local notation "Fam" => RetainedFieldFamily M₀ S
variable {n m l : ℕ}

private theorem proper_orderedHeadSlice (A : ContractionPair S (n + 1) m 0)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (σ : Equiv.Perm (Fin (n + 1))) (a : Fin n → K) :
    IsProperInvariantPair (L := L) (P := P) (A.orderedHeadSlice σ a).carrier (A.orderedHeadSlice σ a).form := by
  let Q := A.orderedHeadSlice σ a
  let emb (v : Fin 1 → K) : Fin (n + 1) → K := Fin.cons (v 0) a ∘ σ.symm
  have hGraph : MixedPred (baseAt S a) (fun x t =>
      (emb x, t) ∈ IntegrationTCVF.Section4.formGraph A.form '' A.carrier) := by
    have hDef := mixedPred_of_sorted mem_fromSorted_iff Q.sharp.definable
    refine hDef.congr fun v t => ?_
    rw [A.orderedHeadSlice_sharp σ a]
    exact A.sharp_zero_mem (mixedPoint (emb v) t)
  refine properInvariantPair_of_fieldSlice hA emb (fun _ => σ 0) (fun v j => by
    simp [emb, Fin.eq_zero j]) ?_ hGraph
  intro δ x y h j
  change SameClass O δ (Fin.cons (α := fun _ => K) (x 0) a (σ.symm j)) (Fin.cons (α := fun _ => K) (y 0) a (σ.symm j))
  refine Fin.cases ?_ (fun i => ?_) (σ.symm j)
  · exact h 0
  · exact sameClass_refl δ (a _)

private theorem named_common_invariance_radius {k : ℕ} (I : ContractionComparisonInputs S)
    (U V : Fam n k) (hU : IsProperInvariant O U.carrier) (hV : IsProperInvariant O V.carrier) :
    ∃ d ∈ S.carrier .vf, d ≠ 0 ∧
      (∀ t, IsInvariant O (fun _ : Fin n => O.valuation d) (vfFiber U.carrier t)) ∧
      ∀ t, IsInvariant O (fun _ : Fin n => O.valuation d) (vfFiber V.carrier t) := by
  have hDef (W : Fam n k) : MixedPred S (I := Fin 1) (R := Empty) (fun v _ =>
      ∀ t, IsInvariant O (fun _ : Fin n => O.valuation (v 0)) (vfFiber W.carrier t)) := by
    letI corollary517TagsFinite : Finite W.tags := W.finiteTags
    obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin W.tags
    let ρ : ∀ z, MixedVariables n W.tags z → MixedVariables n (Fin q) z
      | .vf => id
      | .rv => e
    have h : MixedPred S (fun v t => (v, t) ∈ numberedFamily W e.symm) :=
      W.definable.pullback_relabel ρ
    refine (mixedPred_isInvariant_radius I.covariance.section2.terms h).congr fun v _ => ?_
    have eq (t : Fin q → RV0 O) : vfFiber (numberedFamily W e.symm) t = vfFiber W.carrier (t ∘ e) := rfl
    simp only [eq]
    constructor
    · intro hw t
      simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hw (t ∘ e.symm)
    · exact fun hw t => hw (t ∘ e)
  obtain ⟨α, hα, hUi⟩ := hU.radius
  obtain ⟨β, hβ, hVi⟩ := hV.radius
  obtain ⟨d, he⟩ := O.valuation_surjective (min α β)
  have hγ : min α β ≠ 0 := (lt_min (zero_lt_iff.mpr hα) (zero_lt_iff.mpr hβ)).ne'
  exact exists_base_point_ne_zero I.points I.covariance.section2.terms ((hDef U).and (hDef V))
    ⟨d, fun hd => hγ (by rw [← he, hd, map_zero]), he ▸ fun t => (hUi t).mono (fun _ => min_le_left _ _),
      he ▸ fun t => (hVi t).mono (fun _ => min_le_right _ _)⟩

private theorem fiber_baseChange_iso {k r : ℕ} (U : Fam n k) {a b : Fin n → K}
    (I : RVAlgebraInputs (baseAt S a))
    (hBa : ∀ z, (baseAt S b).carrier z ⊆ (baseAt S a).carrier z)
    (same : ∀ t, (b, t) ∈ U.carrier ↔ (a, t) ∈ U.carrier)
    (e : Fin r ≃ U.tags) (j : U.tags) (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) :
    (baseChangeObj hBa (retainedFiberComponent U b e j nz k)).Isomorphic
      (retainedFiberComponent U a e j nz k) := by
  let Q := retainedFiberLe U b e
  let R := retainedFiberLe U a e
  have hm (t : Fin r → RV0 O) : t ∈ Q.degreeSet k ↔ t ∈ R.degreeSet k := by
    refine (mem_top_degree_iff Q).trans (Iff.trans ?_ (mem_top_degree_iff R).symm)
    change (∃ _ : (b, t ∘ e.symm) ∈ U.carrier, ∀ i, t (e.symm (U.select i)) ≠ 0) ↔
      ∃ _ : (a, t ∘ e.symm) ∈ U.carrier, ∀ i, t (e.symm (U.select i)) ≠ 0
    simp only [exists_prop, same]
  refine MuRVObject.isomorphic_of_reindex I.laws I.sat _ _ (Equiv.refl _) hm 1 (fun x => ?_) (fun x => ?_)
  · let xQ : (Q.component k).carrier := ⟨x.val, x.property⟩
    let xR : (R.component k).carrier := ⟨x.val, (hm x.val).mp x.property⟩
    exact (top_label_eq R xR).trans (top_label_eq Q xQ).symm
  · rw [residueRV_sign_one]
    exact (mul_one (x.val (e.symm j))).symm

/-- After contracting the moving coordinate, the remaining proper families have equivalent
measured fibers. The comparison is made at a nearby regular tail named in the original fiber base. -/
theorem ContractionPair.compareProperHeadTargets (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S (n + 1) m 0) (B : ContractionPair S (n + 1) l 0)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    (σ : Equiv.Perm (Fin (n + 1))) (f : DiamondStep A.sharp B.sharp)
    (unary : RelativelyUnaryOn (σ 0) (fromSorted A.sharp.carrier) f.map)
    {U V : Fam n 1} {g h}
    (H : ContractionHead .proper (A.graphFamily.permuteVF σ) U g)
    (J : ContractionHead .proper (B.graphFamily.permuteVF σ) V h) :
    ∃ (jU : U.tags) (jV : V.tags) (nzU : ∀ p ∈ U.carrier, p.2 jU ≠ 0)
      (nzV : ∀ p ∈ V.carrier, p.2 jV ≠ 0),
      (∀ p ∈ (A.graphFamily.permuteVF σ).carrier, (g p).2 jU = p.2 (Fin.last m)) ∧
      (∀ p ∈ (B.graphFamily.permuteVF σ).carrier, (h p).2 jV = p.2 (Fin.last l)) ∧
      retainedFieldwiseComparison .proper U V jU jV nzU nzV := by
  have hsA : fromSorted A.sharp.carrier = A.graphFamily.carrier :=
    Set.ext fun p => A.sharp_zero_mem (mixedPoint p.1 p.2)
  have hAInv : IsProperInvariant O (fromSorted A.sharp.carrier) :=
    hsA.symm ▸ hA.isProperInvariant_formGraph I.covariance
  obtain ⟨N, hN, hDim, hSlice⟩ := A.exists_orderedHeadSlice_diamond I B σ f unary hAInv
  have hU : IsProperInvariant O U.carrier := by cases H with | proper H => exact H.targetProper
  have hV : IsProperInvariant O V.carrier := by cases J with | proper J => exact J.targetProper
  obtain ⟨d, hd, hd₀, hUi, hVi⟩ := named_common_invariance_radius I U V hU hV
  have hγ := (map_ne_zero O.valuation).mpr hd₀
  obtain ⟨jU, keepU, nzU⟩ := H.form_ne_zero (Fin.last m) fun p hp => A.graphFamily_form_ne_zero (p := (p.1 ∘ σ.symm, p.2)) hp
  obtain ⟨jV, keepV, nzV⟩ := J.form_ne_zero (Fin.last l) fun p hp => B.graphFamily_form_ne_zero (p := (p.1 ∘ σ.symm, p.2)) hp
  refine ⟨jU, jV, nzU, nzV, keepU, keepV, ?_⟩
  intro a r s eU eV
  let τ := σ.symm.trans (finRotate (n + 1)).symm
  obtain ⟨b, hb, hbS, hg⟩ := corollary517_exists_named_tail I hN hDim hd hd₀ a (Ia a) τ
  have he (x : K) : Fin.snoc b x ∘ τ = Fin.cons x b ∘ σ.symm := by
    rw [Fin.snoc_eq_cons_rotate]
    funext i
    change Fin.cons (α := fun _ => K) x b (finRotate (n + 1) (τ i)) =
      Fin.cons (α := fun _ => K) x b (σ.symm i)
    simp [τ]
  obtain ⟨f'⟩ := hSlice b (by simpa only [he] using hg)
  have hUab := fun t => (isInvariant_iff.mp (hUi t)) b a
    (fun j => (sameClass_iff hγ).mpr (hb j))
  have hVab := fun t => (isInvariant_iff.mp (hVi t)) b a
    (fun j => (sameClass_iff hγ).mpr (hb j))
  have hBase : ∀ z, (baseAt S b).carrier z ⊆ (baseAt S a).carrier z := by
    apply termGenerated_carrier_subset_of_generators
    intro z j
    rcases j with w | j
    · exact le_baseAt a z w.property
    · cases z with
      | vf => exact hbS j
      | rv => exact j.elim
  let Sa := Ia a
  let Sb := Ia b
  let QA := A.orderedHeadSlice σ b
  let QB := B.orderedHeadSlice σ b
  obtain ⟨CA, hCA⟩ := A.orderedHeadSlice_measured σ H b Sb.algebra eU jU nzU keepU
  obtain ⟨CB, hCB⟩ := B.orderedHeadSlice_measured σ J b Sb.algebra eV jV nzV keepV
  have hQA := proper_orderedHeadSlice A hA σ b
  have hQB := proper_orderedHeadSlice B hB σ b
  have hQAs := QA.sharp_isProperInvariantObject Sb.covariance (CA.properDomain rfl)
  have hQBs := QB.sharp_isProperInvariantObject Sb.covariance (CB.properDomain rfl)
  have cmp := lemma_5_15_db Sb QA QB hQA hQB hQAs hQBs
    (GradedScissors.lpcls_eq_of_iso (C := muVFDiamondLevels O L P (baseAt S b))
      (U := ⟨QA.sharp, hQAs⟩) (V := ⟨QB.sharp, hQBs⟩) ⟨f'⟩) CA CB
  have dbU (c : Fin n → K) := retainedFiberComponent_doublyBounded U c eU jU nzU 1 hU.doublyBounded
  have dbV (c : Fin n → K) := retainedFiberComponent_doublyBounded V c eV jV nzV 1 hV.doublyBounded
  have cmp' : IspDb ⟨retainedFiberComponent U b eU jU nzU 1, dbU b⟩
      ⟨retainedFiberComponent V b eV jV nzV 1, dbV b⟩ :=
    corollary_5_7_db Sb.algebra (GradedScissors.lpcls_eq_of_iso hCA).symm
      (GradedScissors.lpcls_eq_of_iso hCB).symm cmp
  refine ⟨dbU a, dbV a, corollary_5_7_db Sa.algebra ?_ ?_ (ispDb_baseChange hBase cmp')⟩
  · exact GradedScissors.lpcls_eq_of_iso (fiber_baseChange_iso U Sa.algebra hBase hUab eU jU nzU)
  · exact GradedScissors.lpcls_eq_of_iso (fiber_baseChange_iso V Sa.algebra hBase hVab eV jV nzV)

end ProperHeadComparison

end IntegrationTCVF.Section5

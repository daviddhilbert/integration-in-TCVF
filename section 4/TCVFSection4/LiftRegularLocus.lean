module

public import TCVFSection4.BijectionLift
public import TCVFSection4.LiftMorphisms
import TCVFSection4.SpecialMorphisms
public import TCVFSection3.VFProducts
public import Section3.DefinableContraction
public import Mathlib.Topology.Instances.Matrix

/-! Regular loci of pure field lifts and their exceptional RV labels. -/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

open scoped IntegrationTCVF.Section3

@[instance_reducible]
local instance liftRVOrder : LinearOrder (RV0 O) := rvLinearOrder O hO.out

local instance liftRVOrderTopology : OrderTopology (RV0 O) := ⟨rfl⟩

/-- Tuples with a prescribed nonzero leading term in each coordinate form a clopen set. -/
theorem isClopen_rv_tuple_fiber {k : ℕ} {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    {t : Fin k → RV0 O} (ht : ∀ i, t i ≠ 0) : IsClopen {a | rv O ∘ a = t} := by
  have : OrderTopology K := ⟨rfl⟩
  choose a ha using fun i => rv_surjective O (t i)
  have h₀ i : a i ≠ 0 := fun h => ht i (by rw [← ha i, h, map_zero])
  have e : {x | rv O ∘ x = t} = univ.pi fun i => openDisc O (a i) (O.valuation (a i)) := by
    ext x
    simp only [mem_ofPred_eq, mem_univ_pi, funext_iff, Function.comp_apply, ← ha]
    exact forall_congr' fun i => rv_eq_rv_iff_valuation O (h₀ i)
  rw [e]
  exact ⟨isClosed_set_pi fun i _ => isClosed_openDisc hO.out hc0 hc _
      ((map_ne_zero O.valuation).mpr (h₀ i)),
    isOpen_set_pi finite_univ fun i _ => isOpen_openDisc hO.out hc0 hc _
      ((map_ne_zero O.valuation).mpr (h₀ i))⟩

/-- Generic regularity gives a nonzero field element whose valuation is less than one. -/
theorem exists_small_of_vfRegularity {S : SortedSubstructure M₀} (reg : VFRegularity S) :
    ∃ c : K, c ≠ 0 ∧ O.valuation c < 1 := by
  classical
  let r := regularize O (n := 1) (r := 0)
  have hgr : MixedPred (O := O) (J := L) (P := P) S (GraphOn univ r) :=
    Section4.mixedPred_regularize_graph.congr fun _ _ =>
      ⟨fun h => ⟨mem_univ _, h⟩, And.right⟩
  have hD : SortedDefinableOver M₀ S.carrier (toSorted (univ :
      Set ((Fin 1 → K) × (Fin 0 → RV0 O)))) := by
    exact ⟨SortedFormula.falsum.neg, fun _ => by
      simp [SortedFormula.realize_neg, SortedFormula.realize, toSorted]⟩
  let H := EssentialBijection.ofInjOn (A := univ) (B := r '' univ) (D := toSorted univ)
    (D' := toSorted (r '' univ)) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    hD (mixedPred_image hgr).to_set regularize_injective.injOn rfl hgr
  obtain ⟨N, _, hNd, hreg⟩ := reg H
  have hNi := IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT hNd 0
  obtain ⟨a, ha⟩ : ∃ a : Fin 1 → K, mixedPoint a (0 : Fin 0 → RV0 O) ∉ N := by
    by_contra! h
    have he : sortedFiber (mixedTuple '' N) 0 = univ :=
      eq_univ_of_forall fun a => ⟨mixedPoint a 0, h a, rfl⟩
    rw [he, interior_univ] at hNi
    exact univ_nonempty.ne_empty hNi
  obtain ⟨⟨U, hU, haU, hg⟩, _⟩ :=
    hreg (⟨mixedPoint a 0, mem_univ _⟩ : H.domain) ha
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨δ, hδ, hbox⟩ := IntegrationTCVF.Section3.exists_box_subset (hU.mem_nhds haU)
  let b : Fin 1 → K := fun _ => a 0 + δ / 2
  have hab : b 0 ≠ a 0 := by dsimp [b]; linarith
  have hbU : b ∈ U := hbox b fun i => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change |a 0 + δ / 2 - a 0| < δ
    rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  obtain ⟨_, hrv⟩ := hg b hbU
  have he : rv O (b 0) = rv O (a 0) := by
    have he' := congrFun hrv (Fin.castAdd 0 (0 : Fin 1))
    change Fin.append (rv O ∘ b) (0 : Fin 0 → RV0 O) (Fin.castAdd 0 0) =
      Fin.append (rv O ∘ a) (0 : Fin 0 → RV0 O) (Fin.castAdd 0 0) at he'
    simpa only [Fin.append_left, Function.comp_apply] using he'
  have ha0 : a 0 ≠ 0 := by
    intro ha0
    rw [ha0, map_zero, rv_eq_zero_iff] at he
    exact hab (he.trans ha0.symm)
  have hlt := (rv_eq_rv_iff_valuation O ha0).mp he
  refine ⟨(b 0 - a 0) / a 0, div_ne_zero (sub_ne_zero.mpr hab) ha0, ?_⟩
  rw [map_div₀]
  exact (div_lt_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr ha0))).mpr hlt

/-- The leading terms of a definable field set form a definable RV set. -/
theorem isRVSet_rv_image_of_mixedPred {S : SortedSubstructure M₀} {k : ℕ}
    {N : Set (Fin k → K)}
    (hN : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty)
      (fun a _ => a ∈ N)) :
    isRVSet M₀ S ((fun a => rv O ∘ a) '' N) := by
  have hN' := fieldAssignment_blockDefinable hN
  change BlockDefinable M₀ (fun s (a : S.carrier s) => a.val) .vf N at hN'
  have h := (blockDefinable_rv_image M₀ _ hN').sortedDefinableOver_rv M₀ _
    (fun _ a => a.property)
  have e : (M₀).rvMap = rv O := funext (canonicalStructure_rvMap O hO.out P)
  rwa [e] at h

/-- Any realized nonzero label of a field set of empty interior belongs to its RV-boundary. -/
theorem rv_image_inter_subset_boundary {k : ℕ} {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    {N : Set (Fin k → K)} (hN : interior N = ∅) {U : Set (Fin k → RV0 O)}
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) :
    U ∩ (fun a => rv O ∘ a) '' N ⊆ rvBoundary (fun a => rv O ∘ a) N := by
  intro u ⟨hu, huN⟩
  refine ⟨huN, ?_⟩
  by_contra! h
  obtain ⟨a, -, ha⟩ := huN
  have ho := (isClopen_rv_tuple_fiber hc0 hc (hUnz u hu)).2
  have ha' := (interior_maximal (fun z hz => h z hz) ho) ha
  rw [hN] at ha'
  exact ha'

/-- Nonzero labels of a definable field set with empty interior have smaller RV-dimension. -/
theorem rvDimLT_rv_image_of_interior_eq_empty {S : SortedSubstructure M₀} (Lin : LiftInputs S)
    {k : ℕ} {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1) {N : Set (Fin k → K)}
    (hN : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty)
      (fun a _ => a ∈ N)) (hNi : interior N = ∅) {U : Set (Fin k → RV0 O)}
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) :
    RVDimLT O (U ∩ (fun a => rv O ∘ a) '' N) k := by
  have hN' := fieldAssignment_blockDefinable hN
  change BlockDefinable M₀ (fun s (a : S.carrier s) => a.val) .vf N at hN'
  have h := Lin.boundary k N hN'
  have e : (M₀).rvMap = rv O := funext (canonicalStructure_rvMap O hO.out P)
  rw [e] at h
  exact RVDimLT.mono O h (rv_image_inter_subset_boundary hc0 hc hNi hUnz)

/-- Outside a definable lower-dimensional label set, every lifted fiber lies
entirely in a definable field set or is disjoint from it. -/
theorem exists_rv_boundary_exception {S : SortedSubstructure M₀} (Lin : LiftInputs S)
    {k : ℕ} {N : Set (Fin k → K)}
    (hN : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty)
      (fun a _ => a ∈ N)) :
    ∃ D : Set (Fin k → RV0 O), isRVSet M₀ S D ∧ RVDimLT O D k ∧
      ∀ a b : Fin k → K, rv O ∘ a = rv O ∘ b → rv O ∘ a ∉ D →
        a ∈ N → b ∈ N := by
  have hN' := fieldAssignment_blockDefinable hN
  change BlockDefinable M₀ (fun s (a : S.carrier s) => a.val) .vf N at hN'
  refine ⟨_, (blockDefinable_boundary M₀ _ hN').sortedDefinableOver_rv M₀ _
    (fun _ a => a.property), Lin.boundary k N hN', ?_⟩
  intro a b hab haD ha
  by_contra hb
  have e : (M₀).rvMap = rv O := funext (canonicalStructure_rvMap O hO.out P)
  apply haD
  rw [e]
  exact ⟨⟨a, ha, rfl⟩, b, hab.symm, hb⟩

/-- An RV exception and finitely many field exceptions of empty interior may be avoided by
removing a single smaller-dimensional subset of the original nonzero label set. -/
theorem exists_rv_exception_of_field_family {S : SortedSubstructure M₀}
    (Lin : LiftInputs S) (laws : OrdinaryRVProjectionLaws M₀) {k : ℕ} {c : K}
    (hc0 : c ≠ 0) (hc : O.valuation c < 1) {U B : Set (Fin k → RV0 O)}
    (hU : isRVSet M₀ S U) (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0)
    (hB : isRVSet M₀ S B) (hBk : RVDimLT O B k)
    {m : ℕ} (N : Fin m → Set (Fin k → K))
    (hN : ∀ j, MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty)
      (fun a _ => a ∈ N j)) (hNi : ∀ j, interior (N j) = ∅) :
    ∃ C : Set (Fin k → RV0 O), isRVSet M₀ S C ∧ C ⊆ U ∧ RVDimLT O C k ∧
      ∀ a : Fin k → K, rv O ∘ a ∈ U \ C → rv O ∘ a ∉ B ∧ ∀ j, a ∉ N j := by
  let T (j : Fin m) := U ∩ (fun a => rv O ∘ a) '' N j
  have hT j : isRVSet M₀ S (T j) := isRVSet_inter hU (isRVSet_rv_image_of_mixedPred (hN j))
  have hTk j : RVDimLT O (T j) k :=
    rvDimLT_rv_image_of_interior_eq_empty Lin hc0 hc (hN j) (hNi j) hUnz
  let C := U ∩ (B ∪ ⋃ j, T j)
  have hTd : isRVSet M₀ S (⋃ j, T j) := isRVSet_iUnion hT
  have hBu : isRVSet M₀ S (B ∪ ⋃ j, T j) := SortedDefinableOver.union hB hTd
  have hCd := isRVSet_inter hU hBu
  have hCk := RVDimLT.mono O (rvDimLT_union laws hB hTd hBk
    (rvDimLT_iUnion laws T hT hTk)) (inter_subset_right : C ⊆ _)
  refine ⟨C, hCd, inter_subset_left, hCk, fun a ha => ?_⟩
  refine ⟨fun h => ha.2 ⟨ha.1, Or.inl h⟩, ?_⟩
  exact fun j hj => ha.2
    ⟨ha.1, Or.inr (mem_iUnion.mpr ⟨j, ha.1, mem_image_of_mem _ hj⟩)⟩

/-- Evaluating a definable mixed set along the leading-term graph gives a definable field set. -/
theorem mixedPred_rv_diagonal {S : SortedSubstructure M₀} {k : ℕ}
    {N : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin k)))}
    (hN : SortedDefinableOver M₀ S.carrier N) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty)
      (fun a _ => mixedPoint a (rv O ∘ a) ∈ N) := by
  have h₁ := (MixedPred.of_set hN).comap (I' := Fin k ⊕ Empty) (R' := Empty ⊕ Fin k)
    Sum.inl Sum.inr
  have h₂ : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Empty) (R := Empty ⊕ Fin k)
      (fun a t => ∀ i, t (.inr i) = rv O (a (.inl i))) :=
    MixedPred.iInter fun i => mixedPred_rv_eq (Sum.inl i) (Sum.inr i)
  refine ((h₁.and h₂).exists_mixed (Y := Empty) (Z := Fin k)).congr fun a _ => ?_
  constructor
  · rintro ⟨_, t, h, e⟩
    have et : t = rv O ∘ a := funext e
    exact et ▸ h
  · intro h
    exact ⟨Empty.elim, rv O ∘ a, h, fun _ => rfl⟩

/-- The leading-term diagonal of a mixed set of smaller VF-dimension has empty interior. -/
theorem interior_rv_diagonal_eq_empty_of_vfDimLT {k : ℕ} {c : K}
    (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    {N : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin k)))}
    (hN : VFDimLT N k) : interior {a | mixedPoint a (rv O ∘ a) ∈ N} = ∅ := by
  have : OrderTopology K := ⟨rfl⟩
  let D := {a : Fin k → K | mixedPoint a (rv O ∘ a) ∈ N}
  by_contra hn
  have hd : Dense (univ.pi (fun _ : Fin k => ({0}ᶜ : Set K))) :=
    dense_pi _ fun _ _ => dense_compl_singleton 0
  obtain ⟨a, ha₀, ha⟩ := hd.exists_mem_open isOpen_interior (nonempty_iff_ne_empty.mpr hn)
  let u := rv O ∘ a
  have hu₀ (i : Fin k) : u i ≠ 0 := (map_ne_zero (rv O)).mpr (ha₀ i (mem_univ _))
  have hi := IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT hN u
  let U := interior D ∩ {b | rv O ∘ b = u}
  have ho : IsOpen U := isOpen_interior.inter (isClopen_rv_tuple_fiber hc0 hc hu₀).2
  have hsub : U ⊆ sortedFiber (mixedTuple '' N) u := by
    rintro b ⟨hb, he⟩
    exact ⟨mixedPoint b (rv O ∘ b), (interior_subset hb : b ∈ D), Prod.ext rfl he⟩
  have h := interior_maximal hsub ho (show a ∈ U from ⟨ha, rfl⟩)
  rw [hi] at h
  exact h

/-- A pure field set coded as sorted assignments with no RV coordinates. -/
@[expose]
def pureFieldCarrier {k : ℕ} (D : Set (Fin k → K)) :
    Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin 0))) :=
  {x | x .vf ∈ D}

/-- Reading the field coordinates identifies a pure field carrier with its tuple set. -/
@[expose]
def pureFieldCarrierEquiv {k : ℕ} (D : Set (Fin k → K)) :
    D ≃ pureFieldCarrier (O := O) D where
  toFun x := ⟨mixedPoint x.val 0, x.property⟩
  invFun x := ⟨x.val .vf, x.property⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (by
    funext s i
    cases s
    · rfl
    · exact Fin.elim0 i)

/-- The pure field bijection given by a definable tuple graph is essential. -/
@[expose]
def pureFieldEssential {S : SortedSubstructure M₀} {k : ℕ} {D A : Set (Fin k → K)}
    {f : (Fin k → K) → Fin k → K}
    (hD : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty)
      (fun a _ => a ∈ D))
    (hA : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty)
      (fun a _ => a ∈ A))
    (hf : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inl ∈ D ∧ v ∘ Sum.inr = f (v ∘ Sum.inl)))
    (hbij : BijOn f D A) :
    EssentialBijection (M := M₀) (S := S) k (pureFieldCarrier D) (pureFieldCarrier A) where
  domain := pureFieldCarrier D
  range := pureFieldCarrier A
  domain_subset := subset_rfl
  range_subset := subset_rfl
  domain_definable := (hD.comap id Empty.elim).to_set
  range_definable := (hA.comap id Empty.elim).to_set
  domain_small := by rw [Set.sdiff_self]; exact vfDimLT_empty k
  range_small := by rw [Set.sdiff_self]; exact vfDimLT_empty k
  equiv := (pureFieldCarrierEquiv D).symm.trans ((hbij.equiv f).trans (pureFieldCarrierEquiv A))
  definable := by
    apply MixedPred.to_relation
    refine (hf.comap id Empty.elim).congr fun v t => ?_
    change (_ ∈ D ∧ _ = f _) ↔
      ∃ h : v ∘ Sum.inl ∈ D, mixedPoint (f (v ∘ Sum.inl)) 0 =
        mixedPoint (v ∘ Sum.inr) (t ∘ Sum.inr)
    refine ⟨fun ⟨h, he⟩ => ⟨h, ?_⟩, fun ⟨h, he⟩ => ⟨h, (congrFun he .vf).symm⟩⟩
    change v ∘ Sum.inr = f (v ∘ Sum.inl) at he
    rw [he]
    funext s i
    cases s
    · rfl
    · exact Fin.elim0 i

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Reading a pure carrier's unique RV-fiber recovers its field tuple set. -/
private theorem sortedFiber_pureFieldCarrier {k : ℕ} (D : Set (Fin k → K)) :
    sortedFiber (mixedTuple '' pureFieldCarrier (O := O) D) 0 = D := by
  ext a
  refine ⟨?_, fun h => ⟨mixedPoint a 0, h, rfl⟩⟩
  rintro ⟨x, hx, e⟩
  have ex : x .vf = a := congrArg Prod.fst e
  exact ex ▸ (show x .vf ∈ D from hx)

omit [IsStrictOrderedRing K] hO in
private theorem pureFieldCarrier_vfDimLT {k : ℕ} {D : Set (Fin k → K)} :
    VFDimLT (pureFieldCarrier (O := O) D) k ↔ interior D = ∅ := by
  constructor
  · intro h
    have h' := IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT h 0
    rwa [sortedFiber_pureFieldCarrier] at h'
  · intro h
    apply vfDimLT_of_interior_fiber
    intro t
    rw [show t = 0 from funext fun i => i.elim0, sortedFiber_pureFieldCarrier]
    exact h

/-- A definable set of pure sorted assignments with zero RV coordinates gives a pure tuple set. -/
private theorem mixedPred_pureFieldCarrier {S : SortedSubstructure M₀} {k : ℕ}
    {D : Set (Fin k → K)} (hD : SortedDefinableOver M₀ S.carrier (pureFieldCarrier D)) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty) (fun a _ => a ∈ D) :=
  (MixedPred.of_set hD).comap id Fin.elim0

/-- The preimage of a definable set of empty interior under a definable field bijection is
definable and has empty interior on the source. -/
theorem pureField_preimage_of_interior_eq_empty {S : SortedSubstructure M₀}
    (I : VFDimensionInputs S)
    {k : ℕ} {D A N : Set (Fin k → K)} {f : (Fin k → K) → Fin k → K}
    (hD : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty)
      (fun a _ => a ∈ D))
    (hA : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty)
      (fun a _ => a ∈ A))
    (hf : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inl ∈ D ∧ v ∘ Sum.inr = f (v ∘ Sum.inl)))
    (hbij : BijOn f D A)
    (hN : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty)
      (fun a _ => a ∈ N)) (hNi : interior N = ∅) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty)
        (fun a _ => a ∈ D ∧ f a ∈ N) ∧ interior {a | a ∈ D ∧ f a ∈ N} = ∅ := by
  let H := pureFieldEssential hD hA hf hbij
  have hN' : SortedDefinableOver M₀ S.carrier (pureFieldCarrier (O := O) N) :=
    (hN.comap id Empty.elim).to_set
  have h := H.vfDimLT_preimage I hN' (pureFieldCarrier_vfDimLT.mpr hNi)
  have e : {x | ∃ hx : x ∈ H.domain, (H.equiv ⟨x, hx⟩).val ∈ pureFieldCarrier N} =
      pureFieldCarrier {a | a ∈ D ∧ f a ∈ N} := by
    ext x
    change (∃ _ : x .vf ∈ D, f (x .vf) ∈ N) ↔ x .vf ∈ D ∧ f (x .vf) ∈ N
    exact exists_prop
  rw [e] at h
  exact ⟨mixedPred_pureFieldCarrier h.1, pureFieldCarrier_vfDimLT.mp h.2⟩

/-- The union of two definable pure field sets of empty interior has empty interior. -/
theorem pureField_union_interior_eq_empty {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    {k : ℕ} {A B : Set (Fin k → K)}
    (hA : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty)
      (fun a _ => a ∈ A))
    (hB : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty)
      (fun a _ => a ∈ B)) (hAi : interior A = ∅) (hBi : interior B = ∅) :
    interior (A ∪ B) = ∅ :=
  pureFieldCarrier_vfDimLT.mp (I.union (hA.comap id Empty.elim).to_set
    (hB.comap id Empty.elim).to_set (pureFieldCarrier_vfDimLT.mpr hAi)
    (pureFieldCarrier_vfDimLT.mpr hBi))

/-- A pure field definable bijection and its inverse have strict partials off a definable set
with empty interior. The remaining source points lie in the interior of the domain, map
into the interior of the range and have nonzero Jacobian. -/
theorem exists_pureField_regularLocus {S : SortedSubstructure M₀} (I : MuVFInputs S)
    {k : ℕ} {D A : Set (Fin k → K)} {f g : (Fin k → K) → Fin k → K}
    (hD : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty)
      (fun a _ => a ∈ D))
    (hA : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty)
      (fun a _ => a ∈ A))
    (hf : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inl ∈ D ∧ v ∘ Sum.inr = f (v ∘ Sum.inl)))
    (hbij : BijOn f D A) (hleft : LeftInvOn g f D) :
    ∃ N : Set (Fin k → K),
      MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty) (fun a _ => a ∈ N) ∧
      interior N = ∅ ∧ ∀ a ∈ D, a ∉ N →
        a ∈ interior D ∧ f a ∈ interior A ∧
          ∃ Df Dg, HasStrictPartialsAt f a Df ∧ HasStrictPartialsAt g (f a) Dg ∧
            Df.det ≠ 0 := by
  have : OrderTopology K := ⟨rfl⟩
  let H := pureFieldEssential hD hA hf hbij
  obtain ⟨Nf, hNf, hNfk, hreg⟩ := I.reg H
  obtain ⟨Ng, hNg, hNgk, hreg'⟩ := I.reg H.symm
  obtain ⟨hNg', hNgk'⟩ := H.vfDimLT_preimage I.toVFDimensionInputs hNg hNgk
  let N₀ := Nf ∪ {x | ∃ h : x ∈ H.domain, (H.equiv ⟨x, h⟩).val ∈ Ng}
  have hN₀ := hNf.union hNg'
  have hN₀k := I.union hNf hNg' hNfk hNgk'
  let N := {a | mixedPoint a (0 : Fin 0 → RV0 O) ∈ N₀}
  refine ⟨N, ((MixedPred.of_set hN₀).comap id (Fin.elim0 : Fin 0 → Empty)).congr ?_,
    ?_, ?_⟩
  · intro a t
    rw [show t ∘ Fin.elim0 = 0 from funext fun i => i.elim0]
    exact Iff.rfl
  · convert IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT hN₀k 0 using 2
    ext a
    refine ⟨fun h => ⟨mixedPoint a 0, h, rfl⟩, ?_⟩
    rintro ⟨x, hx, e⟩
    change (x .vf, x .rv) = (a, 0) at e
    have e₁ : x .vf = a := congrArg Prod.fst e
    have e₂ : x .rv = 0 := congrArg Prod.snd e
    have ex := mixedPoint_eta x
    rw [e₁, e₂] at ex
    change mixedPoint a (0 : Fin 0 → RV0 O) ∈ N₀
    exact ex.symm ▸ hx
  · intro a ha haN
    let x : H.domain := ⟨mixedPoint a 0, ha⟩
    let y : H.symm.domain := H.equiv x
    have hx := hreg x (fun h => haN (Or.inl h))
    have hy := hreg' y (fun h => haN (Or.inr ⟨x.property, h⟩))
    obtain ⟨D', hD', hJ⟩ := EssentialBijection.hasVFJacobian_of_isRegularAt H hx
    have hJne := (H.hasVFJacobian_symm x hJ hy).2
    obtain ⟨⟨U, hU, haU, hdom⟩, Df, hDf⟩ := hx
    obtain ⟨⟨V, hV, hbV, hran⟩, Dg, hDg⟩ := hy
    have hyv : y.val .vf = f a := rfl
    have hUD : U ⊆ D := fun z hz => (hdom z hz).choose
    have hVA : V ⊆ A := fun z hz => (hran z hz).choose
    have hAf : f a ∈ V := hyv ▸ hbV
    have haD := interior_maximal hUD hU haU
    have haA := interior_maximal hVA hV hAf
    obtain ⟨ε, hε, hbox⟩ := IntegrationTCVF.Section3.exists_box_subset (hU.mem_nhds haU)
    obtain ⟨δ, hδ, hbox'⟩ := IntegrationTCVF.Section3.exists_box_subset (hV.mem_nhds hbV)
    refine ⟨haD, haA, Df, Dg, hDf.congr_nhds hε ?_, hyv ▸ hDg.congr_nhds hδ ?_, ?_⟩
    · intro z hz
      have hm := (hdom z (hbox z hz)).choose
      rw [H.vfPart_of_mem hm]
      rfl
    · intro z hz
      have hm := (hran z (hbox' z hz)).choose
      rw [H.symm.vfPart_of_mem hm]
      obtain ⟨w, hw, hfw⟩ := hbij.surjOn (hVA (hbox' z hz))
      have hw' : (H.equiv (⟨mixedPoint w 0, hw⟩ : H.domain)).val =
          mixedPoint z (y.val .rv) := by
        rw [← mixedPoint_eta (H.equiv ⟨mixedPoint w 0, hw⟩).val]
        congr 1
      have he : (⟨mixedPoint z (y.val .rv), hm⟩ : H.symm.domain) =
          H.equiv (⟨mixedPoint w 0, hw⟩ : H.domain) := Subtype.ext hw'.symm
      rw [he]
      change (H.equiv.symm (H.equiv ⟨mixedPoint w 0, hw⟩)).val .vf = g z
      rw [Equiv.symm_apply_apply, ← hfw]
      exact (hleft hw).symm
    · rw [H.det_eq_of_regular hJ hDf]
      exact hJne

/-- Strict partials at a point bound the variation of other strict partials near that point. -/
private theorem strictPartial_variation {n m : ℕ} {f : (Fin n → K) → Fin m → K}
    {a : Fin n → K} {D : Matrix (Fin m) (Fin n) K} (ha : HasStrictPartialsAt f a D)
    {ε : K} (hε : 0 < ε) :
    ∃ δ > 0, ∀ b : Fin n → K, (∀ i, |b i - a i| < δ) →
      ∀ Q : Matrix (Fin m) (Fin n) K, HasStrictPartialsAt f b Q →
        ∀ i j, |Q i j - D i j| < ε := by
  obtain ⟨δ, hδ, hD⟩ := ha (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun b hb Q hQ i j => ?_⟩
  obtain ⟨η, hη, hQ⟩ := hQ (ε / 3) (by positivity)
  let h := min δ η / 2
  have hh : 0 < h := by positivity
  have hhδ : |b j + h - b j| < δ := by
    rw [add_sub_cancel_left, abs_of_pos hh]
    exact (half_lt_self (lt_min hδ hη)).trans_le (min_le_left _ _)
  have hhη : |b j + h - b j| < η := by
    rw [add_sub_cancel_left, abs_of_pos hh]
    exact (half_lt_self (lt_min hδ hη)).trans_le (min_le_right _ _)
  have h₁ := hD b hb j (b j + h) hhδ i
  have h₂ := hQ b (fun c => by simpa only [sub_self, abs_zero] using hη) j (b j + h) hhη i
  simp only [add_sub_cancel_left, abs_of_pos hh] at h₁ h₂
  let q := f (Function.update b j (b j + h)) i - f b i
  have hsum := (abs_sub_le (Q i j * h) q (D i j * h)).trans (add_le_add
    (by simpa only [abs_sub_comm (Q i j * h) q] using h₂) h₁)
  rw [← sub_mul, abs_mul, abs_of_pos hh, ← add_mul] at hsum
  exact (le_of_mul_le_mul_right hsum hh).trans_lt (by linarith)

/-- A matrix of strict partials is continuous within the set where it gives strict partials. -/
theorem continuousWithinAt_strictPartials {n m : ℕ} {f : (Fin n → K) → Fin m → K}
    {A : Set (Fin n → K)} {D : (Fin n → K) → Matrix (Fin m) (Fin n) K} {a : Fin n → K}
    (ha : HasStrictPartialsAt f a (D a)) (hA : ∀ b ∈ A, HasStrictPartialsAt f b (D b)) :
    ContinuousWithinAt D A a := by
  have : OrderTopology K := ⟨rfl⟩
  unfold ContinuousWithinAt
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  rw [(nhds_basis_Ioo_pos (D a i j)).tendsto_right_iff]
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := strictPartial_variation ha hε
  have hbox : univ.pi (fun c => Ioo (a c - δ) (a c + δ)) ∈ 𝓝 a :=
    set_pi_mem_nhds finite_univ fun c _ => Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [nhdsWithin_le_nhds hbox, self_mem_nhdsWithin] with b hboxb hbA
  have e := hb b (fun c => by
    have hc := hboxb c (mem_univ _)
    rw [abs_lt]
    exact ⟨by linarith [hc.1], by linarith [hc.2]⟩) _ (hA b hbA) i j
  rw [abs_lt] at e
  exact ⟨by linarith [e.1], by linarith [e.2]⟩

/-- The leading term of a nonzero determinant of strict partials is locally constant. -/
theorem eventuallyEq_rv_det_strictPartials {k : ℕ} {f : (Fin k → K) → Fin k → K}
    {A : Set (Fin k → K)} {D : (Fin k → K) → Matrix (Fin k) (Fin k) K} {a : Fin k → K}
    (ha : HasStrictPartialsAt f a (D a)) (hD : ∀ b ∈ A, HasStrictPartialsAt f b (D b))
    (ha₀ : (D a).det ≠ 0) {c : K} (hc₀ : c ≠ 0) (hc : O.valuation c < 1) :
    ∀ᶠ b in 𝓝[A] a, rv O (D b).det = rv O (D a).det := by
  have : OrderTopology K := ⟨rfl⟩
  have ht := continuousWithinAt_strictPartials ha hD
  have hdet : Continuous (fun X : Matrix (Fin k) (Fin k) K => X.det) :=
    continuous_id.matrix_det
  have ho : IsOpen (rv O ⁻¹' {rv O (D a).det}) := by
    rw [rv_fiber_eq_openDisc O ha₀]
    exact isOpen_openDisc hO.out hc₀ hc _ ((map_ne_zero O.valuation).mpr ha₀)
  exact (hdet.continuousAt.tendsto.comp ht).eventually (ho.mem_nhds (by simp))

/-- An inverse continuous at every image point sends an open source subset to an open set
whenever those image points lie in the interior of the range. -/
theorem isOpen_image_of_continuousAt_leftInverse {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} {g : β → α} {W B : Set α} {Z : Set β}
    (hbij : BijOn f W Z) (hleft : LeftInvOn g f W) (hB : IsOpen B) (hBW : B ⊆ W)
    (hBZ : ∀ a ∈ B, f a ∈ interior Z) (hcont : ∀ a ∈ B, ContinuousAt g (f a)) :
    IsOpen (f '' B) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  have hright : RightInvOn g f Z := hbij.surjOn.leftInvOn_of_rightInvOn hleft
  have hz := mem_interior_iff_mem_nhds.mp (hBZ a ha)
  have hg := (hcont a ha).preimage_mem_nhds (hB.mem_nhds ((hleft (hBW ha)).symm ▸ ha))
  exact mem_of_superset (inter_mem hz hg) (fun b ⟨hb, hb'⟩ => ⟨g b, hb', hright hb⟩)

private theorem mixedPred_add_eq {S : SortedSubstructure M₀} {I : Type}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) (i j l : I) :
    MixedPred (O := O) (J := L) (P := P) S (I := I) (R := Empty)
      (fun v _ => v i = v j + v l) := by
  let t : SortedTerm L E (WithBase S.carrier (VRVars I Empty)) .vf :=
    vfAddTerm F (.var (.inr j)) (.var (.inr l))
  have ht := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
    (Var := VRVars I Empty) .vf i t
  unfold MixedPred
  convert ht using 1
  ext v
  rw [mem_ofPred_eq, mem_ofPred_eq]
  simp only [t, realize_vfAddTerm O hO.out P hF, SortedTerm.realize, Sum.elim_inr]

/-- A total definable field map has strict partials off a definable field set of empty
interior. The map is read off from the derivatives of its associated additive shear. -/
theorem exists_pureField_smoothLocus {S : SortedSubstructure M₀} (I : MuVFInputs S)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) {n m : ℕ}
    {f : (Fin n → K) → Fin m → K}
    (hf : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin m) (R := Empty)
      (fun v _ => v ∘ Sum.inr = f (v ∘ Sum.inl))) :
    ∃ B : Set (Fin n → K),
      MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty) (fun a _ => a ∈ B) ∧
      interior B = ∅ ∧ ∀ a ∉ B, ∃ D, HasStrictPartialsAt f a D := by
  classical
  let i : Fin n → Fin (n + m) := Fin.castAdd m
  let j : Fin m → Fin (n + m) := Fin.natAdd n
  let p (v : Fin (n + m) → K) := Fin.append (v ∘ i) (fun l => v (j l) + f (v ∘ i) l)
  let q (v : Fin (n + m) → K) := Fin.append (v ∘ i) (fun l => v (j l) - f (v ∘ i) l)
  have pi (v : Fin (n + m) → K) : p v ∘ i = v ∘ i :=
    funext fun k => Fin.append_left _ _ k
  have pj (v : Fin (n + m) → K) (l : Fin m) : p v (j l) = v (j l) + f (v ∘ i) l :=
    Fin.append_right _ _ l
  have qi (v : Fin (n + m) → K) : q v ∘ i = v ∘ i :=
    funext fun k => Fin.append_left _ _ k
  have qj (v : Fin (n + m) → K) (l : Fin m) : q v (j l) = v (j l) - f (v ∘ i) l :=
    Fin.append_right _ _ l
  have hl : Function.LeftInverse q p := fun v => by
    funext l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · exact (congrFun (qi (p v)) k).trans (congrFun (pi v) k)
    · change q (p v) (j k) = v (j k)
      rw [qj, pj, pi, add_sub_cancel_right]
  have hr : Function.RightInverse q p := fun v => by
    funext l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · exact (congrFun (pi (q v)) k).trans (congrFun (qi v) k)
    · change p (q v) (j k) = v (j k)
      rw [pj, qj, qi, sub_add_cancel]
  let W := Fin (n + m) ⊕ Fin (n + m)
  let iv : Fin n → W ⊕ Fin m := fun k => .inl (.inl (i k))
  let jv : Fin m → W ⊕ Fin m := fun k => .inl (.inl (j k))
  let iy : Fin n → W ⊕ Fin m := fun k => .inl (.inr (i k))
  let jy : Fin m → W ⊕ Fin m := fun k => .inl (.inr (j k))
  have htrue : MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + m)) (R := Empty)
      (fun v _ => v ∈ (univ : Set (Fin (n + m) → K))) :=
    ⟨SortedFormula.falsum.neg, fun _ => by
      simp [SortedFormula.realize_neg, SortedFormula.realize]⟩
  have hgraph : MixedPred (O := O) (J := L) (P := P) S (I := W) (R := Empty)
      (fun v _ => v ∘ Sum.inl ∈ (univ : Set (Fin (n + m) → K)) ∧
        v ∘ Sum.inr = p (v ∘ Sum.inl)) := by
    have h₁ := hf.comap (Sum.elim iv Sum.inr) (id : Empty → Empty)
    have h₂ := MixedPred.iInter fun k : Fin m =>
      mixedPred_add_eq (S := S) hF (jy k) (jv k) (.inr k)
    have h₃ := MixedPred.iInter fun k : Fin n =>
      MixedPred.eq_vf (S := S) (R := Empty) (iy k) (iv k)
    refine ((h₁.and (h₂.and h₃)).exists_vf).congr fun v _ => ?_
    constructor
    · rintro ⟨w, hw, hy, hx⟩
      change w = f ((v ∘ Sum.inl) ∘ i) at hw
      subst w
      refine ⟨mem_univ _, funext fun l => Fin.addCases (fun k => ?_) (fun k => ?_) l⟩
      · exact (hx k).trans (congrFun (pi (v ∘ Sum.inl)) k).symm
      · exact (hy k).trans (pj (v ∘ Sum.inl) k).symm
    · rintro ⟨_, hv⟩
      refine ⟨f ((v ∘ Sum.inl) ∘ i), rfl, fun k => ?_, fun k => ?_⟩
      · change (v ∘ Sum.inr) (j k) = _
        rw [hv, pj]
        rfl
      · exact (congrFun hv (i k)).trans (congrFun (pi (v ∘ Sum.inl)) k)
  let H := pureFieldEssential htrue htrue hgraph
    (show BijOn p univ univ from ⟨mapsTo_univ _ _, hl.injective.injOn, hr.surjective.surjOn⟩)
  obtain ⟨N, hN, hNk, hgood⟩ := I.reg H
  let N' := {v | mixedPoint v (0 : Fin 0 → RV0 O) ∈ N}
  have hN' : MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + m)) (R := Empty)
      (fun v _ => v ∈ N') :=
    ((MixedPred.of_set hN).comap id (Fin.elim0 : Fin 0 → Empty)).congr fun _ t => by
      rw [show t ∘ Fin.elim0 = 0 from funext fun l => l.elim0]
      exact Iff.rfl
  let B := {a | ∀ b : Fin m → K, Fin.append a b ∈ N'}
  refine ⟨B, ?_, ?_, ?_⟩
  · exact (hN'.comap finSumFinEquiv.symm (id : Empty → Empty)).forall_vf.congr fun a _ => by
      change (∀ b, Sum.elim a b ∘ finSumFinEquiv.symm ∈ N') ↔ _
      have e (b : Fin m → K) : Sum.elim a b ∘ finSumFinEquiv.symm = Fin.append a b := by
        rw [← Equiv.eq_comp_symm]
        funext l
        cases l with
        | inl k => exact (Fin.append_left a b k).symm
        | inr k => exact (Fin.append_right a b k).symm
      simp only [e, B, mem_ofPred_eq]
  · have e : sortedFiber (mixedTuple '' N) (0 : Fin 0 → RV0 O) = N' := by
      ext a
      refine ⟨?_, fun h => ⟨mixedPoint a 0, h, rfl⟩⟩
      rintro ⟨x, hx, e⟩
      have e₁ : x .vf = a := congrArg Prod.fst e
      have e₂ : x .rv = 0 := congrArg Prod.snd e
      have ex := mixedPoint_eta x
      rw [e₁, e₂] at ex
      change mixedPoint a (0 : Fin 0 → RV0 O) ∈ N
      exact ex.symm ▸ hx
    have hNi := IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT hNk 0
    rw [e] at hNi
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hsub : (fun v : Fin (n + m) → K => v ∘ i) ⁻¹' interior B ⊆ N' := by
      intro v hv
      have h := (interior_subset hv : v ∘ i ∈ B) (v ∘ j)
      change Fin.append (fun k => v (Fin.castAdd m k)) (fun k => v (Fin.natAdd n k)) ∈ N' at h
      rwa [Fin.append_castAdd_natAdd] at h
    have hc : Continuous (fun v : Fin (n + m) → K => v ∘ i) :=
      continuous_pi fun k => continuous_apply (i k)
    have hmem := interior_maximal hsub (isOpen_interior.preimage hc)
      (show Fin.append a (0 : Fin m → K) ∘ i ∈ interior B from
        (funext (Fin.append_left a 0) : Fin.append a (0 : Fin m → K) ∘ i = a).symm ▸ ha)
    exact (hNi ▸ hmem : Fin.append a (0 : Fin m → K) ∈ (∅ : Set _))
  · intro a ha
    obtain ⟨b, hb⟩ := not_forall.mp ha
    let x : H.domain := ⟨mixedPoint (Fin.append a b) 0, mem_univ _⟩
    obtain ⟨_, D, hD⟩ := hgood x hb
    have eq (v : Fin (n + m) → K) : H.vfPart 0 v = p v := by
      rw [H.vfPart_of_mem (show mixedPoint v 0 ∈ H.domain from mem_univ _)]
      rfl
    refine ⟨fun k l => D (j k) (i l), fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hbound⟩ := hD ε hε
    refine ⟨δ, hδ, fun w hw l z hz k => ?_⟩
    have hw' : ∀ l, |Fin.append w b l - Fin.append a b l| < δ := fun l =>
      Fin.addCases (fun q => by simpa only [Fin.append_left] using hw q)
        (fun q => by simpa only [Fin.append_right, sub_self, abs_zero] using hδ) l
    have hu : Function.update (Fin.append w b) (i l) z =
        Fin.append (Function.update w l z) b := by
      funext t
      refine Fin.addCases (fun t => ?_) (fun t => ?_) t
      · by_cases ht : t = l
        · subst ht
          simp [i]
        · simp [i, Function.update_of_ne, ht]
      · have hne : Fin.natAdd n t ≠ i l := by
          intro e
          have ev := congrArg Fin.val e
          change n + (t : ℕ) = (l : ℕ) at ev
          omega
        rw [Function.update_of_ne hne, Fin.append_right, Fin.append_right]
    have h := hbound (Fin.append w b) hw' (i l) z (by simpa [i] using hz) (j k)
    change |H.vfPart 0 _ _ - H.vfPart 0 _ _ - _ * _| ≤ _ at h
    rw [eq, eq, hu, pj, pj, Fin.append_right, Fin.append_right] at h
    have el (w : Fin n → K) : Fin.append w b ∘ i = w := funext (Fin.append_left w b)
    rw [el, el, show Fin.append w b (i l) = w l from Fin.append_left w b l,
      add_sub_add_left_eq_sub] at h
    exact h

private theorem strictPartials_pair_estimate {n m : ℕ} {f : (Fin n → K) → Fin m → K}
    {a : Fin n → K} {D : Matrix (Fin m) (Fin n) K} (hf : HasStrictPartialsAt f a D)
    {ε : K} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p q : Fin n → K, (∀ i, |p i - a i| < δ) → (∀ i, |q i - a i| < δ) →
      ∀ j, |f q j - f p j - ∑ i, D j i * (q i - p i)| ≤ ε * ∑ i, |q i - p i| := by
  classical
  obtain ⟨δ, hδ, hb⟩ := hf ε hε
  refine ⟨δ / 2, by positivity, fun p q hp hq j => ?_⟩
  let path (l : ℕ) (i : Fin n) := if (i : ℕ) < l then q i else p i
  have hstart : path 0 = p := funext fun i => by simp [path]
  have hend : path n = q := funext fun i => by simp [path, i.isLt]
  have hself (i : Fin n) : path i i = p i := by simp [path]
  have hsucc (i : Fin n) : path (i + 1) = Function.update (path i) i (q i) := by
    funext l
    by_cases hl : l = i
    · subst hl
      simp [path]
    · rw [Function.update_of_ne hl]
      have hv : (l : ℕ) ≠ (i : ℕ) := fun e => hl (Fin.ext e)
      have e : (l : ℕ) < (i : ℕ) + 1 ↔ (l : ℕ) < (i : ℕ) := by omega
      simp only [path, e]
  have hstep (i : Fin n) : |f (path (i + 1)) j - f (path i) j - D j i * (q i - p i)| ≤
      ε * |q i - p i| := by
    have hnear (l : Fin n) : |path i l - a l| < δ := by
      have := (half_lt_self hδ).le
      simp only [path]
      split_ifs
      · exact (hq l).trans_le this
      · exact (hp l).trans_le this
    have hdiff : |q i - p i| < δ := by
      calc |q i - p i| ≤ |q i - a i| + |p i - a i| := by
            simpa only [abs_sub_comm (p i) (a i)] using abs_sub_le (q i) (a i) (p i)
        _ < δ := by linarith [hp i, hq i]
    have h := hb (path i) hnear i (q i) (by rwa [hself]) j
    rwa [← hsucc, hself] at h
  have hsum : f q j - f p j = ∑ i : Fin n, (f (path (i + 1)) j - f (path i) j) := by
    rw [Fin.sum_univ_eq_sum_range (fun l => f (path (l + 1)) j - f (path l) j) n,
      Finset.sum_range_sub (fun l => f (path l) j) n, hend, hstart]
  rw [hsum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hstep i)

/-- Strict partial derivatives satisfy the chain rule with matrix multiplication. -/
theorem hasStrictPartialsAt_comp {n m r : ℕ} {f : (Fin n → K) → Fin m → K}
    {g : (Fin m → K) → Fin r → K} {a : Fin n → K}
    {D : Matrix (Fin m) (Fin n) K} {E : Matrix (Fin r) (Fin m) K}
    (hf : HasStrictPartialsAt f a D) (hg : HasStrictPartialsAt g (f a) E) :
    HasStrictPartialsAt (g ∘ f) a (E * D) := by
  have : OrderTopology K := ⟨rfl⟩
  intro ε hε
  let B := (∑ j : Fin r, ∑ k : Fin m, |E j k|) + 1
  let C := (∑ k : Fin m, ((∑ i : Fin n, |D k i|) + 1)) + 1
  have hB : 0 < B := by positivity
  have hC : 0 < C := by positivity
  let η := min 1 ((ε / 2) / B)
  let θ := (ε / 2) / C
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hθ : 0 < θ := by positivity
  obtain ⟨δf, hδf, hf'⟩ := hf η hη
  obtain ⟨δg, hδg, hg'⟩ := strictPartials_pair_estimate hg hθ
  have hbox : univ.pi (fun i => Ioo (f a i - δg) (f a i + δg)) ∈ 𝓝 (f a) :=
    set_pi_mem_nhds finite_univ fun i _ => Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨ρ, hρ, hpre⟩ := IntegrationTCVF.Section3.exists_box_subset
    (hf.continuousAt.preimage_mem_nhds hbox)
  have hnear (x : Fin n → K) (hx : ∀ k, |x k - a k| < ρ) (i : Fin m) :
      |f x i - f a i| < δg := by
    have h := hpre x hx i (mem_univ _)
    rw [abs_lt]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  let δ := min δf (ρ / 2)
  refine ⟨δ, lt_min hδf (by positivity), fun p hp i u hu j => ?_⟩
  classical
  let q := Function.update p i u
  have hpn (k : Fin n) : |p k - a k| < ρ :=
    ((hp k).trans_le (min_le_right _ _)).trans (half_lt_self hρ)
  have hqn (k : Fin n) : |q k - a k| < ρ := by
    change |Function.update p i u k - a k| < ρ
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self]
      have h₁ := hu.trans_le (min_le_right δf (ρ / 2))
      have h₂ := (hp k).trans_le (min_le_right δf (ρ / 2))
      exact (abs_sub_le u (p k) (a k)).trans_lt (by linarith)
    · rw [Function.update_of_ne hk]
      exact hpn k
  let x := u - p i
  let Δ (k : Fin m) := f q k - f p k
  have hferr (k : Fin m) : |Δ k - D k i * x| ≤ η * |x| :=
    hf' p (fun l => (hp l).trans_le (min_le_left _ _)) i u
      (hu.trans_le (min_le_left _ _)) k
  have hE j : ∑ k : Fin m, |E j k| ≤ B :=
    (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun k _ => abs_nonneg (E j k))
      (Finset.mem_univ j)).trans (le_add_of_nonneg_right zero_le_one)
  have hD k : |D k i| ≤ ∑ l : Fin n, |D k l| :=
    Finset.single_le_sum (fun l _ => abs_nonneg (D k l)) (Finset.mem_univ i)
  have hΔ k : |Δ k| ≤ ((∑ l : Fin n, |D k l|) + 1) * |x| := by
    have h := abs_sub_abs_le_abs_sub (Δ k) (D k i * x)
    rw [abs_mul] at h
    have h₁ := mul_le_mul_of_nonneg_right (hD k) (abs_nonneg x)
    have h₂ := mul_le_mul_of_nonneg_right (min_le_left 1 ((ε / 2) / B)) (abs_nonneg x)
    rw [add_mul]
    linarith [hferr k]
  have hΔsum : ∑ k, |Δ k| ≤ C * |x| := by
    refine (Finset.sum_le_sum fun k _ => hΔ k).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg x)
  have houter := hg' (f p) (f q) (hnear p hpn) (hnear q hqn) j
  have houter' : |g (f q) j - g (f p) j - ∑ k, E j k * Δ k| ≤ (ε / 2) * |x| := by
    calc _ ≤ θ * ∑ k, |Δ k| := houter
      _ ≤ θ * (C * |x|) := mul_le_mul_of_nonneg_left hΔsum hθ.le
      _ = (ε / 2) * |x| := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
  have hinner : |(∑ k, E j k * Δ k) - (E * D) j i * x| ≤ (ε / 2) * |x| := by
    have eh : (∑ k, E j k * Δ k) - (E * D) j i * x =
        ∑ k, E j k * (Δ k - D k i * x) := by
      rw [Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [eh]
    calc _ ≤ ∑ k, |E j k * (Δ k - D k i * x)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, |E j k| * |Δ k - D k i * x| := Finset.sum_congr rfl fun k _ => abs_mul _ _
      _ ≤ ∑ k, |E j k| * (η * |x|) := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hferr k) (abs_nonneg _)
      _ ≤ B * (η * |x|) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hE j) (mul_nonneg hη.le (abs_nonneg x))
      _ ≤ B * (((ε / 2) / B) * |x|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg x)) hB.le
      _ = (ε / 2) * |x| := by rw [← mul_assoc, mul_comm B, div_mul_cancel₀ _ hB.ne']
  exact (abs_sub_le (g (f q) j - g (f p) j) (∑ k, E j k * Δ k) ((E * D) j i * x)).trans
    ((add_le_add houter' hinner).trans (by rw [← add_mul, add_halves]))

/-- Strict partials of a scalar-valued function, viewed as a one-coordinate tuple. -/
@[expose]
def HasStrictScalarPartialsAt {n : ℕ} (f : (Fin n → K) → K) (a : Fin n → K)
    (d : Fin n → K) : Prop :=
  HasStrictPartialsAt (fun p (_ : Fin 1) => f p) a (fun _ i => d i)

omit [IsStrictOrderedRing K] in
/-- A coordinate of a map with strict partials has strict scalar partials. -/
theorem hasStrictScalarPartialsAt_apply {n m : ℕ} {f : (Fin n → K) → Fin m → K}
    {a : Fin n → K} {D : Matrix (Fin m) (Fin n) K} (hD : HasStrictPartialsAt f a D)
    (j : Fin m) : HasStrictScalarPartialsAt (fun p => f p j) a (D j) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hD ε hε
  exact ⟨δ, hδ, fun p hp i u hu _ => h p hp i u hu j⟩

/-- A finite tuple of scalar maps has strict partials when each coordinate does. -/
theorem hasStrictPartialsAt_of_components {n m : ℕ} {f : (Fin n → K) → Fin m → K}
    {a : Fin n → K} {D : Matrix (Fin m) (Fin n) K}
    (hD : ∀ j, HasStrictScalarPartialsAt (fun p => f p j) a (D j)) :
    HasStrictPartialsAt f a D := by
  classical
  intro ε hε
  choose δ hδ h using fun j => hD j ε hε
  let J := insert 1 (Finset.univ.image δ)
  have hJ : J.Nonempty := Finset.insert_nonempty _ _
  refine ⟨J.min' hJ, ?_, fun p hp i u hu j => ?_⟩
  · have hm := J.min'_mem hJ
    simp only [J, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hm
    rcases hm with he | ⟨j, he⟩
    · exact he.symm ▸ one_pos
    · exact he ▸ hδ j
  · have hle := J.min'_le (δ j) (by simp [J])
    exact h j p (fun k => (hp k).trans_le hle) i u (hu.trans_le hle) 0

/-- A coordinate projection has the corresponding row of the identity as its strict partials. -/
theorem hasStrictScalarPartialsAt_coordinate {n : ℕ} (a : Fin n → K) (j : Fin n) :
    HasStrictScalarPartialsAt (fun p => p j) a (fun i => if j = i then 1 else 0) := by
  intro ε hε
  refine ⟨1, one_pos, fun p hp i u hu r => ?_⟩
  by_cases h : j = i
  · subst j
    simp only [Function.update_self, ↓reduceIte, one_mul, sub_self, abs_zero]
    positivity
  · simp only [Function.update_of_ne h, ite_eq_right h, zero_mul, sub_self, abs_zero]
    positivity

/-- The strict scalar partials of a sum are the sums of the strict scalar partials. -/
theorem HasStrictScalarPartialsAt.add {n : ℕ} {f g : (Fin n → K) → K} {a : Fin n → K}
    {d e : Fin n → K} (hf : HasStrictScalarPartialsAt f a d)
    (hg : HasStrictScalarPartialsAt g a e) :
    HasStrictScalarPartialsAt (fun p => f p + g p) a (d + e) := by
  intro ε hε
  obtain ⟨δ, hδ, h₁⟩ := hf (ε / 2) (by positivity)
  obtain ⟨η, hη, h₂⟩ := hg (ε / 2) (by positivity)
  refine ⟨min δ η, lt_min hδ hη, fun p hp i u hu _ => ?_⟩
  have h₁' := h₁ p (fun k => (hp k).trans_le (min_le_left _ _)) i u
    (hu.trans_le (min_le_left _ _)) 0
  have h₂' := h₂ p (fun k => (hp k).trans_le (min_le_right _ _)) i u
    (hu.trans_le (min_le_right _ _)) 0
  let q := Function.update p i u
  change |f q + g q - (f p + g p) - (d i + e i) * (u - p i)| ≤ ε * |u - p i|
  have he : f q + g q - (f p + g p) - (d i + e i) * (u - p i) =
      (f q - f p - d i * (u - p i)) + (g q - g p - e i * (u - p i)) := by ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add h₁' h₂').trans (by rw [← add_mul, add_halves]))

omit [IsStrictOrderedRing K] in
/-- Negation negates all strict scalar partials. -/
theorem HasStrictScalarPartialsAt.neg {n : ℕ} {f : (Fin n → K) → K} {a : Fin n → K}
    {d : Fin n → K} (hf : HasStrictScalarPartialsAt f a d) :
    HasStrictScalarPartialsAt (fun p => -f p) a (-d) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun p hp i u hu _ => ?_⟩
  let q := Function.update p i u
  change |-f q - -f p - -d i * (u - p i)| ≤ ε * |u - p i|
  have e : -f q - -f p - -d i * (u - p i) = -(f q - f p - d i * (u - p i)) := by ring
  rw [e, abs_neg]
  exact h p hp i u hu 0

/-- Subtraction subtracts the strict scalar partials. -/
theorem HasStrictScalarPartialsAt.sub {n : ℕ} {f g : (Fin n → K) → K} {a : Fin n → K}
    {d e : Fin n → K} (hf : HasStrictScalarPartialsAt f a d)
    (hg : HasStrictScalarPartialsAt g a e) :
    HasStrictScalarPartialsAt (fun p => f p - g p) a (d - e) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem strictScalar_mul_coordinates (a : Fin 2 → K) :
    HasStrictScalarPartialsAt (fun p => p 0 * p 1) a (fun i => if i = 0 then a 1 else a 0) := by
  intro ε hε
  refine ⟨ε, hε, fun p hp i u hu _ => ?_⟩
  fin_cases i
  · change |Function.update p 0 u 0 * Function.update p 0 u 1 - p 0 * p 1 -
      a 1 * (u - p 0)| ≤ ε * |u - p 0|
    simp only [Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    have e : u * p 1 - p 0 * p 1 - a 1 * (u - p 0) = (p 1 - a 1) * (u - p 0) := by ring
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_right (hp 1).le (abs_nonneg _)
  · change |Function.update p 1 u 0 * Function.update p 1 u 1 - p 0 * p 1 -
      a 0 * (u - p 1)| ≤ ε * |u - p 1|
    simp only [Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    have e : p 0 * u - p 0 * p 1 - a 0 * (u - p 1) = (p 0 - a 0) * (u - p 1) := by ring
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_right (hp 0).le (abs_nonneg _)

/-- Strict scalar partials satisfy the product rule. -/
theorem HasStrictScalarPartialsAt.mul {n : ℕ} {f g : (Fin n → K) → K} {a : Fin n → K}
    {d e : Fin n → K} (hf : HasStrictScalarPartialsAt f a d)
    (hg : HasStrictScalarPartialsAt g a e) :
    HasStrictScalarPartialsAt (fun p => f p * g p) a (fun i => g a * d i + f a * e i) := by
  let F (p : Fin n → K) : Fin 2 → K := ![f p, g p]
  let D : Matrix (Fin 2) (Fin n) K := fun j => ![d, e] j
  have hF : HasStrictPartialsAt F a D := hasStrictPartialsAt_of_components (fun j => by
    fin_cases j
    · exact hf
    · exact hg)
  let M : Matrix (Fin 1) (Fin 2) K := fun _ l => if l = 0 then F a 1 else F a 0
  have h : HasStrictPartialsAt (fun p (_ : Fin 1) => f p * g p) a (M * D) :=
    hasStrictPartialsAt_comp hF (strictScalar_mul_coordinates (F a))
  have he : M * D = fun _ i => g a * d i + f a * e i := by
    ext j i
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  rw [he] at h
  exact h

private theorem strictScalar_inv_coordinate (a : Fin 1 → K) (ha : a 0 ≠ 0) :
    HasStrictScalarPartialsAt (fun p => (p 0)⁻¹) a (fun _ => -(a 0 * a 0)⁻¹) := by
  have : OrderTopology K := ⟨rfl⟩
  intro ε hε
  let A : Fin 2 → K := fun _ => a 0
  let F (v : Fin 2 → K) := -(v 0 * v 1)⁻¹
  have hprod : Continuous (fun v : Fin 2 → K => v 0 * v 1) :=
    (continuous_apply 0).mul (continuous_apply 1)
  have hcont : ContinuousAt F A := (hprod.continuousAt.inv₀ (mul_ne_zero ha ha)).neg
  have hnhds : F ⁻¹' Ioo (F A - ε) (F A + ε) ∈ 𝓝 A :=
    hcont.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨ρ, hρ, hr⟩ := IntegrationTCVF.Section3.exists_box_subset hnhds
  let δ := min (ρ / 2) (|a 0| / 2)
  have hδ : 0 < δ := lt_min (by positivity) (half_pos (abs_pos.mpr ha))
  refine ⟨δ, hδ, fun p hp i u hu _ => ?_⟩
  have ei : i = 0 := Subsingleton.elim i 0
  subst i
  have hp' : |p 0 - a 0| < ρ := ((hp 0).trans_le (min_le_left _ _)).trans (half_lt_self hρ)
  have hu' : |u - a 0| < ρ := (abs_sub_le _ (p 0) _).trans_lt (by
    have h₁ := hu.trans_le (min_le_left (ρ / 2) (|a 0| / 2))
    have h₂ := (hp 0).trans_le (min_le_left (ρ / 2) (|a 0| / 2))
    linarith)
  have hb₀ : p 0 ≠ 0 := by
    intro he
    have h := (hp 0).trans_le (min_le_right (ρ / 2) (|a 0| / 2))
    rw [he, zero_sub, abs_neg] at h
    exact ((half_lt_self (abs_pos.mpr ha)).not_gt h)
  have hu₀ : u ≠ 0 := by
    intro he
    have h₁ := hu.trans_le (min_le_right (ρ / 2) (|a 0| / 2))
    have h₂ := (hp 0).trans_le (min_le_right (ρ / 2) (|a 0| / 2))
    have h := (abs_sub_le u (p 0) (a 0)).trans_lt (by linarith)
    rw [he, zero_sub, abs_neg] at h
    exact h.false
  have h := hr ![u, p 0] (fun i => by
    fin_cases i
    · exact hu'
    · exact hp')
  change F ![u, p 0] ∈ Ioo (F A - ε) (F A + ε) at h
  have hh : |F ![u, p 0] - F A| ≤ ε := by
    rw [abs_le]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  change |(Function.update p 0 u 0)⁻¹ - (p 0)⁻¹ - -(a 0 * a 0)⁻¹ * (u - p 0)| ≤ _
  rw [Function.update_self]
  have he : u⁻¹ - (p 0)⁻¹ = -(u * p 0)⁻¹ * (u - p 0) := by
    field_simp
    ring
  rw [he, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)

/-- The inverse of a nonzero scalar function has strict partials given by the inverse rule. -/
theorem HasStrictScalarPartialsAt.inv {n : ℕ} {f : (Fin n → K) → K} {a : Fin n → K}
    {d : Fin n → K} (hf : HasStrictScalarPartialsAt f a d) (ha : f a ≠ 0) :
    HasStrictScalarPartialsAt (fun p => (f p)⁻¹) a (fun i => -(f a * f a)⁻¹ * d i) := by
  let M : Matrix (Fin 1) (Fin 1) K := fun _ _ => -(f a * f a)⁻¹
  let D : Matrix (Fin 1) (Fin n) K := fun _ i => d i
  have h : HasStrictPartialsAt (fun p (_ : Fin 1) => (f p)⁻¹) a (M * D) :=
    hasStrictPartialsAt_comp hf (strictScalar_inv_coordinate (fun _ => f a) ha)
  have he : M * D = fun _ i => -(f a * f a)⁻¹ * d i := by
    ext j i
    rw [Matrix.mul_apply, Fin.sum_univ_one]
  rw [he] at h
  exact h

/-- Reading a subtuple through an injective coordinate map preserves existence of strict
partials. Unused coordinates have zero partial derivative. -/
theorem hasStrictPartialsAt_precomp_coordinates {n m r : ℕ} {f : (Fin n → K) → Fin m → K}
    (p : Fin n ↪ Fin r) {a : Fin r → K} {D : Matrix (Fin m) (Fin n) K}
    (hD : HasStrictPartialsAt f (a ∘ p) D) :
    ∃ D', HasStrictPartialsAt (fun v => f (v ∘ p)) a D' := by
  classical
  let D' : Matrix (Fin m) (Fin r) K :=
    fun j i => if hi : i ∈ Set.range p then D j hi.choose else 0
  refine ⟨D', fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h⟩ := hD ε hε
  refine ⟨δ, hδ, fun x hx i y hy j => ?_⟩
  change |f (Function.update x i y ∘ p) j - f (x ∘ p) j - D' j i * (y - x i)| ≤ _
  by_cases hi : i ∈ Set.range p
  · rw [show D' j i = D j hi.choose from dite_eq_left hi]
    have hu := Function.update_comp_eq_of_injective x p.injective (i := hi.choose) (a := y)
    rw [hi.choose_spec] at hu
    rw [hu]
    simpa only [Function.comp_apply, hi.choose_spec] using
      h (x ∘ p) (fun l => hx (p l)) hi.choose y
        (by simpa only [Function.comp_apply, hi.choose_spec] using hy) j
  · rw [Function.update_comp_eq_of_notMem_range x y hi,
      show D' j i = 0 from dite_eq_right hi]
    simpa using mul_nonneg hε.le (abs_nonneg (y - x i))

/-- A field update has strict partials when the updated coordinate has strict scalar partials. -/
theorem hasStrictPartialsAt_update {n : ℕ} {f : (Fin n → K) → K} {a : Fin n → K}
    {d : Fin n → K} (h : HasStrictScalarPartialsAt f a d) (i : Fin n) :
    ∃ D, HasStrictPartialsAt (fun p => Function.update p i (f p)) a D := by
  classical
  let D : Matrix (Fin n) (Fin n) K := fun j k => if j = i then d k else if j = k then 1 else 0
  refine ⟨D, hasStrictPartialsAt_of_components fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simpa only [D, ite_true, Function.update_self] using h
  · simpa only [D, ite_eq_right hj, Function.update_of_ne hj] using
      hasStrictScalarPartialsAt_coordinate a j

/-- Maps that agree near the point have the same strict partial derivatives there. -/
theorem hasStrictPartialsAt_congr_eventually {n m : ℕ}
    {f g : (Fin n → K) → Fin m → K} {a : Fin n → K} {D : Matrix (Fin m) (Fin n) K}
    (h : HasStrictPartialsAt f a D) (he : f =ᶠ[𝓝 a] g) : HasStrictPartialsAt g a D := by
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨δ, hδ, hb⟩ := IntegrationTCVF.Section3.exists_box_subset he
  exact h.congr_nhds hδ hb

/-- The identity has the identity matrix as its strict partial derivative. -/
theorem hasStrictPartialsAt_id {n : ℕ} (a : Fin n → K) :
    HasStrictPartialsAt id a (1 : Matrix (Fin n) (Fin n) K) := by
  classical
  apply hasStrictPartialsAt_of_components
  intro j
  have e : (1 : Matrix (Fin n) (Fin n) K) j = fun i => if j = i then 1 else 0 :=
    funext fun _ => Matrix.one_apply
  rw [e]
  exact hasStrictScalarPartialsAt_coordinate a j

/-- Strict partial derivatives have a unique matrix. -/
theorem hasStrictPartialsAt_matrix_unique {n m : ℕ} {f : (Fin n → K) → Fin m → K}
    {a : Fin n → K} {D E : Matrix (Fin m) (Fin n) K}
    (hD : HasStrictPartialsAt f a D) (hE : HasStrictPartialsAt f a E) : D = E :=
  Matrix.ext fun j i =>
    (hD.hasOrderDerivativeAt_partial i j).unique (hE.hasOrderDerivativeAt_partial i j)

/-- A strictly differentiable map with a strictly differentiable local left inverse has
nonzero determinant. -/
theorem hasStrictPartialsAt_det_ne_zero_of_eventually_leftInverse {n : ℕ}
    {f g : (Fin n → K) → Fin n → K} {a : Fin n → K} {D E : Matrix (Fin n) (Fin n) K}
    (hf : HasStrictPartialsAt f a D) (hg : HasStrictPartialsAt g (f a) E)
    (hleft : (g ∘ f) =ᶠ[𝓝 a] id) : D.det ≠ 0 := by
  have h := hasStrictPartialsAt_congr_eventually (hasStrictPartialsAt_comp hf hg) hleft
  have he := hasStrictPartialsAt_matrix_unique h (hasStrictPartialsAt_id a)
  have hdet := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  intro hz
  rw [hz, mul_zero] at hdet
  exact zero_ne_one hdet

/-- Restricting to a definable set's fiberwise interior discards only a small set. -/
private theorem fiberInterior_data {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {k r : ℕ}
    {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    (hD : SortedDefinableOver M₀ S.carrier D) :
    let C := {x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)) |
      x .vf ∈ interior {a | mixedPoint a (x .rv) ∈ D}}
    SortedDefinableOver M₀ S.carrier C ∧ C ⊆ D ∧ VFDimLT (D \ C) k := by
  dsimp only
  have hdiag : MixedPred S (I := Fin k ⊕ Fin k) (R := Fin r)
      (fun v t => mixedPoint (v ∘ Sum.inr) t ∈ D) :=
    (MixedPred.of_set hD).comap Sum.inr id
  have hinterior := MixedPred.interior (Q := fun _ a t => mixedPoint a t ∈ D) hF hdiag
  refine ⟨hinterior.to_set, ?_, ?_⟩
  · intro x hx
    have hxD := interior_subset (s := {a | mixedPoint a (x .rv) ∈ D}) hx
    change mixedPoint (x .vf) (x .rv) ∈ D at hxD
    rwa [mixedPoint_eta] at hxD
  · apply vfDimLT_of_interior_fiber
    intro t
    let U := {a : Fin k → K | mixedPoint a t ∈ D}
    let V := sortedFiber (mixedTuple '' (D \ {x |
      x .vf ∈ interior {a | mixedPoint a (x .rv) ∈ D}})) t
    have hV : V ⊆ U \ interior U := by
      rintro a ⟨x, hx, hx'⟩
      have ea : x .vf = a := congrArg Prod.fst hx'
      have et : x .rv = t := congrArg Prod.snd hx'
      have e : mixedPoint a t = x := by rw [← ea, ← et, mixedPoint_eta]
      refine ⟨?_, ?_⟩
      · change mixedPoint a t ∈ D
        exact e ▸ hx.1
      · intro ha
        apply hx.2
        change x .vf ∈ interior {a | mixedPoint a (x .rv) ∈ D}
        rw [ea, et]
        exact ha
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact (hV (interior_subset ha)).2
      (interior_maximal (fun _ h => (hV (interior_subset h)).1) isOpen_interior ha)

/-- A measured morphism restricts to a congruent morphism regular at every point of its domain. -/
theorem MuVFObject.Hom.exists_regular_restriction {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (I : MuVFInputs S) {k : ℕ} {A B : MuVFObject M₀ S k} (f : A.Hom B) :
    ∃ g : A.Hom B, g.toEssential.Congruent f.toEssential ∧
      (∀ x : g.toEssential.domain, g.toEssential.IsRegularAt x) ∧
      ∀ x : g.toEssential.domain, ∃ y : f.toEssential.domain,
        x.val = y.val ∧ (g.toEssential.equiv x).val = (f.toEssential.equiv y).val := by
  classical
  let H := f.toEssential
  obtain ⟨N, hN, hkN, hreg⟩ := I.reg H
  let D := H.domain \ N
  let C := {x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin A.rvArity)) |
    x .vf ∈ interior {a | mixedPoint a (x .rv) ∈ D}}
  have hD := H.domain_definable.inter hN.compl
  obtain ⟨hC, hCD, hkDC⟩ := fiberInterior_data hF hD
  have hCH : C ⊆ H.domain := hCD.trans sdiff_subset
  have hHD : VFDimLT (H.domain \ C) k :=
    (I.toVFDimensionInputs.union hN (hD.inter hC.compl) hkN hkDC).mono fun _ hx =>
      if hn : _ ∈ N then Or.inl hn else Or.inr ⟨⟨hx.1, hn⟩, hx.2⟩
  have hAc : VFDimLT (A.carrier \ C) k :=
    (I.toVFDimensionInputs.union (A.definable.inter H.domain_definable.compl)
      (H.domain_definable.inter hC.compl) H.domain_small hHD).mono fun _ hx =>
        if hh : _ ∈ H.domain then Or.inr ⟨hh, hx.2⟩ else Or.inl ⟨hx.1, hh⟩
  let R := {y | ∃ hy : y ∈ H.range, (H.equiv.symm ⟨y, hy⟩).val ∈ C}
  have hR : SortedDefinableOver M₀ S.carrier R := by
    convert H.symm.definable.preimage hC using 1
    ext y
    exact ⟨fun ⟨hy, hc⟩ => ⟨_, hc, hy, rfl⟩,
      fun ⟨_, hc, hy, he⟩ => ⟨hy, he ▸ hc⟩⟩
  have hRsmall : VFDimLT (B.carrier \ R) k := by
    obtain ⟨hP, hkP⟩ := H.symm.vfDimLT_preimage I.toVFDimensionInputs
      (H.domain_definable.inter hC.compl) hHD
    refine (I.toVFDimensionInputs.union (B.definable.inter H.range_definable.compl) hP
      H.range_small hkP).mono fun y hy => ?_
    by_cases hh : y ∈ H.range
    · exact Or.inr ⟨hh, (H.equiv.symm ⟨y, hh⟩).2, fun hc => hy.2 ⟨hh, hc⟩⟩
    · exact Or.inl ⟨hy.1, hh⟩
  let e : C ≃ R :=
    { toFun := fun x =>
        ⟨(H.equiv ⟨x, hCH x.2⟩).val, (H.equiv ⟨x, hCH x.2⟩).2, by simp⟩
      invFun := fun y =>
        ⟨(H.equiv.symm ⟨y, y.2.choose⟩).val, y.2.choose_spec⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  let G : EssentialBijection (M := M₀) (S := S) k A.carrier B.carrier :=
    { domain := C
      range := R
      domain_subset := hCH.trans H.domain_subset
      range_subset := fun _ hy => H.range_subset hy.choose
      domain_definable := hC
      range_definable := hR
      domain_small := hAc
      range_small := hRsmall
      equiv := e
      definable := (H.definable.inter_left hC).congr fun a b => by
        constructor
        · rintro ⟨⟨ha, heq⟩, hc⟩
          exact ⟨hc, heq⟩
        · rintro ⟨hc, heq⟩
          exact ⟨⟨hCH hc, heq⟩, hc⟩ }
  let toH (x : G.domain) : H.domain := ⟨x.val, hCH x.2⟩
  have hval (x : G.domain) : (G.equiv x).val = (H.equiv (toH x)).val := rfl
  have hopen (x : G.domain) : ∃ U : Set (Fin k → K),
      IsOpen U ∧ x.val .vf ∈ U ∧ ∀ a ∈ U, mixedPoint a (x.val .rv) ∈ G.domain :=
    ⟨interior {a | mixedPoint a (x.val .rv) ∈ D}, isOpen_interior, x.2, fun a ha => ha⟩
  have hGreg (x : G.domain) : G.IsRegularAt x := by
    obtain ⟨⟨U, hU, hxU, hvalU⟩, M, hM⟩ := hreg (toH x) (hCD x.2).2
    obtain ⟨V, hV, hxV, hvalV⟩ := hopen x
    refine ⟨⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, fun a ha => ?_⟩,
      M, Section4.hasStrictPartialsAt_congr_eventually hM ?_⟩
    · obtain ⟨haH, hr⟩ := hvalU a ha.1
      exact ⟨hvalV a ha.2, hr⟩
    · filter_upwards [hV.mem_nhds hxV] with a ha
      have haG := hvalV a ha
      rw [H.vfPart_of_mem (hCH haG), G.vfPart_of_mem haG]
      rfl
  have hGpres : G.Preserves (rv O) A.form B.form := by
    obtain ⟨N', hN', hkN', hP⟩ := f.generic
    refine ⟨N', hN', hkN', fun x hx => ?_⟩
    obtain ⟨j, ⟨U, g, hU, hxU, hvalU, M, hM, hj⟩, hform⟩ := hP (toH x) hx
    obtain ⟨V, hV, hxV, hvalV⟩ := hopen x
    exact ⟨j, ⟨U ∩ V, g, hU.inter hV, ⟨hxU, hxV⟩, fun a ha => by
        obtain ⟨haH, hrv, hvf⟩ := hvalU a ha.1
        exact ⟨hvalV a ha.2, hrv, hvf⟩, M, hM, hj⟩, hform⟩
  exact ⟨⟨G, hGpres⟩, ⟨N, hN, hkN, fun x y hxy _ =>
    (hval x).trans (congrArg (fun z => (H.equiv z).val) (Subtype.ext hxy))⟩,
    hGreg, fun x => ⟨toH x, rfl, hval x⟩⟩

end IntegrationTCVF.Section4

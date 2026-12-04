module

public import TCVFSection3.VFCategories
public import Section5.VFDefinableRank
public import Section5.FieldClassPartitions

/-!
# Remark 3.5 · The congruence of essential bijections is an equivalence relation

Two essential bijections are congruent when they agree outside a definable set of `VF`-dimension
less than `k` (`EssentialBijection.Congruent`). The relation is reflexive and symmetric
(`EssentialBijection.Congruent.refl`, `EssentialBijection.Congruent.symm`). It is transitive
(`EssentialBijection.Congruent.trans`): if `F ~ G` outside `N₁` and `G ~ H` outside `N₂`, then
`F ~ H` outside `N₁ ∪ N₂ ∪ (dom F ∖ dom G)`, which has `VF`-dimension less than `k` by the finite
union law (`vfDimLT_union`). The union law follows from the first paper's description of the
`VF`-dimension of each `RV`-fiber by the rank of its points (`vf_fiber_projection_rank`, from
Macpherson–Marker–Steinhorn's projection-rank theorem `HasVFProjectionRankBySingletons`, with the
first paper's `UnaryRecoveryHypotheses` and saturation over the named fibers, the inputs of its
`mixedVFDimensionInvariant_of_vfProjectionRank`): a point of the union of maximal rank lies in one
of the two sets. So the congruence is an equivalence relation
(`EssentialBijection.congruent_equivalence`).

The category structure, the compatibility of the congruence with composition and the groupoid
statements are in the modules `EssentialBijections`, `MeasurePreserving` and `Remark35Groupoid`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

attribute [local instance] Preorder.topology

/-! ### `VF`-dimension less than `k` -/

omit [IsStrictOrderedRing K] hO in
theorem VFDimLT.mono {n r k : ℕ}
    {D D' : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin r)))}
    (h : VFDimLT D k) (hD : D' ⊆ D) : VFDimLT D' k := by
  unfold VFDimLT at *
  rcases (mixedTuple '' D').eq_empty_or_nonempty with he | hne
  · change dimensionWithBot (mixedTuple '' D') _ < _
    rw [he, dimensionWithBot_empty]
    exact WithBot.bot_lt_coe k
  · have hne' := hne.mono (Set.image_mono hD)
    change dimensionWithBot (mixedTuple '' D') _ < _
    change dimensionWithBot (mixedTuple '' D) _ < _ at h
    rw [dimensionWithBot_of_nonempty hne]
    rw [dimensionWithBot_of_nonempty hne'] at h
    exact lt_of_le_of_lt (WithBot.coe_le_coe.mpr (vfDimension_mono (Set.image_mono hD))) h

section Union

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

variable (recovery : UnaryRecoveryHypotheses S)
  (rank : HasVFProjectionRankBySingletons (L := J) (hO := hO.out) (power := P))
  (sat : ∀ n m (y : Fin m → RV0 O),
    RealizesFinitelySatisfiableTypes (canonicalStructure (L := J) O hO.out P)
      (WithBase ((canonicalStructure (L := J) O hO.out P).termGenerated
        (namedTuple S (rvTermAssignment y))).carrier (MixedVariables n Empty))
      (BaseAssignments ((canonicalStructure (L := J) O hO.out P).termGenerated
        (namedTuple S (rvTermAssignment y))).carrier (MixedVariables n Empty)))

include recovery rank sat in
/-- **The union of two definable sets of `VF`-dimension less than `k` has `VF`-dimension less than
`k`**: on an `RV`-fiber of maximal dimension, a point of the union of maximal rank lies in one of the
two sets, where its rank is at most the dimension of that set. -/
theorem vfDimLT_union {n r k : ℕ}
    {X Y : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin r)))}
    (hX : SortedDefinableOver M₀ S.carrier X) (hY : SortedDefinableOver M₀ S.carrier Y)
    (hXk : VFDimLT X k) (hYk : VFDimLT Y k) : VFDimLT (X ∪ Y) k := by
  unfold VFDimLT at *
  change dimensionWithBot (mixedTuple '' (X ∪ Y)) _ < _
  rcases (mixedTuple '' (X ∪ Y)).eq_empty_or_nonempty with he | hne
  · rw [he, dimensionWithBot_empty]
    exact WithBot.bot_lt_coe k
  rw [dimensionWithBot_of_nonempty hne]
  obtain ⟨y, hyne, hy⟩ := exists_nonempty_fiber_projectionDimension_eq_vfDimension hne
  obtain ⟨x, hxU, hxr⟩ := (vf_fiber_projection_rank S recovery rank (hX.union hY) y (sat n r y)).2
    hyne
  obtain ⟨a, ha, hax⟩ := hxU
  have bound : ∀ {Z : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin r)))},
      SortedDefinableOver M₀ S.carrier Z → a ∈ Z →
      dimensionWithBot (mixedTuple '' Z) (vfDimension (mixedTuple '' Z)) < k →
      vfDimension (mixedTuple '' (X ∪ Y)) < k := by
    intro Z hZ haZ hZk
    have hZne : (mixedTuple '' Z).Nonempty := ⟨_, a, haZ, rfl⟩
    rw [dimensionWithBot_of_nonempty hZne] at hZk
    have hx' : x ∈ sortedFiber (mixedTuple '' Z) y := ⟨a, haZ, hax⟩
    have hle := (vf_fiber_projection_rank S recovery rank hZ y (sat n r y)).1 x hx'
    rw [hxr, hy] at hle
    exact lt_of_le_of_lt (hle.trans (projectionDimension_fiber_le_vfDimension _ y))
      (WithBot.coe_lt_coe.mp hZk)
  rcases ha with haX | haY
  · exact WithBot.coe_lt_coe.mpr (bound hX haX hXk)
  · exact WithBot.coe_lt_coe.mpr (bound hY haY hYk)

end Union

/-! ### The congruence -/

section Congruence

variable {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)}
  {S : SortedSubstructure M}

omit [IsStrictOrderedRing K] hO in
/-- **The congruence is reflexive.** -/
theorem EssentialBijection.Congruent.refl {k r r' : ℕ}
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
    (F : EssentialBijection (M := M) (S := S) k A B) : F.Congruent F :=
  ⟨F.domain \ F.domain, F.domain_definable.inter F.domain_definable.compl,
    F.domain_small.mono fun _ hx => absurd hx.1 hx.2,
    fun x y hxy _ => by rw [Subtype.ext hxy]⟩

omit [IsStrictOrderedRing K] hO in
/-- **The congruence is symmetric.** -/
theorem EssentialBijection.Congruent.symm {k r r' : ℕ}
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
    {F G : EssentialBijection (M := M) (S := S) k A B} (h : F.Congruent G) : G.Congruent F :=
  let ⟨N, hN, hd, h⟩ := h
  ⟨N, hN, hd, fun x y hxy hx => (h y x hxy.symm (hxy ▸ hx)).symm⟩

end Congruence

section Transitive

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

variable (recovery : UnaryRecoveryHypotheses S)
  (rank : HasVFProjectionRankBySingletons (L := J) (hO := hO.out) (power := P))
  (sat : ∀ n m (y : Fin m → RV0 O),
    RealizesFinitelySatisfiableTypes (canonicalStructure (L := J) O hO.out P)
      (WithBase ((canonicalStructure (L := J) O hO.out P).termGenerated
        (namedTuple S (rvTermAssignment y))).carrier (MixedVariables n Empty))
      (BaseAssignments ((canonicalStructure (L := J) O hO.out P).termGenerated
        (namedTuple S (rvTermAssignment y))).carrier (MixedVariables n Empty)))

include recovery rank sat in
/-- **The congruence is transitive**: `F ~ H` outside `N₁ ∪ N₂ ∪ (dom F ∖ dom G)`. -/
theorem EssentialBijection.Congruent.trans {k r r' : ℕ}
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
    {F G H : EssentialBijection (M := M₀) (S := S) k A B} (h₁ : F.Congruent G)
    (h₂ : G.Congruent H) : F.Congruent H := by
  obtain ⟨N₁, hN₁, hd₁, h1⟩ := h₁
  obtain ⟨N₂, hN₂, hd₂, h2⟩ := h₂
  refine ⟨N₁ ∪ N₂ ∪ (F.domain \ G.domain),
    (hN₁.union hN₂).union (F.domain_definable.inter G.domain_definable.compl),
    vfDimLT_union recovery rank sat (hN₁.union hN₂)
      (F.domain_definable.inter G.domain_definable.compl)
      (vfDimLT_union recovery rank sat hN₁ hN₂ hd₁ hd₂)
      (G.domain_small.mono (sdiff_subset_sdiff_left F.domain_subset)),
    fun x z hxz hx => ?_⟩
  have hxG : x.val ∈ G.domain := by
    by_contra hG
    exact hx (Or.inr ⟨x.property, hG⟩)
  exact (h1 x ⟨x.val, hxG⟩ rfl fun h => hx (Or.inl (Or.inl h))).trans
    (h2 ⟨x.val, hxG⟩ z hxz fun h => hx (Or.inl (Or.inr h)))

include recovery rank sat in
/-- **Remark 3.5: the congruence of essential bijections is an equivalence relation.** -/
theorem EssentialBijection.congruent_equivalence {k r r' : ℕ}
    (A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))))
    (B : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))) :
    Equivalence (fun F G : EssentialBijection (M := M₀) (S := S) k A B => F.Congruent G) :=
  ⟨EssentialBijection.Congruent.refl, EssentialBijection.Congruent.symm,
    EssentialBijection.Congruent.trans recovery rank sat⟩

end Transitive

end IntegrationTCVF.Section3

module

public import TCVFSection3.Remark35

/-!
# Remark 3.5 · Identities, inverses and composites of essential bijections

The essential bijections of Definition 3.4 between sets of `VF`-dimension at most `k` form a
category in which the congruence of Remark 3.5 is compatible with composition:

* the identity of a definable set (`EssentialBijection.refl`), the inverse
  (`EssentialBijection.symm`) and the composite `F ≫ G`, defined on `F⁻¹(dom G)` with range
  `G(ran F)` (`EssentialBijection.comp`);
* the composite is again essential: the points of `A` outside `F⁻¹(dom G)` are outside `dom F`
  or are sent by `F` outside `dom G`, and a preimage of a set of `VF`-dimension less than `k` under
  a definable bijection has `VF`-dimension less than `k` (`EssentialBijection.vfDimLT_preimage`),
  since definably bijective sets have the same `VF`-dimension (the first paper's
  `mixedVFDimensionInvariant_of_vfProjectionRank`, under the inputs of the union law
  `vfDimLT_union`, bundled as `VFDimensionInputs`);
* the identity and associativity laws hold on the nose (`EssentialBijection.refl_comp`,
  `EssentialBijection.comp_refl`, `EssentialBijection.comp_assoc`, through the extensionality
  lemma `EssentialBijection.ext'`);
* `F ≫ F⁻¹` and `F⁻¹ ≫ F` are congruent to the identities (`EssentialBijection.comp_symm`,
  `EssentialBijection.symm_comp`), and the congruence is compatible with composition on both sides
  (`EssentialBijection.Congruent.comp_left`, `EssentialBijection.Congruent.comp_right`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

attribute [local instance] Preorder.topology

/-! ### Identities and inverses -/

section General

variable {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)}
  {S : SortedSubstructure M} {k r r' r'' r''' : ℕ}
  {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
  {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
  {C : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r'')))}
  {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r''')))}

omit [IsStrictOrderedRing K] hO in
/-- Essential bijections with the same domain, range and values are equal. -/
theorem EssentialBijection.ext' {F G : EssentialBijection (M := M) (S := S) k A B}
    (hd : F.domain = G.domain) (hr : F.range = G.range)
    (he : ∀ x (hF : x ∈ F.domain) (hG : x ∈ G.domain),
      (F.equiv ⟨x, hF⟩).val = (G.equiv ⟨x, hG⟩).val) : F = G := by
  obtain ⟨d, r, _, _, _, _, _, _, e, _⟩ := F
  obtain ⟨d', r', _, _, _, _, _, _, e', _⟩ := G
  dsimp only at hd hr he
  subst hd hr
  obtain rfl : e = e' := Equiv.ext fun x => Subtype.ext (he x.1 x.2 x.2)
  rfl

omit [IsStrictOrderedRing K] hO in
theorem vfDimLT_empty {n : ℕ} (k : ℕ) :
    VFDimLT (∅ : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin r)))) k := by
  unfold VFDimLT
  change dimensionWithBot (mixedTuple '' ∅) _ < _
  rw [Set.image_empty, dimensionWithBot_empty]
  exact WithBot.bot_lt_coe k

/-- The identity of a definable set, an essential bijection. -/
@[expose]
def EssentialBijection.refl (hA : SortedDefinableOver M S.carrier A) :
    EssentialBijection (M := M) (S := S) k A A where
  domain := A
  range := A
  domain_subset := subset_rfl
  range_subset := subset_rfl
  domain_definable := hA
  range_definable := hA
  domain_small := by rw [Set.sdiff_self]; exact vfDimLT_empty k
  range_small := by rw [Set.sdiff_self]; exact vfDimLT_empty k
  equiv := Equiv.refl _
  definable := (DefinableRelation.diagonal.inter_left hA).congr fun _ _ =>
    ⟨fun ⟨h, ha⟩ => ⟨ha, h⟩, fun ⟨ha, h⟩ => ⟨h, ha⟩⟩

/-- The inverse of an essential bijection. -/
@[expose]
def EssentialBijection.symm (F : EssentialBijection (M := M) (S := S) k A B) :
    EssentialBijection (M := M) (S := S) k B A where
  domain := F.range
  range := F.domain
  domain_subset := F.range_subset
  range_subset := F.domain_subset
  domain_definable := F.range_definable
  range_definable := F.domain_definable
  domain_small := F.range_small
  range_small := F.domain_small
  equiv := F.equiv.symm
  definable := F.definable.transpose.congr fun b a => by
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨(F.equiv ⟨a, h⟩).2, by simp⟩
    · rintro ⟨h, rfl⟩
      exact ⟨(F.equiv.symm ⟨b, h⟩).2, by simp⟩

/-- The composite `F ≫ G` (first `F`, then `G`), given the smallness of its domain and range
complements. -/
@[expose]
def EssentialBijection.compOfSmall (F : EssentialBijection (M := M) (S := S) k A B)
    (G : EssentialBijection (M := M) (S := S) k B C)
    (hd : VFDimLT (A \ {x | ∃ h : x ∈ F.domain, (F.equiv ⟨x, h⟩).val ∈ G.domain}) k)
    (hr : VFDimLT (C \ {z | ∃ h : z ∈ G.range, (G.equiv.symm ⟨z, h⟩).val ∈ F.range}) k) :
    EssentialBijection (M := M) (S := S) k A C where
  domain := {x | ∃ h : x ∈ F.domain, (F.equiv ⟨x, h⟩).val ∈ G.domain}
  range := {z | ∃ h : z ∈ G.range, (G.equiv.symm ⟨z, h⟩).val ∈ F.range}
  domain_subset := fun _ ⟨h, _⟩ => F.domain_subset h
  range_subset := fun _ ⟨h, _⟩ => G.range_subset h
  domain_definable := by
    convert F.definable.preimage G.domain_definable using 1
    ext x
    exact ⟨fun ⟨h, hy⟩ => ⟨_, hy, h, rfl⟩, fun ⟨_, hy, h, he⟩ => ⟨h, he ▸ hy⟩⟩
  range_definable := by
    convert G.definable.image F.range_definable using 1
    ext z
    constructor
    · rintro ⟨h, hz⟩
      exact ⟨_, hz, (G.equiv.symm ⟨z, h⟩).2, by simp⟩
    · rintro ⟨y, hy, h, rfl⟩
      exact ⟨(G.equiv ⟨y, h⟩).2, by simpa using hy⟩
  domain_small := hd
  range_small := hr
  equiv :=
    { toFun := fun x => ⟨(G.equiv ⟨(F.equiv ⟨x.1, x.2.1⟩).1, x.2.2⟩).1, (G.equiv _).2, by simp⟩
      invFun := fun z => ⟨(F.equiv.symm ⟨(G.equiv.symm ⟨z.1, z.2.1⟩).1, z.2.2⟩).1,
        (F.equiv.symm _).2, by simp⟩
      left_inv := fun x => by simp
      right_inv := fun z => by simp }
  definable := (F.definable.comp G.definable).congr fun a c => by
    constructor
    · rintro ⟨b, ⟨h, rfl⟩, h', rfl⟩
      exact ⟨⟨h, h'⟩, rfl⟩
    · rintro ⟨⟨h, h'⟩, rfl⟩
      exact ⟨_, ⟨h, rfl⟩, h', rfl⟩

omit [IsStrictOrderedRing K] hO in
theorem EssentialBijection.compOfSmall_apply (F : EssentialBijection (M := M) (S := S) k A B)
    (G : EssentialBijection (M := M) (S := S) k B C) (hd hr)
    (x : (F.compOfSmall G hd hr).domain) :
    ((F.compOfSmall G hd hr).equiv x).val = (G.equiv ⟨(F.equiv ⟨x.1, x.2.1⟩).1, x.2.2⟩).val :=
  rfl

end General

/-! ### Composites in the canonical structure -/

section Canonical

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {k r r' r'' r''' : ℕ}
  {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
  {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
  {C : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r'')))}
  {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r''')))}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

variable (S) in
/-- The inputs of the finite union law of `VF`-dimension (`vfDimLT_union`): the first paper's
`UnaryRecoveryHypotheses`, Macpherson–Marker–Steinhorn's projection-rank theorem
`HasVFProjectionRankBySingletons`, and saturation over the named fibers. -/
structure VFDimensionInputs : Prop where
  recovery : UnaryRecoveryHypotheses S
  rank : HasVFProjectionRankBySingletons (L := J) (hO := hO.out) (power := P)
  sat : ∀ n m (y : Fin m → RV0 O),
    RealizesFinitelySatisfiableTypes (canonicalStructure (L := J) O hO.out P)
      (WithBase ((canonicalStructure (L := J) O hO.out P).termGenerated
        (namedTuple S (rvTermAssignment y))).carrier (MixedVariables n Empty))
      (BaseAssignments ((canonicalStructure (L := J) O hO.out P).termGenerated
        (namedTuple S (rvTermAssignment y))).carrier (MixedVariables n Empty))

theorem VFDimensionInputs.union (I : VFDimensionInputs S) {n r k : ℕ}
    {X Y : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin r)))}
    (hX : SortedDefinableOver M₀ S.carrier X) (hY : SortedDefinableOver M₀ S.carrier Y)
    (hXk : VFDimLT X k) (hYk : VFDimLT Y k) : VFDimLT (X ∪ Y) k :=
  vfDimLT_union I.recovery I.rank I.sat hX hY hXk hYk

/-- Definably bijective definable sets have the same `VF`-dimension (first paper,
`mixedVFDimensionInvariant_of_vfProjectionRank`). -/
theorem VFDimensionInputs.vfDimLT_of_equivalent (I : VFDimensionInputs S) {n m n' m' k : ℕ}
    {X : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin m)))}
    {Y : Set (SortedAssignment (CanonicalSort O) (MixedVariables n' (Fin m')))}
    (hX : SortedDefinableOver M₀ S.carrier X) (hY : SortedDefinableOver M₀ S.carrier Y)
    (h : MixedDefinablyEquivalent M₀ S X Y) (hYk : VFDimLT Y k) : VFDimLT X k := by
  unfold VFDimLT at *
  change dimensionWithBot (mixedTuple '' X) _ < _
  change dimensionWithBot (mixedTuple '' Y) _ < _ at hYk
  rcases (mixedTuple '' X).eq_empty_or_nonempty with he | hne
  · rw [he, dimensionWithBot_empty]
    exact WithBot.bot_lt_coe k
  obtain ⟨e, -⟩ := id h
  have hne' : (mixedTuple '' Y).Nonempty := by
    obtain ⟨_, ⟨x, hx, rfl⟩⟩ := hne
    exact ⟨_, (e ⟨x, hx⟩).val, (e ⟨x, hx⟩).2, rfl⟩
  rw [dimensionWithBot_of_nonempty hne]
  rw [dimensionWithBot_of_nonempty hne'] at hYk
  rwa [mixedVFDimensionInvariant_of_vfProjectionRank S I.recovery I.rank I.sat hX hY h]

/-- The preimage under an essential bijection of a definable set of `VF`-dimension less than `k`
is definable of `VF`-dimension less than `k`. -/
theorem EssentialBijection.vfDimLT_preimage (I : VFDimensionInputs S)
    (F : EssentialBijection (M := M₀) (S := S) k A B) {N : Set (SortedAssignment (CanonicalSort O)
      (MixedVariables k (Fin r')))} (hN : SortedDefinableOver M₀ S.carrier N) (hNk : VFDimLT N k) :
    SortedDefinableOver M₀ S.carrier {x | ∃ h : x ∈ F.domain, (F.equiv ⟨x, h⟩).val ∈ N} ∧
      VFDimLT {x | ∃ h : x ∈ F.domain, (F.equiv ⟨x, h⟩).val ∈ N} k := by
  obtain ⟨hD, hequiv⟩ := MixedDefinablyEquivalent.restrict_target F.equiv F.definable (N ∩ F.range)
    inter_subset_right (hN.inter F.range_definable)
  have e : {x | ∃ h : x ∈ F.domain, (F.equiv ⟨x, h⟩).val ∈ N ∩ F.range} =
      {x | ∃ h : x ∈ F.domain, (F.equiv ⟨x, h⟩).val ∈ N} :=
    Set.ext fun x => ⟨fun ⟨h, hN, _⟩ => ⟨h, hN⟩, fun ⟨h, hN⟩ => ⟨h, hN, (F.equiv ⟨x, h⟩).2⟩⟩
  rw [e] at hD hequiv
  exact ⟨hD, I.vfDimLT_of_equivalent hD (hN.inter F.range_definable) hequiv
    (hNk.mono inter_subset_left)⟩

/-- The composite `F ≫ G` (first `F`, then `G`) of essential bijections: it is defined on
`F⁻¹(dom G)`, whose complement in `A` is small by the smallness of preimages, and likewise for the
range. -/
@[expose]
def EssentialBijection.comp (I : VFDimensionInputs S) (hA : SortedDefinableOver M₀ S.carrier A)
    (hB : SortedDefinableOver M₀ S.carrier B) (hC : SortedDefinableOver M₀ S.carrier C)
    (F : EssentialBijection (M := M₀) (S := S) k A B)
    (G : EssentialBijection (M := M₀) (S := S) k B C) :
    EssentialBijection (M := M₀) (S := S) k A C :=
  F.compOfSmall G
    (by
      have hpre := F.vfDimLT_preimage I (hB.inter G.domain_definable.compl) G.domain_small
      refine (I.union (hA.inter F.domain_definable.compl) hpre.1 F.domain_small hpre.2).mono
        fun x ⟨hxA, hx⟩ => ?_
      by_cases h : x ∈ F.domain
      · exact Or.inr ⟨h, F.range_subset (F.equiv ⟨x, h⟩).2, fun hG => hx ⟨h, hG⟩⟩
      · exact Or.inl ⟨hxA, h⟩)
    (by
      have hpre := G.symm.vfDimLT_preimage I (hB.inter F.range_definable.compl) F.range_small
      refine (I.union (hC.inter G.range_definable.compl) hpre.1 G.range_small hpre.2).mono
        fun z ⟨hzC, hz⟩ => ?_
      by_cases h : z ∈ G.range
      · exact Or.inr ⟨h, G.domain_subset (G.equiv.symm ⟨z, h⟩).2, fun hF => hz ⟨h, hF⟩⟩
      · exact Or.inl ⟨hzC, h⟩)

theorem EssentialBijection.comp_apply (I : VFDimensionInputs S)
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (hC : SortedDefinableOver M₀ S.carrier C) (F : EssentialBijection (M := M₀) (S := S) k A B)
    (G : EssentialBijection (M := M₀) (S := S) k B C) (x : (F.comp I hA hB hC G).domain) :
    ((F.comp I hA hB hC G).equiv x).val = (G.equiv ⟨(F.equiv ⟨x.1, x.2.1⟩).1, x.2.2⟩).val :=
  rfl

/-! ### The category laws -/

theorem EssentialBijection.refl_comp (I : VFDimensionInputs S)
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (F : EssentialBijection (M := M₀) (S := S) k A B) :
    (EssentialBijection.refl hA).comp I hA hA hB F = F :=
  EssentialBijection.ext'
    (Set.ext fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨F.domain_subset h, h⟩⟩)
    (Set.ext fun _ => ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, F.domain_subset (F.equiv.symm ⟨_, h⟩).2⟩⟩)
    fun _ _ _ => rfl

theorem EssentialBijection.comp_refl (I : VFDimensionInputs S)
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (F : EssentialBijection (M := M₀) (S := S) k A B) :
    F.comp I hA hB hB (EssentialBijection.refl hB) = F :=
  EssentialBijection.ext'
    (Set.ext fun _ => ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, F.range_subset (F.equiv ⟨_, h⟩).2⟩⟩)
    (Set.ext fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨F.range_subset h, h⟩⟩)
    fun _ _ _ => rfl

theorem EssentialBijection.comp_assoc (I : VFDimensionInputs S)
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (hC : SortedDefinableOver M₀ S.carrier C) (hD : SortedDefinableOver M₀ S.carrier D)
    (F : EssentialBijection (M := M₀) (S := S) k A B)
    (G : EssentialBijection (M := M₀) (S := S) k B C)
    (H : EssentialBijection (M := M₀) (S := S) k C D) :
    (F.comp I hA hB hC G).comp I hA hC hD H = F.comp I hA hB hD (G.comp I hB hC hD H) :=
  EssentialBijection.ext'
    (Set.ext fun _ => ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩)
    (Set.ext fun _ => ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, h₃⟩, fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩)
    fun _ _ _ => rfl

/-! ### The congruence and composition -/

/-- `F ≫ F⁻¹` agrees with the identity wherever both are defined. -/
theorem EssentialBijection.comp_symm (I : VFDimensionInputs S)
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (F : EssentialBijection (M := M₀) (S := S) k A B) :
    (F.comp I hA hB hA F.symm).Congruent (EssentialBijection.refl hA) :=
  ⟨A \ A, hA.inter hA.compl, (vfDimLT_empty k).mono fun _ hx => absurd hx.1 hx.2,
    fun x y hxy _ => by
      change (F.equiv.symm (F.equiv ⟨x.1, x.2.1⟩)).val = y.val
      rw [Equiv.symm_apply_apply]
      exact hxy⟩

/-- `F⁻¹ ≫ F` agrees with the identity wherever both are defined. -/
theorem EssentialBijection.symm_comp (I : VFDimensionInputs S)
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (F : EssentialBijection (M := M₀) (S := S) k A B) :
    (F.symm.comp I hB hA hB F).Congruent (EssentialBijection.refl hB) :=
  ⟨B \ B, hB.inter hB.compl, (vfDimLT_empty k).mono fun _ hx => absurd hx.1 hx.2,
    fun x y hxy _ => by
      change (F.equiv (F.equiv.symm ⟨x.1, x.2.1⟩)).val = y.val
      rw [Equiv.apply_symm_apply]
      exact hxy⟩

/-- **The congruence is compatible with precomposition**: if `G ~ G'` then `F ≫ G ~ F ≫ G'`,
outside the preimage under `F` of the exceptional set. -/
theorem EssentialBijection.Congruent.comp_left (I : VFDimensionInputs S)
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (hC : SortedDefinableOver M₀ S.carrier C) (F : EssentialBijection (M := M₀) (S := S) k A B)
    {G G' : EssentialBijection (M := M₀) (S := S) k B C} (h : G.Congruent G') :
    (F.comp I hA hB hC G).Congruent (F.comp I hA hB hC G') := by
  obtain ⟨N, hN, hNk, hGG⟩ := h
  obtain ⟨hpre, hprek⟩ := F.vfDimLT_preimage I hN hNk
  refine ⟨_, hpre, hprek, fun x y hxy hx => ?_⟩
  obtain ⟨x, hx₁, hx₂⟩ := x
  obtain ⟨y, hy₁, hy₂⟩ := y
  dsimp only at hxy
  subst hxy
  exact hGG ⟨_, hx₂⟩ ⟨_, hy₂⟩ rfl fun h => hx ⟨hx₁, h⟩

/-- **The congruence is compatible with postcomposition**: if `F ~ F'` then `F ≫ G ~ F' ≫ G`,
outside the same exceptional set. -/
theorem EssentialBijection.Congruent.comp_right (I : VFDimensionInputs S)
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (hC : SortedDefinableOver M₀ S.carrier C) {F F' : EssentialBijection (M := M₀) (S := S) k A B}
    (G : EssentialBijection (M := M₀) (S := S) k B C) (h : F.Congruent F') :
    (F.comp I hA hB hC G).Congruent (F'.comp I hA hB hC G) := by
  obtain ⟨N, hN, hNk, hFF⟩ := h
  refine ⟨N, hN, hNk, fun x y hxy hx => ?_⟩
  obtain ⟨x, hx₁, hx₂⟩ := x
  obtain ⟨y, hy₁, hy₂⟩ := y
  dsimp only at hxy
  subst hxy
  have e : (F.equiv ⟨x, hx₁⟩).val = (F'.equiv ⟨x, hy₁⟩).val := hFF ⟨x, hx₁⟩ ⟨x, hy₁⟩ rfl hx
  change (G.equiv ⟨(F.equiv ⟨x, hx₁⟩).val, hx₂⟩).val = (G.equiv ⟨(F'.equiv ⟨x, hy₁⟩).val, hy₂⟩).val
  congr 2
  exact Subtype.ext e

end Canonical

end IntegrationTCVF.Section3

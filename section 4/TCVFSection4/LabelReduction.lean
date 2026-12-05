module

public import TCVFSection4.LiftJacobian
import TCVFSection3.LocalBijection
import all Section2.SignedValue

/-!
# Reduction to the identity labels

The class of the lift of an object of `μRV[k]` (of `μΓRV[k]`) depends only on its isomorphism
class once this holds for objects with the identity labels (the paper's simplification before
Lemma 4.20: the finite-to-finite correspondence `F†` is `F` itself).

* `MuRVObject.lpcls_lift_eq_of_identity`, `MuGammaRVObject.lpcls_lift_eq_of_identity`.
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
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

open Filter Topology

/-- The morphism with the same underlying bijection and signed value forms. -/
abbrev gammaHomOfRV {S : SortedSubstructure M₀} {k : ℕ}
    {U V : MuRVObject M₀ S k} (F : U.Hom V) : U.toGamma.Hom V.toGamma :=
  F.toGammaHom U.form_ne_zero V.form_ne_zero

/-- On a definable subset with injective label, the original map gives a restricted morphism. -/
theorem MuRVObject.exists_hom_restrict_of_injective {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    {k : ℕ} {U V : MuRVObject M₀ S k} (F : U.Hom V) (A : Set (Fin U.arity → RV0 O))
    (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier)
    (hlabel : Function.Injective (U.restrict A hA hAU).label) :
    ∃ G : (U.restrict A hA hAU).Hom
        (V.restrict (homImage (gammaHomOfRV F) A) (isRVSet_homImage (gammaHomOfRV F) hA)
          (homImage_subset (gammaHomOfRV F) A)),
      ∀ x (hx : x ∈ A), (G.toEquiv ⟨x, hx⟩).val = (F.toEquiv ⟨x, hAU hx⟩).val := by
  classical
  let Fr := gammaHomOfRV F
  let UA := U.restrict A hA hAU
  have hFe {y : V.carrier} (hy : y.val ∈ homImage Fr A) : (F.toEquiv.symm y).val ∈ A := by
    obtain ⟨x, hx, he⟩ := hy
    have e : F.toEquiv.symm y = x := (Equiv.symm_apply_eq F.toEquiv).mpr (Subtype.ext he.symm)
    exact e ▸ hx
  let G : A ≃ homImage Fr A :=
    { toFun := fun x =>
        let x' : U.carrier := ⟨x.val, hAU x.property⟩
        ⟨(F.toEquiv x').val, ⟨x', x.property, rfl⟩⟩
      invFun := fun y =>
        let y' : V.carrier := ⟨y.val, homImage_subset Fr A y.property⟩
        ⟨(F.toEquiv.symm y').val, hFe (y := y') y.property⟩
      left_inv := fun x =>
        Subtype.ext (congrArg (fun z : U.carrier => z.val)
          (F.toEquiv.symm_apply_apply ⟨x.val, hAU x.property⟩))
      right_inv := fun y =>
        Subtype.ext (congrArg (fun z : V.carrier => z.val)
          (F.toEquiv.apply_symm_apply ⟨y.val, homImage_subset Fr A y.property⟩)) }
  have hG : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : UA.carrier => (G x).val) :=
    rvGraph_restrict hAU (fun x => (F.toEquiv x).val) F.definable hA
  have hinj (x y : U.carrier) (hx : x.val ∈ A) (hy : y.val ∈ A)
      (e : U.label x = U.label y) : x = y :=
    Subtype.ext (congrArg (fun a : A => a.val)
      (hlabel (a₁ := ⟨x.val, hx⟩) (a₂ := ⟨y.val, hy⟩) e))
  let D := corrPieceDom U.toRVObject A
  let ψ := corrPieceMap U.toRVObject V.toRVObject F.toEquiv A
  have hψ (x : U.carrier) (hx : x.val ∈ A) : ψ (U.label x) = V.label (F.toEquiv x) :=
    corrPieceMap_spec U.toRVObject V.toRVObject F.toEquiv hinj x hx
  obtain ⟨Y, hY, hYk, hYcont⟩ := exists_small_discontinuity tsmooth laws T separate ψ
    (isRVSet_corrPieceDom U.toRVObject V.toRVObject F.toEquiv F.definable hA)
    (isRVSet_corrPiece_graph U.toRVObject V.toRVObject F.toEquiv F.definable hA hinj)
    (fun _ ⟨x, _, e⟩ i => e ▸ U.nonzero x i)
    (fun _ ⟨x, hx, e⟩ i => by
      rw [← e, hψ x hx]
      exact V.nonzero _ i)
  let Pre : Set (Fin U.arity → RV0 O) := {x | ∃ h : x ∈ U.carrier, U.label ⟨x, h⟩ ∈ Y}
  let LB := labelBoundary UA.toRVObject
  have hPre : isRVSet M₀ S Pre := isRVSet_label_preimage U.toRVObject hY
  have hLB : isRVSet M₀ S LB := isRVSet_labelBoundary _
  have hBad := rvDimLT_union laws hPre hLB
    (rvDimLT_label_preimage_small laws sat U.toRVObject hY hYk)
    (rvDimLT_labelBoundary laws sat UA.toRVObject)
  obtain ⟨B, hB, hBk, hgen⟩ := F.generic
  have hPreLB := SortedDefinableOver.union hPre hLB
  refine ⟨⟨G, hG, ⟨B ∪ (Pre ∪ LB), SortedDefinableOver.union hB hPreLB,
    rvDimLT_union laws hB hPreLB hBk hBad, fun x hx => ?_⟩,
    fun x => F.everywhere ⟨x.val, hAU x.property⟩⟩, fun _ _ => rfl⟩
  let x' : U.carrier := ⟨x.val, hAU x.property⟩
  obtain ⟨J, hJ, hform⟩ := hgen x' (fun h => hx (Or.inl h))
  refine ⟨J, ?_, hform⟩
  obtain ⟨φ, M, ⟨U₀, V₀, hU₀, hV₀, hu₀, hv₀, hmaps, hiff⟩, hpart, hdet⟩ := hJ
  have hrange : Set.range UA.label = D := by
    ext u
    exact ⟨fun ⟨y, h⟩ => ⟨⟨y.val, hAU y.property⟩, y.property, h⟩,
      fun ⟨y, hy, h⟩ => ⟨⟨y.val, hy⟩, h⟩⟩
  have hint : U.label x' ∈ interior D :=
    hrange ▸ label_mem_interior UA.toRVObject x (fun h => hx (Or.inr (Or.inr h)))
  have hcont : ContinuousAt ψ (U.label x') :=
    hYcont _ hint (fun h => hx (Or.inr (Or.inl ⟨x'.property, h⟩)))
  have hN : ψ ⁻¹' V₀ ∩ interior D ∈ 𝓝 (U.label x') :=
    Filter.inter_mem (hcont.preimage_mem_nhds (hV₀.mem_nhds (hψ x' x.property ▸ hv₀)))
      (isOpen_interior.mem_nhds hint)
  obtain ⟨N, hNsub, hNopen, hxN⟩ := mem_nhds_iff.mp hN
  refine ⟨φ, M, ⟨U₀ ∩ N, V₀, hU₀.inter hNopen, hV₀, ⟨hu₀, hxN⟩, hv₀,
    hmaps.mono_left inter_subset_left, fun u hu v hv => ?_⟩, hpart, hdet⟩
  constructor
  · rintro ⟨z, hz⟩
    exact (hiff u hu.1 v hv).mp ⟨⟨z.val, hAU z.property⟩, hz⟩
  · intro hvφ
    obtain ⟨hψV, hintN⟩ := hNsub hu.2
    obtain ⟨z, hzA, hzu⟩ := interior_subset hintN
    have hψz := hψ z hzA
    rw [hzu] at hψz
    have hC : (u, ψ u) ∈ U.data.correspondence V.data F.toEquiv :=
      ⟨z, Prod.ext hzu hψz.symm⟩
    have he := (hiff u hu.1 _ hψV).mp hC
    exact ⟨⟨z.val, hzA⟩, Prod.ext hzu (hψz.symm.trans (he.trans hvφ.symm))⟩

/-- A μRV-morphism restricts to its image on a definable subset with injective label. -/
theorem MuRVObject.isomorphic_restrict_of_injective {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    {k : ℕ} {U V : MuRVObject M₀ S k} (F : U.Hom V) (A : Set (Fin U.arity → RV0 O))
    (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier)
    (hlabel : Function.Injective (U.restrict A hA hAU).label) :
    (U.restrict A hA hAU).Isomorphic
      (V.restrict (homImage (gammaHomOfRV F) A) (isRVSet_homImage (gammaHomOfRV F) hA)
        (homImage_subset (gammaHomOfRV F) A)) := by
  obtain ⟨G, _⟩ := Section4.MuRVObject.exists_hom_restrict_of_injective
    laws sat tsmooth T separate F A hA hAU hlabel
  exact ⟨G⟩

/-- A function on definable subsets that adds over disjoint cuts adds over finite partitions. -/
theorem definable_partition_sum {S : SortedSubstructure M₀} {m : ℕ}
    {I : Type} [Fintype I] {G : Type*} [AddCommMonoid G]
    (D : Set (Fin m → RV0 O)) (hD : isRVSet M₀ S D)
    (b : ∀ A, isRVSet M₀ S A → A ⊆ D → G)
    (zero : ∀ h, b ∅ h (empty_subset D) = 0)
    (cut : ∀ A B (hA : isRVSet M₀ S A) (hB : isRVSet M₀ S B)
        (hAD : A ⊆ D) (hBD : B ⊆ D), Disjoint A B →
      b (A ∪ B) (hA.union hB) (union_subset hAD hBD) = b A hA hAD + b B hB hBD)
    (Q : I → Set (Fin m → RV0 O)) (hQ : ∀ i, isRVSet M₀ S (Q i)) (hsub : ∀ i, Q i ⊆ D)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) (hcover : ⋃ i, Q i = D) :
    b D hD subset_rfl = ∑ i, b (Q i) (hQ i) (hsub i) := by
  let Pred (A : Set (Fin m → RV0 O)) := isRVSet M₀ S A ∧ A ⊆ D
  let weight (A) (h : Pred A) := b A h.1 h.2
  have empty : Pred ∅ := ⟨⟨.falsum, fun _ => Iff.rfl⟩, empty_subset D⟩
  have union {A B} (hA : Pred A) (hB : Pred B) : Pred (A ∪ B) :=
    ⟨hA.1.union hB.1, union_subset hA.2 hB.2⟩
  obtain ⟨hu, eq⟩ := finite_scissor_sum weight empty (zero empty.1) @union
    (fun A B hA hB => cut A B hA.1 hB.1 hA.2 hB.2) Q (fun i => ⟨hQ i, hsub i⟩) hdisj
  change b (⋃ i, Q i) hu.1 hu.2 = _ at eq
  subst D
  exact eq

/-- A class assigned to definable subsets, with the empty-set and cut relations. -/
private structure DefinableCutWeight {S : SortedSubstructure M₀} {m : ℕ}
    (D : Set (Fin m → RV0 O)) (G : Type*) [AddCommMonoid G] where
  weight : ∀ A, isRVSet M₀ S A → A ⊆ D → G
  empty : ∀ h, weight ∅ h (empty_subset D) = 0
  cut : ∀ A B (hA : isRVSet M₀ S A) (hB : isRVSet M₀ S B)
      (hAD : A ⊆ D) (hBD : B ⊆ D), Disjoint A B →
    weight (A ∪ B) (hA.union hB) (union_subset hAD hBD) = weight A hA hAD + weight B hB hBD

/-- The classes of the restricted RV lifts satisfy the cut relations. -/
private def rvLiftWeight {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    {k : ℕ} (U : MuRVObject M₀ S k) :
    DefinableCutWeight (S := S) U.carrier ((muVFLevels O L P S).LevelPlus k) where
  weight A hA hsub := (muVFLevels O L P S).lpcls (MuRVObject.lift (U.restrict A hA hsub))
  empty h := GradedScissors.lpcls_eq_zero (C := muVFLevels O L P S)
    (Section4.MuRVObject.lift_carrier_eq_empty (U.restrict ∅ h _) rfl)
  cut A B hA hB hAD hBD hd :=
    Section4.MuRVObject.lpcls_lift_split Idim (U.restrict (A ∪ B) (hA.union hB)
      (union_subset hAD hBD)) hA hB subset_union_left subset_union_right hd rfl

/-- The classes of the restricted signed lifts satisfy the cut relations. -/
private def gammaLiftWeight {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    {k : ℕ} (U : MuGammaRVObject M₀ S k) :
    DefinableCutWeight (S := S) U.carrier ((muGammaVFLevels O L P S).LevelPlus k) where
  weight A hA hsub := (muGammaVFLevels O L P S).lpcls
    (MuGammaRVObject.lift (U.restrict A hA hsub))
  empty h := GradedScissors.lpcls_eq_zero (C := muGammaVFLevels O L P S)
    (Section4.MuGammaRVObject.lift_carrier_eq_empty (U.restrict ∅ h _) rfl)
  cut A B hA hB hAD hBD hd :=
    Section4.MuGammaRVObject.lpcls_lift_split Idim (U.restrict (A ∪ B) (hA.union hB)
      (union_subset hAD hBD)) hA hB subset_union_left subset_union_right hd rfl

/-- The class of an RV lift is the sum of the lift classes over a definable partition. -/
private theorem lpcls_lift_partition_rv {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    {k : ℕ} (U : MuRVObject M₀ S k) {I : Type} [Fintype I]
    (Q : I → Set (Fin U.arity → RV0 O)) (hQ : ∀ i, isRVSet M₀ S (Q i))
    (hsub : ∀ i, Q i ⊆ U.carrier) (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hcover : ⋃ i, Q i = U.carrier) :
    (muVFLevels O L P S).lpcls (MuRVObject.lift U) =
      ∑ i, (muVFLevels O L P S).lpcls (MuRVObject.lift (U.restrict (Q i) (hQ i) (hsub i))) :=
  let b := rvLiftWeight Idim U
  Section4.definable_partition_sum U.carrier U.definable b.weight b.empty b.cut
    Q hQ hsub hdisj hcover

/-- The lexicographic tags partition an RV object into definable pieces with injective labels. -/
private theorem exists_label_partition {S : SortedSubstructure M₀}
    (sat : RVCountableSaturation S) {k : ℕ} (U : RVObject M₀ S k) :
    ∃ (n : ℕ) (A : Fin n → Set (Fin U.arity → RV0 O)),
      (∀ i, isRVSet M₀ S (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (⋃ i, A i) = U.carrier ∧
      ∀ i, Set.InjOn U.label {x : U.carrier | x.val ∈ A i} := by
  let _ := rvLinearOrder O hO.out
  let lt (x y : Fin U.arity → RV0 O) := toLex x < toLex y
  have hlt := canonical_lex_definable (J := L) O hO.out P S (n := U.arity)
  obtain ⟨n, hdisj, hcover⟩ :=
    U.tag_partition lt (fun D hD hanti hne => sat D hD hanti hne)
  refine ⟨n, fun i => U.tagPiece lt i.val, fun i => U.tagPiece_definable lt hlt i.val,
    hdisj, hcover, fun i x hx y hy eq => ?_⟩
  have h := U.tagPiece_injective lt (fun h g => lt_trans h g) (fun _ => lt_irrefl _)
    (fun a b ne => lt_or_gt_of_ne (fun e => ne (toLex.injective e))) i.val
    (a₁ := ⟨x.val, hx⟩) (a₂ := ⟨y.val, hy⟩) eq
  exact Subtype.ext (congrArg (fun z : U.tagPiece lt i.val => z.val) h)

/-- Injectivity on a subset is injectivity of its restricted label. -/
theorem restrict_label_injective {S : SortedSubstructure M₀} {k : ℕ}
    (U : RVObject M₀ S k) {A : Set (Fin U.arity → RV0 O)} {hA : isRVSet M₀ S A}
    {hsub : A ⊆ U.carrier} (h : Set.InjOn U.label {x : U.carrier | x.val ∈ A}) :
    Function.Injective (restrictRVObject U A hA hsub).label := by
  intro x y he
  have e : (⟨x.val, hsub x.property⟩ : U.carrier) = ⟨y.val, hsub y.property⟩ :=
    h x.property y.property he
  exact Subtype.ext (congrArg (fun z : U.carrier => z.val) e)

/-- Refining the tags by inverse images gives paired partitions with injective labels. -/
theorem exists_paired_label_partition {S : SortedSubstructure M₀}
    (sat : RVCountableSaturation S) {k : ℕ} {U V : MuGammaRVObject M₀ S k}
    (F : FormedSet.GammaHom M₀ S U.data V.data) :
    ∃ (n m : ℕ) (A : Fin n × Fin m → Set (Fin U.arity → RV0 O)),
      (∀ i, isRVSet M₀ S (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (⋃ i, A i) = U.carrier ∧
      Pairwise (fun i j => Disjoint (homImage F (A i)) (homImage F (A j))) ∧
      (⋃ i, homImage F (A i)) = V.carrier ∧
      (∀ i, Set.InjOn U.label {x : U.carrier | x.val ∈ A i}) ∧
      (∀ i, Set.InjOn V.label {y : V.carrier | y.val ∈ homImage F (A i)}) := by
  obtain ⟨n, Q, hQ, hQdisj, hQcover, hQinj⟩ := exists_label_partition sat U.toRVObject
  obtain ⟨m, R, hR, hRdisj, hRcover, hRinj⟩ := exists_label_partition sat V.toRVObject
  let A (i : Fin n × Fin m) :=
    Q i.1 ∩ {u | ∃ x : U.carrier, x.val = u ∧ (F.toEquiv x).val ∈ R i.2}
  have hRmem {i : Fin n × Fin m} {x : U.carrier} (hx : x.val ∈ A i) :
      (F.toEquiv x).val ∈ R i.2 := by
    obtain ⟨y, e, hy⟩ := hx.2
    exact (Subtype.ext e : y = x) ▸ hy
  have hdisj : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases not_and_or.mp (Prod.ext_iff.not.mp hij) with h | h
    · exact Set.disjoint_left.mp (hQdisj h) hx.1 hy.1
    · obtain ⟨z, rfl, -⟩ := hx.2
      exact Set.disjoint_left.mp (hRdisj h) (hRmem hx) (hRmem hy)
  have hcover : (⋃ i, A i) = U.carrier := by
    refine Set.Subset.antisymm (iUnion_subset fun i => inter_subset_left.trans ?_) ?_
    · exact hQcover ▸ subset_iUnion Q i.1
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hQcover ▸ hx)
      have hy : (F.toEquiv ⟨x, hx⟩).val ∈ V.carrier := (F.toEquiv ⟨x, hx⟩).property
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hRcover ▸ hy)
      exact mem_iUnion.mpr ⟨(i, j), hi, ⟨x, hx⟩, rfl, hj⟩
  refine ⟨n, m, A, fun i => isRVSet_inter (hQ i.1)
    (isRVSet_preimage_of_graph U.toRVObject V.toRVObject F.toEquiv F.definable (hR i.2)),
    hdisj, hcover, ?_, ?_, fun i _ hx _ hy => hQinj i.1 hx.1 hy.1, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    obtain rfl := F.toEquiv.injective (Subtype.ext he)
    exact Set.disjoint_left.mp (hdisj hij) hx hy
  · refine Set.Subset.antisymm (iUnion_subset fun i => homImage_subset F (A i)) ?_
    intro y hy
    let x := F.toEquiv.symm ⟨y, hy⟩
    have hx : x.val ∈ U.carrier := x.property
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ hx)
    exact mem_iUnion.mpr
      ⟨i, x, hi, congrArg Subtype.val (F.toEquiv.apply_symm_apply ⟨y, hy⟩)⟩
  · intro i y hy z hz
    apply hRinj i.2
    · obtain ⟨x, hx, he⟩ := hy
      exact (show _ ∈ R i.2 from he ▸ hRmem hx)
    · obtain ⟨x, hx, he⟩ := hz
      exact (show _ ∈ R i.2 from he ▸ hRmem hx)

/-- Replacing the tag by its label on the lift of an injectively labelled object is unimodular. -/
theorem lift_label_unimodular {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    {k : ℕ} (U : RVObject M₀ S k) (hinj : Function.Injective U.label) :
    IsUnimodularOn S (fromSorted (ObjectLift.carrier U)) (fun p => (p.1, rv O ∘ p.1)) ∧
      (fun p => (p.1, rv O ∘ p.1)) '' fromSorted (ObjectLift.carrier U) =
        fromSorted (ObjectLift.carrier (setRVObject (range U.label)
          (definable_range_of_rvGraph U.label U.graph)
          (by rintro _ ⟨x, rfl⟩ i; exact label_ne_zero U x i))) := by
  let W := setRVObject (range U.label) (definable_range_of_rvGraph U.label U.graph)
    (by rintro _ ⟨x, rfl⟩ i; exact label_ne_zero U x i)
  have hrv : (M₀).rvMap = rv O := funext (canonicalStructure_rvMap (L := L) O hO.out P)
  have hmem (v : Fin k → K) (t : Fin U.arity → RV0 O) :
      (v, t) ∈ fromSorted (ObjectLift.carrier U) ↔
        ∃ x : U.carrier, x.val = t ∧ U.label x = rv O ∘ v := by
    change (∃ x : U.carrier, x.val = t ∧ U.label x = (M₀).rvMap ∘ v) ↔ _
    rw [hrv]
  have hW (v : Fin k → K) (t : Fin k → RV0 O) :
      (v, t) ∈ fromSorted (ObjectLift.carrier W) ↔ t ∈ range U.label ∧ t = rv O ∘ v := by
    change (∃ y : range U.label, y.val = t ∧ y.val = (M₀).rvMap ∘ v) ↔ _
    rw [hrv]
    exact ⟨fun ⟨y, h, hl⟩ => ⟨h ▸ y.2, h.symm.trans hl⟩,
      fun ⟨ht, he⟩ => ⟨⟨t, ht⟩, rfl, he⟩⟩
  have hdef := mixedPred_of_sorted mem_fromSorted_iff (ObjectLift.definable U)
  have hg : MixedPred (O := O) (J := L) (P := P) S
      (GraphOn (fromSorted (ObjectLift.carrier U)) (fun p => (p.1, rv O ∘ p.1))) :=
    ((hdef.comap Sum.inl Sum.inl).and ((MixedPred.iInter fun i =>
      MixedPred.eq_vf (Sum.inl i) (Sum.inr i)).and (MixedPred.iInter fun j =>
        mixedPred_rv_eq (Sum.inl j) (Sum.inr j)))).congr fun v t => by
      simp only [GraphOn, Prod.ext_iff, funext_iff, Function.comp_apply]
      exact and_congr_right fun _ => ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, fun j => (h₂ j).symm⟩,
        fun ⟨h₁, h₂⟩ => ⟨h₁, fun j => (h₂ j).symm⟩⟩
  refine ⟨IntegrationTCVF.Section4.isUnimodularOn_of_fst Idim.toVFDimensionInputs Idim.reg
    ?_ hg fun _ _ => rfl, ?_⟩
  · rintro ⟨v, t⟩ ht ⟨v', t'⟩ ht' he
    have hv : v = v' := congrArg Prod.fst he
    subst v'
    obtain ⟨x, hx, hl⟩ := (hmem v t).mp ht
    obtain ⟨x', hx', hl'⟩ := (hmem v t').mp ht'
    exact Prod.ext rfl (hx.symm.trans ((congrArg Subtype.val (hinj (hl.trans hl'.symm))).trans hx'))
  · change _ = fromSorted (ObjectLift.carrier W)
    ext p
    rcases p with ⟨v, t⟩
    constructor
    · rintro ⟨⟨a, u⟩, hu, he⟩
      obtain ⟨x, -, hx⟩ := (hmem a u).mp hu
      obtain ⟨rfl : a = v, ht : rv O ∘ a = t⟩ := Prod.mk.inj he
      exact (hW _ _).mpr ⟨⟨x, hx.trans ht⟩, ht.symm⟩
    · intro hp
      obtain ⟨⟨x, hx⟩, ht⟩ := (hW v t).mp hp
      exact ⟨(v, x.val), (hmem v x.val).mpr ⟨x, rfl, hx.trans ht⟩, Prod.ext rfl ht.symm⟩

/-- The volume form on the image of an injective label. -/
def rvImageForm {S : SortedSubstructure M₀} {k : ℕ} (U : MuRVObject M₀ S k)
    (hinj : Function.Injective U.label) (y : Fin k → RV0 O) : RV0 O := by
  classical
  exact if hy : y ∈ range U.label then U.form ((Equiv.ofInjective U.label hinj).symm ⟨y, hy⟩)
    else 1

/-- The transported form agrees with the original form at the label of each point. -/
theorem rvImageForm_label {S : SortedSubstructure M₀} {k : ℕ}
    (U : MuRVObject M₀ S k) (hinj : Function.Injective U.label) (x : U.carrier) :
    rvImageForm U hinj (U.label x) = U.form x := by
  rw [rvImageForm, dite_eq_left (mem_range_self x)]
  exact congrArg U.form ((Equiv.ofInjective U.label hinj).symm_apply_apply x)

/-- The identity-label object on the image of an injective label. -/
abbrev rvImageObject {S : SortedSubstructure M₀} {k : ℕ}
    (U : MuRVObject M₀ S k) (hinj : Function.Injective U.label) : MuRVObject M₀ S k :=
  MuRVObject.ofSet (range U.label) (definable_range_of_rvGraph U.label U.graph)
    (by rintro _ ⟨x, rfl⟩; exact U.nonzero x) (rvImageForm U hinj)
    (by rintro _ ⟨x, rfl⟩; rw [rvImageForm_label]; exact U.form_ne_zero x) (by
      let e := Equiv.ofInjective U.label hinj
      have he := definable_rvGraph_inverse (M := M₀) (A := S.carrier) e U.graph
      let f (x : U.carrier) : {z : Fin 1 → RV0 O // z ∈ (univ : Set (Fin 1 → RV0 O))} :=
        ⟨fun _ => U.form x, mem_univ _⟩
      have h := definable_rvGraph_comp e.symm f he U.form_graph
      change SortedDefinableOver M₀ S.carrier
        {a : SortedAssignment (CanonicalSort O) (RVVariables (Fin k ⊕ Fin 1)) |
          a .rv ∘ Sum.inl ∈ range U.label ∧
          a .rv (.inr 0) = rvImageForm U hinj (a .rv ∘ Sum.inl)}
      convert h using 1
      ext a
      change (_ ∧ _) ↔ ∃ x : range U.label, x.val = a .rv ∘ Sum.inl ∧
        (fun _ : Fin 1 => U.form (e.symm x)) = a .rv ∘ Sum.inr
      constructor
      · rintro ⟨hx, hω⟩
        refine ⟨⟨_, hx⟩, rfl, funext fun i => ?_⟩
        rw [rvImageForm, dite_eq_left hx] at hω
        change U.form (e.symm ⟨_, hx⟩) = a .rv (.inr i)
        rw [Fin.fin_one_eq_zero i]
        exact hω.symm
      · rintro ⟨x, hx, hω⟩
        refine ⟨hx ▸ x.property, ?_⟩
        have hω0 : U.form (e.symm x) = a .rv (.inr 0) := congrFun hω 0
        rw [← hω0, ← hx, rvImageForm, dite_eq_left x.property])

/-- The induced bijection of label images is definable and has the original correspondence. -/
private theorem exists_label_image_equiv {S : SortedSubstructure M₀} {k : ℕ}
    (U V : RVObject M₀ S k) (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier (rvGraph fun x => (F x).val))
    (hU : Function.Injective U.label) (hV : Function.Injective V.label) :
    ∃ G : range U.label ≃ range V.label,
      (∀ x : U.carrier, G (Equiv.ofInjective U.label hU x) =
        Equiv.ofInjective V.label hV (F x)) ∧
      SortedDefinableOver M₀ S.carrier (rvGraph fun x => (G x).val) ∧
      (range fun x : range U.label => (x.val, (G x).val)) =
        range fun x : U.carrier => (U.label x, V.label (F x)) := by
  let eU := Equiv.ofInjective U.label hU
  let eV := Equiv.ofInjective V.label hV
  let G := (eU.symm.trans F).trans eV
  have hG (x : U.carrier) : G (eU x) = eV (F x) := by
    change eV (F (eU.symm (eU x))) = _
    rw [eU.symm_apply_apply]
  refine ⟨G, hG, definable_rvGraph_comp (eU.symm.trans F) eV
    (definable_rvGraph_comp eU.symm F (definable_rvGraph_inverse eU U.graph) hF) V.graph, ?_⟩
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := eU.surjective x
    exact ⟨y, Prod.ext rfl (congrArg Subtype.val (hG y).symm)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨eU x, Prod.ext rfl (congrArg Subtype.val (hG x))⟩

/-- An injective label change transports the graph and both Jacobian identities. -/
private theorem transport_label_image {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k : ℕ} {W : Type*} [Mul W] (χ : RV0 O → W) (absForm : W → O.ValueGroup)
    (U V : RVObject M₀ S k) (hU : Function.Injective U.label) (hV : Function.Injective V.label)
    (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier (rvGraph fun x => (F x).val))
    (ω : U.carrier → W) (σ : V.carrier → W)
    (ω' : (Fin k → RV0 O) → W) (σ' : (Fin k → RV0 O) → W)
    (hω : ∀ x, ω' (U.label x) = ω x) (hσ : ∀ x, σ' (V.label x) = σ x)
    (generic : ∃ B : Set (Fin U.arity → RV0 O), isRVSet M₀ S B ∧ RVDimLT O B k ∧
      ∀ x : U.carrier, x.val ∉ B → ∃ J,
        HasNormalizedJacobian O (range fun a => (U.label a, V.label (F a)))
          (U.label x) (V.label (F x)) J ∧
        ω x = σ (F x) * χ (rvJacobian O (U.label x) (V.label (F x)) J))
    (everywhere : ∀ x, absForm (ω x) = absForm (σ (F x)) *
      absGammaJacobian O (U.label x) (V.label (F x))) :
    ∃ G : range U.label ≃ range V.label,
      (∀ x : U.carrier, G (Equiv.ofInjective U.label hU x) =
        Equiv.ofInjective V.label hV (F x)) ∧
      SortedDefinableOver M₀ S.carrier (rvGraph fun x => (G x).val) ∧
      (∃ B : Set (Fin k → RV0 O), isRVSet M₀ S B ∧ RVDimLT O B k ∧
        ∀ x : range U.label, x.val ∉ B → ∃ J,
          HasNormalizedJacobian O (range fun a => (a.val, (G a).val)) x.val (G x).val J ∧
          ω' x.val = σ' (G x).val * χ (rvJacobian O x.val (G x).val J)) ∧
      ∀ x : range U.label, absForm (ω' x.val) =
        absForm (σ' (G x).val) * absGammaJacobian O x.val (G x).val := by
  obtain ⟨G, hG, hgraph, hc⟩ := exists_label_image_equiv U V F hF hU hV
  obtain ⟨B, hB, hBk, hgen⟩ := generic
  let R := restrictRVObject U (U.carrier ∩ B) (isRVSet_inter U.definable hB) inter_subset_left
  refine ⟨G, hG, hgraph, ⟨range R.label, definable_range_of_rvGraph R.label R.graph,
    rvDimLT_label_range laws sat R (RVDimLT.mono O hBk inter_subset_right), ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := (Equiv.ofInjective U.label hU).surjective y
    obtain ⟨J, hJ, hform⟩ := hgen x (fun hx => hy ⟨⟨x.val, x.property, hx⟩, rfl⟩)
    refine ⟨J, ?_, ?_⟩
    · rw [hc, hG x]
      exact hJ
    · rw [hG x]
      change ω' (U.label x) = σ' (V.label (F x)) *
        χ (rvJacobian O (U.label x) (V.label (F x)) J)
      rw [hω, hσ]
      exact hform
  · intro y
    obtain ⟨x, rfl⟩ := (Equiv.ofInjective U.label hU).surjective y
    rw [hG x]
    change absForm (ω' (U.label x)) = absForm (σ' (V.label (F x))) *
      absGammaJacobian O (U.label x) (V.label (F x))
    rw [hω, hσ]
    exact everywhere x

/-- An isomorphism between injectively labelled objects induces a morphism of their label images. -/
theorem exists_rvImageObject_hom {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S) {k : ℕ}
    (U V : MuRVObject M₀ S k) (hU : Function.Injective U.label) (hV : Function.Injective V.label)
    (F : U.Hom V) : ∃ G : (rvImageObject U hU).Hom (rvImageObject V hV),
      ∀ x : U.carrier, (G.toEquiv ⟨U.label x, mem_range_self x⟩).val = V.label (F.toEquiv x) := by
  obtain ⟨G, hMap, hG, hgeneric, heverywhere⟩ :=
    transport_label_image laws sat id (unsignedValue O) U.toRVObject V.toRVObject hU hV
      F.toEquiv F.definable U.form V.form (rvImageForm U hU) (rvImageForm V hV)
      (rvImageForm_label U hU) (rvImageForm_label V hV) F.generic F.everywhere
  exact ⟨⟨G, hG, hgeneric, heverywhere⟩, fun x => congrArg Subtype.val (hMap x)⟩

/-- Transporting an isomorphism to the images of injective labels preserves its correspondence. -/
theorem rvImageObject_isomorphic {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S) {k : ℕ}
    (U V : MuRVObject M₀ S k) (hU : Function.Injective U.label) (hV : Function.Injective V.label)
    (F : U.Hom V) : (rvImageObject U hU).Isomorphic (rvImageObject V hV) := by
  obtain ⟨G, _⟩ := Section4.exists_rvImageObject_hom laws sat U V hU hV F
  exact ⟨G⟩

/-- On a lift with the tag replaced by its label, the target tag is that label. -/
private theorem lift_image_tag {S : SortedSubstructure M₀} {k : ℕ}
    (U : RVObject M₀ S k) {D : Set (Fin k → RV0 O)}
    (hD : isRVSet M₀ S D) (hnz : ∀ x ∈ D, ∀ i, x i ≠ 0)
    (x : ObjectLift.carrier U) (y : ObjectLift.carrier (setRVObject D hD hnz))
    (hy : y.val .rv = rv O ∘ x.val .vf) :
    (ObjectLift.tag (setRVObject D hD hnz) y).val = U.label (ObjectLift.tag U x) := by
  have hx : U.label (ObjectLift.tag U x) = rv O ∘ x.val .vf :=
    (ObjectLift.tag_label U x).trans
      (funext fun i => canonicalStructure_rvMap (L := L) O hO.out P (x.val .vf i))
  exact (ObjectLift.tag_val _ y).trans (hy.trans hx.symm)

/-- Replacing tags with their injective labels gives a morphism on the whole lift. -/
theorem exists_total_lift_rvImageObject_hom {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) {k : ℕ} (U : MuRVObject M₀ S k) (hinj : Function.Injective U.label) :
    ∃ f : (IntegrationTCVF.Section4.MuRVObject.lift U).Hom
        (IntegrationTCVF.Section4.MuRVObject.lift (IntegrationTCVF.Section4.rvImageObject U hinj)),
      (∀ x : f.toEssential.domain, (f.toEssential.equiv x).val =
        mixedPoint (x.val .vf) (rv O ∘ x.val .vf)) ∧
      f.toEssential.domain = (IntegrationTCVF.Section4.MuRVObject.lift U).carrier ∧
      f.toEssential.range = (IntegrationTCVF.Section4.MuRVObject.lift
        (IntegrationTCVF.Section4.rvImageObject U hinj)).carrier := by
  obtain ⟨hun, himg⟩ :=
    IntegrationTCVF.Section4.lift_label_unimodular Idim U.toRVObject hinj
  let V := IntegrationTCVF.Section4.rvImageObject U hinj
  refine ⟨IntegrationTCVF.Section4.IsUnimodularOn.toHom
    (𝒜 := IntegrationTCVF.Section4.MuRVObject.lift U)
    (ℬ := IntegrationTCVF.Section4.MuRVObject.lift V) hun himg (fun x hx y hy hxy => ?_),
    fun _ => rfl, rfl, rfl⟩
  let t := ObjectLift.tag U.toRVObject ⟨x, hx⟩
  let s := ObjectLift.tag V.toRVObject ⟨y, hy⟩
  have hs : s.val = U.label t :=
    IntegrationTCVF.Section4.lift_image_tag U.toRVObject V.definable
      (fun x hx i => V.nonzero ⟨x, hx⟩ i) ⟨x, hx⟩ ⟨y, hy⟩ (congrFun hxy .rv).symm
  change U.form t = IntegrationTCVF.Section4.rvImageForm U hinj s.val
  rw [hs, IntegrationTCVF.Section4.rvImageForm_label]

/-- The lift of an injectively labelled object maps to its image by replacing tags with labels. -/
theorem exists_lift_rvImageObject_hom {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) {k : ℕ} (U : MuRVObject M₀ S k) (hinj : Function.Injective U.label) :
    ∃ f : (MuRVObject.lift U).Hom (MuRVObject.lift (rvImageObject U hinj)),
      ∀ x : f.toEssential.domain, (f.toEssential.equiv x).val =
        mixedPoint (x.val .vf) (rv O ∘ x.val .vf) := by
  obtain ⟨f, hf, _, _⟩ :=
    IntegrationTCVF.Section4.exists_total_lift_rvImageObject_hom Idim U hinj
  exact ⟨f, hf⟩

/-- The lift of an injectively labelled object is isomorphic to the lift of its image object. -/
private theorem lift_rvImageObject_isomorphic {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) {k : ℕ} (U : MuRVObject M₀ S k) (hinj : Function.Injective U.label) :
    (MuRVObject.lift U).Isomorphic (MuRVObject.lift (rvImageObject U hinj)) := by
  obtain ⟨f, _⟩ := Section4.exists_lift_rvImageObject_hom Idim U hinj
  exact ⟨f⟩

/-- The identity-labelled object with the volume form transported along an injective label. -/
private abbrev gammaLabelImage {S : SortedSubstructure M₀} {k : ℕ}
    (U : MuGammaRVObject M₀ S k) (hinj : Function.Injective U.label) :
    MuGammaRVObject M₀ S k :=
  MuGammaRVObject.ofSet (range U.label) (definable_range_of_rvGraph U.label U.graph)
    (by rintro _ ⟨x, rfl⟩ i; exact label_ne_zero U.toRVObject x i)
    U.imageForm (U.isRVSet_imageForm hinj)

/-- The lifts before and after transport of the signed volume form are isomorphic. -/
private theorem lift_gammaLabelImage {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    {k : ℕ} (U : MuGammaRVObject M₀ S k) (hinj : Function.Injective U.label) :
    (MuGammaRVObject.lift U).Isomorphic (MuGammaRVObject.lift (gammaLabelImage U hinj)) := by
  obtain ⟨hu, himg⟩ := lift_label_unimodular Idim U.toRVObject hinj
  refine ⟨IntegrationTCVF.Section4.IsUnimodularOn.toGammaHom hu himg fun x hx y hy hxy => ?_⟩
  have ht := lift_image_tag U.toRVObject
    (gammaLabelImage U hinj).definable (fun x hx i =>
      (gammaLabelImage U hinj).nonzero ⟨x, hx⟩ i) ⟨x, hx⟩ ⟨y, hy⟩ (congrFun hxy .rv).symm
  change U.form _ = U.imageForm _
  exact ((congrArg U.imageForm ht).trans (U.imageForm_label hinj _)).symm

/-- An isomorphism transports to the images of two injective labels. -/
private theorem gammaLabelImage_isomorphic {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S) {k : ℕ}
    (U V : MuGammaRVObject M₀ S k) (hU : Function.Injective U.label)
    (hV : Function.Injective V.label) (h : U.Isomorphic V) :
    (gammaLabelImage U hU).Isomorphic (gammaLabelImage V hV) := by
  obtain ⟨F⟩ := h
  obtain ⟨G, _, hG, hgeneric, heverywhere⟩ :=
    transport_label_image laws sat (signedValue O hO.out) (signedToUnsignedWithZero O)
      U.toRVObject V.toRVObject hU hV F.toEquiv F.definable
      (fun x => (U.form x : WithZero (SignedValueGroup O)))
      (fun x => (V.form x : WithZero (SignedValueGroup O)))
      (fun x => (U.imageForm x : WithZero (SignedValueGroup O)))
      (fun x => (V.imageForm x : WithZero (SignedValueGroup O)))
      (fun x => congrArg WithZero.coe (U.imageForm_label hU x))
      (fun x => congrArg WithZero.coe (V.imageForm_label hV x)) F.generic F.everywhere
  exact ⟨⟨G, hG, hgeneric, heverywhere⟩⟩

/-- Equality over each paired injective-label piece implies equality of the total weights. -/
private theorem weight_eq_of_paired_label_partition {S : SortedSubstructure M₀}
    (sat : RVCountableSaturation S) {k : ℕ} {U V : MuGammaRVObject M₀ S k}
    (F : FormedSet.GammaHom M₀ S U.data V.data) {G : Type*} [AddCommMonoid G]
    (bU : DefinableCutWeight (S := S) U.carrier G)
    (bV : DefinableCutWeight (S := S) V.carrier G)
    (piece : ∀ A (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier),
      Set.InjOn U.label {x : U.carrier | x.val ∈ A} →
      Set.InjOn V.label {y : V.carrier | y.val ∈ homImage F A} →
      bU.weight A hA hAU =
        bV.weight (homImage F A) (isRVSet_homImage F hA) (homImage_subset F A)) :
    bU.weight U.carrier U.definable subset_rfl =
      bV.weight V.carrier V.definable subset_rfl := by
  obtain ⟨n, m, A, hA, hAdisj, hAcov, hBdisj, hBcov, hiA, hiB⟩ :=
    Section4.exists_paired_label_partition sat F
  have hAU (i) : A i ⊆ U.carrier := hAcov ▸ subset_iUnion A i
  rw [Section4.definable_partition_sum U.carrier U.definable bU.weight bU.empty bU.cut
      A hA hAU hAdisj hAcov,
    Section4.definable_partition_sum V.carrier V.definable bV.weight bV.empty bV.cut
      (homImage F ∘ A) (fun i => isRVSet_homImage F (hA i))
      (fun i => homImage_subset F (A i)) hBdisj hBcov]
  exact Finset.sum_congr rfl fun i _ => piece (A i) (hA i) (hAU i) (hiA i) (hiB i)

/-- **Reduction to the identity labels in `μRV[k]`**: if isomorphic objects of `μRV[k]` with the
identity labels have lifts with the same class in `K₊ μVF[k]`, then so do all isomorphic objects
of `μRV[k]`. -/
theorem MuRVObject.lpcls_lift_eq_of_identity {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    {k : ℕ}
    (hid : ∀ (U V : Set (Fin k → RV0 O)) (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
      (hUnz : ∀ x ∈ U, ∀ i, x i ≠ 0) (hVnz : ∀ x ∈ V, ∀ i, x i ≠ 0)
      (ω σ : (Fin k → RV0 O) → RV0 O) (hωnz : ∀ x ∈ U, ω x ≠ 0) (hσnz : ∀ x ∈ V, σ x ≠ 0)
      (hω : isRVSet M₀ S
        {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧ w (.inr 0) = ω (w ∘ Sum.inl)})
      (hσ : isRVSet M₀ S
        {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ V ∧ w (.inr 0) = σ (w ∘ Sum.inl)}),
      (MuRVObject.ofSet U hU hUnz ω hωnz hω).Isomorphic (MuRVObject.ofSet V hV hVnz σ hσnz hσ) →
      (muVFLevels O L P S).lpcls (MuRVObject.lift (MuRVObject.ofSet U hU hUnz ω hωnz hω)) =
        (muVFLevels O L P S).lpcls (MuRVObject.lift (MuRVObject.ofSet V hV hVnz σ hσnz hσ)))
    (U V : MuRVObject M₀ S k) (h : U.Isomorphic V) :
    (muVFLevels O L P S).lpcls (MuRVObject.lift U) =
      (muVFLevels O L P S).lpcls (MuRVObject.lift V) := by
  have sat : RVCountableSaturation S :=
    IntegrationTCVF.Section4.MuVFInputs.rvCountableSaturation Idim
  obtain ⟨F⟩ := h
  let G := gammaHomOfRV F
  refine weight_eq_of_paired_label_partition sat G (rvLiftWeight Idim U)
    (rvLiftWeight Idim V) ?_
  intro A hA hAU hiA hiB
  let UA := U.restrict A hA hAU
  let VB := V.restrict (homImage G A) (isRVSet_homImage G hA) (homImage_subset G A)
  have hU : Function.Injective UA.label :=
    restrict_label_injective U.toRVObject (hA := hA) (hsub := hAU) hiA
  have hV : Function.Injective VB.label :=
    restrict_label_injective V.toRVObject (hA := isRVSet_homImage G hA)
      (hsub := homImage_subset G A) hiB
  obtain ⟨F'⟩ :=
    MuRVObject.isomorphic_restrict_of_injective laws sat tsmooth T separate F A hA
      hAU hU
  calc
    _ = (muVFLevels O L P S).lpcls (MuRVObject.lift (rvImageObject UA hU)) :=
      GradedScissors.lpcls_eq_of_iso (lift_rvImageObject_isomorphic Idim UA hU)
    _ = (muVFLevels O L P S).lpcls (MuRVObject.lift (rvImageObject VB hV)) :=
      hid _ _ _ _ _ _ _ _ _ _ _ _ (rvImageObject_isomorphic laws sat UA VB hU hV F')
    _ = _ := (GradedScissors.lpcls_eq_of_iso (lift_rvImageObject_isomorphic Idim VB hV)).symm

/-- **Reduction to the identity labels in `μΓRV[k]`** (the `Γ`-version). -/
theorem MuGammaRVObject.lpcls_lift_eq_of_identity {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    {k : ℕ}
    (hid : ∀ (U V : Set (Fin k → RV0 O)) (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
      (hUnz : ∀ x ∈ U, ∀ i, x i ≠ 0) (hVnz : ∀ x ∈ V, ∀ i, x i ≠ 0)
      (ω σ : (Fin k → RV0 O) → SignedValueGroup O)
      (hω : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧
        signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
      (hσ : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ V ∧
        signedValue O hO.out (w (.inr 0)) = σ (w ∘ Sum.inl)}),
      (MuGammaRVObject.ofSet U hU hUnz ω hω).Isomorphic (MuGammaRVObject.ofSet V hV hVnz σ hσ) →
      (muGammaVFLevels O L P S).lpcls
          (MuGammaRVObject.lift (MuGammaRVObject.ofSet U hU hUnz ω hω)) =
        (muGammaVFLevels O L P S).lpcls
          (MuGammaRVObject.lift (MuGammaRVObject.ofSet V hV hVnz σ hσ)))
    (U V : MuGammaRVObject M₀ S k) (h : U.Isomorphic V) :
    (muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift U) =
      (muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift V) := by
  have sat : RVCountableSaturation S :=
    IntegrationTCVF.Section4.MuVFInputs.rvCountableSaturation Idim
  obtain ⟨F⟩ := h
  refine weight_eq_of_paired_label_partition sat F (gammaLiftWeight Idim U)
    (gammaLiftWeight Idim V) ?_
  intro A hA hAU hiA hiB
  let UA := U.restrict A hA hAU
  let VB := V.restrict (homImage F A) (isRVSet_homImage F hA) (homImage_subset F A)
  have hU : Function.Injective UA.label :=
    restrict_label_injective U.toRVObject (hA := hA) (hsub := hAU) hiA
  have hV : Function.Injective VB.label :=
    restrict_label_injective V.toRVObject (hA := isRVSet_homImage F hA)
      (hsub := homImage_subset F A) hiB
  have hF := MuGammaRVObject.isomorphic_restrict laws sat tsmooth T separate F A hA hAU
  calc
    _ = (muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift (gammaLabelImage UA hU)) :=
      GradedScissors.lpcls_eq_of_iso (lift_gammaLabelImage Idim UA hU)
    _ = (muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift (gammaLabelImage VB hV)) :=
      hid _ _ _ _ _ _ _ _ _ _ (gammaLabelImage_isomorphic laws sat UA VB hU hV hF)
    _ = _ := (GradedScissors.lpcls_eq_of_iso (lift_gammaLabelImage Idim VB hV)).symm

end IntegrationTCVF.Section4

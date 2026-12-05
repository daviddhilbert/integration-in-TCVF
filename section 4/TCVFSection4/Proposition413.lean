module

public import TCVFSection4.Proposition413Core

/-!
# Proposition 4.13 · Proper special covariant bijections making a finite cover into `RV`-pullbacks

`proposition_4_13`: let `H` be a proper invariant `RV`-pullback, not necessarily doubly bounded,
and `(A_i)_i` a definable finite cover of `H` by proper invariant sets. Then there is a
proper special covariant bijection `f` on `H` (`IsContProperSpecialCovariant`: Remark 4.9's
preparation followed by Definition 4.8's steps) such that

* its focus maps are continuous, and hence its components: every `VF`-fiber of `f` is continuous;
* its restriction to each `A_i` is a proper special covariant bijection (with continuous foci);
* every `f(A_i)` is a doubly bounded `RV`-pullback.

The base is assumed to have points in its definable sets (`BaseVFPoints`, the paper's standing
hypothesis that `S` is `VF`-generated with nontrivial `Γ(S)`); `proposition_4_13_of_liftInputs`
takes it from the elementarity of the base. The proof (`exists_frozen_chain`) prepares the field
coordinates from the last to the first.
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

attribute [local instance] Preorder.topology

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A finite family of nonzero radii has a common nonzero lower bound. -/
theorem exists_common_radius {ι : Type*} [Finite ι] (γ : ι → O.ValueGroup) (hγ : ∀ i, γ i ≠ 0) :
    ∃ δ : O.ValueGroup, δ ≠ 0 ∧ ∀ i, δ ≤ γ i := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_ne_zero, fun i => isEmptyElim i⟩
  | inr h =>
    have := Fintype.ofFinite ι
    obtain ⟨i₀⟩ := h
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' ⟨i₀, Finset.mem_univ _⟩ γ
    exact ⟨Finset.univ.inf' ⟨i₀, Finset.mem_univ _⟩ γ, hj ▸ hγ j,
      fun i => Finset.inf'_le _ (Finset.mem_univ _)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A finite union of proper invariant sets is proper invariant. -/
theorem properInvariant_iUnion {ι : Type*} [Finite ι] {k r : ℕ}
    {A : ι → Set ((Fin k → K) × (Fin r → RV0 O))}
    (hA : ∀ i, IsProperInvariant O (A i)) : IsProperInvariant O (⋃ i, A i) where
  bounded := by
    choose γ hγ hbound using fun i => (isBoundedVF_iff _).mp (hA i).bounded
    obtain ⟨δ, hδ, hle⟩ := IntegrationTCVF.Section4.exists_common_radius
      (fun i => (γ i)⁻¹) fun i => inv_ne_zero (hγ i)
    refine (isBoundedVF_iff _).mpr ⟨δ⁻¹, inv_ne_zero hδ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ j
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hρ := (inv_le_inv₀ (zero_lt_iff.mpr (inv_ne_zero (hγ i)))
      (zero_lt_iff.mpr hδ)).mpr (hle i)
    rw [inv_inv] at hρ
    exact (hbound i _ ⟨x, hi, rfl⟩ j).trans hρ
  doublyBounded := by
    choose γ hγ hbound using fun i => (isDoublyBoundedRV_iff _).mp (hA i).doublyBounded
    obtain ⟨δ, hδ, hle⟩ := IntegrationTCVF.Section4.exists_common_radius γ hγ
    refine (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ j
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨hl, hu⟩ := hbound i _ ⟨x, hi, rfl⟩ j
    exact ⟨(hle i).trans hl, hu.trans
      ((inv_le_inv₀ (zero_lt_iff.mpr (hγ i)) (zero_lt_iff.mpr hδ)).mpr (hle i))⟩
  radius := by
    choose γ hγ hinv using fun i => (hA i).radius
    obtain ⟨δ, hδ, hle⟩ := IntegrationTCVF.Section4.exists_common_radius γ hγ
    refine ⟨δ, hδ, fun t => (isInvariant_const_iff hδ).mpr ?_⟩
    intro a ha b hab
    obtain ⟨i, hi⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨i, (isInvariant_const_iff hδ).mp
      ((hinv i t).mono fun _ => hle i) a hi hab⟩

/-- A finite union of definable sets is definable. -/
theorem mixedPred_iUnion {S : SortedSubstructure M₀} {ι : Type*} [Finite ι] {n r : ℕ}
    {A : ι → Set ((Fin n → K) × (Fin r → RV0 O))}
    (hA : ∀ i, MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A i)) :
    MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ ⋃ i, A i) :=
  (MixedPred.iInter fun i => (hA i).not).not.congr fun v t => by simp

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem isDoublyBoundedVF_mono {n : Type*} {X Y : Set (n → K)} (hX : IsDoublyBoundedVF O X)
    (hYX : Y ⊆ X) : IsDoublyBoundedVF O Y := by
  obtain ⟨γ, hγ, hb⟩ := (isDoublyBoundedVF_iff _).mp hX
  exact (isDoublyBoundedVF_iff _).mpr ⟨γ, hγ, fun a ha => hb a (hYX ha)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem isDoublyBoundedRV_mono {m : Type*} {X Y : Set (m → RV0 O)} (hX : IsDoublyBoundedRV O X)
    (hYX : Y ⊆ X) : IsDoublyBoundedRV O Y := by
  obtain ⟨γ, hγ, hb⟩ := (isDoublyBoundedRV_iff _).mp hX
  exact (isDoublyBoundedRV_iff _).mpr ⟨γ, hγ, fun a ha => hb a (hYX ha)⟩

/-- **Proposition 4.13.** -/
theorem proposition_4_13 (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) (pts : BaseVFPoints S) {n r : ℕ}
    {ι : Type*} [Finite ι] {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (hHpb : rvHull O H = H)
    (A : ι → Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
    (hA : ∀ i, MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A i))
    (hAi : ∀ i, IsProperInvariant O (A i))
    (hcov : ⋃ i, A i = H) :
    ∃ (r' : ℕ) (f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)),
      IsContProperSpecialCovariant S H f ∧
      (∀ s s', ContinuousOn (fiberMap f s) (fiberDom H f s s')) ∧
      (∀ i, IsContProperSpecialCovariant S (A i) f) ∧
      ∀ i, rvHull O (f '' A i) = f '' A i ∧ IsDoublyBoundedVF O (Prod.fst '' (f '' A i)) ∧
        IsDoublyBoundedRV O (Prod.snd '' (f '' A i)) := by
  have hF := I.section2.terms
  classical
  have hHi : IsProperInvariant O H :=
    hcov ▸ IntegrationTCVF.Section4.properInvariant_iUnion hAi
  have hAH : ∀ i, A i ⊆ H := fun i => hcov ▸ subset_iUnion A i
  have hH : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ H) :=
    hcov ▸ mixedPred_iUnion hA
  -- a point `b` of the base with `H` and every `A i` `v(b)`-invariant
  obtain ⟨b, hb, hb0, hbH, hbA⟩ := exists_base_point_ne_zero pts hF
    (Φ := fun e => (∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation e) (vfFiber H t)) ∧
      ∀ i t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation e) (vfFiber (A i) t))
    ((mixedPred_isInvariant_radius hF hH).and
      (MixedPred.iInter fun i => mixedPred_isInvariant_radius hF (hA i))) (by
      obtain ⟨γH, hγH, hinvH⟩ := hHi.radius
      choose γ hγ hinv using fun i => (hAi i).radius
      obtain ⟨δ, hδ, hδγ⟩ := exists_common_radius γ hγ
      obtain ⟨e, he⟩ := O.valuation_surjective (min δ γH)
      have hm : min δ γH ≠ 0 := (lt_min (zero_lt_iff.mpr hδ) (zero_lt_iff.mpr hγH)).ne'
      refine ⟨e, fun h0 => hm (by rw [← he, h0, map_zero]), fun t => ?_, fun i t => ?_⟩
      · exact (hinvH t).mono fun _ => he.symm ▸ min_le_right _ _
      · exact (hinv i t).mono fun _ => he.symm ▸ (min_le_left _ _).trans (hδγ i))
  -- the prepared sets (Remark 4.9)
  have hgr : ∀ {B : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))},
      MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ B) →
      MixedPred (O := O) (J := L) (P := P) S (GraphOn B (boundedPreparation O b)) :=
    fun hB => (hB.comap Sum.inl Sum.inl).and (mixedPred_boundedPreparation_graph hF hb)
  have hH' := mixedPred_image (hgr hH)
  have hA' := fun i => mixedPred_image (hgr (hA i))
  have hH'i := isProperInvariant_boundedPreparation_image hb0 hHi hbH
  have hH'db := isDoublyBoundedVF_boundedPreparation_image hb0 hHi.bounded
  have hH'pb := rvHull_boundedPreparation_image hb0 hHpb hbH
  have hlow : ∀ y ∈ boundedPreparation O b '' H, ∀ i,
      O.valuation b ≤ O.valuation (y.1 i) := by
    rintro _ ⟨y, -, rfl⟩ i
    exact le_valuation_boundedPreparation b y i
  -- the induction, with the pieces as targets
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨r', g, ρ', -, -, -, hchain, -, -, -, htarget, -⟩ :=
    exists_frozen_chain I Pin pts hH' hH'i hH'db hH'pb (n + 1) 0 (by simp) b hb hb0
      (isInvariant_boundedPreparation_image hb0 hbH) hlow (ι := Fin N) (p := fun _ => 0)
      (fun l _ => boundedPreparation O b '' A (e.symm l))
      (fun l => ((hA' (e.symm l)).comap id Sum.inl).congr fun _ _ => Iff.rfl)
      (fun l _ => ⟨image_mono (hAH _), isInvariant_boundedPreparation_image hb0 (hbA _)⟩)
      (fun l w y hy y' _ h2 h3 => by
        have : y' = y := Prod.ext (funext fun i => h2 i (Nat.zero_le _)) h3
        rw [this]
        exact hy)
  have hcont : ∀ (r : ℕ) (B : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) (T : Centripetal O n r),
      FrozenGood 0 r B T → T.FocusContinuousOn B := fun _ _ _ h => h.2
  have hgC : IsContSpecialCovariant S .proper (boundedPreparation O b '' H) g :=
    hchain.toCont hcont
  obtain ⟨hgi, hgdb⟩ := IsSpecialCovariant.isProperInvariant_image I hgC.toSpecial hH'i hH'db
  refine ⟨r', g ∘ boundedPreparation O b, .prepared b hb hb0 hHi hbH hgC, fun s s' => ?_,
    fun i => ?_, fun i => ?_⟩
  · exact (continuousOn_fiber_prepared I hb0 hHi hbH hgC s).1.mono fun a ha => ha.1
  · have hprep := isProperInvariant_boundedPreparation_image hb0 (hAi i) (hbA i)
    have hprepdb := isDoublyBoundedVF_boundedPreparation_image hb0 (hAi i).bounded
    exact .prepared b hb hb0 (hAi i) (hbA i) (hchain.restrict hF hcont
      ⟨image_mono (hAH i), isInvariant_boundedPreparation_image hb0 (hbA i)⟩
      (image_mono (hAH i)) (hA' i) ⟨hprep, hprepdb, hprep.doublyBounded⟩)
  · have himg : (g ∘ boundedPreparation O b) '' A i = g '' (boundedPreparation O b '' A i) :=
      image_comp _ _ _
    have hsub : g '' (boundedPreparation O b '' A i) ⊆ g '' (boundedPreparation O b '' H) :=
      image_mono (image_mono (hAH i))
    rw [himg]
    refine ⟨?_, isDoublyBoundedVF_mono hgdb (image_mono hsub),
      isDoublyBoundedRV_mono hgi.doublyBounded (image_mono hsub)⟩
    simpa using htarget (e i) Fin.elim0

/-- **Proposition 4.13** over an elementary base. -/
theorem proposition_4_13_of_liftInputs (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S) {n r : ℕ}
    {ι : Type*} [Finite ι] {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (hHpb : rvHull O H = H)
    (A : ι → Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
    (hA : ∀ i, MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A i))
    (hAi : ∀ i, IsProperInvariant O (A i))
    (hcov : ⋃ i, A i = H) :
    ∃ (r' : ℕ) (f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)),
      IsContProperSpecialCovariant S H f ∧
      (∀ s s', ContinuousOn (fiberMap f s) (fiberDom H f s s')) ∧
      (∀ i, IsContProperSpecialCovariant S (A i) f) ∧
      ∀ i, rvHull O (f '' A i) = f '' A i ∧ IsDoublyBoundedVF O (Prod.fst '' (f '' A i)) ∧
        IsDoublyBoundedRV O (Prod.snd '' (f '' A i)) :=
  IntegrationTCVF.Section4.proposition_4_13 I Pin Lin.baseVFPoints hHpb A hA hAi hcov

/-- Proposition 4.13 gives a common preparation on the RV hull of a finite family. -/
theorem exists_partition_preparation_map (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) (pts : BaseVFPoints S)
    {n r : ℕ} {ι : Type} [Finite ι] (A : ι → Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
    (hA : ∀ i, MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A i))
    (hprop : ∀ i, IsProperInvariant O (A i)) (_hdisj : Pairwise (Function.onFun Disjoint A)) :
    ∃ (r' : ℕ) (f : (Fin (n + 1) → K) × (Fin r → RV0 O) →
        (Fin (n + 1) → K) × (Fin r' → RV0 O)),
      IsContProperSpecialCovariant S (rvHull O (⋃ i, A i)) f ∧
      (∀ i, IsContProperSpecialCovariant S (A i) f) ∧ ∀ i,
        rvHull O (f '' A i) = f '' A i ∧ IsDoublyBoundedVF O (Prod.fst '' (f '' A i)) ∧
        IsDoublyBoundedRV O (Prod.snd '' (f '' A i)) := by
  let V := ⋃ i, A i
  let H := rvHull O V
  let D : Option ι → Set ((Fin (n + 1) → K) × (Fin r → RV0 O)) := fun i => i.elim (H \ V) A
  have hVdef := IntegrationTCVF.Section4.mixedPred_iUnion hA
  have hV := IntegrationTCVF.Section4.properInvariant_iUnion hprop
  have hD : ∀ i, MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ D i)
    | none => (IntegrationTCVF.Section4.mixedPred_rvHull hVdef).and hVdef.not
    | some i => hA i
  have hDi : ∀ i, IsProperInvariant O (D i)
    | none => hV.rvHull_diff
    | some i => hprop i
  have hsub (i : ι) : A i ⊆ V := subset_iUnion A i
  have hcov : ⋃ i, D i = H := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      cases i with
      | none => exact hi.1
      | some i => exact subset_rvHull O V (hsub i hi)
    · intro hx
      by_cases hv : x ∈ V
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hv
        exact mem_iUnion.mpr ⟨some i, hi⟩
      · exact mem_iUnion.mpr ⟨none, hx, hv⟩
  obtain ⟨r', f, hH, _, hf, htarget⟩ :=
    IntegrationTCVF.Section4.proposition_4_13 I Pin pts (rvHull_idem O V) D hD hDi hcov
  exact ⟨r', f, hH, fun i => hf (some i), fun i => htarget (some i)⟩

/-- Proposition 4.13 applies to a finite family and the complement of its union in the RV hull. -/
theorem exists_partition_preparation (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) (pts : BaseVFPoints S)
    {n r : ℕ} {ι : Type} [Finite ι] (A : ι → Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
    (hA : ∀ i, MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A i))
    (hprop : ∀ i, IsProperInvariant O (A i)) (_hdisj : Pairwise (Function.onFun Disjoint A)) :
    ∃ (r' : ℕ) (f : (Fin (n + 1) → K) × (Fin r → RV0 O) →
        (Fin (n + 1) → K) × (Fin r' → RV0 O)),
      (∀ i, IsContProperSpecialCovariant S (A i) f) ∧ ∀ i,
        rvHull O (f '' A i) = f '' A i ∧ IsDoublyBoundedVF O (Prod.fst '' (f '' A i)) ∧
        IsDoublyBoundedRV O (Prod.snd '' (f '' A i)) := by
  obtain ⟨r', f, _, hf, htarget⟩ := exists_partition_preparation_map I Pin pts A hA hprop _hdisj
  exact ⟨r', f, hf, htarget⟩

end IntegrationTCVF.Section4

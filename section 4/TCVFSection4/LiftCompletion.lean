module

public import TCVFSection4.LiftFactorization
public import Section5.GradedSpecialBlowupLength
import all TCVFSection4.LiftFactorization
import all TCVFSection4.LabelReduction
import TCVFSection4.Definability
import TCVFSection4.Proposition413

/-!
# Definition 4.16 and Lemma 4.24 · Lifting from RV to VF

Unmeasured lifts assemble the homogeneous lifts into a definable disjoint union and induce
the lifting homomorphism on classes. Measured lifts have definable graphs on the whole carrier.
For doubly bounded objects with nonzero carrier coordinates, the proper lift factors on a
finite definable partition of the original carrier into differentiable diamond steps.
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

local notation "μL" => IntegrationTCVF.Section4.MuRVObject.lift

/-- The whole-carrier lift in Lemma 4.24, with its domain and range recorded. -/
private theorem exists_full_lift {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) {k : ℕ}
    {U V : MuRVObject M₀ S k} (Φ : U.Hom V) :
    ∃ f : (μL U).Hom (μL V),
      (∀ x : f.toEssential.domain,
        (f.toEssential.equiv x).val .rv = IntegrationTCVF.Section4.rvHomMap Φ (x.val .rv)) ∧
      f.toEssential.domain = (μL U).carrier ∧ f.toEssential.range = (μL V).carrier := by
  classical
  have sat : RVCountableSaturation S :=
    IntegrationTCVF.Section4.MuVFInputs.rvCountableSaturation Idim
  let Γ := IntegrationTCVF.Section4.gammaHomOfRV Φ
  obtain ⟨n, m, A, hA, hAd, hAc, hBd, hBc, hAl, hBl⟩ :=
    IntegrationTCVF.Section4.exists_paired_label_partition sat Γ
  let B (i : Fin n × Fin m) := homImage Γ (A i)
  have hAU i : A i ⊆ U.carrier := hAc ▸ subset_iUnion A i
  have hB i : isRVSet M₀ S (B i) := isRVSet_homImage Γ (hA i)
  have hBV i : B i ⊆ V.carrier := homImage_subset Γ (A i)
  let UA i := U.restrict (A i) (hA i) (hAU i)
  let VB i := V.restrict (B i) (hB i) (hBV i)
  let φ := IntegrationTCVF.Section4.rvHomMap Φ
  suffices ∀ i, ∃ f : (μL (UA i)).Hom (μL (VB i)),
      (∀ x : f.toEssential.domain, (f.toEssential.equiv x).val .rv = φ (x.val .rv)) ∧
      f.toEssential.domain = (μL (UA i)).carrier ∧
      f.toEssential.range = (μL (VB i)).carrier by
    choose f hf hd hr using this
    exact IntegrationTCVF.Section4.MuRVObject.exists_gluedTotalLiftHom Idim
      hA hB hAU hBV hAd hBd hAc hBc φ f hf hd hr
  intro i
  have hUA : Function.Injective (UA i).label :=
    IntegrationTCVF.Section4.restrict_label_injective U.toRVObject
      (hA := hA i) (hsub := hAU i) (hAl i)
  have hVB : Function.Injective (VB i).label :=
    IntegrationTCVF.Section4.restrict_label_injective V.toRVObject
      (hA := hB i) (hsub := hBV i) (hBl i)
  obtain ⟨Φi, hΦi⟩ := IntegrationTCVF.Section4.MuRVObject.exists_hom_restrict_of_injective
    laws sat tsmooth T separate Φ (A i) (hA i) (hAU i) hUA
  obtain ⟨Ψ, hΨ⟩ := IntegrationTCVF.Section4.exists_rvImageObject_hom
    laws sat (UA i) (VB i) hUA hVB Φi
  obtain ⟨g, hg, hd, hr⟩ := IntegrationTCVF.Section4.MuRVObject.Hom.existsTotalLiftOfSet
    Idim Pin Lin laws tsmooth T separate rdi hF Ψ
  have htag (x : g.toEssential.domain) (a : (UA i).carrier)
      (ha : x.val .rv = (UA i).label a) :
      (g.toEssential.equiv x).val .rv = (VB i).label (Φi.toEquiv a) := by
    exact (hg x).trans ((congrArg (IntegrationTCVF.Section4.rvHomMap Ψ) ha).trans
      ((IntegrationTCVF.Section4.rvHomMap_of_mem Ψ (mem_range_self a)).trans (hΨ a)))
  obtain ⟨f, hf, hfd, hfr⟩ := IntegrationTCVF.Section4.exists_lift_of_injective_labels
    Idim hUA hVB Φi g htag hd hr
  refine ⟨f, fun x => ?_, hfd, hfr⟩
  obtain ⟨ha, he⟩ := hf x.val x.property
  exact he.trans ((hΦi _ ha).trans
    (IntegrationTCVF.Section4.rvHomMap_of_mem Φ (hAU i ha)).symm)

/-- **Lemma 4.24, ordinary lift.** A measured RV morphism lifts to a bijection with an
`S`-definable graph on the whole lifted carrier. Its representing measured VF morphism
is a composite of differentiable relatively unary morphisms up to generic congruence. -/
theorem MuRVObject.lemma_4_24_definable {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) {k : ℕ}
    {U V : MuRVObject M₀ S k} (Φ : U.Hom V) :
    ∃ Fs : (MuRVObject.lift U).Hom (MuRVObject.lift V),
      (∀ x (hx : x ∈ Fs.toEssential.domain), ∃ hu : x .rv ∈ U.carrier,
        (Fs.toEssential.equiv ⟨x, hx⟩).val .rv = (Φ.toEquiv ⟨x .rv, hu⟩).val) ∧
      IntegrationTCVF.Section4.MuVFObject.DiffUnaryChain Idim (MuRVObject.lift U)
        (MuRVObject.lift V) Fs ∧
      ∃ G : (Fin k → K) × (Fin U.arity → RV0 O) → (Fin k → K) × (Fin V.arity → RV0 O),
        BijOn G (fromSorted (MuRVObject.lift U).carrier)
          (fromSorted (MuRVObject.lift V).carrier) ∧
        (∀ x ∈ (MuRVObject.lift U).carrier, ∃ hu : x .rv ∈ U.carrier,
          (G (x .vf, x .rv)).2 = (Φ.toEquiv ⟨x .rv, hu⟩).val) ∧
        (∀ x (hx : x ∈ Fs.toEssential.domain),
          ((Fs.toEssential.equiv ⟨x, hx⟩).val .vf, (Fs.toEssential.equiv ⟨x, hx⟩).val .rv) =
            G (x .vf, x .rv)) ∧
        DefinableRelation M₀ S.carrier
          (fun (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin U.arity)))
            (y : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin V.arity))) =>
            x ∈ (MuRVObject.lift U).carrier ∧ G (x .vf, x .rv) = (y .vf, y .rv)) := by
  obtain ⟨Fs, htag, hd, hr⟩ := exists_full_lift Idim Pin Lin laws tsmooth T separate rdi hF Φ
  obtain ⟨G, hG, hEq⟩ := IntegrationTCVF.Section4.full_carriers_bijOn Fs hd hr
  have hRV (x : Fs.toEssential.domain) : ∃ hu : x.val .rv ∈ U.carrier,
      (Fs.toEssential.equiv x).val .rv = (Φ.toEquiv ⟨x.val .rv, hu⟩).val := by
    obtain ⟨hu, _⟩ := (IntegrationTCVF.Section4.MuRVObject.mem_lift_iff U x.val).mp
      (Fs.toEssential.domain_subset x.property)
    exact ⟨hu, (htag x).trans (IntegrationTCVF.Section4.rvHomMap_of_mem Φ hu)⟩
  refine ⟨Fs, fun x hx => hRV ⟨x, hx⟩, ?_, G, hG, ?_, fun x hx => (hEq x hx).symm, ?_⟩
  · exact IntegrationTCVF.Section4.diffUnaryChain_of_unaryChain hF Idim
      (IntegrationTCVF.Section4.lemma_4_22_muVF hF Idim Pin Fs)
  · intro x hx
    have hx' : x ∈ Fs.toEssential.domain := hd.symm ▸ hx
    obtain ⟨hu, he⟩ := hRV ⟨x, hx'⟩
    exact ⟨hu, (congrArg Prod.snd (hEq x hx')).trans he⟩
  · refine Fs.toEssential.definable.congr fun x y => ?_
    refine ⟨?_, ?_⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨hd ▸ hx, hEq x hx⟩
    · rintro ⟨hx, he⟩
      have hx' : x ∈ Fs.toEssential.domain := hd.symm ▸ hx
      refine ⟨hx', ?_⟩
      have hp := (hEq x hx').symm.trans he
      exact (mixedPoint_eta _).symm.trans
        ((congrArg (fun p => mixedPoint p.1 p.2) hp).trans (mixedPoint_eta y))

/-- **Definition 4.16**: the unmeasured lift across all degrees, with the homogeneous lifts as
separately indexed summands of a finite disjoint union. -/
@[expose]
def liftGraded {S : SortedSubstructure M₀} (U : List (GradedObject M₀ S)) :
    List (VFObject M₀ S) :=
  U.map fun W => ⟨W.1, liftFieldObject W.2⟩

/-- **Definition 4.16**: the unmeasured class of the disjoint union of the homogeneous lifts. -/
@[expose]
def liftGradedClass {S : SortedSubstructure M₀} (U : List (GradedObject M₀ S)) :
    VFSemiring M₀ S :=
  ((IntegrationTCVF.Section4.liftGraded U).map (fieldClass M₀ S)).sum

/-- **Definition 4.16**: the class of the lift of a graded object is the image of its class
under the first paper's unmeasured lifting homomorphism. -/
theorem liftGradedClass_eq_liftClassHom {S : SortedSubstructure M₀}
    (liftIso : LiftsRVIsomorphisms M₀ S) (U : List (GradedObject M₀ S)) :
    IntegrationTCVF.Section4.liftGradedClass U =
      liftClassHom liftIso (U.map (objectClass M₀ S)).sum := by
  induction U with
  | nil => simp [IntegrationTCVF.Section4.liftGradedClass, IntegrationTCVF.Section4.liftGraded]
  | cons W U ih =>
    change liftObjectClass W + IntegrationTCVF.Section4.liftGradedClass U =
      liftClassHom liftIso (objectClass M₀ S W + (U.map (objectClass M₀ S)).sum)
    rw [map_add, liftClassHom_class, ih]

private def liftGradedTagIndex {S : SortedSubstructure M₀} {k : ℕ}
    (U : (i : Fin (k + 1)) → RVObject M₀ S i) :
    Fin (Fintype.card (paddedTags U)) ≃ paddedTags U :=
  (Fintype.equivFin _).symm

private def liftGradedPiece {S : SortedSubstructure M₀} {k : ℕ}
    (U : (i : Fin (k + 1)) → RVObject M₀ S i) (i : Fin (k + 1)) :
    Set (SortedAssignment (CanonicalSort O)
      (MixedVariables k (Fin (Fintype.card (paddedTags U))))) :=
  {x | packPullbackLabel (x .vf, x .rv ∘ (liftGradedTagIndex U).symm) ∈ paddedSummandLabels U i}

private theorem liftGradedPiece_definable {S : SortedSubstructure M₀} {k : ℕ}
    (U : (i : Fin (k + 1)) → RVObject M₀ S i) (i : Fin (k + 1)) :
    SortedDefinableOver M₀ S.carrier (liftGradedPiece U i) := by
  let V := MixedVariables k (paddedTags U)
  let W := MixedVariables k (Fin (Fintype.card (paddedTags U)))
  let q : ∀ s, V s → W s
    | .vf => id
    | .rv => (liftGradedTagIndex U).symm
  have h := (packPullbackLabel_definable hO.out P S (n := k) (I := paddedTags U)).transpose.image
    (paddedSummandLabels_definable O hO.out P S U i)
  have hh : SortedDefinableOver M₀ S.carrier
      {x : SortedAssignment (CanonicalSort O) V |
        packPullbackLabel (mixedTuple x) ∈ paddedSummandLabels U i} := by
    obtain ⟨φ, hφ⟩ := h
    refine ⟨φ, fun x => (Iff.trans ?_ (hφ x))⟩
    constructor
    · intro hx
      let y : SortedAssignment (CanonicalSort O) (RVVariables (Fin k ⊕ paddedTags U))
        | .vf => PEmpty.elim
        | .rv => packPullbackLabel (mixedTuple x)
      exact ⟨y, hx, rfl⟩
    · rintro ⟨y, hy, he⟩
      change packPullbackLabel (mixedTuple x) ∈ paddedSummandLabels U i
      exact he.symm ▸ hy
  exact hh.pullback_relabel q

private theorem liftGradedPiece_cover {S : SortedSubstructure M₀} {k : ℕ}
    (U : (i : Fin (k + 1)) → RVObject M₀ S i) :
    ⋃ i, liftGradedPiece U i =
      {x | (x .vf, x .rv ∘ Fintype.equivFin (paddedTags U)) ∈ paddedLiftPoints U} := by
  ext x
  change x ∈ (⋃ i, liftGradedPiece U i) ↔
    packPullbackLabel (x .vf, x .rv ∘ (liftGradedTagIndex U).symm) ∈ paddedLabels U
  rw [Set.mem_iUnion, paddedLabels, Set.mem_iUnion]
  rfl

/-- **Definition 4.16**: the lift of an object of `RV[≤k]` as a single filtered object of
`VF[k]`. The summands are padded by zero in the unused field and RV coordinates. -/
@[expose]
def liftGradedLE {S : SortedSubstructure M₀} {k : ℕ}
    (U : (i : Fin (k + 1)) → RVObject M₀ S i) : FieldObject M₀ S k where
  vfArity := k
  rvArity := Fintype.card (paddedTags U)
  carrier := {x | (x .vf, x .rv ∘ Fintype.equivFin (paddedTags U)) ∈ paddedLiftPoints U}
  definable := by
    rw [← liftGradedPiece_cover U]
    exact SortedDefinableOver.iUnion (liftGradedPiece_definable U)
  dimension := ambient_vf_dimension_bound _
  finiteFibers a := by
    have h := (paddedLabels_finite U (rv O ∘ a)).image
      (fun r => r ∘ liftGradedTagIndex U)
    apply h.subset
    rintro r ⟨x, hx, he⟩
    change (x .vf, x .rv) = (a, r) at he
    have e₁ : x .vf = a := congrArg Prod.fst he
    have e₂ : x .rv = r := congrArg Prod.snd he
    refine ⟨x .rv ∘ (liftGradedTagIndex U).symm, ?_, ?_⟩
    · change Sum.elim (rv O ∘ a) (x .rv ∘ (liftGradedTagIndex U).symm) ∈ paddedLabels U
      rw [← e₁]
      exact hx
    · funext j
      change x .rv ((liftGradedTagIndex U).symm (liftGradedTagIndex U j)) = r j
      rw [Equiv.symm_apply_apply]
      exact congrFun e₂ j

private theorem liftGradedPiece_disjoint {S : SortedSubstructure M₀} {k : ℕ}
    (U : (i : Fin (k + 1)) → RVObject M₀ S i) :
    Pairwise (fun i j => Disjoint (liftGradedPiece U i) (liftGradedPiece U j)) := by
  intro i j h
  refine Set.disjoint_left.mpr (fun x hi hj => h (degreeSegment_injective ?_))
  ext q
  exact (paddedSummandLabels_support hi q).symm.trans (paddedSummandLabels_support hj q)

private theorem liftGradedPiece_iso {S : SortedSubstructure M₀} {k : ℕ}
    (U : (i : Fin (k + 1)) → RVObject M₀ S i) (i : Fin (k + 1)) :
    MixedDefinablyEquivalent M₀ S (liftGradedPiece U i) (ObjectLift.carrier (U i)) := by
  let p := Fin.castLEEmb (fin_succ_val_le i)
  let e := liftGradedTagIndex U
  let q : ∀ s, ObjectLift.Vars (U i) s → MixedVariables k (Fin (Fintype.card (paddedTags U))) s
    | .vf => p
    | .rv => fun j => e.symm ⟨i, j⟩
  have hRV : (canonicalStructure (L := L) O hO.out P).rvMap = rv O :=
    funext (canonicalStructure_rvMap (L := L) O hO.out P)
  classical
  apply mixed_projection_equivalent q _ _ (liftGradedPiece_definable U i)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨u, hu, hl⟩, _, _⟩ := hx
    exact ⟨u, hu, by rw [hRV]; exact hl⟩
  · intro x hx y hy eq
    obtain ⟨_, hxVF, hxRV⟩ := hx
    obtain ⟨_, hyVF, hyRV⟩ := hy
    funext s j
    cases s with
    | vf =>
      by_cases hj : (j : ℕ) < i
      · exact congrFun (congrFun eq .vf) ⟨j, hj⟩
      · exact ((rv_eq_zero_iff O).mp (hxVF j (Nat.le_of_not_gt hj))).trans
          ((rv_eq_zero_iff O).mp (hyVF j (Nat.le_of_not_gt hj))).symm
    | rv =>
      obtain ⟨⟨j', c⟩, rfl⟩ := e.symm.surjective j
      by_cases hj : j' = i
      · subst j'
        exact congrFun (congrFun eq .rv) c
      · exact (hxRV j' c hj).trans (hyRV j' c hj).symm
  · intro y hy
    obtain ⟨u, hu, hl⟩ := hy
    let x : SortedAssignment (CanonicalSort O)
        (MixedVariables k (Fin (Fintype.card (paddedTags U))))
      | .vf => Function.extend p (y .vf) (fun _ => 0)
      | .rv => fun j => paddedPointLabels U i u (.inr (e j))
    have hV (j : Fin i) : x .vf (p j) = y .vf j :=
      congrFun (Function.extend_comp p.injective (y .vf) (fun _ => 0)) j
    have hR (j : paddedTags U) : x .rv (e.symm j) = paddedPointLabels U i u (.inr j) := by
      change paddedPointLabels U i u (.inr (e (e.symm j))) = _
      rw [Equiv.apply_symm_apply]
    refine ⟨x, ⟨⟨u, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · funext j
      exact (paddedPointLabels_block U i u j).symm.trans (hR ⟨i, j⟩).symm
    · funext j
      change (U i).label u j = rv O (x .vf (p j))
      rw [hV]
      simpa only [hRV, Function.comp_apply] using congrFun hl j
    · intro j hj
      change rv O (Function.extend p (y .vf) (fun _ => 0) j) = 0
      rw [Function.extend_apply' _ _ _ (fun ⟨l, he⟩ => (not_lt_of_ge hj) (he ▸ l.isLt))]
      exact map_zero (rv O)
    · intro j c hj
      change x .rv (e.symm ⟨j, c⟩) = 0
      rw [hR]
      exact (paddedPointLabels_mem U i u).2.2 j c hj
    · funext s j
      cases s with
      | vf => exact hV j
      | rv =>
        exact (hR ⟨i, j⟩).trans ((paddedPointLabels_block U i u j).trans (congrFun hu j))

/-- **Definition 4.16**: the class of the filtered lift of a bounded graded object agrees with
the first paper's lifting homomorphism on the sum of its homogeneous classes. -/
theorem liftGradedLE_class {S : SortedSubstructure M₀} {k : ℕ}
    (liftIso : LiftsRVIsomorphisms M₀ S) (U : (i : Fin (k + 1)) → RVObject M₀ S i) :
    fieldClass M₀ S ⟨k, IntegrationTCVF.Section4.liftGradedLE U⟩ =
      liftClassHom liftIso (∑ i : Fin (k + 1), objectClass M₀ S ⟨(i : ℕ), U i⟩) := by
  let A : VFObject M₀ S := ⟨k, IntegrationTCVF.Section4.liftGradedLE U⟩
  have cover : ⋃ i, liftGradedPiece U i = A.2.carrier := liftGradedPiece_cover U
  have sub (i : Fin (k + 1)) : liftGradedPiece U i ⊆ A.2.carrier :=
    cover ▸ Set.subset_iUnion (liftGradedPiece U) i
  rw [map_sum]
  refine (fieldClass_partition A (liftGradedPiece U) (liftGradedPiece_definable U) sub
    (liftGradedPiece_disjoint U) cover).trans (Finset.sum_congr rfl (fun i _ => ?_))
  rw [liftClassHom_class]
  exact fieldClass_of_iso M₀ S
    (A := restrictedFieldObject A (liftGradedPiece U i) (sub i) (liftGradedPiece_definable U i))
    (B := ⟨(i : ℕ), liftFieldObject (U i)⟩) (liftGradedPiece_iso U i)

/-- **Definition 4.16**: the unmeasured lifting homomorphism on the Section 3
Grothendieck semiring of `RV[*]`, through the first paper's presentation. -/
@[expose]
def unmeasuredLiftClassHom {S : SortedSubstructure M₀} (liftIso : LiftsRVIsomorphisms M₀ S) :
    (IntegrationTCVF.Section3.rvScissors M₀ S).Semiring →+* VFSemiring M₀ S :=
  (liftClassHom liftIso).comp (IntegrationTCVF.Section3.rvToFirst M₀ S)

/-- **Definition 4.16**: the class of the unmeasured graded lift is the image of the sum of
the homogeneous classes in the Section 3 presentation. -/
theorem unmeasuredLiftClassHom_class {S : SortedSubstructure M₀}
    (liftIso : LiftsRVIsomorphisms M₀ S) (U : List (GradedObject M₀ S)) :
    IntegrationTCVF.Section4.unmeasuredLiftClassHom liftIso
        (U.map fun W => (IntegrationTCVF.Section3.rvScissors M₀ S).cls W.2).sum =
      IntegrationTCVF.Section4.liftGradedClass U := by
  rw [IntegrationTCVF.Section4.liftGradedClass_eq_liftClassHom liftIso]
  change liftClassHom liftIso
      (IntegrationTCVF.Section3.rvToFirst M₀ S
        (U.map fun W => (IntegrationTCVF.Section3.rvScissors M₀ S).cls W.2).sum) = _
  congr 1
  induction U with
  | nil => simp
  | cons W U ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ih, IntegrationTCVF.Section3.rvToFirst_cls]

private theorem isDoublyBoundedRV_range_of_graph {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {n m : ℕ} {A : Set (Fin n → RV0 O)} (f : A → Fin m → RV0 O)
    (hf : SortedDefinableOver M₀ S.carrier (rvGraph f))
    (hA : IsDoublyBoundedRV O A) (hnz : ∀ x j, f x j ≠ 0) :
    IsDoublyBoundedRV O (Set.range f) := by
  classical
  have bounds (j : Fin m) : ∃ δ : O.ValueGroup, δ ≠ 0 ∧
      ∀ x, δ ≤ unsignedValue O (f x j) ∧ unsignedValue O (f x j) ≤ δ⁻¹ := by
    let g (t : Fin n → RV0 O) := if ht : t ∈ A then unsignedValue O (f ⟨t, ht⟩ j) else 1
    let ρ : Fin n ⊕ Fin m → Fin (n + 1) ⊕ Fin m :=
      Sum.elim (Sum.inl ∘ Fin.castSucc) Sum.inr
    let D : Set (Fin n ⊕ Fin m → RV0 O) :=
      {w | ∃ x : A, x.val = w ∘ Sum.inl ∧ f x = w ∘ Sum.inr}
    have hD : isRVSet M₀ S D := hf
    have h := isRVSet_project
      (isRVSet_inter (isRVSet_precomp ρ hD)
        (isRVSet_unsignedValue_eq (S := S) (Sum.inl (Fin.last n)) (Sum.inr j)))
    have hg : ValueGraphDefinable (L := L) O P A g := by
      refine IntegrationTCVF.Section4.valueGraphDefinable_of_mixedPred
        ((IntegrationTCVF.Section4.MixedPred.toTop
          (IntegrationTCVF.Section4.mixedPred_of_isRVSet h id)).congr fun _ t => ?_)
      change (∃ z : Fin m → RV0 O,
        (∃ x : A, x.val = Fin.init t ∧ f x = z) ∧
          unsignedValue O (t (Fin.last n)) = unsignedValue O (z j)) ↔
        Fin.init t ∈ A ∧ unsignedValue O (t (Fin.last n)) = g (Fin.init t)
      constructor
      · rintro ⟨z, ⟨x, hx, rfl⟩, hz⟩
        have ht : Fin.init t ∈ A := hx ▸ x.property
        refine ⟨ht, ?_⟩
        have he : x = ⟨Fin.init t, ht⟩ := Subtype.ext hx
        simpa only [g, dite_eq_left ht, ← he] using hz
      · rintro ⟨ht, hz⟩
        refine ⟨f ⟨_, ht⟩, ⟨⟨_, ht⟩, rfl, rfl⟩, ?_⟩
        simpa only [g, dite_eq_left ht] using hz
    obtain ⟨δ, hδ, hb⟩ := I.value_bound A g hA
      (fun t ht => by
        simpa only [g, dite_eq_left ht] using unsignedValue_ne_zero O (hnz ⟨t, ht⟩ j)) hg
    refine ⟨δ, hδ, fun x => ?_⟩
    simpa only [g, dite_eq_left x.property] using hb _ ⟨x.val, x.property, rfl⟩ ()
  choose δ hδ hb using bounds
  obtain ⟨ε, hε, hεδ⟩ := IntegrationTCVF.Section4.exists_common_radius δ hδ
  refine (isDoublyBoundedRV_iff _).mpr ⟨ε, hε, ?_⟩
  rintro _ ⟨x, rfl⟩ j
  exact ⟨(hεδ j).trans (hb j x).1,
    (hb j x).2.trans (inv_anti₀ (zero_lt_iff.mpr hε) (hεδ j))⟩

private theorem rvObject_isDoublyBoundedCarrier_of_nonzero {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    (sat : RVCountableSaturation S) {k : ℕ}
    (U : RVObject M₀ S k) (hU : RVObject.IsDoublyBounded U)
    (hnz : ∀ t ∈ U.carrier, ∀ j, t j ≠ 0) :
    IsDoublyBoundedRV O U.carrier := by
  classical
  obtain ⟨n, Q, hQ, _, hcov, hinj⟩ :=
    IntegrationTCVF.Section4.exists_label_partition sat U
  have hsub (i : Fin n) : Q i ⊆ U.carrier := hcov ▸ subset_iUnion Q i
  obtain ⟨δ, hδ, hδb⟩ := IntegrationTCVF.Section4.RVObject.exists_label_bound hU
  have hb (i : Fin n) : IsDoublyBoundedRV O (Q i) := by
    let R := restrictRVObject U (Q i) (hQ i) (hsub i)
    let e := Equiv.ofInjective R.label
      (IntegrationTCVF.Section4.restrict_label_injective U (hinj i))
    have hgraph : SortedDefinableOver M₀ S.carrier (rvGraph fun x => (e x).val) := R.graph
    have hrange : IsDoublyBoundedRV O (Set.range R.label) := by
      refine (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, ?_⟩
      rintro _ ⟨x, rfl⟩ j
      exact hδb ⟨x.val, hsub i x.property⟩ j
    have hf := isDoublyBoundedRV_range_of_graph I (fun x => (e.symm x).val)
      (definable_rvGraph_inverse e hgraph) hrange
      (fun x => hnz _ (hsub i (e.symm x).property))
    refine IntegrationTCVF.Section4.isDoublyBoundedRV_mono hf fun x hx => ?_
    exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  have hpiece (i : Fin n) := (isDoublyBoundedRV_iff _).mp (hb i)
  choose ε hε hεb using hpiece
  obtain ⟨ζ, hζ, hζε⟩ := IntegrationTCVF.Section4.exists_common_radius ε hε
  refine (isDoublyBoundedRV_iff _).mpr ⟨ζ, hζ, fun x hx j => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.symm ▸ hx)
  exact ⟨(hζε i).trans (hεb i x hi j).1,
    (hεb i x hi j).2.trans (inv_anti₀ (zero_lt_iff.mpr hζ) (hζε i))⟩

/-- The note after Definition 4.16: the unmeasured lift of a doubly bounded RV object
with nonzero carrier coordinates is a doubly bounded proper invariant set. -/
theorem RVObject.isProperInvariant_lift_of_nonzero {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    (sat : RVCountableSaturation S) {k : ℕ}
    (U : RVObject M₀ S k) (hU : RVObject.IsDoublyBounded U)
    (hnz : ∀ t ∈ U.carrier, ∀ j, t j ≠ 0) :
    IsProperInvariant O (fromSorted (liftFieldObject U).carrier) ∧
      IsDoublyBoundedVF O (Prod.fst '' fromSorted (liftFieldObject U).carrier) :=
  IntegrationTCVF.Section4.MuRVObject.isProperInvariant_lift (RVObject.withUnitForm U) hU
    (rvObject_isDoublyBoundedCarrier_of_nonzero I sat U hU hnz)

/-- The note after Definition 4.16 for a doubly bounded RV object with nonzero carrier
coordinates, using Lemma 2.31 to bound those coordinates. -/
theorem MuRVObject.isProperInvariant_lift_of_nonzero {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    (sat : RVCountableSaturation S) {k : ℕ}
    (U : MuRVObject M₀ S k) (hU : MuRVObject.IsDoublyBounded U)
    (hnz : ∀ t ∈ U.carrier, ∀ j, t j ≠ 0) :
    IsProperInvariant O (fromSorted (MuRVObject.lift U).carrier) ∧
      IsDoublyBoundedVF O (Prod.fst '' fromSorted (MuRVObject.lift U).carrier) :=
  IntegrationTCVF.Section4.RVObject.isProperInvariant_lift_of_nonzero I sat U.toRVObject hU hnz

local notation "LiftPoint[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)
local notation "LiftSorted[" k ", " r "]" =>
  SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))

/-- A differentiable diamond path has a definable graph on its whole source. -/
private theorem diamondPath_graph {S : SortedSubstructure M₀} {k : ℕ}
    {A B : MuVFObject M₀ S k} {g : LiftPoint[k, A.rvArity] → LiftPoint[k, B.rvArity]}
    (p : DiamondPath A B g) :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A.carrier) g) := by
  induction p with
  | refl A _ =>
    have hA := IntegrationTCVF.Section4.mixedPred_of_sorted
      IntegrationTCVF.Section4.mem_fromSorted_iff A.definable
    have hEq : MixedPred (O := O) (J := L) (P := P) S
        (I := Fin k ⊕ Fin k) (R := Fin A.rvArity ⊕ Fin A.rvArity)
        (fun v t => (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)) :=
      ((MixedPred.iInter fun i => MixedPred.eq_vf (Sum.inl i) (Sum.inr i)).and
        (MixedPred.iInter fun j => MixedPred.eq_rv (Sum.inl j) (Sum.inr j))).congr fun _ _ => by
          simp only [Prod.ext_iff, funext_iff, Function.comp_apply]
    exact (hA.comap Sum.inl Sum.inl).and hEq
  | cons _ s _ _ ih =>
    exact IntegrationTCVF.Section4.mixedPred_graph_comp s.graph (s.image.symm ▸ ih)

/-- Reindexing a diamond path's target labels preserves definability of its graph. -/
private theorem diamondPath_graph_cast {S : SortedSubstructure M₀} {k r : ℕ}
    {A B : MuVFObject M₀ S k} {g : LiftPoint[k, A.rvArity] → LiftPoint[k, B.rvArity]}
    (hB : B.rvArity = r) (p : DiamondPath A B g) :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A.carrier)
      (fun x => ((g x).1, fun j => (g x).2 (Fin.cast hB.symm j)))) := by
  subst r
  simpa using diamondPath_graph p

/-- A graph on a finite cover by diamond paths is definable on the whole source. -/
private theorem graph_of_diamond_cover {S : SortedSubstructure M₀} {k r : ℕ}
    {A : MuVFObject M₀ S k} {ι : Type} [Finite ι]
    {D : ι → Set LiftSorted[k, A.rvArity]} (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i))
    (hDA : ∀ i, D i ⊆ A.carrier) (hcover : (⋃ i, D i) = A.carrier)
    {G : LiftPoint[k, A.rvArity] → LiftPoint[k, r]}
    (hpath : ∀ i, ∃ (B : MuVFObject M₀ S k) (hB : B.rvArity = r)
      (g : LiftPoint[k, A.rvArity] → LiftPoint[k, B.rvArity]),
      DiamondPath (MuVFObject.restrict A (D i) (hD i) (hDA i)) B g ∧
      ∀ x ∈ fromSorted (D i), G x = ((g x).1, fun j => (g x).2 (Fin.cast hB.symm j))) :
    DefinableRelation M₀ S.carrier
      (fun (x : LiftSorted[k, A.rvArity]) (y : LiftSorted[k, r]) =>
        x ∈ A.carrier ∧ G (x .vf, x .rv) = (y .vf, y .rv)) := by
  let Q (i : ι) (x : LiftSorted[k, A.rvArity]) (y : LiftSorted[k, r]) :=
    x ∈ D i ∧ G (x .vf, x .rv) = (y .vf, y .rv)
  have hp (i) : DefinableRelation M₀ S.carrier (Q i) := by
    obtain ⟨B, hB, g, hp, he⟩ := hpath i
    have hgraph : MixedPred (J := L) S (GraphOn (fromSorted (D i))
        (fun x => ((g x).1, fun j => (g x).2 (Fin.cast hB.symm j)))) :=
      diamondPath_graph_cast hB hp
    apply MixedPred.to_relation
    refine hgraph.congr fun v t => ?_
    change ((_ , _) ∈ fromSorted (D i) ∧ _ = _) ↔
      ((_ , _) ∈ fromSorted (D i) ∧ _ = _)
    refine and_congr_right fun hx => ?_
    change _ = (v ∘ Sum.inr, t ∘ Sum.inr) ↔
      G (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)
    rw [he _ hx]
  have hu : DefinableRelation M₀ S.carrier (fun x y => ∃ i, Q i x y) := by
    unfold DefinableRelation at hp ⊢
    convert SortedDefinableOver.iUnion hp using 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  refine hu.congr fun x y => ?_
  rw [← hcover, Set.mem_iUnion]
  exact ⟨fun ⟨i, hx, he⟩ => ⟨⟨i, hx⟩, he⟩,
    fun ⟨⟨i, hx⟩, he⟩ => ⟨i, hx, he⟩⟩

/-- Lemma 4.24 for doubly bounded objects with nonzero carrier coordinates. The specified
morphism has a definable lift on the original carriers that factors over a finite definable
partition into differentiable diamond steps. -/
theorem MuRVObject.lemma_4_24_db_of_nonzero {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {k : ℕ} {U V : MuRVObject M₀ S k} (hU : MuRVObject.IsDoublyBounded U)
    (hV : MuRVObject.IsDoublyBounded V) (hUnz : ∀ t ∈ U.carrier, ∀ j, t j ≠ 0)
    (hVnz : ∀ t ∈ V.carrier, ∀ j, t j ≠ 0) (Φ : U.Hom V) :
    ∃ Fs : (Fin k → K) × (Fin U.arity → RV0 O) → (Fin k → K) × (Fin V.arity → RV0 O),
      BijOn Fs (fromSorted (MuRVObject.lift U).carrier) (fromSorted (MuRVObject.lift V).carrier) ∧
      (∀ x ∈ (MuRVObject.lift U).carrier, ∃ hu : x .rv ∈ U.carrier,
        (Fs (x .vf, x .rv)).2 = (Φ.toEquiv ⟨x .rv, hu⟩).val) ∧
      DefinableRelation M₀ S.carrier
        (fun (x : LiftSorted[k, U.arity]) (y : LiftSorted[k, V.arity]) =>
          x ∈ (MuRVObject.lift U).carrier ∧ Fs (x .vf, x .rv) = (y .vf, y .rv)) ∧
      ∃ (ι : Type) (_ : Finite ι)
        (D : ι → Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin U.arity))))
        (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i))
        (hDU : ∀ i, D i ⊆ (MuRVObject.lift U).carrier),
        Pairwise (Function.onFun Disjoint D) ∧ (⋃ i, D i) = (MuRVObject.lift U).carrier ∧
        ∀ i, ∃ (ℬ : MuVFObject M₀ S k) (hB : ℬ.rvArity = V.arity)
          (g : (Fin k → K) × (Fin U.arity → RV0 O) →
            (Fin k → K) × (Fin ℬ.rvArity → RV0 O)),
          DiamondPath (MuVFObject.restrict (MuRVObject.lift U) (D i) (hD i) (hDU i)) ℬ g ∧
          (∀ x ∈ fromSorted (D i), Fs x = ((g x).1, fun j => (g x).2 (Fin.cast hB.symm j))) ∧
          (fun y : (Fin k → K) × (Fin ℬ.rvArity → RV0 O) =>
              (y.1, fun j => y.2 (Fin.cast hB.symm j))) '' fromSorted ℬ.carrier =
            Fs '' fromSorted (D i) ∧
          ∀ y ∈ fromSorted ℬ.carrier, MuVFObject.formExt ℬ y =
            MuVFObject.formExt (MuRVObject.lift V) (y.1, fun j => y.2 (Fin.cast hB.symm j)) := by
  have sat : RVCountableSaturation S :=
    IntegrationTCVF.Section4.MuVFInputs.rvCountableSaturation Idim
  obtain ⟨Fs, hFs, htag, hcover⟩ :=
    IntegrationTCVF.Section4.MuRVObject.lemma_4_24_db I Idim Pin Lin laws tsmooth T separate rdi
    hU hV (rvObject_isDoublyBoundedCarrier_of_nonzero I sat U.toRVObject hU hUnz)
    (rvObject_isDoublyBoundedCarrier_of_nonzero I sat V.toRVObject hV hVnz) Φ
  refine ⟨Fs, hFs, htag, ?_, hcover⟩
  obtain ⟨ι, hι, D, hD, hDU, _, hcover, hpaths⟩ := hcover
  let _ : Finite ι := hι
  refine graph_of_diamond_cover (A := μL U) (D := D) (G := Fs) hD hDU hcover fun i => ?_
  obtain ⟨B, hB, g, hp, he, _, _⟩ := hpaths i
  exact ⟨B, hB, g, hp, he⟩

end IntegrationTCVF.Section4

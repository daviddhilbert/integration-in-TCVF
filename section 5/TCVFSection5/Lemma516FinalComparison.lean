module

public import TCVFSection5.Lemma516FinalBases
public import TCVFSection5.Lemma516PathOutputs
public import TCVFSection5.Lemma516FieldwiseComparison
public import TCVFSection5.Lemma516FinalGluing
import all TCVFSection5.Lemma516Unary
public import TCVFSection5.Lemma516FinalSameSource
public import TCVFSection5.Lemma516ProperSlice
import all TCVFSection5.BlowupCongruence
import all TCVFSection5.Lemma516FinalGluing
import all TCVFSection5.ContractionComparison
import all TCVFSection5.Lemma516UnaryComparison

/-!
# Comparison of ordinary and proper standard contractions

Compares unary heads using common prepared histories, then iterates the unary
comparison through an ordinary or proper standard contraction.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

/-! ### Fiberwise comparison over the names of common unary histories -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "W" => MixedVariables 1 Empty
local notation "FAM" => RetainedFieldFamily M₀ S
local notation "T(" q ")" => SortedStructure.termGenerated M₀ (namedTuple S (rvTupleAssignment (X := Z) q))

variable {k r s h : ℕ}

/-- For one history the descended rows inherit the pointwise common-blowup comparison. -/
theorem isp_descended_measuredFieldRow
    (Ia : ∀ a : Fin 1 → K, ContractionComparisonInputs (baseAt S a))
    (A B : FAM 1 k) (eA : Fin r ≃ A.tags) (eB : Fin s ≃ B.tags)
    (jA : A.tags) (jB : B.tags) (nzA : ∀ p ∈ A.carrier, p.2 jA ≠ 0)
    (nzB : ∀ p ∈ B.carrier, p.2 jB ≠ 0)
    (cmpField : retainedFieldwiseComparison .pseudo A B jA jB nzA nzB)
    (boundA boundB : ℕ)
    {R : SortedAssignment Z W → SortedAssignment Z (RVVariables (Fin h)) → Prop}
    (dR : DefinableRelation M₀ S.carrier R) {q : Fin h → RV0 O}
    {a : Fin 1 → K} (ha : R (fieldTupleAssignment a) (rvTupleAssignment q))
    (inc : ∀ t, (T(q)).carrier t ⊆ (baseAt S a).carrier t)
    (down : RVDefinitionsDescend (T(q)) (baseAt S a))
    (agreeA : ∀ p', R p' (rvTupleAssignment q) → RelativeRVTest.Agree
      (RetainedFieldFamily.measuredFieldRow A eA jA boundA).tests (fieldTupleAssignment a) p')
    (agreeB : ∀ p', R p' (rvTupleAssignment q) → RelativeRVTest.Agree
      (RetainedFieldFamily.measuredFieldRow B eB jB boundB).tests (fieldTupleAssignment a) p')
    (vA : (RetainedFieldFamily.measuredFieldRow A eA jA boundA).valid (fieldTupleAssignment a))
    (vB : (RetainedFieldFamily.measuredFieldRow B eB jB boundB).valid (fieldTupleAssignment a))
    (wA : ((RetainedFieldFamily.measuredFieldRow A eA jA boundA).descend dR).valid (rvTupleAssignment q))
    (wB : ((RetainedFieldFamily.measuredFieldRow B eB jB boundB).descend dR).valid (rvTupleAssignment q)) :
    Isp (((RetainedFieldFamily.measuredFieldRow A eA jA boundA).descend dR).realize (rvTupleAssignment q) wA)
      (((RetainedFieldFamily.measuredFieldRow B eB jB boundB).descend dR).realize (rvTupleAssignment q) wB) := by
  let Iₐ := (Ia a).algebra
  let FA := RetainedFieldFamily.measuredFieldRow A eA jA boundA
  let FB := RetainedFieldFamily.measuredFieldRow B eB jB boundB
  let UA := baseChangeObj inc ((FA.descend dR).realize (rvTupleAssignment q) wA)
  let UB := baseChangeObj inc ((FB.descend dR).realize (rvTupleAssignment q) wB)
  have base_id {X : MuRVObject M₀ (baseAt S a) k} :
      baseChangeObj (fun _ => Subset.rfl) X = X := by cases X; rfl
  have isoA : UA.Isomorphic (FA.realize (fieldTupleAssignment a) vA) := by
    have hi := measuredFieldRow_descend_isomorphic A eA jA boundA dR ha agreeA
      vA wA Iₐ (fun _ => Subset.rfl) inc
    exact (base_id (X := FA.realize (fieldTupleAssignment a) vA)) ▸ hi
  have isoB : UB.Isomorphic (FB.realize (fieldTupleAssignment a) vB) := by
    have hi := measuredFieldRow_descend_isomorphic B eB jB boundB dR ha agreeB
      vB wB Iₐ (fun _ => Subset.rfl) inc
    exact (base_id (X := FB.realize (fieldTupleAssignment a) vB)) ▸ hi
  have e₁ := RetainedFieldFamily.measuredFieldRow_isomorphic A eA jA nzA boundA a vA Iₐ
  have e₂ := RetainedFieldFamily.measuredFieldRow_isomorphic B eB jB nzB boundB a vB Iₐ
  have cmp : Isp UA UB := corollary_5_7 Iₐ
    (GradedScissors.lpcls_eq_of_iso (MuRVObject.isomorphic_trans' Iₐ isoA e₁)).symm
    (GradedScissors.lpcls_eq_of_iso (MuRVObject.isomorphic_trans' Iₐ isoB e₂)).symm (cmpField a r s eA eB)
  exact isp_of_rvDefinitionsDescend inc down cmp

end

/-! ### Pseudo contraction with a common preparation of the two unary families -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "W" => MixedVariables 1 Empty
local notation "R" n => RVVariables (Fin n)
local notation "FAM" => RetainedFieldFamily M₀ S
local notation "T(" q ")" => SortedStructure.termGenerated M₀ (namedTuple S (rvTupleAssignment (X := Z) q))

variable {k r s h d : ℕ}

/-- Glue local common-blowup comparisons in every degree. -/
theorem glued_isp_of_isp_fibers (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    {J : MuRVIndex S h d} {A B : RelativeMuRVObjectScheme S (R h)}
    (a : A.labels.data.degree = k) (b : B.labels.data.degree = k)
    (vA : ∀ q ∈ J.labels, A.valid (rvTupleAssignment q))
    (vB : ∀ q ∈ J.labels, B.valid (rvTupleAssignment q))
    (G : GluedMuRVObject J A) (H : GluedMuRVObject J B)
    (localIsp : ∀ q (hq : q ∈ J.labels),
      Isp (a ▸ A.realize (rvTupleAssignment q) (vA q hq)) (b ▸ B.realize (rvTupleAssignment q) (vB q hq))) :
    Isp (G.regrade a) (H.regrade b) := by
  have base (q : Fin h → RV0 O) : S.adjoinRV (range q) = T(q) :=
    sortedSubstructure_eq_of_carriers (S.adjoinRV_range q)
  let alg (q : Fin h → RV0 O) : RVAlgebraInputs (T(q)) :=
    (base q) ▸ rvAlgebraInputs_adjoinRV I Ia q
  have sat (q : Fin h → RV0 O) (n : ℕ) :
      RealizesFinitelySatisfiableTypes M₀
        (WithBase (T(q)).carrier (R n)) (BaseAssignments (T(q)).carrier (R n)) :=
    (base q) ▸ saturation_adjoinRV Ia q n
  cases k with
  | zero =>
    apply glued_isp_of_iso_cover I.algebra (I.lift.satRV h) (fun q _ => (alg q).sat) G H a b vA vB
    intro q hq
    obtain ⟨f⟩ := isp_zero_isomorphic (localIsp q hq)
    exact RelativeMuRVIsomorphismScheme.exists_of_hom (rvTupleAssignment q) (vA q hq) (vB q hq)
      a b (alg q).toRVRegularityInputs f
  | succ k =>
    apply glued_isp_of_finite_index_cover I.algebra (I.lift.satRV h) (fun q _ => (alg q).sat) G H a b
    intro q hq
    exact RelativeMuRVCommonPathScheme.exists_of_isp (rvTupleAssignment q) (alg q) (sat q)
      (vA q hq) (vB q hq) a b (localIsp q hq)

/-- Form the two terminal components using one field preparation, and compare them by gluing
the common-blowup witnesses over the prepared histories. -/
theorem exists_common_pseudo_terminal_comparison (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A B : FAM 1 k) (eA : Fin r ≃ A.tags) (eB : Fin s ≃ B.tags)
    (jA : A.tags) (jB : B.tags)
    (nzA : ∀ p ∈ A.carrier, p.2 jA ≠ 0) (nzB : ∀ p ∈ B.carrier, p.2 jB ≠ 0)
    (common : retainedFieldwiseComparison .pseudo A B jA jB nzA nzB) :
    ∃ (C : HeadContractionData A) (D : HeadContractionData B) (m n : ℕ)
      (fC : Fin m ≃ C.target.tags) (fD : Fin n ≃ D.target.tags)
      (hC : ∀ p ∈ C.target.carrier, p.2 (.inr jA) ≠ 0)
      (hD : ∀ p ∈ D.target.carrier, p.2 (.inr jB) ≠ 0),
      Isp (retainedTerminalComponent C.target fC (.inr jA) hC)
        (retainedTerminalComponent D.target fD (.inr jB) hD) := by
  let Iu := I.unaryFieldwise
  obtain ⟨boundA, vA⟩ := RetainedFieldFamily.measuredFieldRow_exists_bound A eA jA nzA (Iu.satRows k)
  obtain ⟨boundB, vB⟩ := RetainedFieldFamily.measuredFieldRow_exists_bound B eB jB nzB (Iu.satRows k)
  obtain ⟨cs, sameA, sameB, tests⟩ :=
    exists_common_measuredFieldRow_preparation I A B eA eB jA jB boundA boundB
  let f := (Fintype.equivFin (HistoryIndex cs.length)).symm
  let D₀ : Set (fieldAssignment 1 Z) := univ
  have defD₀ : SortedDefinableOver M₀ S.carrier D₀ :=
    ⟨.imp .falsum .falsum, fun _ => ⟨fun _ h => h, fun _ => mem_univ _⟩⟩
  let rel := preparedHistoryRelation O hO.out P S cs f D₀
  let defRel := preparedHistoryRelation_definable O hO.out P S cs f Iu.fieldTerms Iu.minusOne
    Iu.minusOne_realizes Iu.fieldTerms_realize defD₀
  have defIndex := preparedHistoryLabels_definable O hO.out P S cs f Iu.fieldTerms Iu.minusOne
    Iu.minusOne_realizes Iu.fieldTerms_realize defD₀
  obtain ⟨J, index, sel⟩ := preparedHistoryLabels_nonzero_index O hO.out P S cs f defIndex
  let FA := RetainedFieldFamily.measuredFieldRow A eA jA boundA
  let FB := RetainedFieldFamily.measuredFieldRow B eB jB boundB
  let GA := FA.descend defRel
  let GB := FB.descend defRel
  have validA (q) (hq : q ∈ J.labels) : GA.valid (rvTupleAssignment q) := by
    obtain ⟨p, hp⟩ := (show q ∈ {t ∈ preparedHistoryLabels O hO.out P S cs f D₀ |
      t (f.symm (lastIndex cs.length)) ≠ 0} from index ▸ hq).1
    exact FA.descend_valid defRel hp (fun p' hp' => (tests p p' (hp.2.trans hp'.2.symm)).1) (vA p)
  have validB (q) (hq : q ∈ J.labels) : GB.valid (rvTupleAssignment q) := by
    obtain ⟨p, hp⟩ := (show q ∈ {t ∈ preparedHistoryLabels O hO.out P S cs f D₀ |
      t (f.symm (lastIndex cs.length)) ≠ 0} from index ▸ hq).1
    exact FB.descend_valid defRel hp (fun p' hp' => (tests p p' (hp.2.trans hp'.2.symm)).2) (vB p)
  let G := GluedMuRVObject.ofValid validA
  let H := GluedMuRVObject.ofValid validB
  have cmp : Isp G.obj H.obj := by
    apply glued_isp_of_isp_fibers (A := GA) (B := GB) I Ia rfl rfl validA validB G H
    intro q hq
    have hq' := show q ∈ {t ∈ preparedHistoryLabels O hO.out P S cs f D₀ |
      t (f.symm (lastIndex cs.length)) ≠ 0} from index ▸ hq
    obtain ⟨x, hx, inc, down⟩ := preparedHistory_exists_field_base I (fun a => Ia a) cs f hq'.1 hq'.2
    let p : fieldAssignment 1 Z := fieldTupleAssignment (fun _ => x)
    exact isp_descended_measuredFieldRow (fun a => Ia a) A B eA eB jA jB nzA nzB common
      boundA boundB defRel hx inc down (fun p' hp' => (tests p p' (hx.2.trans hp'.2.symm)).1)
      (fun p' hp' => (tests p p' (hx.2.trans hp'.2.symm)).2) (vA p) (vB p)
      (validA q hq) (validB q hq)
  obtain ⟨hC, isoC⟩ := prepared_measuredFieldRow_isomorphic I A eA jA nzA boundA cs f
    D₀ defD₀ (fun _ _ _ => mem_univ _) sameA J index sel G
  obtain ⟨hD, isoD⟩ := prepared_measuredFieldRow_isomorphic I B eB jB nzB boundB cs f
    D₀ defD₀ (fun _ _ _ => mem_univ _) sameB J index sel H
  exact ⟨_, _, _, _, _, _, hC, hD, isp_of_relabel_equiv I.algebra I.rv_neg_one_mem
    (preparedHeadReadingOrder k) (corollary_5_7 I.algebra
      (GradedScissors.lpcls_eq_of_iso isoC) (GradedScissors.lpcls_eq_of_iso isoD) cmp)⟩

end

/-! ### The ordinary unary comparison and its iteration through a standard contraction -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

/-- Compare arbitrary pseudo heads through the two heads from a common preparation. -/
theorem unaryRetainedHeadComparison_pseudo (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a)) :
    UnaryRetainedHeadComparison .pseudo S := by
  intro k A B U V f g HA HB jA jB jU jV nzA nzB nzU nzV keepA keepB common r s eU eV
  let : Finite A.tags := A.finiteTags
  let : Finite B.tags := B.finiteTags
  obtain ⟨p, ⟨ea⟩⟩ := Finite.exists_equiv_fin A.tags
  obtain ⟨q, ⟨eb⟩⟩ := Finite.exists_equiv_fin B.tags
  obtain ⟨C, D, m, n, eC, eD, nzC, nzD, cmp⟩ :=
    exists_common_pseudo_terminal_comparison I Ia A B ea.symm eb.symm jA jB nzA nzB common
  have keepC p (_ : p ∈ A.carrier) : (C.toTagged.liftPoint p).2 (.inr jA) = p.2 jA :=
    congrFun (C.toTagged.liftPoint_tags p) jA
  have keepD p (_ : p ∈ B.carrier) : (D.toTagged.liftPoint p).2 (.inr jB) = p.2 jB :=
    congrFun (D.toTagged.liftPoint_tags p) jB
  have hA := ContractionHead.compare_unaryTerminal_same_source I Ia HA (.pseudo C.toTagged)
    ea.symm eU eC jA jU (.inr jA) nzU nzC keepA keepC
  have hB := ContractionHead.compare_unaryTerminal_same_source I Ia HB (.pseudo D.toTagged)
    eb.symm eV eD jB jV (.inr jB) nzV nzD keepB keepD
  let rel := isp_equivalence I.algebra (k + 1)
  exact rel.trans hA (rel.trans cmp (rel.symm hB))

namespace ContractionPair

/-- The ordinary pointwise comparison implies the comparison of the full measured endpoints. -/
theorem compareContractions_pseudo516 {n m l k : ℕ}
    (A : ContractionPair S n m k) (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (B : ContractionPair S n l k) (projection : Prod.fst '' A.carrier = Prod.fst '' B.carrier)
    (fibers : ∀ a ∈ Prod.fst '' A.carrier, Isp (A.fiberComponent a k) (B.fiberComponent a k))
    {σ : Equiv.Perm (Fin n)} (C : StandardContraction .pseudo A.graphFamily σ)
    (D : StandardContraction .pseudo B.graphFamily σ) :
    Isp (A.measured C) (B.measured D) := by
  have step : RetainedHeadComparison .pseudo S :=
    retainedHeadComparison_pseudo_of_unary (fun a =>
      unaryRetainedHeadComparison_pseudo (Ia a) (comparisonInputs_baseAt_append Ia a))
  exact A.compareContractions_of_headComparison B .pseudo I (fun a => Ia a)
    I.rv_neg_one_mem step projection fibers C D

end ContractionPair

end

/-! ### Valuation bounds for prepared terminal rows -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "FAM" => RetainedFieldFamily M₀ S

/-- The top component of a terminal family reads its labels from the bounded tags. -/
theorem retainedTerminalComponent_doublyBounded_of_tags {k r : ℕ} (U : FAM 0 k)
    (e : Fin r ≃ U.tags) (j : U.tags) (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0)
    (hU : IsDoublyBoundedRV O (Prod.snd '' U.carrier)) :
    (retainedTerminalComponent U e j nz).IsDoublyBounded := by
  obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedRV_iff _).mp hU
  refine component_isDoublyBounded_of_labels (retainedTerminalLe U e) k hδ (fun x l => ?_)
  have hx : (Fin.elim0, x.val ∘ e.symm) ∈ U.carrier := x.property
  exact hb (x.val ∘ e.symm) ⟨_, hx, rfl⟩ (U.select l)

namespace GluedMuRVObject

variable {k h r : ℕ}
  {A : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S 1 k}
  {e : Fin r ≃ A.tags} {j : A.tags} {bound : ℕ}
  {Q : SortedAssignment (CanonicalSort O) (MixedVariables 1 Empty) →
    SortedAssignment (CanonicalSort O) (RVVariables (Fin h)) → Prop}
  {defQ : DefinableRelation (canonicalStructure (L := L) O hO.out P) S.carrier Q}
  {J : MuRVIndex S h 1}

/-- The bounded history and old tags bound every tag and structural label of their glued row. -/
theorem fieldRow_doublyBounded (G : GluedMuRVObject J ((RetainedFieldFamily.measuredFieldRow A e j bound).descend defQ))
    (dbA : IsDoublyBoundedRV O (Prod.snd '' A.carrier)) (dbJ : IsDoublyBoundedRV O J.labels) :
    IsDoublyBoundedRV O (Prod.snd '' G.fieldRowTerminal.carrier) ∧
      IsDoublyBoundedRV O G.obj.carrier ∧ G.obj.IsDoublyBounded := by
  obtain ⟨δ, hδ, bA⟩ := (isDoublyBoundedRV_iff _).mp dbA
  obtain ⟨ε, hε, bJ⟩ := (isDoublyBoundedRV_iff _).mp dbJ
  let β := min δ ε
  have hβ : 0 < β := lt_min (zero_lt_iff.mpr hδ) (zero_lt_iff.mpr hε)
  let inBound (ν : RV0 O) : Prop := β ≤ unsignedValue O ν ∧ unsignedValue O ν ≤ β⁻¹
  have flat (x : G.obj.carrier) (i : Fin (h + r)) : inBound (G.flat x i) := by
    have hx : (Fin.elim0, G.flat x) ∈ G.fieldRowTerminal.carrier := by
      change G.flat x ∘ Fin.cast G.arity_eq ∈ G.obj.carrier
      exact (G.carrier_iff _).mpr (G.flat_mem x)
    obtain ⟨hJ, p, _, hA, _⟩ := (G.fieldRowTerminal_mem Fin.elim0 (G.flat x)).mp hx
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    cases i with
    | inl i =>
      obtain ⟨lo, hi⟩ := bJ _ hJ i
      exact ⟨(min_le_right _ _).trans lo, hi.trans (inv_anti₀ hβ (min_le_right _ _))⟩
    | inr i =>
      have hm := mem_image_of_mem Prod.snd hA
      obtain ⟨lo, hi⟩ := bA _ hm (e i)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at lo hi
      exact ⟨(min_le_left _ _).trans lo, hi.trans (inv_anti₀ hβ (min_le_left _ _))⟩
  refine ⟨(isDoublyBoundedRV_iff _).mpr ⟨β, hβ.ne', ?_⟩,
    (isDoublyBoundedRV_iff _).mpr ⟨β, hβ.ne', ?_⟩,
    doublyBounded_range_of_label_bound G.obj hβ.ne' ?_⟩
  · rintro t ⟨⟨_, t⟩, ht, rfl⟩ i
    let q : G.obj.carrier := ⟨t ∘ Fin.cast G.arity_eq, ht⟩
    have eq : G.flat q i = t i := congrArg t (Fin.ext rfl)
    change inBound (t i)
    rw [← eq]
    exact flat q i
  · intro t ht i
    exact flat ⟨t, ht⟩ (Fin.cast G.arity_eq i)
  · intro x i
    have eq := congrFun (G.fieldRow_label x) ((preparedHeadReadingOrder k).symm i)
    change G.obj.label x ((preparedHeadReadingOrder k) ((preparedHeadReadingOrder k).symm i)) =
      G.flat x (G.fieldRowSelect ((preparedHeadReadingOrder k).symm i)) at eq
    have eq' := (congrArg (G.obj.label x) ((preparedHeadReadingOrder k).apply_symm_apply i).symm).trans eq
    change inBound (G.obj.label x i)
    rw [eq']
    exact flat x (G.fieldRowSelect ((preparedHeadReadingOrder k).symm i))

end GluedMuRVObject

end

/-! ### Undo a common label reading order in proper comparisons -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- Undo the common reading order in a doubly bounded measured comparison. -/
theorem ispDb_of_relabel_equiv (I : RVAlgebraInputs S) (neg : rv O (-1) ∈ S.carrier .rv)
    {a b : ℕ} (e : Fin a ≃ Fin b) {U V : (muRVdb M₀ S).Obj a}
    (boundU : (U.1.relabel e).IsDoublyBounded) (boundV : (V.1.relabel e).IsDoublyBounded)
    (h : IspDb ⟨U.1.relabel e, boundU⟩ ⟨V.1.relabel e, boundV⟩) : IspDb U V := by
  have eq : a = b := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst b
  have iso (X : MuRVObject M₀ S a) : ((X.relabel e).relabel e.symm).Isomorphic X := by
    refine MuRVObject.isomorphic_of_reindex I.laws I.sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1 ?_ ?_
    · intro t
      funext i
      change X.label t i = X.label t (e.symm (e i))
      rw [e.symm_apply_apply]
    · intro t
      rw [residueRV_sign_one]
      exact (mul_one (X.form t)).symm
  have bound (X : (muRVdb M₀ S).Obj a) : ((X.1.relabel e).relabel e.symm).IsDoublyBounded := by
    obtain ⟨δ, hδ⟩ := X.2
    exact ⟨δ, fun x i => by simpa only [MuRVObject.relabel, relabelRVObject, Function.comp_apply, Equiv.symm_symm, e.symm_apply_apply] using hδ x i⟩
  refine corollary_5_7_db I ?_ ?_ (ispDb_relabel_perm I neg e.symm (bound U) (bound V) h)
  · exact GradedScissors.lpcls_eq_of_iso (iso U.1)
  · exact GradedScissors.lpcls_eq_of_iso (iso V.1)

/-- A simultaneous ordinary or proper comparison can be read in its original order. -/
theorem retainedRVComparison_of_relabel_equiv (I : RVAlgebraInputs S)
    (neg : rv O (-1) ∈ S.carrier .rv) {kind : SpecialKind} {a b : ℕ}
    (e : Fin a ≃ Fin b) {U V : MuRVObject M₀ S a}
    (h : retainedRVComparison kind (U.relabel e) (V.relabel e)) : retainedRVComparison kind U V := by
  cases kind with
  | pseudo => exact isp_of_relabel_equiv I neg e h
  | proper =>
    obtain ⟨bU, bV, h⟩ := h
    have bound (X : MuRVObject M₀ S a) (hX : (X.relabel e).IsDoublyBounded) : X.IsDoublyBounded := by
      obtain ⟨δ, hδ⟩ := hX
      refine ⟨δ, fun x i => ?_⟩
      simpa only [MuRVObject.relabel, relabelRVObject, Function.comp_apply, e.symm_apply_apply] using hδ x (e i)
    exact ⟨bound U bU, bound V bV, ispDb_of_relabel_equiv I neg e bU bV h⟩

end

/-! ### Compare two proper unary heads through the common field preparation -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "W" => MixedVariables 1 Empty
local notation "R" n => RVVariables (Fin n)
local notation "FAM" => RetainedFieldFamily M₀ S

variable {k r s : ℕ}

private theorem unaryTerminalFiber_empty_of_zero_label (U : FAM 0 (k + 1)) (e : Fin r ≃ U.tags)
    (j : U.tags) (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0)
    (db : IsDoublyBoundedRV O (Prod.snd '' U.carrier)) {b : Fin k → RV0 O}
    {i : Fin k} (zero : b i = 0) :
    (unaryTerminalFiber U e b j nz).carrier = ∅ := by
  obtain ⟨δ, hδ, h⟩ := (isDoublyBoundedRV_iff _).mp db
  refine eq_empty_of_forall_notMem fun t ht => ?_
  have ht' : (Fin.elim0, t ∘ e.symm) ∈ U.carrier := ht.1
  have he : (t ∘ e.symm) (U.select (Fin.castSucc i)) = 0 := (congrFun ht.2.1 i).trans zero
  have hb := (h (t ∘ e.symm) (mem_image_of_mem Prod.snd ht') (U.select (Fin.castSucc i))).1
  rw [he, map_zero] at hb
  exact hδ (le_antisymm hb zero_le)

/-- Compare an actual proper head with a chart given by the common field history. -/
theorem compare_proper_head_shared_terminal (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    {D : Set K} (T : ProperSharedUnaryHistory S D)
    {A : FAM 1 k} {U V : FAM 0 (k + 1)} {f}
    (H : ContractionHead .proper A U f)
    (a : Fin r ≃ A.tags) (eU : Fin s ≃ U.tags) (eV : Fin (T.arity + r) ≃ V.tags)
    (i : A.tags) (jU : U.tags) (jV : V.tags)
    (nzU : ∀ p ∈ U.carrier, p.2 jU ≠ 0) (nzV : ∀ p ∈ V.carrier, p.2 jV ≠ 0)
    (keepU : ∀ p ∈ A.carrier, (f p).2 jU = p.2 i)
    (dbV : IsDoublyBoundedRV O (Prod.snd '' V.carrier))
    (keepV : eV.symm jV = rvTail (a.symm i))
    (dom : ∀ p ∈ A.carrier, p.1 0 ∈ D)
    (same : ∀ x ∈ D, ∀ y ∈ D, T.history x = T.history y →
      ∀ t, ((fun _ => x), t) ∈ A.carrier ↔ ((fun _ => y), t) ∈ A.carrier)
    (car : ∀ t : Fin (T.arity + r) → RV0 O,
      (Fin.elim0, t ∘ eV.symm) ∈ V.carrier ↔ ∃ x ∈ D,
        ((fun _ => x), (t ∘ rvTail) ∘ a.symm) ∈ A.carrier ∧
        T.history x = t ∘ rvHead ∧ ∀ l, ((t ∘ rvTail) ∘ a.symm) (A.select l) ≠ 0)
    (old : ∀ l : Fin k, eV.symm (V.select l.castSucc) = rvTail (a.symm (A.select l)))
    (lead : eV.symm (V.select (Fin.last k)) = rvHead T.lead) :
    retainedRVComparison .proper (retainedTerminalComponent U eU jU nzU)
      (retainedTerminalComponent V eV jV nzV) := by
  classical
  have dbU : IsDoublyBoundedRV O (Prod.snd '' U.carrier) := by
    cases H with
    | proper H => exact H.targetProper.doublyBounded
  apply compare_unaryTerminals_of_fibers I Ia U V eU eV jU jV nzU nzV (fun _ => dbU) (fun _ => dbV)
  intro b
  let X := unaryTerminalFiber U eU b jU nzU
  let Y := unaryTerminalFiber V eV b jV nzV
  obtain ⟨hcX, bX⟩ := unaryTerminalFiber_doublyBounded U eU b jU nzU dbU
  obtain ⟨hcY, bY⟩ := unaryTerminalFiber_doublyBounded V eV b jV nzV dbV
  refine ⟨bX, bY, ?_⟩
  by_cases bnz : ∀ l, b l ≠ 0
  · obtain ⟨fBij, fGraph, fProperties⟩ := H.proper_raw_unary_fiber a eU b i jU nzU keepU
    obtain ⟨gBij, gGraph, gProperties⟩ := T.raw_terminal_fiber a eV b bnz i jV nzV keepV dom same car old lead
    obtain ⟨c, _, inc, down⟩ := exists_baseAt_rv_definition_descent Ia b
    let X' := baseChangeObj inc X
    let Y' := baseChangeObj inc Y
    have cmp : IspDb ⟨X', bX⟩ ⟨Y', bY⟩ := by
      refine compareDiamondLifts_of_common_source_translation (Ia c) hcX hcY fBij gBij
        (fGraph.mono inc) (gGraph.mono inc) ?_ (fun p hp => (fProperties p hp).2)
        (fun p hp => (gProperties p hp).2)
      intro p hp
      exact (formExt_lift_baseChange inc X _ (fBij.mapsTo hp)).trans
        (((fProperties p hp).1.trans (gProperties p hp).1.symm).trans
          (formExt_lift_baseChange inc Y _ (gBij.mapsTo hp)).symm)
    exact ispDb_of_rvDefinitionsDescend inc down cmp
  · push_neg at bnz
    obtain ⟨l, hl⟩ := bnz
    exact ⟨_, _, 0, 0, rfl, rfl, isomorphic_of_empty
      (unaryTerminalFiber_empty_of_zero_label U eU jU nzU dbU hl)
      (unaryTerminalFiber_empty_of_zero_label V eV jV nzV dbV hl)⟩

/-- Proper unary heads preserve the pointwise common annular blowup relation. -/
theorem unaryRetainedHeadComparison_proper516 (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a)) :
    UnaryRetainedHeadComparison .proper S := by
  intro k A B U V f g HA HB jA jB jU jV nzA nzB nzU nzV keepA keepB common r s eU eV
  have hA : IsProperInvariant O A.carrier := by cases HA with | proper H => exact H.sourceProper
  have hB : IsProperInvariant O B.carrier := by cases HB with | proper H => exact H.sourceProper
  let D := {x : K | (fun _ : Fin 1 => x) ∈ Prod.fst '' A.carrier ∪ Prod.fst '' B.carrier}
  obtain ⟨T, same⟩ := exists_proper_shared_unary_history I A B hA hB
  let index := T.index
  let : Finite A.tags := A.finiteTags
  let : Finite B.tags := B.finiteTags
  obtain ⟨m, ⟨eA'⟩⟩ := Finite.exists_equiv_fin A.tags
  obtain ⟨n, ⟨eB'⟩⟩ := Finite.exists_equiv_fin B.tags
  let eA := eA'.symm
  let eB := eB'.symm
  obtain ⟨boundA, vA⟩ := RetainedFieldFamily.measuredFieldRow_exists_bound A eA jA nzA (I.unaryFieldwise.satRows k)
  obtain ⟨boundB, vB⟩ := RetainedFieldFamily.measuredFieldRow_exists_bound B eB jB nzB (I.unaryFieldwise.satRows k)
  let FA := RetainedFieldFamily.measuredFieldRow A eA jA boundA
  let FB := RetainedFieldFamily.measuredFieldRow B eB jB boundB
  let GA := FA.descend T.relation_definable
  let GB := FB.descend T.relation_definable
  have scalar (a : Fin 1 → K) : (fun _ : Fin 1 => a 0) = a :=
    funext fun i => congrArg a (Fin.eq_zero i).symm
  have agreeA {q : Fin T.arity → RV0 O} {p p' : SortedAssignment Z W}
      (hp : T.relation p (rvTupleAssignment q)) (hp' : T.relation p' (rvTupleAssignment q)) :
      RelativeRVTest.Agree FA.tests p p' := by
    apply measuredFieldRow_agree_of_same_carrier
    intro t
    simpa only [scalar] using (same _ hp.1 _ hp'.1 (hp.2.trans hp'.2.symm)).1 t
  have agreeB {q : Fin T.arity → RV0 O} {p p' : SortedAssignment Z W}
      (hp : T.relation p (rvTupleAssignment q)) (hp' : T.relation p' (rvTupleAssignment q)) :
      RelativeRVTest.Agree FB.tests p p' := by
    apply measuredFieldRow_agree_of_same_carrier
    intro t
    simpa only [scalar] using (same _ hp.1 _ hp'.1 (hp.2.trans hp'.2.symm)).2 t
  have validA (q) (hq : q ∈ index.labels) : GA.valid (rvTupleAssignment q) := by
    obtain ⟨x, hx, rfl⟩ := hq
    let p : SortedAssignment Z W := fieldTupleAssignment (fun _ => x)
    have hp : T.relation p (rvTupleAssignment (T.history x)) := ⟨hx, rfl⟩
    exact FA.descend_valid T.relation_definable hp (fun _ hp' => agreeA hp hp') (vA p)
  have validB (q) (hq : q ∈ index.labels) : GB.valid (rvTupleAssignment q) := by
    obtain ⟨x, hx, rfl⟩ := hq
    let p : SortedAssignment Z W := fieldTupleAssignment (fun _ => x)
    have hp : T.relation p (rvTupleAssignment (T.history x)) := ⟨hx, rfl⟩
    exact FB.descend_valid T.relation_definable hp (fun _ hp' => agreeB hp hp') (vB p)
  let G := GluedMuRVObject.ofValid (A := GA) validA
  let H := GluedMuRVObject.ofValid (A := GB) validB
  obtain ⟨dbTA, _, dbG⟩ := G.fieldRow_doublyBounded hA.doublyBounded T.bounded
  obtain ⟨dbTB, _, dbH⟩ := H.fieldRow_doublyBounded hB.doublyBounded T.bounded
  have cmp : IspDb ⟨G.obj, dbG⟩ ⟨H.obj, dbH⟩ := by
    apply glued_ispDb_of_ispDb_fibers (A := GA) (B := GB) I Ia rfl rfl validA validB G H dbG dbH
    intro q hq
    obtain ⟨x, hx, inc, down⟩ := T.exists_field_base I (fun a => Ia a) hq
    let p : SortedAssignment Z W := fieldTupleAssignment (fun _ => x)
    exact ispDb_descended_measuredFieldRow (fun a => Ia a) A B eA eB jA jB nzA nzB common
      boundA boundB T.relation_definable hx inc down (fun _ hp => agreeA hx hp)
      (fun _ hp => agreeB hx hp) (vA p) (vB p) (validA q hq) (validB q hq)
  obtain ⟨nzTA, isoTA⟩ := G.fieldRowTerminal_isomorphic I.algebra
  obtain ⟨nzTB, isoTB⟩ := H.fieldRowTerminal_isomorphic I.algebra
  have domA (p : (Fin 1 → K) × (A.tags → RV0 O)) (hp : p ∈ A.carrier) : p.1 0 ∈ D := by
    exact Or.inl ⟨p, hp, scalar p.1 |>.symm⟩
  have domB (p : (Fin 1 → K) × (B.tags → RV0 O)) (hp : p ∈ B.carrier) : p.1 0 ∈ D := by
    exact Or.inr ⟨p, hp, scalar p.1 |>.symm⟩
  have carrier (C : FAM 1 k) {m : ℕ} (e : Fin m ≃ C.tags) (j : C.tags) (bound : ℕ)
      (G' : GluedMuRVObject index ((RetainedFieldFamily.measuredFieldRow C e j bound).descend
        T.relation_definable)) (t : Fin (T.arity + m) → RV0 O) :
      (Fin.elim0, t) ∈ G'.fieldRowTerminal.carrier ↔ ∃ x ∈ D,
        ((fun _ => x), (t ∘ rvTail) ∘ e.symm) ∈ C.carrier ∧
        T.history x = t ∘ rvHead ∧ ∀ l, ((t ∘ rvTail) ∘ e.symm) (C.select l) ≠ 0 := by
    rw [G'.fieldRowTerminal_mem]
    constructor
    · rintro ⟨_, p, hp, hc, hn⟩
      exact ⟨p .vf 0, hp.1, (by simpa only [scalar] using hc), hp.2, hn⟩
    · rintro ⟨x, hx, hc, he, hn⟩
      exact ⟨⟨x, hx, he⟩, fieldTupleAssignment (fun _ => x), ⟨hx, he⟩, hc, hn⟩
  have left := compare_proper_head_shared_terminal (V := G.fieldRowTerminal)
    I Ia T HA eA eU (Equiv.refl (Fin (T.arity + m))) jA jU (rvTail (eA.symm jA))
    nzU nzTA keepA dbTA rfl domA (fun x hx y hy he => (same x hx y hy he).1)
    (by
      intro t
      change (Fin.elim0, t) ∈ G.fieldRowTerminal.carrier ↔ _
      exact carrier A eA jA boundA G t)
    (by
      intro l
      change G.fieldRowSelect l.castSucc = _
      exact Fin.lastCases_castSucc ..)
    (by
      change G.fieldRowSelect (Fin.last k) = rvHead T.lead
      exact Fin.lastCases_last ..)
  have right := compare_proper_head_shared_terminal (V := H.fieldRowTerminal)
    I Ia T HB eB eV (Equiv.refl (Fin (T.arity + n))) jB jV (rvTail (eB.symm jB))
    nzV nzTB keepB dbTB rfl domB (fun x hx y hy he => (same x hx y hy he).2)
    (by
      intro t
      change (Fin.elim0, t) ∈ H.fieldRowTerminal.carrier ↔ _
      exact carrier B eB jB boundB H t)
    (by
      intro l
      change H.fieldRowSelect l.castSucc = _
      exact Fin.lastCases_castSucc ..)
    (by
      change H.fieldRowSelect (Fin.last k) = rvHead T.lead
      exact Fin.lastCases_last ..)
  refine ⟨left.1, right.1, ?_⟩
  have center := retainedRVComparison_of_relabel_equiv I.algebra I.rv_neg_one_mem (preparedHeadReadingOrder k)
    (kind := .proper) ⟨MuRVObject.isDoublyBounded_of_iso516 I dbG isoTA,
      MuRVObject.isDoublyBounded_of_iso516 I dbH isoTB,
      corollary_5_7_db I.algebra (U := ⟨G.obj, dbG⟩) (V := ⟨H.obj, dbH⟩)
        (GradedScissors.lpcls_eq_of_iso isoTA)
        (GradedScissors.lpcls_eq_of_iso isoTB) cmp⟩
  let rel := ispDb_equivalence516 I.algebra (k + 1)
  exact rel.trans left.2.2 (rel.trans center.2.2 (rel.symm right.2.2))

end

/-! ### Iterating the proper unary comparison through a standard contraction -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

namespace ContractionPair

/-- The pointwise annular comparisons imply a common annular blowup of the measured endpoints. -/
theorem compareContractions_proper516 {n m l k : ℕ}
    (A : ContractionPair S n m k) (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (B : ContractionPair S n l k) (projection : Prod.fst '' A.carrier = Prod.fst '' B.carrier)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    (fibers : ∀ a ∈ Prod.fst '' A.carrier,
      IspDb ⟨A.fiberComponent a k, A.proper_fiberComponent_doublyBounded a hA k⟩
        ⟨B.fiberComponent a k, B.proper_fiberComponent_doublyBounded a hB k⟩)
    {σ : Equiv.Perm (Fin n)} (C : StandardContraction .proper A.graphFamily σ)
    (D : StandardContraction .proper B.graphFamily σ) :
    IspDb (A.measuredDb C) (B.measuredDb D) := by
  have step : RetainedHeadComparison .proper S :=
    retainedHeadComparison_proper_of_unary (fun a =>
      unaryRetainedHeadComparison_proper516 (Ia a) (comparisonInputs_baseAt_append Ia a))
  obtain ⟨_, _, cmp⟩ := A.compareContractions_of_headComparison B .proper I (fun a => Ia a)
    I.rv_neg_one_mem step projection (fun a ha => ⟨_, _, fibers a ha⟩) C D
  exact cmp

end ContractionPair

end

end IntegrationTCVF.Section5

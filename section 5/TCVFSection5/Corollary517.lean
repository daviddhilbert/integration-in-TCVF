module

public import TCVFSection5.Corollary517FibersAndSlices
public import TCVFSection5.Corollary517Localization
public import TCVFSection5.Lemma516FinalComparison

/-!
# Corollary 5.17: standard contractions across a relatively unary morphism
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

variable {n m l k : ℕ}

namespace ContractionPair

variable (A : ContractionPair S n m k) {σ : Equiv.Perm (Fin n)}

private theorem retainedFormTag {kind : SpecialKind} {d : ℕ}
    {U : RetainedFieldFamily M₀ S n k} {V : RetainedFieldFamily M₀ S 0 d} {f}
    (C : ContractionRun kind U V f) (i : U.tags) (nz : ∀ p ∈ U.carrier, p.2 i ≠ 0) :
    ∃ j : V.tags, (∀ p ∈ U.carrier, (f p).2 j = p.2 i) ∧ ∀ p ∈ V.carrier, p.2 j ≠ 0 := by
  obtain ⟨old, keep⟩ := C.oldTags
  refine ⟨old i, fun p hp => congrFun (keep p hp) i, ?_⟩
  intro t ht
  rw [← C.terminal_image] at ht
  obtain ⟨p, hp, rfl⟩ := ht
  exact (congrFun (keep p hp) i).trans_ne (nz p hp)

private theorem compare_pseudo_run_endpoints (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S (n + 1) m 0) (B : ContractionPair S (n + 1) l 0)
    (σ : Equiv.Perm (Fin (n + 1))) (f : A.sharp.Hom B.sharp) (unary : IsRelativelyUnaryIn (σ 0) f)
    {d : ℕ} {X Y : RetainedFieldFamily M₀ S 0 d} {g h}
    (C : ContractionRun .pseudo (A.graphFamily.permuteVF σ) X g)
    (D : ContractionRun .pseudo (B.graphFamily.permuteVF σ) Y h) :
    ∃ (jX : X.tags) (jY : Y.tags) (nzX : ∀ p ∈ X.carrier, p.2 jX ≠ 0)
      (nzY : ∀ p ∈ Y.carrier, p.2 jY ≠ 0),
      (∀ p ∈ (A.graphFamily.permuteVF σ).carrier, (g p).2 jX = p.2 (Fin.last m)) ∧
      (∀ p ∈ (B.graphFamily.permuteVF σ).carrier, (h p).2 jY = p.2 (Fin.last l)) ∧
      retainedFieldwiseComparison .pseudo X Y jX jY nzX nzY := by
  obtain ⟨N, hN, hDim, hSlice⟩ := A.exists_orderedHeadSlice_hom B σ f unary
  let Bad {r : ℕ} (E : Set (SortedAssignment (CanonicalSort O) (MixedVariables (n + 1) (Fin r)))) :=
    {a : Fin n → K | (interior {v : Fin 1 → K | ∃ t, mixedPoint (orderedFieldLine σ a v) t ∈ E}).Nonempty}
  let F := f.toEssential
  let D₁ := Bad N
  let D₂ := Bad (A.sharp.carrier \ F.domain)
  let D₃ := Bad (B.sharp.carrier \ F.range)
  have hD₁ : (MixedPred S (I := Fin n) (R := Empty) (fun a _ => a ∈ D₁)) ∧ interior D₁ = ∅ :=
    corollary517_badTail I hN hDim σ
  have hD₂ : (MixedPred S (I := Fin n) (R := Empty) (fun a _ => a ∈ D₂)) ∧ interior D₂ = ∅ :=
    corollary517_badTail I (A.sharp.definable.inter F.domain_definable.compl) F.domain_small σ
  have hD₃ : (MixedPred S (I := Fin n) (R := Empty) (fun a _ => a ∈ D₃)) ∧ interior D₃ = ∅ :=
    corollary517_badTail I (B.sharp.definable.inter F.range_definable.compl) F.range_small σ
  let E := (D₁ ∪ D₂) ∪ D₃
  have dE : MixedPred S (I := Fin n) (R := Empty) (fun a _ => a ∈ E) := (hD₁.1.or hD₂.1).or hD₃.1
  have hE : interior E = ∅ := corollary517_interior_union I.vf.toVFDimensionInputs
    (hD₁.1.or hD₂.1) hD₃.1
    (corollary517_interior_union I.vf.toVFDimensionInputs hD₁.1 hD₂.1 hD₁.2 hD₂.2) hD₃.2
  cases C with
  | next H tailA =>
    cases D with
    | next J tailB =>
      obtain ⟨jU, keepU, nzU⟩ := H.form_ne_zero (Fin.last m) fun p hp =>
        A.graphFamily_form_ne_zero (p := (p.1 ∘ σ.symm, p.2)) hp
      obtain ⟨jV, keepV, nzV⟩ := J.form_ne_zero (Fin.last l) fun p hp =>
        B.graphFamily_form_ne_zero (p := (p.1 ∘ σ.symm, p.2)) hp
      obtain ⟨jX, keepX, nzX⟩ := retainedFormTag tailA jU nzU
      obtain ⟨jY, keepY, nzY⟩ := retainedFormTag tailB jV nzV
      refine ⟨jX, jY, nzX, nzY, ?_, ?_, ?_⟩
      · intro p hp
        exact (keepX _ (H.image_contractHead.2.subset (mem_image_of_mem _ hp))).trans (keepU p hp)
      · intro p hp
        exact (keepY _ (J.image_contractHead.2.subset (mem_image_of_mem _ hp))).trans (keepV p hp)
      · apply Corollary517.comparePseudoRuns_offThin I Ia tailA tailB dE hE jU jV jX jY nzU nzV nzX nzY keepX keepY
        intro a ha r s eU eV
        have hom := hSlice a (not_nonempty_iff_eq_empty.mp (fun h => ha (Or.inl (Or.inl h))))
          (not_nonempty_iff_eq_empty.mp (fun h => ha (Or.inl (Or.inr h))))
          (not_nonempty_iff_eq_empty.mp (fun h => ha (Or.inr h)))
        let Ia' := Ia a
        obtain ⟨CA, isoA⟩ := A.orderedHeadSlice_measured σ H a Ia'.algebra eU jU nzU keepU
        obtain ⟨CB, isoB⟩ := B.orderedHeadSlice_measured σ J a Ia'.algebra eV jV nzV keepV
        have cmp := lemma_5_15 Ia' (A.orderedHeadSlice σ a) (B.orderedHeadSlice σ a)
          (GradedScissors.lpcls_eq_of_iso (C := muVFLevels O L P (baseAt S a)) hom) CA CB
        exact corollary_5_7 Ia'.algebra (GradedScissors.lpcls_eq_of_iso isoA).symm
          (GradedScissors.lpcls_eq_of_iso isoB).symm cmp

/-- Corollary 5.17. The single relatively unary step of Definition 4.21 fixes
all j ≠ i on the essential domain. The order contracts i first, and a names the
remaining n field coordinates. -/
theorem corollary_5_17 (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S (n + 1) m 0) (B : ContractionPair S (n + 1) l 0)
    (i : Fin (n + 1)) (f : A.sharp.Hom B.sharp)
    (unary : IsRelativelyUnaryIn i f)
    (σ : Equiv.Perm (Fin (n + 1))) (first : σ 0 = i)
    (C : StandardContraction .pseudo A.graphFamily σ)
    (D : StandardContraction .pseudo B.graphFamily σ) :
    Isp (A.measured C) (B.measured D) := by
  obtain ⟨jX, jY, nzX, nzY, keepX, keepY, cmp⟩ :=
    compare_pseudo_run_endpoints I Ia A B σ f (first.symm ▸ unary) C.run D.run
  exact A.compareContractions_of_terminalComparison C B D I.algebra I.rv_neg_one_mem
    jX jY nzX nzY keepX keepY cmp

private theorem compare_proper_run_endpoints (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S (n + 1) m 0) (B : ContractionPair S (n + 1) l 0)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    (σ : Equiv.Perm (Fin (n + 1))) (f : DiamondStep A.sharp B.sharp)
    (unary : RelativelyUnaryOn (σ 0) (fromSorted A.sharp.carrier) f.map)
    {d : ℕ} {X Y : RetainedFieldFamily M₀ S 0 d} {g h}
    (C : ContractionRun .proper (A.graphFamily.permuteVF σ) X g)
    (D : ContractionRun .proper (B.graphFamily.permuteVF σ) Y h) :
    ∃ (jX : X.tags) (jY : Y.tags) (nzX : ∀ p ∈ X.carrier, p.2 jX ≠ 0)
      (nzY : ∀ p ∈ Y.carrier, p.2 jY ≠ 0),
      (∀ p ∈ (A.graphFamily.permuteVF σ).carrier, (g p).2 jX = p.2 (Fin.last m)) ∧
      (∀ p ∈ (B.graphFamily.permuteVF σ).carrier, (h p).2 jY = p.2 (Fin.last l)) ∧
      retainedFieldwiseComparison .proper X Y jX jY nzX nzY := by
  cases C with
  | next H tailA =>
    cases D with
    | next J tailB =>
      obtain ⟨jU, jV, nzU, nzV, keepU, keepV, cmp⟩ := A.compareProperHeadTargets I Ia B hA hB σ f unary H J
      have step : RetainedHeadComparison .proper S := retainedHeadComparison_proper_of_unary fun a =>
        unaryRetainedHeadComparison_proper516 (Ia a) (comparisonInputs_baseAt_append Ia a)
      obtain ⟨jX, jY, nzX, nzY, keepX, keepY, tail⟩ :=
        contractionRun_retainedFieldwiseComparison .proper step tailA tailB jU jV nzU nzV cmp
      refine ⟨jX, jY, nzX, nzY, ?_, ?_, tail⟩
      · intro p hp
        exact (keepX _ (H.image_contractHead.2.subset (mem_image_of_mem _ hp))).trans (keepU p hp)
      · intro p hp
        exact (keepY _ (J.image_contractHead.2.subset (mem_image_of_mem _ hp))).trans (keepV p hp)

/-- Corollary 5.17 for a continuous proper covariant diamond step in coordinate i. -/
theorem corollary_5_17_db (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S (n + 1) m 0) (B : ContractionPair S (n + 1) l 0)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    (i : Fin (n + 1)) (f : DiamondStep A.sharp B.sharp)
    (unary : RelativelyUnaryOn i (fromSorted A.sharp.carrier) f.map)
    (σ : Equiv.Perm (Fin (n + 1))) (first : σ 0 = i)
    (C : StandardContraction .proper A.graphFamily σ)
    (D : StandardContraction .proper B.graphFamily σ) :
    IspDb (A.measuredDb C) (B.measuredDb D) := by
  obtain ⟨jX, jY, nzX, nzY, keepX, keepY, cmp⟩ :=
    compare_proper_run_endpoints I Ia A B hA hB σ f (first.symm ▸ unary) C.run D.run
  obtain ⟨_, _, h⟩ := A.compareContractions_of_terminalComparison C B D I.algebra I.rv_neg_one_mem
    jX jY nzX nzY keepX keepY cmp
  exact h

end ContractionPair

end IntegrationTCVF.Section5

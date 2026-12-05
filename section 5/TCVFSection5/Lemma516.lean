module

public import TCVFSection5.ContractionComparison
public import TCVFSection5.Lemma515
public import TCVFSection5.Lemma516ObjectsAndApertures
public import TCVFSection5.Lemma516Slices
public import TCVFSection5.Lemma516Bookends
public import TCVFSection5.Lemma516Unary
public import TCVFSection5.Lemma516WeightsAndJacobians
public import TCVFSection5.Lemma516FieldwiseComparison
public import TCVFSection5.Lemma516FieldFixed
public import TCVFSection5.Lemma516FinalComparison
public import TCVFSection5.Lemma516ProperSlice
public import TCVFSection5.Lemma516PathGluing
public import TCVFSection5.Lemma516PathSchemes
public import TCVFSection5.Lemma516PathOutputs
public import TCVFSection5.Lemma516Terminals
public import TCVFSection5.Lemma516UnaryComparison

/-!
# Fiberwise comparison of standard contractions (Lemma 5.16)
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

private theorem empty_of_projection_eq (B : ContractionPair S n l k)
    (projection : Prod.fst '' A.carrier = Prod.fst '' B.carrier) (hA : A.carrier = ∅) :
    B.carrier = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have h := mem_image_of_mem Prod.fst hx
  rwa [← projection, hA, image_empty] at h

/-- Lemma 5.16. If over each point `a` of the common VF projection the fibers (objects of degree
`k` over `S⟨a⟩`, by the head start) have isomorphic blowups, then so do the top components of
standard contractions in the same order (the classes of Definition 5.13 for pairs). -/
theorem lemma_5_16 (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (B : ContractionPair S n l k) (projection : Prod.fst '' A.carrier = Prod.fst '' B.carrier)
    (fibers : ∀ a ∈ Prod.fst '' A.carrier, Isp (A.fiberComponent a k) (B.fiberComponent a k))
    (C : StandardContraction .pseudo A.graphFamily σ)
    (D : StandardContraction .pseudo B.graphFamily σ) :
    Isp (A.measured C) (B.measured D) := by
  by_cases hEmpty : A.carrier = ∅
  · exact ⟨_, _, 0, 0, rfl, rfl, isomorphic_of_empty
      (measured_carrier_eq_empty_of_carrier_eq_empty C hEmpty)
      (measured_carrier_eq_empty_of_carrier_eq_empty D (A.empty_of_projection_eq B projection hEmpty))⟩
  by_cases hn : n = 0
  · subst n
    exact A.compareContraction_zero C (Ia Fin.elim0) B projection fibers D
  by_cases hn₁ : n = 1 ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := hn₁
    exact lemma_5_16_unary_zero I A B projection fibers C D
  exact A.compareContractions_pseudo516 I Ia B projection fibers C D

/-- Lemma 5.16 in `μRV^db`, for proper invariant pairs and proper contractions. -/
theorem lemma_5_16_db (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (B : ContractionPair S n l k) (projection : Prod.fst '' A.carrier = Prod.fst '' B.carrier)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    (fibers : ∀ a ∈ Prod.fst '' A.carrier,
      IspDb ⟨A.fiberComponent a k, A.proper_fiberComponent_doublyBounded a hA k⟩
        ⟨B.fiberComponent a k, B.proper_fiberComponent_doublyBounded a hB k⟩)
    (C : StandardContraction .proper A.graphFamily σ)
    (D : StandardContraction .proper B.graphFamily σ) :
    IspDb (A.measuredDb C) (B.measuredDb D) := by
  by_cases hEmpty : A.carrier = ∅
  · exact ⟨_, _, 0, 0, rfl, rfl, isomorphic_of_empty
      (measured_carrier_eq_empty_of_carrier_eq_empty C hEmpty)
      (measured_carrier_eq_empty_of_carrier_eq_empty D (A.empty_of_projection_eq B projection hEmpty))⟩
  by_cases hn : n = 0
  · subst n
    exact A.compareContraction_zero_db (C := C) (Ia Fin.elim0) B projection hA hB fibers D
  by_cases hn₁ : n = 1 ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := hn₁
    exact A.lemma_5_16_db_unary_zero B I projection hA hB fibers C D
  exact A.compareContractions_proper516 I Ia B projection hA hB fibers C D

end ContractionPair

end IntegrationTCVF.Section5

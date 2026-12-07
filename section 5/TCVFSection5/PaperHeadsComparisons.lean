module

public import TCVFSection5.PaperHeadsBridge
public import TCVFSection5.Lemma516
public import TCVFSection5.Corollary517
public import TCVFSection5.Lemma524

/-! Comparison of measured contractions with fiberwise pseudo special covariant heads. -/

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

variable {n m l k : ℕ}

namespace ContractionPair

/-- In degree one, equality of the measured VF classes implies that the measured
contractions have isomorphic blowups. -/
theorem lemma_5_15_general (I : ContractionComparisonInputs S) (A : ContractionPair S 1 m 0)
    (B : ContractionPair S 1 l 0) {σ τ : Equiv.Perm (Fin 1)}
    (h : (muVFLevels O L P S).lpcls A.sharp = (muVFLevels O L P S).lpcls B.sharp)
    (C : PaperStandardContractionGeneral A.graphFamily σ)
    (D : PaperStandardContractionGeneral B.graphFamily τ) :
    Isp (A.measuredGeneral C) (B.measuredGeneral D) := by
  obtain ⟨C', hC⟩ := PaperStandardContractionGeneral.exists_measured_isomorphic I A C
  obtain ⟨D', hD⟩ := PaperStandardContractionGeneral.exists_measured_isomorphic I B D
  exact corollary_5_7 I.algebra (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) hC)
    (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) hD) (lemma_5_15 I A B h C' D')

variable (A : ContractionPair S n m k) {σ : Equiv.Perm (Fin n)}

/-- Fiberwise isomorphic blowups over the common VF projection give isomorphic blowups
of the measured contractions taken in the same order. -/
theorem lemma_5_16_general (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (B : ContractionPair S n l k) (projection : Prod.fst '' A.carrier = Prod.fst '' B.carrier)
    (fibers : ∀ a ∈ Prod.fst '' A.carrier, Isp (A.fiberComponent a k) (B.fiberComponent a k))
    (C : PaperStandardContractionGeneral A.graphFamily σ)
    (D : PaperStandardContractionGeneral B.graphFamily σ) :
    Isp (A.measuredGeneral C) (B.measuredGeneral D) := by
  obtain ⟨C', hC⟩ := PaperStandardContractionGeneral.exists_measured_isomorphic I A C
  obtain ⟨D', hD⟩ := PaperStandardContractionGeneral.exists_measured_isomorphic I B D
  exact corollary_5_7 I.algebra (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) hC)
    (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) hD)
    (A.lemma_5_16 I Ia B projection fibers C' D')

/-- A relatively unary morphism gives isomorphic blowups of the measured contractions
when its moving coordinate is contracted first. -/
theorem corollary_5_17_general (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S (n + 1) m 0) (B : ContractionPair S (n + 1) l 0)
    (i : Fin (n + 1)) (f : A.sharp.Hom B.sharp)
    (unary : IsRelativelyUnaryIn i f)
    (σ : Equiv.Perm (Fin (n + 1))) (first : σ 0 = i)
    (C : PaperStandardContractionGeneral A.graphFamily σ)
    (D : PaperStandardContractionGeneral B.graphFamily σ) :
    Isp (A.measuredGeneral C) (B.measuredGeneral D) := by
  obtain ⟨C', hC⟩ := PaperStandardContractionGeneral.exists_measured_isomorphic I A C
  obtain ⟨D', hD⟩ := PaperStandardContractionGeneral.exists_measured_isomorphic I B D
  exact corollary_5_7 I.algebra (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) hC)
    (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) hD)
    (corollary_5_17 I Ia A B i f unary σ first C' D')

/-- Exchanging the first two coordinates of the contraction order preserves the
measured endpoint up to isomorphic blowups. -/
theorem lemma_5_24_general (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (Imix : ∀ {r : ℕ} (a : Fin r → K), ChartsAtMixedBases (baseAt S a) 0)
    (A : ContractionPair S n m 0) {σ₁ σ₂ : Equiv.Perm (Fin n)} (hσ : FirstTwoSwapped σ₁ σ₂)
    (C : PaperStandardContractionGeneral A.graphFamily σ₁)
    (D : PaperStandardContractionGeneral A.graphFamily σ₂) :
    Isp (A.measuredGeneral C) (A.measuredGeneral D) := by
  obtain ⟨C', hC⟩ := PaperStandardContractionGeneral.exists_measured_isomorphic I A C
  obtain ⟨D', hD⟩ := PaperStandardContractionGeneral.exists_measured_isomorphic I A D
  exact corollary_5_7 I.algebra (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) hC)
    (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) hD) (lemma_5_24 I Ia Imix A hσ C' D')

/-- Measured contractions of the same pair with the same head start have isomorphic
blowups in arbitrary orders. -/
theorem standardContractions_isp_general (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (Imix : ∀ {r : ℕ} (a : Fin r → K), ChartsAtMixedBases (baseAt S a) 0)
    (A : ContractionPair S n m k) {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (C : PaperStandardContractionGeneral A.graphFamily σ₁)
    (D : PaperStandardContractionGeneral A.graphFamily σ₂) :
    Isp (A.measuredGeneral C) (A.measuredGeneral D) := by
  obtain ⟨C', hC⟩ := PaperStandardContractionGeneral.exists_measured_isomorphic I A C
  obtain ⟨D', hD⟩ := PaperStandardContractionGeneral.exists_measured_isomorphic I A D
  exact corollary_5_7 I.algebra (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) hC)
    (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) hD) (standardContractions_isp I Ia Imix A C' D')

end ContractionPair

end IntegrationTCVF.Section5

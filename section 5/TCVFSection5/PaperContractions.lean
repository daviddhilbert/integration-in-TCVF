module

public import TCVFSection5.PaperContractionsExistence
public import TCVFSection5.PaperContractionsIdentity
public import TCVFSection5.Lemma524

/-! Comparison of pseudo standard contractions in the paper's class. -/

public section

noncomputable section

namespace IntegrationTCVF.Section5.ContractionPair

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {n m l k : ℕ} {σ : Equiv.Perm (Fin n)}

/-- Lemma 5.15 for certified pseudo standard contractions. -/
theorem lemma_5_15_paper (I : ContractionComparisonInputs S) (A : ContractionPair S 1 m 0)
    (B : ContractionPair S 1 l 0) {σ τ : Equiv.Perm (Fin 1)}
    (h : (muVFLevels O L P S).lpcls A.sharp = (muVFLevels O L P S).lpcls B.sharp)
    (C : PaperStandardContraction A.graphFamily σ)
    (D : PaperStandardContraction B.graphFamily τ) :
    Isp (A.measured C.toStandardContraction) (B.measured D.toStandardContraction) :=
  lemma_5_15 I A B h C.toStandardContraction D.toStandardContraction

/-- Lemma 5.16 for certified pseudo standard contractions. -/
theorem lemma_5_16_paper (A : ContractionPair S n m k) (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (B : ContractionPair S n l k) (projection : Prod.fst '' A.carrier = Prod.fst '' B.carrier)
    (fibers : ∀ a ∈ Prod.fst '' A.carrier, Isp (A.fiberComponent a k) (B.fiberComponent a k))
    (C : PaperStandardContraction A.graphFamily σ)
    (D : PaperStandardContraction B.graphFamily σ) :
    Isp (A.measured C.toStandardContraction) (B.measured D.toStandardContraction) :=
  lemma_5_16 A I Ia B projection fibers C.toStandardContraction D.toStandardContraction

/-- Corollary 5.17 for certified pseudo standard contractions. -/
theorem corollary_5_17_paper (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S (n + 1) m 0) (B : ContractionPair S (n + 1) l 0)
    (i : Fin (n + 1)) (f : A.sharp.Hom B.sharp) (unary : IsRelativelyUnaryIn i f)
    (σ : Equiv.Perm (Fin (n + 1))) (first : σ 0 = i)
    (C : PaperStandardContraction A.graphFamily σ)
    (D : PaperStandardContraction B.graphFamily σ) :
    Isp (A.measured C.toStandardContraction) (B.measured D.toStandardContraction) :=
  corollary_5_17 I Ia A B i f unary σ first C.toStandardContraction D.toStandardContraction

/-- Lemma 5.24 for certified pseudo standard contractions. -/
theorem lemma_5_24_paper (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (Imix : ∀ {r : ℕ} (a : Fin r → K), ChartsAtMixedBases (baseAt S a) 0)
    (A : ContractionPair S n m 0) {σ₁ σ₂ : Equiv.Perm (Fin n)} (hσ : FirstTwoSwapped σ₁ σ₂)
    (C : PaperStandardContraction A.graphFamily σ₁)
    (D : PaperStandardContraction A.graphFamily σ₂) :
    Isp (A.measured C.toStandardContraction) (A.measured D.toStandardContraction) :=
  lemma_5_24 I Ia Imix A hσ C.toStandardContraction D.toStandardContraction

/-- The claim in Proposition 5.25 for certified pseudo standard contractions. -/
theorem standardContractions_isp_paper (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (Imix : ∀ {r : ℕ} (a : Fin r → K), ChartsAtMixedBases (baseAt S a) 0)
    (A : ContractionPair S n m k) {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (C : PaperStandardContraction A.graphFamily σ₁)
    (D : PaperStandardContraction A.graphFamily σ₂) :
    Isp (A.measured C.toStandardContraction) (A.measured D.toStandardContraction) :=
  standardContractions_isp I Ia Imix A C.toStandardContraction D.toStandardContraction

end IntegrationTCVF.Section5.ContractionPair

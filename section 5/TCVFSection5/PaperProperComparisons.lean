module

public import TCVFSection5.PaperProperLift
public import TCVFSection5.PaperIntegration
public import TCVFSection5.Prop525Converse
public import TCVFSection5.Corollary517Diamond
import all TCVFSection5.Lemma515
import TCVFSection5.Lemma514
import TCVFSection5.Lemma516
import TCVFSection5.Corollary517
import TCVFSection5.Lemma524

/-! Bounded blowup comparisons for standard contractions with fiberwise proper heads. -/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder FirstOrder.Language Set

universe u

section Comparison

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local instance paperProperComparisonsTopology : TopologicalSpace K := Preorder.topology K

variable {n m l k : ℕ}

namespace ContractionPair

/-- The endpoints of a fiberwise proper contraction and a proper contraction of the same
invariant pair have isomorphic doubly bounded blowups. -/
theorem ispDb_paper_legacy (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S n m k)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    {σ τ : Equiv.Perm (Fin n)} (C : PaperProperStandardContraction A.graphFamily σ)
    (D : StandardContraction .proper A.graphFamily τ) :
    IspDb (A.measuredPaperProperDb C) (A.measuredDb D) := by
  have hs := A.sharp_isProperInvariantObject I.covariance (hA.isProperInvariant_formGraph I.covariance)
  exact ispDb_of_diamondLiftClass_eq I Ia _ _
    ((A.diamondLiftClass_measuredPaperProperDb C I hA hs).trans
      (A.diamondLiftClass_measuredDb D I hA hs).symm)

/-- In degree one, equality of the sharp diamond classes gives isomorphic doubly bounded
blowups of the measured endpoints. -/
theorem lemma_5_15_db_paperProper (I : ContractionComparisonInputs S) (A : ContractionPair S 1 m 0)
    (B : ContractionPair S 1 l 0) {σ τ : Equiv.Perm (Fin 1)}
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    (hsA : MuVFObject.IsProperInvariantObject A.sharp) (hsB : MuVFObject.IsProperInvariantObject B.sharp)
    (h : (muVFDiamondLevels O L P S).lpcls ⟨A.sharp, hsA⟩ =
      (muVFDiamondLevels O L P S).lpcls ⟨B.sharp, hsB⟩)
    (C : PaperProperStandardContraction A.graphFamily σ)
    (D : PaperProperStandardContraction B.graphFamily τ) :
    IspDb (A.measuredPaperProperDb C) (B.measuredPaperProperDb D) := by
  have hC : IsDoublyBoundedRV O (A.measuredPaperProper C).carrier := by
    rw [A.measuredPaperProper_carrier C]
    exact C.terminal_doublyBounded
  have hD : IsDoublyBoundedRV O (B.measuredPaperProper D).carrier := by
    rw [B.measuredPaperProper_carrier D]
    exact D.terminal_doublyBounded
  have hclass := (A.diamondLiftClass_measuredPaperProperDb C I hA hsA).trans
    (h.trans (B.diamondLiftClass_measuredPaperProperDb D I hB hsB).symm)
  have hLift := (diamondLiftClass_eq I.algebra I.covariance I.vf I.preparation I.lift
    (A.measuredPaperProperDb C) hC).symm.trans
    (hclass.trans (diamondLiftClass_eq I.algebra I.covariance I.vf I.preparation I.lift
      (B.measuredPaperProperDb D) hD))
  obtain ⟨f⟩ := (muVFDiamondLevels_lpcls_eq_iff I).mp hLift
  exact compareDiamondLifts I (A.measuredPaperProperDb C) (B.measuredPaperProperDb D) hC hD f

private theorem compare_paperProper_of_legacy (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S n m k) (B : ContractionPair S n l k)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    {σ τ : Equiv.Perm (Fin n)} (C : PaperProperStandardContraction A.graphFamily σ)
    (D : PaperProperStandardContraction B.graphFamily τ)
    (compare : ∀ (C' : StandardContraction .proper A.graphFamily σ)
      (D' : StandardContraction .proper B.graphFamily τ), IspDb (A.measuredDb C') (B.measuredDb D')) :
    IspDb (A.measuredPaperProperDb C) (B.measuredPaperProperDb D) := by
  obtain ⟨C'⟩ := A.lemma_5_14 I.covariance I.preparation I.points hA σ
  obtain ⟨D'⟩ := B.lemma_5_14 I.covariance I.preparation I.points hB τ
  have E := ispDb_equivalence I.algebra (n + k)
  exact E.trans (ispDb_paper_legacy I Ia A hA C C')
    (E.trans (compare C' D') (E.symm (ispDb_paper_legacy I Ia B hB D D')))

variable (A : ContractionPair S n m k) {σ : Equiv.Perm (Fin n)}

/-- Bounded blowup equivalence on every fiber over the common VF projection gives bounded
blowup equivalence of the measured contractions taken in the same order. -/
theorem lemma_5_16_db_paperProper (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (B : ContractionPair S n l k) (projection : Prod.fst '' A.carrier = Prod.fst '' B.carrier)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    (fibers : ∀ a ∈ Prod.fst '' A.carrier,
      IspDb ⟨A.fiberComponent a k, A.proper_fiberComponent_doublyBounded a hA k⟩
        ⟨B.fiberComponent a k, B.proper_fiberComponent_doublyBounded a hB k⟩)
    (C : PaperProperStandardContraction A.graphFamily σ)
    (D : PaperProperStandardContraction B.graphFamily σ) :
    IspDb (A.measuredPaperProperDb C) (B.measuredPaperProperDb D) :=
  compare_paperProper_of_legacy I Ia A B hA hB C D (A.lemma_5_16_db I Ia B projection hA hB fibers)

/-- A relatively unary diamond step gives isomorphic doubly bounded blowups of the measured
endpoints when the moving coordinate is contracted first. -/
theorem corollary_5_17_db_paperProper (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S (n + 1) m 0) (B : ContractionPair S (n + 1) l 0)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    (i : Fin (n + 1)) (f : DiamondStep A.sharp B.sharp)
    (unary : RelativelyUnaryOn i (fromSorted A.sharp.carrier) f.map)
    (σ : Equiv.Perm (Fin (n + 1))) (first : σ 0 = i)
    (C : PaperProperStandardContraction A.graphFamily σ)
    (D : PaperProperStandardContraction B.graphFamily σ) :
    IspDb (A.measuredPaperProperDb C) (B.measuredPaperProperDb D) :=
  compare_paperProper_of_legacy I Ia A B hA hB C D
    (A.corollary_5_17_db I Ia B hA hB i f unary σ first)

/-- The bounded blowup comparison holds for a diamond morphism whose composite is relatively
unary in the first contracted coordinate. -/
theorem corollary_5_17_db_hom_paperProper (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S (n + 1) m 0) (B : ContractionPair S (n + 1) l 0)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    (i : Fin (n + 1)) (f : DiamondHom A.sharp B.sharp)
    (unary : RelativelyUnaryOn i (fromSorted A.sharp.carrier) f.map)
    (σ : Equiv.Perm (Fin (n + 1))) (first : σ 0 = i)
    (C : PaperProperStandardContraction A.graphFamily σ)
    (D : PaperProperStandardContraction B.graphFamily σ) :
    IspDb (A.measuredPaperProperDb C) (B.measuredPaperProperDb D) :=
  compare_paperProper_of_legacy I Ia A B hA hB C D
    (A.corollary_5_17_db_hom I Ia B hA hB i f unary σ first)

/-- Swapping the first two coordinates in the contraction order gives isomorphic doubly
bounded blowups of the measured endpoints. -/
theorem lemma_5_24_db_paperProper (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S n m 0)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (hσ : FirstTwoSwapped σ₁ σ₂)
    (C : PaperProperStandardContraction A.graphFamily σ₁)
    (D : PaperProperStandardContraction A.graphFamily σ₂) :
    IspDb (A.measuredPaperProperDb C) (A.measuredPaperProperDb D) :=
  compare_paperProper_of_legacy I Ia A A hA hA C D (lemma_5_24_db I Ia A hA hσ)

/-- Proper invariant pairs give measured endpoints in the same bounded blowup class in
arbitrary contraction orders with the same head start. -/
theorem standardContractions_ispDb_paperProper (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S n m k)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form) {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (C : PaperProperStandardContraction A.graphFamily σ₁)
    (D : PaperProperStandardContraction A.graphFamily σ₂) :
    IspDb (A.measuredPaperProperDb C) (A.measuredPaperProperDb D) :=
  compare_paperProper_of_legacy I Ia A A hA hA C D (standardContractions_ispDb I Ia A hA)

end ContractionPair

end Comparison


namespace TCVFModel

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {T : L.Theory} [T.IsUniversal]
  {Tv : (convexLanguage L).Theory} {powerGraph : E → L.Formula (Fin 2)}

/-- Over an admissible base, a proper head has finitely many offsets above each fixed
field tail as the source and target RV tuples vary. -/
theorem finite_offsets_paperProper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {n k : ℕ}
      {A : RetainedFieldFamily (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)
        S (n + 1) k} (H : PaperProperHead A) (b : Fin n → K),
      (Set.range (fun t : A.tags ⊕ H.target.tags → RV0 M.d.ring =>
        H.offset b (t ∘ Sum.inl) (t ∘ Sum.inr))).Finite := by
  let instField := M.d.field
  let instOrder := M.d.order
  let instRing := M.d.orderedRing
  let instStructure := M.d.languageStructure
  let instResidueStructure := M.d.residueStructure
  let instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n k A H b
  let X := M.context hS
  exact H.finite_offsets (X.base.toComparisonInputs X.cov) b

/-- The lifted contraction of a proper invariant pair over an admissible base is a diamond
morphism on the sharp carrier. -/
theorem lift_diamond_paperProper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {n m k : ℕ} (A : ContractionPair S n m k)
      {σ : Equiv.Perm (Fin n)} (C : PaperProperStandardContraction A.graphFamily σ),
      IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) A.carrier A.form →
      ∃ f : DiamondHom A.sharp (MuRVObject.lift (A.measuredPaperProper C)),
        EqOn f.map (A.sharpLiftPaperProper C) (fromSorted A.sharp.carrier) := by
  let instField := M.d.field
  let instOrder := M.d.order
  let instRing := M.d.orderedRing
  let instStructure := M.d.languageStructure
  let instResidueStructure := M.d.residueStructure
  let instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n m k A σ C hA
  exact PaperProperStandardContraction.lift_diamond A C (M.context hS).cov hA

/-- The diamond lift class of the measured contraction over an admissible base is the
diamond class of the sharp source. -/
theorem diamondLiftClass_measuredPaperProperDb (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (hS : M.IsPaperBase S) {n m k : ℕ} (A : ContractionPair S n m k)
      {σ : Equiv.Perm (Fin n)} (C : PaperProperStandardContraction A.graphFamily σ)
      (_hA : IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) A.carrier A.form)
      (hs : MuVFObject.IsProperInvariantObject A.sharp),
      diamondLiftClass (M.context hS).base.rv (M.context hS).cov (A.measuredPaperProperDb C) =
        (muVFDiamondLevels M.d.ring L M.d.rvPowers.pow S).lpcls ⟨A.sharp, hs⟩ := by
  let instField := M.d.field
  let instOrder := M.d.order
  let instRing := M.d.orderedRing
  let instStructure := M.d.languageStructure
  let instResidueStructure := M.d.residueStructure
  let instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n m k A σ C hA hs
  let X := M.context hS
  exact A.diamondLiftClass_measuredPaperProperDb C (X.base.toComparisonInputs X.cov) hA hs

/-- Two proper contractions of the same pair over an admissible base have isomorphic
bounded blowups, with fiberwise special covariant heads on one side. -/
theorem ispDb_paper_legacy (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {n m k : ℕ} (A : ContractionPair S n m k),
      IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) A.carrier A.form →
      ∀ {σ τ : Equiv.Perm (Fin n)} (C : PaperProperStandardContraction A.graphFamily σ)
        (D : StandardContraction .proper A.graphFamily τ),
        IspDb (A.measuredPaperProperDb C) (A.measuredDb D) := by
  let instField := M.d.field
  let instOrder := M.d.order
  let instRing := M.d.orderedRing
  let instStructure := M.d.languageStructure
  let instResidueStructure := M.d.residueStructure
  let instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n m k A hA σ τ C D
  let X := M.context hS
  exact ContractionPair.ispDb_paper_legacy (X.base.toComparisonInputs X.cov)
    (fun a => (X.fibers a).toComparisonInputs X.cov) A hA C D

/-- In degree one over an admissible base, equality of sharp diamond classes gives
isomorphic bounded blowups of the measured contractions. -/
theorem lemma_5_15_db_paperProper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {m l : ℕ} (A : ContractionPair S 1 m 0) (B : ContractionPair S 1 l 0)
      {σ τ : Equiv.Perm (Fin 1)},
      IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) A.carrier A.form →
      IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) B.carrier B.form →
      ∀ (hsA : MuVFObject.IsProperInvariantObject A.sharp)
        (hsB : MuVFObject.IsProperInvariantObject B.sharp),
        (muVFDiamondLevels M.d.ring L M.d.rvPowers.pow S).lpcls ⟨A.sharp, hsA⟩ =
          (muVFDiamondLevels M.d.ring L M.d.rvPowers.pow S).lpcls ⟨B.sharp, hsB⟩ →
        ∀ (C : PaperProperStandardContraction A.graphFamily σ)
          (D : PaperProperStandardContraction B.graphFamily τ),
          IspDb (A.measuredPaperProperDb C) (B.measuredPaperProperDb D) := by
  let instField := M.d.field
  let instOrder := M.d.order
  let instRing := M.d.orderedRing
  let instStructure := M.d.languageStructure
  let instResidueStructure := M.d.residueStructure
  let instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS m l A B σ τ hA hB hsA hsB h C D
  let X := M.context hS
  exact ContractionPair.lemma_5_15_db_paperProper (X.base.toComparisonInputs X.cov)
    A B hA hB hsA hsB h C D

/-- Over an admissible base, isomorphic bounded blowups on every fiber of the common
field projection give isomorphic bounded blowups of the measured contractions in the same order. -/
theorem lemma_5_16_db_paperProper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {n m l k : ℕ} (A : ContractionPair S n m k) (B : ContractionPair S n l k)
      {σ : Equiv.Perm (Fin n)},
      Prod.fst '' A.carrier = Prod.fst '' B.carrier →
      ∀ (hA : IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) A.carrier A.form)
        (hB : IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) B.carrier B.form),
        (∀ a ∈ Prod.fst '' A.carrier,
          IspDb ⟨A.fiberComponent a k, A.proper_fiberComponent_doublyBounded a hA k⟩
            ⟨B.fiberComponent a k, B.proper_fiberComponent_doublyBounded a hB k⟩) →
        ∀ (C : PaperProperStandardContraction A.graphFamily σ)
          (D : PaperProperStandardContraction B.graphFamily σ),
          IspDb (A.measuredPaperProperDb C) (B.measuredPaperProperDb D) := by
  let instField := M.d.field
  let instOrder := M.d.order
  let instRing := M.d.orderedRing
  let instStructure := M.d.languageStructure
  let instResidueStructure := M.d.residueStructure
  let instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n m l k A B σ projection hA hB fibers C D
  let X := M.context hS
  exact A.lemma_5_16_db_paperProper (X.base.toComparisonInputs X.cov)
    (fun a => (X.fibers a).toComparisonInputs X.cov) B projection hA hB fibers C D

/-- Over an admissible base, a relatively unary diamond step gives isomorphic bounded
blowups of the measured contractions when its moving coordinate is contracted first. -/
theorem corollary_5_17_db_paperProper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {n m l : ℕ} (A : ContractionPair S (n + 1) m 0)
      (B : ContractionPair S (n + 1) l 0),
      IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) A.carrier A.form →
      IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) B.carrier B.form →
      ∀ (i : Fin (n + 1)) (f : DiamondStep A.sharp B.sharp),
        RelativelyUnaryOn i (fromSorted A.sharp.carrier) f.map →
        ∀ (σ : Equiv.Perm (Fin (n + 1))), σ 0 = i →
        ∀ (C : PaperProperStandardContraction A.graphFamily σ)
          (D : PaperProperStandardContraction B.graphFamily σ),
          IspDb (A.measuredPaperProperDb C) (B.measuredPaperProperDb D) := by
  let instField := M.d.field
  let instOrder := M.d.order
  let instRing := M.d.orderedRing
  let instStructure := M.d.languageStructure
  let instResidueStructure := M.d.residueStructure
  let instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n m l A B hA hB i f unary σ first C D
  let X := M.context hS
  exact ContractionPair.corollary_5_17_db_paperProper (X.base.toComparisonInputs X.cov)
    (fun a => (X.fibers a).toComparisonInputs X.cov) A B hA hB i f unary σ first C D

/-- Over an admissible base, a diamond morphism relatively unary in its composite gives
isomorphic bounded blowups when the moving coordinate is contracted first. -/
theorem corollary_5_17_db_hom_paperProper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {n m l : ℕ} (A : ContractionPair S (n + 1) m 0)
      (B : ContractionPair S (n + 1) l 0),
      IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) A.carrier A.form →
      IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) B.carrier B.form →
      ∀ (i : Fin (n + 1)) (f : DiamondHom A.sharp B.sharp),
        RelativelyUnaryOn i (fromSorted A.sharp.carrier) f.map →
        ∀ (σ : Equiv.Perm (Fin (n + 1))), σ 0 = i →
        ∀ (C : PaperProperStandardContraction A.graphFamily σ)
          (D : PaperProperStandardContraction B.graphFamily σ),
          IspDb (A.measuredPaperProperDb C) (B.measuredPaperProperDb D) := by
  let instField := M.d.field
  let instOrder := M.d.order
  let instRing := M.d.orderedRing
  let instStructure := M.d.languageStructure
  let instResidueStructure := M.d.residueStructure
  let instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n m l A B hA hB i f unary σ first C D
  let X := M.context hS
  exact ContractionPair.corollary_5_17_db_hom_paperProper (X.base.toComparisonInputs X.cov)
    (fun a => (X.fibers a).toComparisonInputs X.cov) A B hA hB i f unary σ first C D

/-- Over an admissible base, exchanging the first two field coordinates of the contraction
order preserves the measured endpoint up to isomorphic bounded blowups. -/
theorem lemma_5_24_db_paperProper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {n m : ℕ} (A : ContractionPair S n m 0),
      IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) A.carrier A.form →
      ∀ {σ₁ σ₂ : Equiv.Perm (Fin n)}, ContractionPair.FirstTwoSwapped σ₁ σ₂ →
        ∀ (C : PaperProperStandardContraction A.graphFamily σ₁)
          (D : PaperProperStandardContraction A.graphFamily σ₂),
          IspDb (A.measuredPaperProperDb C) (A.measuredPaperProperDb D) := by
  let instField := M.d.field
  let instOrder := M.d.order
  let instRing := M.d.orderedRing
  let instStructure := M.d.languageStructure
  let instResidueStructure := M.d.residueStructure
  let instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n m A hA σ₁ σ₂ hσ C D
  let X := M.context hS
  exact ContractionPair.lemma_5_24_db_paperProper (X.base.toComparisonInputs X.cov)
    (fun a => (X.fibers a).toComparisonInputs X.cov) A hA hσ C D

/-- Over an admissible base, all proper contractions of the same pair with a fixed head start
have isomorphic bounded blowups in arbitrary orders. -/
theorem standardContractions_ispDb_paperProper (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {n m k : ℕ} (A : ContractionPair S n m k),
      IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) A.carrier A.form →
      ∀ {σ₁ σ₂ : Equiv.Perm (Fin n)} (C : PaperProperStandardContraction A.graphFamily σ₁)
        (D : PaperProperStandardContraction A.graphFamily σ₂),
        IspDb (A.measuredPaperProperDb C) (A.measuredPaperProperDb D) := by
  let instField := M.d.field
  let instOrder := M.d.order
  let instRing := M.d.orderedRing
  let instStructure := M.d.languageStructure
  let instResidueStructure := M.d.residueStructure
  let instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n m k A hA σ₁ σ₂ C D
  let X := M.context hS
  exact ContractionPair.standardContractions_ispDb_paperProper (X.base.toComparisonInputs X.cov)
    (fun a => (X.fibers a).toComparisonInputs X.cov) A hA C D

end TCVFModel

end IntegrationTCVF.Section5

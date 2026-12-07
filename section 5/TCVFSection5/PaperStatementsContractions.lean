module

public import TCVFSection5.PaperStatements
public import TCVFSection5.PaperHeads
public import TCVFSection5.PaperHeadsCertified
public import TCVFSection5.PaperHeadsComparisons
public import TCVFSection5.Lemma521Certified
public import TCVFSection5.Lemma522Certified
public import TCVFSection5.Lemma523Certified
public import TCVFSection5.PaperProperHeads
public import TCVFSection5.PaperProperLift
public import TCVFSection5.PaperProperComparisons
public import TCVFSection5.PaperProperCounterexample
public import TCVFSection5.Lemma514Certified
public import TCVFSection5.Lemma521ProperCertified
public import TCVFSection5.Lemma522ProperCertified
public import TCVFSection5.Lemma523ProperCertified

/-!
# Standard contractions in the paper's form

**Definition 5.13** (pseudo kind) is encoded by `PaperPseudoHead`, `PaperPseudoRun` and
`PaperStandardContractionGeneral` (`PaperHeads`), with the measured endpoint
`ContractionPair.measuredGeneral`. A head fixes the other field coordinates and all old `RV`
coordinates, appends new `RV` coordinates, has a graph definable over `S`, and on every fiber over
the other field coordinates and all old `RV` coordinates (`paperFiberSource`) has a pseudo special
covariant lift after initial regularization (`PaperPseudoFiberSpecial`). The lift is over the base
naming the fixed coordinates (`paperMixedBase`), with a length that may depend on the fiber. Its
occurring `RV` labels are coded injectively and definably into the target tags. The head image is
the full `RV`-pullback over the contracted family. The finiteness of the fibers of the
contracted family over its selected coordinates, which the paper derives, is recorded in its
`RetainedFieldFamily` and derived in `PaperPseudoHead.target_finite_of_raw`.

The universal statements below range over all such contractions. They follow from the
statements for the encoded contractions through
`PaperStandardContractionGeneral.exists_measured_isomorphic` (`PaperHeadsBridge`). The
certified contractions of the existence statements (`PaperStandardContraction`) are paper
contractions with the same terminal and composite (`PaperStandardContraction.toGeneral`,
`ContractionPair.measuredGeneral_toGeneral`).

For a proper invariant pair, **Definition 5.13** is encoded by `PaperProperHead`,
`PaperProperRun` and `PaperProperStandardContraction` (`PaperProperHeads`), with the measured
component `ContractionPair.measuredPaperProperDb` in `μRV^db`. The head is continuous and proper
covariant. On each pinned fiber, `PaperUnarySpecial` allows a pseudo lift after initial
regularization or a proper descending chain. A proper chain can be put in alternating form
after initial regularization on its domain (`IsDescendingSpecialOfLength.exists_liftedChain`).
With a preparation partition, that domain is the prepared fiber. A proper paper contraction
need not have an encoded proper contraction with an isomorphic measured component
(`paperProper_twoDisc_counterexample`), so the proper statements are transferred through the
diamond lift: the lift of the measured component of every proper paper contraction is related
to the sharp source by a diamond morphism (`PaperProperStandardContraction.lift_diamond`,
`diamondLiftClass_measuredPaperProperDb`), and Proposition 5.25 gives `μD_sp` with any encoded
proper contraction (`ispDb_paper_legacy`).
-/

public section

noncomputable section

set_option linter.style.haveILetI false

namespace IntegrationTCVF.Section5.Paper

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 IntegrationTCVF.Section5 FirstOrder FirstOrder.Language Set

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)} {T : L.Theory}
  [T.IsUniversal] {Tv : (convexLanguage L).Theory}

/-- **Lemma 5.15**: if two pairs with one field coordinate have equal classes in `K₊ μVF[1]`,
then any of their standard contractions are related by `μI_sp`. -/
theorem lemma_5_15 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)},
      M.IsPaperBase S → ∀ {m l : ℕ} (A : ContractionPair S 1 m 0) (B : ContractionPair S 1 l 0)
      {σ τ : Equiv.Perm (Fin 1)},
      (muVFLevels M.d.ring L M.d.rvPowers.pow S).lpcls A.sharp =
        (muVFLevels M.d.ring L M.d.rvPowers.pow S).lpcls B.sharp →
      ∀ (C : PaperStandardContractionGeneral A.graphFamily σ)
        (D : PaperStandardContractionGeneral B.graphFamily τ),
        Isp (A.measuredGeneral C) (B.measuredGeneral D) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS m l A B σ τ h C D
  let X := M.context hS
  exact ContractionPair.lemma_5_15_general (X.base.toComparisonInputs X.cov) A B h C D

/-- **Lemma 5.16**: if the pairs have the same projection to the field coordinates and, over
every point `a` of it, their fibers are related by `μI_sp` over `S⟨a⟩`, then any of their
standard contractions in a common order with head start `k` are related by `μI_sp`. -/
theorem lemma_5_16 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)},
      M.IsPaperBase S → ∀ {n m l k : ℕ} (A : ContractionPair S n m k) (B : ContractionPair S n l k)
      {σ : Equiv.Perm (Fin n)},
      Prod.fst '' A.carrier = Prod.fst '' B.carrier →
      (∀ a ∈ Prod.fst '' A.carrier, Isp (A.fiberComponent a k) (B.fiberComponent a k)) →
      ∀ (C : PaperStandardContractionGeneral A.graphFamily σ)
        (D : PaperStandardContractionGeneral B.graphFamily σ),
        Isp (A.measuredGeneral C) (B.measuredGeneral D) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n m l k A B σ hproj hfib C D
  let X := M.context hS
  exact A.lemma_5_16_general (X.base.toComparisonInputs X.cov)
    (fun a => (X.fibers a).toComparisonInputs X.cov) B hproj hfib C D

/-- **Corollary 5.17**: a morphism of `μVF[n]` relatively unary in the `i`-th field coordinate
relates any standard contractions, in an order contracting the `i`-th coordinate first, by
`μI_sp`. -/
theorem corollary_5_17 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)},
      M.IsPaperBase S → ∀ {n m l : ℕ} (A : ContractionPair S (n + 1) m 0)
      (B : ContractionPair S (n + 1) l 0) (i : Fin (n + 1)) (f : A.sharp.Hom B.sharp),
      IsRelativelyUnaryIn i f → ∀ (σ : Equiv.Perm (Fin (n + 1))), σ 0 = i →
      ∀ (C : PaperStandardContractionGeneral A.graphFamily σ)
        (D : PaperStandardContractionGeneral B.graphFamily σ),
        Isp (A.measuredGeneral C) (B.measuredGeneral D) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n m l A B i f unary σ first C D
  let X := M.context hS
  exact ContractionPair.corollary_5_17_general (X.base.toComparisonInputs X.cov)
    (fun a => (X.fibers a).toComparisonInputs X.cov) A B i f unary σ first C D

/-- **Lemma 5.24**: standard contractions in two orders that differ by exchanging the first
two coordinates are related by `μI_sp`; more generally, any two standard contractions of a pair
with the same head start are. -/
theorem lemma_5_24 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)},
      M.IsPaperBase S → ∀ {n m k : ℕ} (A : ContractionPair S n m k) {σ₁ σ₂ : Equiv.Perm (Fin n)}
      (C : PaperStandardContractionGeneral A.graphFamily σ₁)
      (D : PaperStandardContractionGeneral A.graphFamily σ₂),
        Isp (A.measuredGeneral C) (A.measuredGeneral D) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n m k A σ₁ σ₂ C D
  let X := M.context hS
  exact A.standardContractions_isp_general (X.base.toComparisonInputs X.cov)
    (fun a => (X.fibers a).toComparisonInputs X.cov) (fun a => (X.fibers a).mixedCharts) C D

/-- **Lemma 5.21**, pseudo case. A pair with two field coordinates admits a standard contraction
whose unary head fibers are regularized before lifting pseudo special covariant chains. Its
terminal plane fibers are `2`-cells over the base with the terminal tags adjoined. -/
alias lemma_5_21 := IntegrationTCVF.Section5.TCVFModel.lemma_5_21_paper

/-- **Lemma 5.22**: for a pair in two field coordinates whose plane fibers over the `RV` tags are
`2`-cells and whose volume form is constant, there are certified standard contractions in the orders
`12` and `21` whose measured components have equal classes in `K₊ μRV[2]`. -/
alias lemma_5_22 := IntegrationTCVF.Section5.TCVFModel.lemma_5_22_paper

/-- **Lemma 5.22** for a volume form that depends only on the `RV` tags. -/
alias lemma_5_22_tag_form := IntegrationTCVF.Section5.TCVFModel.lemma_5_22_tag_form_paper

/-- **Lemma 5.23**: every pair in two field coordinates has a morphism, relatively unary in each
field coordinate and fixing both field coordinates on its essential domain, to a pair with certified
standard contractions in the two orders whose measured components have equal classes in
`K₊ μRV[2]`. -/
alias lemma_5_23 := IntegrationTCVF.Section5.TCVFModel.lemma_5_23_paper

/-- **Lemma 5.15**, proper version, for all proper paper contractions. -/
alias lemma_5_15_db := IntegrationTCVF.Section5.TCVFModel.lemma_5_15_db_paperProper

/-- **Lemma 5.16**, proper version, for all proper paper contractions. -/
alias lemma_5_16_db := IntegrationTCVF.Section5.TCVFModel.lemma_5_16_db_paperProper

/-- **Corollary 5.17**, proper version, for a relatively unary diamond step. -/
alias corollary_5_17_db := IntegrationTCVF.Section5.TCVFModel.corollary_5_17_db_paperProper

/-- **Corollary 5.17**, proper version, for a diamond morphism whose composite is relatively
unary. -/
alias corollary_5_17_db_hom := IntegrationTCVF.Section5.TCVFModel.corollary_5_17_db_hom_paperProper

/-- **Lemma 5.24**, proper version, for all proper paper contractions in two orders exchanging
the first two coordinates. -/
alias lemma_5_24_db := IntegrationTCVF.Section5.TCVFModel.lemma_5_24_db_paperProper

/-- **Lemma 5.24**, proper version, for all proper paper contractions in any two orders. -/
alias standardContractions_ispDb := IntegrationTCVF.Section5.TCVFModel.standardContractions_ispDb_paperProper

/-- **Lemma 5.14**: a proper invariant pair admits, in every order, a proper standard contraction
of its form graph in the sense of Definition 5.13 whose heads have proper special covariant chains
on every fiber (`PaperProperRun.IsProperFibered`). -/
alias lemma_5_14_paper := IntegrationTCVF.Section5.TCVFModel.lemma_5_14_paper

/-- **Lemma 5.21**, proper case: a proper invariant pair in two field coordinates whose field
coordinates are doubly bounded admits a proper standard contraction, with proper special covariant
chains on every fiber, whose terminal plane fibers are `2`-cells. -/
alias lemma_5_21_proper := IntegrationTCVF.Section5.TCVFModel.lemma_5_21_proper_paper

/-- **Lemma 5.22**, proper case: for a proper invariant pair whose plane fibers are `2`-cells and
whose form is constant, the two orders have proper standard contractions with proper chains on
every fiber whose measured components have equal classes in `K₊ μRV^db[2]`. -/
alias lemma_5_22_proper := IntegrationTCVF.Section5.TCVFModel.lemma_5_22_proper_paper

/-- **Lemma 5.22**, proper case, for a form that depends only on the `RV` tags. -/
alias lemma_5_22_proper_tag_form := IntegrationTCVF.Section5.TCVFModel.lemma_5_22_proper_tag_form_paper

/-- **Lemma 5.23**, proper case: a proper invariant pair with doubly bounded field coordinates has
a diamond step, relatively unary in both coordinates, to a pair whose two orders have proper
standard contractions with proper chains on every fiber and equal classes in `K₊ μRV^db[2]`. -/
alias lemma_5_23_proper := IntegrationTCVF.Section5.TCVFModel.lemma_5_23_proper_paper

end IntegrationTCVF.Section5.Paper

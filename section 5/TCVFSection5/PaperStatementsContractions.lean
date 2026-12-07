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
existence statements obtain fiberwise contractions from certified heads through
`PaperStandardContraction.toGeneral`. This preserves the terminal object, composite, and
measured endpoint (`ContractionPair.measuredGeneral_toGeneral`).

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

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 IntegrationTCVF.Section5 FirstOrder FirstOrder.Language Set

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E]
  {K : Type u} {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)} {T : L.Theory}
  [T.IsUniversal] {Tv : (convexLanguage L).Theory}

section

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] [L.Structure K] [L.Structure (Residue O)]
  {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "Fam" => RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I

/-- **Lemma 5.21**. The plane fiber over a numbered terminal RV tuple is its inverse image
projected onto the two field coordinates. -/
@[expose] def PaperStandardContractionGeneral.planeFiber {k : ℕ} {A : Fam 2 k}
    {σ : Equiv.Perm (Fin 2)} (C : PaperStandardContractionGeneral A σ)
    (s : Fin C.arity → RV0 O) : Set (K × K) :=
  {z | ∃ t, (![z.1, z.2], t) ∈ A.carrier ∧ C.contract (![z.1, z.2], t) = s}

/-- **Remark after Lemma 5.21**. At the indicated stage of a pseudo run the two-head map
has two-cell fibers over the complementary field coordinates and accumulated tags. -/
inductive PaperPseudoRun.HasTwoCellFibersAt :
    ℕ → {v k d : ℕ} → {A : Fam v k} → {T : Fam 0 d} →
      {f : Pt v A.tags → Pt v T.tags} → PaperPseudoRun A T f → Prop
  | here {n k d : ℕ} {A : Fam (n + 2) k} {T : Fam 0 d}
      (first : PaperPseudoHead A) (second : PaperPseudoHead first.target)
      (cells : TwoHeadCellFibers first.lift second.lift)
      {h : Pt n second.target.tags → Pt n T.tags} (tail : PaperPseudoRun second.target T h) :
      HasTwoCellFibersAt 0 (.next first (.next second tail))
  | next {j v k d : ℕ} {A : Fam (v + 1) k} {T : Fam 0 d}
      (head : PaperPseudoHead A)
      {g : Pt v head.target.tags → Pt v T.tags} {tail : PaperPseudoRun head.target T g}
      (cells : HasTwoCellFibersAt j tail) : HasTwoCellFibersAt (j + 1) (.next head tail)

/-- **Lemma 5.22**. The two planar orders admit pseudo standard contractions with the
same measured degree-two class. -/
@[expose] def ContractionPair.HasEqualMeasuredOrdersGeneral {m : ℕ} (A : ContractionPair S 2 m 0) : Prop :=
  ∃ (C : PaperStandardContractionGeneral A.graphFamily order12)
    (D : PaperStandardContractionGeneral A.graphFamily order21),
    (muRV (canonicalStructure (L := L) O hO.out P) S).lpcls (A.measuredGeneral C) =
      (muRV (canonicalStructure (L := L) O hO.out P) S).lpcls (A.measuredGeneral D)

end

/-- **Lemma 5.21**. The terminal RV object is preserved when the certified heads are
read on their mixed fibers. -/
theorem PaperStandardContraction.terminalObject_toGeneral (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field; letI _instOrder := M.d.order; letI _instOrderedRing := M.d.orderedRing
    letI _instLanguage := M.d.languageStructure; letI _instResidue := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (hS : M.IsPaperBase S) {n k : ℕ} {σ : Equiv.Perm (Fin n)}
      {A : RetainedFieldFamily (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S n k}
      (C : PaperStandardContraction A σ),
      (C.toGeneral M hS).terminalObject = C.val.terminalObject := by
  letI instField := M.d.field; letI instOrder := M.d.order; letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure; letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intros
  rfl

/-- **Lemma 5.21**. The fiberwise presentation preserves every terminal plane fiber. -/
theorem PaperStandardContraction.planeFiber_toGeneral (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field; letI _instOrder := M.d.order; letI _instOrderedRing := M.d.orderedRing
    letI _instLanguage := M.d.languageStructure; letI _instResidue := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (hS : M.IsPaperBase S) {k : ℕ} {σ : Equiv.Perm (Fin 2)}
      {A : RetainedFieldFamily (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S 2 k}
      (C : PaperStandardContraction A σ),
      ∀ s : Fin C.val.arity → RV0 M.d.ring, (C.toGeneral M hS).planeFiber s = C.val.planeFiber s := by
  letI instField := M.d.field; letI instOrder := M.d.order; letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure; letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intros
  rfl

private theorem PaperContractionRun.HasTwoCellFibersAt.toPaperPseudoRun
    (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field; letI _instOrder := M.d.order; letI _instOrderedRing := M.d.orderedRing
    letI _instLanguage := M.d.languageStructure; letI _instResidue := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    let X := canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow
    ∀ {S : SortedSubstructure X} (hS : M.IsPaperBase S) {j v k d : ℕ}
      {A : RetainedFieldFamily X S v k} {T : RetainedFieldFamily X S 0 d}
      {f : PreparationPoint M.d.ring (Fin v) A.tags → PreparationPoint M.d.ring (Fin v) T.tags}
      {run : PaperContractionRun A T f}, run.HasTwoCellFibersAt j →
      (run.toPaperPseudoRun M hS).HasTwoCellFibersAt j := by
  letI instField := M.d.field; letI instOrder := M.d.order; letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure; letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro X S hS j v k d A T f run cells
  induction cells with
  | here first second cells tail =>
    exact .here (first.toPaperPseudoHead M hS) (second.toPaperPseudoHead M hS) cells
      (tail.toPaperPseudoRun M hS)
  | next head _ ih => exact .next (head.toPaperPseudoHead M hS) ih

private theorem ContractionPair.HasEqualMeasuredOrdersPaper.toGeneral
    (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field; letI _instOrder := M.d.order; letI _instOrderedRing := M.d.orderedRing
    letI _instLanguage := M.d.languageStructure; letI _instResidue := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {m : ℕ} {A : ContractionPair S 2 m 0},
      A.HasEqualMeasuredOrdersPaper → A.HasEqualMeasuredOrdersGeneral := by
  letI instField := M.d.field; letI instOrder := M.d.order; letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure; letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS m A h
  obtain ⟨C, D, hCD⟩ := h
  refine ⟨C.toGeneral M hS, D.toGeneral M hS, ?_⟩
  rw [ContractionPair.measuredGeneral_toGeneral M hS A C,
    ContractionPair.measuredGeneral_toGeneral M hS A D]
  exact hCD

end IntegrationTCVF.Section5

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

/-- **Lemma 5.21**. A planar pair admits a pseudo standard contraction whose fibers over
terminal RV tuples are two-cells over the base with the terminal tags adjoined. -/
theorem lemma_5_21 (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field; letI _instOrder := M.d.order; letI _instOrderedRing := M.d.orderedRing
    letI _instLanguage := M.d.languageStructure; letI _instResidue := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {m : ℕ} (A : ContractionPair S 2 m 0),
      ∃ (σ : Equiv.Perm (Fin 2)) (C : PaperStandardContractionGeneral A.graphFamily σ),
        ∀ s ∈ C.terminalObject.carrier, IsTwoCell (S.adjoinRV (range s)) (C.planeFiber s) := by
  letI instField := M.d.field; letI instOrder := M.d.order; letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure; letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS m A
  obtain ⟨σ, C, cells⟩ := M.lemma_5_21_paper hS A
  refine ⟨σ, C.toGeneral M hS, fun s hs => ?_⟩
  have hcell := cells s (show s ∈ C.val.terminalObject.carrier from hs)
  exact (PaperStandardContraction.planeFiber_toGeneral M hS C s).symm ▸ hcell

/-- **Remark after Lemma 5.21**. A pseudo standard contraction can make the fibers of
two consecutive heads at any designated stage two-cells over the pinned base. -/
theorem remark_5_21 (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field; letI _instOrder := M.d.order; letI _instOrderedRing := M.d.orderedRing
    letI _instLanguage := M.d.languageStructure; letI _instResidue := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {n m : ℕ} (before : ℕ) (A : ContractionPair S (n + 2 + before) m 0),
      ∃ (σ : Equiv.Perm (Fin (n + 2 + before)))
        (C : PaperStandardContractionGeneral A.graphFamily σ),
        C.run.HasTwoCellFibersAt before := by
  letI instField := M.d.field; letI instOrder := M.d.order; letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure; letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n m before A
  obtain ⟨σ, C, cells⟩ := M.remark_5_21_paper_hasTwoCellFibersAt hS before A
  exact ⟨σ, C.toGeneral M hS, cells.toPaperPseudoRun M hS⟩

/-- **Lemma 5.22**. Both planar contraction orders for a two-cell family with constant
volume form admit pseudo standard contractions with the same measured class in `K₊ μRV[2]`. -/
theorem lemma_5_22 (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field; letI _instOrder := M.d.order; letI _instOrderedRing := M.d.orderedRing
    letI _instLanguage := M.d.languageStructure; letI _instResidue := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {m : ℕ} (A : ContractionPair S 2 m 0),
      IsTwoCellFamily S A.planeFamily →
      (∃ w, ∀ p ∈ A.carrier, A.form p = w) → A.HasEqualMeasuredOrdersGeneral := by
  letI instField := M.d.field; letI instOrder := M.d.order; letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure; letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS m A cell constant
  exact (M.lemma_5_22_paper hS A cell constant).toGeneral M hS

/-- **Lemma 5.22**. Both planar contraction orders for a two-cell family with a form
depending only on its RV tags have the same measured class for suitable pseudo contractions. -/
theorem lemma_5_22_tag_form (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field; letI _instOrder := M.d.order; letI _instOrderedRing := M.d.orderedRing
    letI _instLanguage := M.d.languageStructure; letI _instResidue := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {m : ℕ} (A : ContractionPair S 2 m 0),
      IsTwoCellFamily S A.planeFamily →
      (∃ w : (Fin m → RV0 M.d.ring) → RV0 M.d.ring, ∀ p ∈ A.carrier, A.form p = w p.2) →
      A.HasEqualMeasuredOrdersGeneral := by
  letI instField := M.d.field; letI instOrder := M.d.order; letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure; letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS m A cell tagForm
  exact (M.lemma_5_22_tag_form_paper hS A cell tagForm).toGeneral M hS

/-- **Lemma 5.23**. A planar pair has a field-fixed morphism, relatively unary in both field
coordinates on its essential domain, to a pair whose two orders admit pseudo standard
contractions with the same measured class in `K₊ μRV[2]`. -/
theorem lemma_5_23 (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field; letI _instOrder := M.d.order; letI _instOrderedRing := M.d.orderedRing
    letI _instLanguage := M.d.languageStructure; letI _instResidue := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (_hS : M.IsPaperBase S) {m : ℕ} (A : ContractionPair S 2 m 0),
      ∃ (r : ℕ) (B : ContractionPair S 2 r 0) (f : A.sharp.Hom B.sharp)
        (g : PreparationPoint M.d.ring (Fin 2) (Fin (m + 1)) →
          PreparationPoint M.d.ring (Fin 2) (Fin (r + 1))),
        (∀ x : f.toEssential.domain, g (mixedTuple x.val) = mixedTuple (f.toEssential.equiv x).val) ∧
        (∀ i : Fin 2, RelativelyUnaryOn i (fromSorted f.toEssential.domain) g) ∧
        B.HasEqualMeasuredOrdersGeneral := by
  letI instField := M.d.field; letI instOrder := M.d.order; letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure; letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS m A
  obtain ⟨r, B, f, g, hg, hu, hB⟩ := M.lemma_5_23_paper hS A
  exact ⟨r, B, f, g, hg, hu, hB.toGeneral M hS⟩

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

/-- **Remark after Lemma 5.21**. A proper invariant pair with doubly bounded field
coordinates admits a properly fibered contraction with two-cell fibers at any designated
consecutive pair of heads. -/
alias remark_5_21_proper := IntegrationTCVF.Section5.TCVFModel.remark_5_21_proper_paper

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

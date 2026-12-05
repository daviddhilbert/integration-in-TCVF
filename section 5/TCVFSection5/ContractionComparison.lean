module

public import TCVFSection5.StandardContractions
public import TCVFSection5.DefinableFunctions
public import TCVFSection5.BlowupCongruence
public import TCVFSection5.GammaIsp
public import TCVFSection5.LiftBlowups
public import Section5.FieldwiseContractionInduction
import all TCVFSection4.FormGraph

/-!
# Comparison of standard contractions

Lemmas 5.15 and 5.16 and Corollary 5.17 compare contractions in a fixed order.
The graded comparisons keep every zero pattern. The degreewise comparisons use the
top component, with the form read at its retained graph coordinate.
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

variable (S) in
/-- Inputs at one parameter base for the measured and fieldwise comparison arguments. -/
structure ContractionComparisonInputs where
  algebra : RVAlgebraInputs S
  vf : MuVFInputs S
  preparation : PreparationInputs S
  lift : LiftInputs S
  covariance : CovarianceInputs (L := L) O P algebra.terms
  charts : PositioningChartHypotheses S
  fieldwise : FieldwiseContractionHypotheses S

/-- Definable field points follow from the lift inputs at the base. -/
@[expose] def ContractionComparisonInputs.points (I : ContractionComparisonInputs S) :
    BaseVFPoints S :=
  I.lift.baseVFPoints

/-- Relative head preparation uses the field terms and valuation data of the base. -/
@[expose] def ContractionComparisonInputs.head (I : ContractionComparisonInputs S) :
    HeadPreparationHypotheses (L := L) O hO.out P S :=
  ⟨I.preparation.minusOne.choose, I.preparation.minusOne.choose_spec,
    I.preparation.fieldTerms.choose, I.preparation.fieldTerms.choose_spec,
    I.preparation.sat, I.preparation.immediate⟩

variable {n m l k : ℕ}

/-- Give each zero-pattern component the volume form stored at coordinate j. -/
@[expose] def componentWithCoordinateForm (U : RVLeObject M₀ S k) (j : Fin U.arity)
    (hj : ∀ t ∈ U.carrier, t j ≠ 0) (i : ℕ) : MuRVObject M₀ S i where
  toRVObject := U.component i
  form x := x.val j
  form_ne_zero x := hj x.val x.property.1
  form_graph := rvGraph_comp_coords (fun x : (U.component i).carrier => x.val)
    (definable_identity_label M₀ S (U.component i).definable) (fun _ : Fin 1 => j)

/-- Definition 4.21 with the moving coordinate specified on the essential domain
of a measured VF morphism. -/
@[expose] def IsRelativelyUnaryIn {U V : MuVFObject M₀ S n} (i : Fin n) (f : U.Hom V) : Prop :=
  ∀ x : f.toEssential.domain, ∀ j ≠ i, (f.toEssential.equiv x).val .vf j = x.val .vf j

/-- Forgetting the coordinate gives a single step of the Section 4 unary chain. -/
theorem IsRelativelyUnaryIn.unaryChain (I : MuVFInputs S) {U V : MuVFObject M₀ S n}
    {i : Fin n} {f : U.Hom V} (h : IsRelativelyUnaryIn i f) :
    MuVFObject.UnaryChain I U V f :=
  .step f (.inl ⟨i, fun x j hj => h x j hj⟩)

private theorem component_isDoublyBounded_of_labels (U : RVLeObject M₀ S k) (i : ℕ)
    {δ : O.ValueGroup} (hδ : δ ≠ 0) (hU : ∀ (x : U.carrier) (j : Fin k),
      δ ≤ unsignedValue O (U.label x j) ∧ unsignedValue O (U.label x j) ≤ δ⁻¹) :
    RVObject.IsDoublyBounded (U.component i) := by
  refine ⟨Additive.ofMul (Units.mk0 δ hδ)⁻¹, fun x j => abs_le.mpr ?_⟩
  let y : U.carrier := ⟨x.val, x.property.1⟩
  have hb := hU y ((RVLeObject.support (U.label y)).orderEmbOfFin x.property.2 j)
  constructor
  · rw [← ofMul_inv, inv_inv, Additive.ofMul_le]
    apply Units.val_le_val.mp
    rw [signedLabel_snd ((U.component i).nonzero x j), Units.val_mk0]
    exact hb.1
  · rw [Additive.ofMul_le]
    apply Units.val_le_val.mp
    rw [signedLabel_snd ((U.component i).nonzero x j), Units.val_inv_eq_inv_val, Units.val_mk0]
    exact hb.2

namespace ContractionPair

variable (A : ContractionPair S n m k) {kind : SpecialKind} {σ : Equiv.Perm (Fin n)}
  (C : StandardContraction kind A.graphFamily σ)

/-- The retained form is nonzero on the entire endpoint, in every degree. -/
theorem terminal_form_ne_zero (t : Fin C.arity → RV0 O) (ht : t ∈ C.terminalObject.carrier) :
    t (C.exists_oldTags.choose (Fin.last m)) ≠ 0 := by
  rw [← C.contract_image] at ht
  obtain ⟨p, hp, rfl⟩ := ht
  exact (congrFun (C.exists_oldTags.choose_spec p hp) (Fin.last m)).trans_ne
    (A.graphFamily_form_ne_zero hp)

/-- The formed component of degree i of the terminal object. -/
@[expose] def measuredComponent (i : ℕ) : MuRVObject M₀ S i :=
  componentWithCoordinateForm C.terminalObject (C.exists_oldTags.choose (Fin.last m))
    (A.terminal_form_ne_zero C) i

theorem measuredComponent_top : A.measuredComponent C (n + k) = A.measured C := rfl

/-- The full contraction class, summed over the possible numbers of nonzero labels. -/
@[expose] def fullClass : IspQuotient S :=
  (ispRingCon S).mk' (∑ i : Fin (n + k + 1), (muRV M₀ S).cls (A.measuredComponent C i))

/-- The same terminal sum with parameters extended by a field tuple. -/
theorem fullClass_baseAt {r : ℕ} (a : Fin r → K) :
    ispQuotientBaseChange (le_baseAt a) (A.fullClass C) = (ispRingCon (baseAt S a)).mk'
      (∑ i : Fin (n + k + 1), (muRV M₀ (baseAt S a)).cls
        (baseChangeObj (le_baseAt a) (A.measuredComponent C i))) := by
  simp only [fullClass, map_sum, ispQuotientBaseChange_cls]

variable (D : StandardContraction .proper A.graphFamily σ)

theorem proper_component_empty (i : ℕ) (hi : i ≠ n + k) :
    (D.terminalObject.component i).carrier = ∅ :=
  D.terminalObject.degreeSet_eq_empty_of_ne_zero
    (fun x j => A.proper_terminal_label_ne_zero D x.property (D.labelIndex j)) hi

theorem proper_measured_doublyBounded : MuRVObject.IsDoublyBounded (A.measured D) := by
  obtain ⟨δ, hδ, hD⟩ := (isDoublyBoundedRV_iff _).mp (A.proper_terminal_doublyBounded D)
  exact component_isDoublyBounded_of_labels D.terminalObject (n + k) hδ
    (fun x j => hD x.val x.property (D.labelIndex j))

/-- A proper contraction determines an object of μRV^db in its top degree. -/
@[expose] def measuredDb : (muRVdb M₀ S).Obj (n + k) :=
  ⟨A.measured D, A.proper_measured_doublyBounded D⟩

@[expose] def fullClassDb : (ispDbRingCon S).Quotient :=
  (ispDbRingCon S).mk' ((muRVdb M₀ S).cls (A.measuredDb D))

/-- The diamond lift of the bounded terminal class represents the sharp source. -/
theorem diamondLiftClass_measuredDb (I : ContractionComparisonInputs S)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hs : MuVFObject.IsProperInvariantObject A.sharp) :
    diamondLiftClass I.algebra I.covariance (A.measuredDb D) =
      (muVFDiamondLevels O L P S).lpcls ⟨A.sharp, hs⟩ := by
  have hc : IsDoublyBoundedRV O (A.measured D).carrier :=
    isDoublyBoundedRV_mono (A.proper_terminal_doublyBounded D)
      (D.terminalObject.degreeSet_subset (n + k))
  obtain ⟨_, _, h⟩ := A.lift_diamond_class I.covariance hA D
  exact (diamondLiftClass_eq I.algebra I.covariance I.vf I.preparation I.lift
    (A.measuredDb D) hc).trans h.symm

/-! ### Fibers over a named field tuple -/

variable (a : Fin n → K)

/-- Naming a makes the fiber of the form graph RV-definable over S⟨a⟩. -/
theorem graphFiber_definable :
    isRVSet M₀ (baseAt S a) {t | (a, t) ∈ A.graphFamily.carrier} := by
  let p := fieldTupleAssignment (X := CanonicalSort O) a
  let ρ : ∀ s, MixedVariables n (Fin (m + 1)) s →
      SumVariables (MixedVariables n Empty) (RVVariables (Fin (m + 1))) s
    | .vf => Sum.inl
    | .rv => Sum.inr
  exact definable_scheme_at_fiber p _ (A.graph.pullback_relabel ρ)

/-- Present the fiber on its form graph. Appending the form preserves the fibers
of the projection to the first k coordinates and allows all auxiliary RV tags. -/
@[expose] def fiberLe : RVLeObject M₀ (baseAt S a) k :=
  RVLeObject.ofProj (Nat.le.step A.head.le) {t | (a, t) ∈ A.graphFamily.carrier}
    (A.graphFiber_definable a) (A.graphFamily.finiteFibers a)

@[expose] def fiberComponent (i : ℕ) : MuRVObject M₀ (baseAt S a) i :=
  componentWithCoordinateForm (A.fiberLe a) (Fin.last m)
    (fun _ ht => A.graphFamily_form_ne_zero ht) i

@[expose] def fiberValue : IspQuotient (baseAt S a) :=
  (ispRingCon (baseAt S a)).mk'
    (∑ i : Fin (k + 1), (muRV M₀ (baseAt S a)).cls (A.fiberComponent a i))

theorem proper_fiberComponent_doublyBounded
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form) (i : ℕ) :
    MuRVObject.IsDoublyBounded (A.fiberComponent a i) := by
  obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedRV_iff _).mp hA.1.doublyBounded
  refine component_isDoublyBounded_of_labels (A.fiberLe a) i hδ fun x j => ?_
  obtain ⟨p, hp, he⟩ := x.property
  have ht : Fin.snoc (α := fun _ => RV0 O) p.2 (A.form p) = x.val := congrArg Prod.snd he
  have hj : (A.fiberLe a).label x j = p.2 (Fin.castLE A.head.le j) := by
    change x.val (Fin.castSucc (Fin.castLE A.head.le j)) = _
    simpa only [Fin.snoc_castSucc] using
      (congrFun ht (Fin.castSucc (Fin.castLE A.head.le j))).symm
  simpa only [hj] using hb p.2 ⟨p, hp, rfl⟩ (Fin.castLE A.head.le j)

@[expose] def fiberValueDb (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form) :
    (ispDbRingCon (baseAt S a)).Quotient :=
  (ispDbRingCon (baseAt S a)).mk' (∑ i : Fin (k + 1), (muRVdb M₀ (baseAt S a)).cls
    ⟨A.fiberComponent a i, A.proper_fiberComponent_doublyBounded a hA i⟩)

/-! ### Comparison lemmas -/

end ContractionPair

end IntegrationTCVF.Section5

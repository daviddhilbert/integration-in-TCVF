module

public import TCVFSection5.IntegralsLinear
public import TCVFSection5.IntegralsFiniteRepresentatives
import all TCVFSection5.IntegralsLinear
import all TCVFSection5.ContractionComparison
import all TCVFSection4.FormGraph

/-!
# Proper pairs in Definition 5.30

A proper pair has a fixed degree because all its structural coordinates are
nonzero. Finite sums of such pairs give the proper function semimodule.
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

local notation "M₀" => canonicalStructure (L := L) O hO.out P
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {n : ℕ} {A : Set (Fin n → K)}

attribute [local instance] instPreorderTopologyIntegrals

open Classical in
/-- Extend the form to the ambient product for the proper pair predicate. -/
@[expose] def DefFnRep.formExt (R : DefFnRep S A)
    (p : (Fin n → K) × (Fin (R.m + R.l) → RV0 O)) : RV0 O :=
  if hp : p ∈ R.carrier then R.form ⟨p, hp⟩ else 1

@[simp] theorem DefFnRep.formExt_of_mem (R : DefFnRep S A) {p} (hp : p ∈ R.carrier) :
    R.formExt p = R.form ⟨p, hp⟩ := dite_eq_left hp

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem properInvariant_coord_ne_zero {m : ℕ}
    {C : Set ((Fin n → K) × (Fin m → RV0 O))} (hC : IsProperInvariant O C)
    {p} (hp : p ∈ C) (i : Fin m) : p.2 i ≠ 0 := by
  obtain ⟨γ, hγ, hbound⟩ := (isDoublyBoundedRV_iff _).mp hC.doublyBounded
  intro hi
  have h := (hbound _ ⟨p, hp, rfl⟩ i).1
  rw [hi, map_zero] at h
  exact hγ (le_antisymm h zero_le)

/-- A representative whose carrier and form constitute a proper invariant pair. -/
structure DefFnPaperDiamondRep (S : SortedSubstructure M₀) (A : Set (Fin n → K))
    extends DefFnRep S A where
  properPair : IsProperInvariantPair (L := L) (P := P) toDefFnRep.carrier toDefFnRep.formExt
  struct_ne_zero : ∀ p ∈ toDefFnRep.carrier, ∀ i : Fin toDefFnRep.m,
    p.2 (Fin.castAdd toDefFnRep.l i) ≠ 0

namespace DefFnPaperDiamondRep

@[expose] def ofProperPair (R : DefFnRep S A)
    (ω : (Fin n → K) × (Fin (R.m + R.l) → RV0 O) → RV0 O)
    (hω : ∀ x : R.carrier, ω x.val = R.form x)
    (hp : IsProperInvariantPair (L := L) (P := P) R.carrier ω) : DefFnPaperDiamondRep S A where
  toDefFnRep := R
  properPair := properInvariantPair_congr_form hp fun p h =>
    (hω ⟨p, h⟩).trans (R.formExt_of_mem h).symm
  struct_ne_zero _ h i := by
    obtain ⟨hC, _⟩ := hp
    exact properInvariant_coord_ne_zero hC h (Fin.castAdd R.l i)

theorem patternPair_proper (R : DefFnPaperDiamondRep S A) (J : Finset (Fin R.m)) :
    IsProperInvariantPair (L := L) (P := P) (R.toDefFnRep.patternPair J).carrier
      (R.toDefFnRep.patternPair J).form :=
  R.toDefFnRep.patternPair_proper_of_proper _ (fun p => R.toDefFnRep.formExt_of_mem p.property)
    R.properPair J

@[expose] def toDiamondRep (R : DefFnPaperDiamondRep S A) : DefFnDiamondRep S A :=
  ⟨R.toDefFnRep, R.patternPair_proper⟩

variable {m k : ℕ} {F : OrderedFieldTerms L}

/-- Every proper chart gives a proper representative of its own degree. -/
@[expose] def ofContractionPair (cov : CovarianceInputs (L := L) O P F)
    (Q : ContractionPair S n m k) (hA : ∀ p ∈ Q.carrier, p.1 ∈ A)
    (hp : IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form) : DefFnPaperDiamondRep S A :=
  let h := DefFnRep.ofTerminal_proper Q.graphFamily (Equiv.refl _) (Fin.last m) cov
    (fun p hp => by obtain ⟨q, hq, rfl⟩ := hp; exact hA q hq)
    (fun _ hp => Q.graphFamily_form_ne_zero hp) (hp.isProperInvariant_formGraph cov)
  ofProperPair (DefFnRep.ofContractionPair Q hA) _ h.1 h.2

theorem ofContractionPair_fiberClass (cov : CovarianceInputs (L := L) O P F)
    (Q : ContractionPair S n m k) (hA : ∀ p ∈ Q.carrier, p.1 ∈ A)
    (hp : IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form)
    (a : Fin n → K) (I : RVAlgebraInputs (baseAt S a)) :
    (ofContractionPair cov Q hA hp).toDiamondRep.fiberClass a =
      (muRVdb M₀ (baseAt S a)).cls ⟨Q.fiberComponent a k,
        Q.proper_fiberComponent_doublyBounded a hp k⟩ := by
  exact DefFnDiamondRep.fiberClass_eq_of_topIso _ a I
    (DefFnRep.ofContractionPair_labels_ne_zero Q hA a) _
    (DefFnRep.ofContractionPair_fiber_iso Q hA a I.toRVRegularityInputs)

@[expose] def cls (R : DefFnPaperDiamondRep S A) : DefFnDiamond S A :=
  Quotient.mk _ R.toDiamondRep

theorem fiberComponent_doublyBounded (R : DefFnPaperDiamondRep S A) (a : Fin n → K) (i : ℕ) :
    (R.toDefFnRep.fiberComponent a i).IsDoublyBounded := by
  obtain ⟨hC, _⟩ := R.properPair
  obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedRV_iff _).mp hC.doublyBounded
  exact component_isDoublyBounded_of_labels (R.toDefFnRep.fiberLe a) i hδ
    (fun x j => hb x.val ⟨(a, x.val), x.property, rfl⟩ (Fin.castAdd R.l j))

/-- A proper pair contributes only to the degree of its structural coordinates. -/
@[expose] def fiberClass (R : DefFnPaperDiamondRep S A) (a : Fin n → K) :
    (muRVdb M₀ (baseAt S a)).Semiring :=
  (muRVdb M₀ (baseAt S a)).cls
    ⟨R.toDefFnRep.fiberComponent a R.m, R.fiberComponent_doublyBounded a R.m⟩

theorem toDiamondRep_fiberClass (R : DefFnPaperDiamondRep S A) (a : Fin n → K)
    (I : RVAlgebraInputs (baseAt S a)) : R.toDiamondRep.fiberClass a = R.fiberClass a :=
  R.toDiamondRep.fiberClass_eq_of_topIso a I
    (fun p i => R.struct_ne_zero (a, p.val) p.property i) _ (MuRVObject.isomorphic_refl I.laws I.sat _)

@[expose] def value (R : DefFnPaperDiamondRep S A) (a : Fin n → K) :
    (ispDbRingCon (baseAt S a)).Quotient := (ispDbRingCon (baseAt S a)).mk' (R.fiberClass a)

theorem toDiamondRep_value (R : DefFnPaperDiamondRep S A) (a : Fin n → K)
    (I : RVAlgebraInputs (baseAt S a)) : R.toDiamondRep.value a = R.value a :=
  congrArg (ispDbRingCon (baseAt S a)).mk' (R.toDiamondRep_fiberClass a I)

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)

@[expose] def liftClass (R : DefFnPaperDiamondRep S A) : (muVFDiamond S).Semiring :=
  let Q := R.toDefFnRep.patternPair Finset.univ
  (muVFDiamond S).cls ⟨Q.sharp, Q.sharp_isProperInvariantObject cov
    ((R.patternPair_proper Finset.univ).isProperInvariant_formGraph cov)⟩

theorem toDiamondRep_liftClass (R : DefFnPaperDiamondRep S A) :
    R.toDiamondRep.liftClass H cov = R.liftClass H cov :=
  R.toDiamondRep.liftClass_eq_top_of_ne_zero H cov
    (fun a p i => R.struct_ne_zero (a, p.val) p.property i)

@[expose] def integral (R : DefFnPaperDiamondRep S A) : (ispDbRingCon S).Quotient :=
  (theorem_5_28_db_graded H fibers cov).choose (R.liftClass H cov)

theorem toDiamondRep_integral (R : DefFnPaperDiamondRep S A) :
    R.toDiamondRep.integral H fibers cov = R.integral H fibers cov := by
  unfold DefFnDiamondRep.integral integral
  rw [R.toDiamondRep_liftClass H cov]

theorem ofContractionPair_liftClass (Q : ContractionPair S n m k) (hA : ∀ p ∈ Q.carrier, p.1 ∈ A)
    (hp : IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form) :
    (ofContractionPair cov Q hA hp).toDiamondRep.liftClass H cov =
      (muVFDiamond S).cls ⟨Q.sharp,
        Q.sharp_isProperInvariantObject cov (hp.isProperInvariant_formGraph cov)⟩ :=
  DefFnRep.ofContractionPair_properSharpSum cov H.prep Q hA hp

end DefFnPaperDiamondRep

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)

local notation "M" => diamondFunctionModule H fibers cov A
local notation "Scalars" => RingCon.Quotient (ispDbRingCon S)

/-- The quotient of finite sums of proper pairs, with equality of their values. -/
abbrev DefFnPaperDiamond (A : Set (Fin n → K)) :=
  @FiniteRepresentativeQuotient _ _ (diamondFunctionModule H fibers cov A).addition
    (DefFnPaperDiamondRep.cls (S := S) (A := A))

namespace DefFnPaperDiamond

private theorem sum_value (U : Multiset (DefFnPaperDiamondRep S A)) (a : A) :
    letI _addition := (M).addition
    ((U.map DefFnPaperDiamondRep.cls).sum : DefFnDiamond S A).value a =
      (U.map fun R => R.value a.val).sum := by
  let _addition := (M).addition
  induction U using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero]
    exact (M).eval_zero a
  | cons r U ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ((M).eval_add r.cls (U.map DefFnPaperDiamondRep.cls).sum a).trans
      (congrArg₂ (· + ·) (r.toDiamondRep_value a.val (fibers a.val).rv) ih)

theorem cls_sum_surjective :
    letI _addition := (M).addition
    Function.Surjective (fun U : Multiset (DefFnPaperDiamondRep S A) =>
      (U.map DefFnPaperDiamondRep.cls).sum) := by
  classical
  let _addition := (M).addition
  intro f
  refine Quotient.inductionOn f fun R => ?_
  let chart (J : Finset (Fin R.m)) : DefFnPaperDiamondRep S A :=
    DefFnPaperDiamondRep.ofContractionPair cov (R.toDefFnRep.patternPair J)
      (fun p hp => R.subset (p.1, R.toDefFnRep.unpackPattern J p.2) hp.1) (R.proper J)
  refine ⟨Finset.univ.val.map chart, DefFnDiamond.ext fun a => ?_⟩
  rw [sum_value H fibers cov]
  change _ = R.value a.val
  have h (J : Finset (Fin R.m)) : (chart J).value a.val =
      (ispDbRingCon (baseAt S a.val)).mk' ((muRVdb M₀ (baseAt S a.val)).cls
        ⟨(R.toDefFnRep.patternPair J).fiberComponent a.val J.card,
          (R.toDefFnRep.patternPair J).proper_fiberComponent_doublyBounded a.val (R.proper J) J.card⟩) :=
    ((chart J).toDiamondRep_value a.val (fibers a.val).rv).symm.trans
      (congrArg (ispDbRingCon (baseAt S a.val)).mk'
        (DefFnPaperDiamondRep.ofContractionPair_fiberClass cov _ _ _ a.val (fibers a.val).rv))
  rw [Multiset.map_map]
  change (∑ J : Finset (Fin R.m), (chart J).value a.val) = R.value a.val
  rw [DefFnDiamondRep.value, DefFnDiamondRep.fiberClass, map_sum]
  refine Finset.sum_congr rfl fun J _ => (h J).trans (congrArg _ ?_)
  symm
  rw [Finset.sum_eq_single (Fin.last J.card)]
  · rfl
  · intro i _ hi
    apply GradedScissors.cls_eq_zero (C := muRVdb M₀ (baseAt S a.val))
    exact (R.toDefFnRep.patternPair J).fiberComponent_eq_empty_of_ne a.val (fun h => hi (Fin.ext h))
  · exact fun h => (h (Finset.mem_univ _)).elim

@[expose] def mk (U : Multiset (DefFnPaperDiamondRep S A)) : DefFnPaperDiamond H fibers cov A :=
  @FiniteRepresentativeQuotient.mk _ _ (M).addition DefFnPaperDiamondRep.cls U

@[expose, instance_reducible] def addCommMonoid : AddCommMonoid (DefFnPaperDiamond H fibers cov A) :=
  letI _addition := (M).addition
  FiniteRepresentativeQuotient.addCommMonoid _ (cls_sum_surjective H fibers cov)

@[expose, instance_reducible] def module :
    letI _scalarSemiring := RingCon.instSemiringQuotient (ispDbRingCon S)
    letI _addition := addCommMonoid (A := A) H fibers cov
    Module Scalarsᵐᵒᵖ (DefFnPaperDiamond H fibers cov A) :=
  letI _scalarSemiring := RingCon.instSemiringQuotient (ispDbRingCon S)
  letI _targetAddition := (M).addition
  letI _targetScalars := (M).scalars
  FiniteRepresentativeQuotient.module _ (cls_sum_surjective H fibers cov)

/-- Compare the proper pair presentation with the quotient using zero-pattern charts. -/
@[expose] def toDiamondLinearEquiv :
    letI _scalarSemiring := RingCon.instSemiringQuotient (ispDbRingCon S)
    letI _targetAddition := (M).addition
    letI _targetScalars := (M).scalars
    letI _addition := addCommMonoid (A := A) H fibers cov
    letI _scalars := module (A := A) H fibers cov
    DefFnPaperDiamond H fibers cov A ≃ₗ[Scalarsᵐᵒᵖ] DefFnDiamond S A :=
  letI _scalarSemiring := RingCon.instSemiringQuotient (ispDbRingCon S)
  letI _targetAddition := (M).addition
  letI _targetScalars := (M).scalars
  FiniteRepresentativeQuotient.linearEquiv _ (cls_sum_surjective H fibers cov)

@[simp] theorem toDiamondLinearEquiv_mk (U : Multiset (DefFnPaperDiamondRep S A)) :
    letI _targetAddition := (M).addition
    toDiamondLinearEquiv H fibers cov (mk H fibers cov U) = (U.map DefFnPaperDiamondRep.cls).sum := rfl

theorem toDiamondLinearEquiv_mk_singleton (R : DefFnPaperDiamondRep S A) :
    toDiamondLinearEquiv H fibers cov (mk H fibers cov {R}) = R.cls := by
  let _targetAddition := (M).addition
  rw [toDiamondLinearEquiv_mk, Multiset.map_singleton, Multiset.sum_singleton]

@[expose] def value (f : DefFnPaperDiamond H fibers cov A) (a : A) :
    (ispDbRingCon (baseAt S a.val)).Quotient :=
  (toDiamondLinearEquiv H fibers cov f).value a

@[simp] theorem value_mk (U : Multiset (DefFnPaperDiamondRep S A)) (a : A) :
    (mk H fibers cov U).value H fibers cov a = (U.map fun R => R.value a.val).sum :=
  sum_value H fibers cov U a

theorem mk_eq_mk_iff (U V : Multiset (DefFnPaperDiamondRep S A)) :
    mk H fibers cov U = mk H fibers cov V ↔
      ∀ a : A, (U.map fun R => R.value a.val).sum = (V.map fun R => R.value a.val).sum := by
  let _targetAddition := (M).addition
  let _targetScalars := (M).scalars
  let _addition := addCommMonoid (A := A) H fibers cov
  let _scalars := module (A := A) H fibers cov
  simp only [← value_mk H fibers cov]
  refine ⟨fun h a => congrArg (fun f => value H fibers cov f a) h, fun h => ?_⟩
  exact (toDiamondLinearEquiv H fibers cov).injective (DefFnDiamond.ext h)

@[expose] def integral (f : DefFnPaperDiamond H fibers cov A) : Scalars :=
  integralOnDiamond H fibers cov (toDiamondLinearEquiv H fibers cov f)

@[simp] theorem integral_mk (U : Multiset (DefFnPaperDiamondRep S A)) :
    (mk H fibers cov U).integral H fibers cov = (U.map (DefFnPaperDiamondRep.integral H fibers cov)).sum := by
  let _targetAddition := (M).addition
  change integralOnDiamond H fibers cov (toDiamondLinearEquiv H fibers cov (mk H fibers cov U)) = _
  rw [toDiamondLinearEquiv_mk]
  induction U using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero]
    exact integralOnDiamond_zero H fibers cov M
  | cons r U ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (integralOnDiamond_add H fibers cov M r.cls (U.map DefFnPaperDiamondRep.cls).sum).trans
      (congrArg₂ (· + ·) (r.toDiamondRep_integral H fibers cov) ih)

theorem integral_linear :
    letI _scalarSemiring := RingCon.instSemiringQuotient (ispDbRingCon S)
    letI _addition := addCommMonoid (A := A) H fibers cov
    letI _scalars := module (A := A) H fibers cov
    ∃ f : DefFnPaperDiamond H fibers cov A →ₗ[Scalarsᵐᵒᵖ] Scalars,
      ∀ x, f x = integral H fibers cov x := by
  let _scalarSemiring := RingCon.instSemiringQuotient (ispDbRingCon S)
  let _targetAddition := (M).addition
  let _targetScalars := (M).scalars
  let _addition := addCommMonoid (A := A) H fibers cov
  let _scalars := module (A := A) H fibers cov
  obtain ⟨f, hf⟩ := integralOnDiamond_linear (A := A) H fibers cov
  exact ⟨f.comp (toDiamondLinearEquiv H fibers cov).toLinearMap, fun x => hf _⟩

end DefFnPaperDiamond

end IntegrationTCVF.Section5

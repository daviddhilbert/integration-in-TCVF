module

public import TCVFSection5.IntegralsPaperProper
public import TCVFSection5.IntegralsPushforward

/-! Unweighted reindexing of proper RV pairs. -/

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
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n : ℕ} {A B : Set (Fin n → K)}

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)

/-- Pullback of a proper RV pair keeps its structural coordinates and its form. -/
@[expose] def DefFnPaperDiamondRep.reindex (φ : DefFnBijection S B A) (hd : IsDiamondReindex φ)
    (R : DefFnPaperDiamondRep S A) : DefFnPaperDiamondRep S B where
  toDefFnRep := R.toDefFnRep.reindex φ
  properPair := R.toDefFnRep.reindex_properPair cov φ hd R.struct_ne_zero
    (fun x => R.toDefFnRep.formExt_of_mem x.property)
    (fun x => (R.toDefFnRep.reindex φ).formExt_of_mem x.property) R.properPair
  struct_ne_zero p hp := R.struct_ne_zero (φ.map p.1, p.2) hp.2

theorem DefFnPaperDiamondRep.toDiamondRep_reindex (φ : DefFnBijection S B A)
    (hd : IsDiamondReindex φ) (R : DefFnPaperDiamondRep S A) :
    (R.reindex H cov φ hd).toDiamondRep = R.toDiamondRep.reindex H cov φ hd := rfl

namespace DefFnPaperDiamond

/-- Pullback on the quotient of finite sums of proper RV pairs. -/
@[expose] def reindexLinearEquiv (φ : DefFnBijection S B A) (hd : IsDiamondReindex φ) :
    letI _scalarSemiring := RingCon.instSemiringQuotient (ispDbRingCon S)
    letI _additionA := addCommMonoid H fibers cov (A := A)
    letI _scalarsA := module H fibers cov (A := A)
    letI _additionB := addCommMonoid H fibers cov (A := B)
    letI _scalarsB := module H fibers cov (A := B)
    DefFnPaperDiamond H fibers cov A ≃ₗ[((ispDbRingCon S).Quotient)ᵐᵒᵖ]
      DefFnPaperDiamond H fibers cov B := by
  letI _scalarSemiring := RingCon.instSemiringQuotient (ispDbRingCon S)
  letI _additionA := addCommMonoid H fibers cov (A := A)
  letI _scalarsA := module H fibers cov (A := A)
  letI _additionB := addCommMonoid H fibers cov (A := B)
  letI _scalarsB := module H fibers cov (A := B)
  let MA := diamondFunctionModule H fibers cov A
  let MB := diamondFunctionModule H fibers cov B
  letI _oldAdditionA := MA.addition
  letI _oldScalarsA := MA.scalars
  letI _oldAdditionB := MB.addition
  letI _oldScalarsB := MB.scalars
  exact (toDiamondLinearEquiv H fibers cov (A := A)).trans
    ((DefFnDiamond.reindexLinearEquiv H fibers cov φ hd).trans
      (toDiamondLinearEquiv H fibers cov (A := B)).symm)

theorem reindexLinearEquiv_mk (φ : DefFnBijection S B A) (hd : IsDiamondReindex φ)
    (U : Multiset (DefFnPaperDiamondRep S A)) :
    reindexLinearEquiv H fibers cov φ hd (mk H fibers cov U) =
      mk H fibers cov (U.map (DefFnPaperDiamondRep.reindex H cov φ hd)) := by
  let _scalarSemiring := RingCon.instSemiringQuotient (ispDbRingCon S)
  let _additionA := addCommMonoid H fibers cov (A := A)
  let _scalarsA := module H fibers cov (A := A)
  let _additionB := addCommMonoid H fibers cov (A := B)
  let _scalarsB := module H fibers cov (A := B)
  let MA := diamondFunctionModule H fibers cov A
  let MB := diamondFunctionModule H fibers cov B
  let _oldAdditionA := MA.addition
  let _oldScalarsA := MA.scalars
  let _oldAdditionB := MB.addition
  let _oldScalarsB := MB.scalars
  apply (toDiamondLinearEquiv H fibers cov (A := B)).injective
  rw [reindexLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, toDiamondLinearEquiv_mk, toDiamondLinearEquiv_mk,
    map_multiset_sum, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro R _
  simp only [Function.comp_apply, DefFnPaperDiamondRep.cls,
    DefFnDiamond.reindexLinearEquiv_mk, DefFnPaperDiamondRep.toDiamondRep_reindex]

end DefFnPaperDiamond

end IntegrationTCVF.Section5

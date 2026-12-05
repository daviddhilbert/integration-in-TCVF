module

public import TCVFSection5.IntegralsGammaDiamondChange
public import TCVFSection5.IntegralsGammaPaperProper

/-! Unweighted reindexing of proper signed pairs. -/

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

local notation "ΓBij" => DefFnGammaBijection (L := L) (O := O) (P := P)
local notation "ΓPaperRep" => DefFnGammaPaperDiamondRep (L := L) (O := O) (P := P)
local notation "ΓPaperFn" => DefFnGammaPaperDiamond (L := L) (O := O) (P := P)
local notation "ΓQdb" => GammaIspDbQuotient (L := L) (O := O) (P := P)

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)
  (Γ : GammaLiftInputs S)

/-- Pullback of a proper Γ-pair keeps its nonzero structural RV coordinates and its form. -/
@[expose] def DefFnGammaPaperDiamondRep.reindex (φ : ΓBij S B A) (hd : IsDiamondReindex φ.toRV)
    (R : ΓPaperRep S A) : ΓPaperRep S B where
  toDefFnGammaRep := R.toDefFnGammaRep.reindex φ
  properCarrier := by
    obtain ⟨σ, hσ, hc⟩ := hd.geometry cov
    exact R.toDefFnGammaRep.reindex_properCarrier cov φ σ hσ hc R.properCarrier
  structural_ne_zero p hp := R.structural_ne_zero (φ.map p.1, p.2) hp.2
  form_invariant := by
    obtain ⟨σ, hσ, hc⟩ := hd.geometry cov
    exact (R.toDefFnGammaRep.reindex_properForm cov φ σ hσ hc R.form_invariant R.form_bounded).1
  form_bounded := by
    obtain ⟨δ, hδ⟩ := R.form_bounded
    exact ⟨δ, fun p => hδ ⟨_, p.property.2⟩⟩

theorem DefFnGammaPaperDiamondRep.toDiamondRep_reindex (φ : ΓBij S B A)
    (hd : IsDiamondReindex φ.toRV) (R : ΓPaperRep S A) :
    (R.reindex H cov φ hd).toDiamondRep = R.toDiamondRep.reindex H cov φ hd := rfl

namespace DefFnGammaPaperDiamond

/-- Pullback on the quotient of finite sums of proper Γ-pairs. -/
@[expose] def reindexLinearEquiv (φ : ΓBij S B A) (hd : IsDiamondReindex φ.toRV) :
    letI _quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
    letI _additionA := addition H fibers cov Γ (A := A)
    letI _scalarsA := scalars H fibers cov Γ (A := A)
    letI _additionB := addition H fibers cov Γ (A := B)
    letI _scalarsB := scalars H fibers cov Γ (A := B)
    ΓPaperFn H fibers cov Γ A ≃ₗ[(ΓQdb S)ᵐᵒᵖ] ΓPaperFn H fibers cov Γ B := by
  letI _quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
  letI _additionA := addition H fibers cov Γ (A := A)
  letI _scalarsA := scalars H fibers cov Γ (A := A)
  letI _additionB := addition H fibers cov Γ (A := B)
  letI _scalarsB := scalars H fibers cov Γ (A := B)
  let MA := diamondGammaFunctionModule H fibers cov Γ A
  let MB := diamondGammaFunctionModule H fibers cov Γ B
  letI _oldAdditionA := MA.addition
  letI _oldScalarsA := MA.scalars
  letI _oldAdditionB := MB.addition
  letI _oldScalarsB := MB.scalars
  exact (toDiamondLinearEquiv H fibers cov Γ (A := A)).trans
    ((DefFnGammaDiamond.reindexLinearEquiv H fibers cov Γ φ hd).trans
      (toDiamondLinearEquiv H fibers cov Γ (A := B)).symm)

theorem reindexLinearEquiv_mk (φ : ΓBij S B A) (hd : IsDiamondReindex φ.toRV)
    (U : Multiset (ΓPaperRep S A)) :
    reindexLinearEquiv H fibers cov Γ φ hd (mk H fibers cov Γ U) =
      mk H fibers cov Γ (U.map (DefFnGammaPaperDiamondRep.reindex H cov φ hd)) := by
  let _quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
  let _additionA := addition H fibers cov Γ (A := A)
  let _scalarsA := scalars H fibers cov Γ (A := A)
  let _additionB := addition H fibers cov Γ (A := B)
  let _scalarsB := scalars H fibers cov Γ (A := B)
  let MA := diamondGammaFunctionModule H fibers cov Γ A
  let MB := diamondGammaFunctionModule H fibers cov Γ B
  let _oldAdditionA := MA.addition
  let _oldScalarsA := MA.scalars
  let _oldAdditionB := MB.addition
  let _oldScalarsB := MB.scalars
  apply (toDiamondLinearEquiv H fibers cov Γ (A := B)).injective
  rw [reindexLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, toDiamondLinearEquiv_mk, toDiamondLinearEquiv_mk,
    map_multiset_sum, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro R _
  simp only [Function.comp_apply, DefFnGammaPaperDiamondRep.cls,
    DefFnGammaDiamond.reindexLinearEquiv_mk, DefFnGammaPaperDiamondRep.toDiamondRep_reindex]

end DefFnGammaPaperDiamond

end IntegrationTCVF.Section5

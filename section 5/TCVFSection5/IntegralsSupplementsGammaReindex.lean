module

public import TCVFSection5.Integrals
public import TCVFSection5.IntegralsGamma
public import TCVFSection5.DefFnRight
public import TCVFSection5.DefinableFunctions
public import TCVFSection5.IntegralsSupplementsReindex
import all TCVFSection5.IntegralsGammaChange
import all TCVFSection5.IntegralsGammaDiamondChange

/-! Unweighted pullback of proper signed forms along geometric bijections. -/

public section
noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set
open scoped BigOperators Classical

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

local instance gammaReindexPreorderTopology : TopologicalSpace K := Preorder.topology K

variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {n : ℕ} {A B : Set (Fin n → K)}

local notation "ΓRep" => DefFnGammaRep (L := L) (O := O) (P := P)
local notation "ΓDRep" => DefFnGammaDiamondRep (L := L) (O := O) (P := P)
local notation "ΓDFn" => DefFnGammaDiamond (L := L) (O := O) (P := P)
local notation "ΓBij" => DefFnGammaBijection (L := L) (O := O) (P := P)
local notation "ΓQdb" => GammaIspDbQuotient (L := L) (O := O) (P := P)
local notation "ΓPaperRep" => DefFnGammaPaperDiamondRep (L := L) (O := O) (P := P)
local notation "ΓPaperFn" => DefFnGammaPaperDiamond (L := L) (O := O) (P := P)

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)
  (Γ : GammaLiftInputs S)

private def DefFnGammaDiamondRep.reindexOfContinuous (φ : ΓBij S B A)
    (hB : MuVFObject.IsProperInvariantObject φ.toRV.inverse.targetWeight.object)
    (hc : ContinuousOn φ.map B) (R : ΓDRep S A) : ΓDRep S B where
  toDefFnGammaRep := R.toDefFnGammaRep.reindex φ
  proper J := by
    let Q := R.toDefFnGammaRep.patternPair J
    have hp : MuGammaVFObject.IsProperInvariantObject Q.sharp := R.proper J
    obtain ⟨hf, hb⟩ := Q.properForm_of_sharp hp
    obtain ⟨hf', hb'⟩ := Q.reindex_properForm cov φ φ.toRV.inverse.targetWeight hB hc hf hb
    have hp' := (Q.reindex φ).sharp_proper_of_form
      (Q.reindex_properCarrier cov φ φ.toRV.inverse.targetWeight hB hc (Q.properCarrier_of_sharp hp))
      hf' hb'
    exact (congrArg (fun T : ΓRep S B => MuGammaVFObject.IsProperInvariantObject T.sharp)
      (R.toDefFnGammaRep.reindex_patternPair φ J)).mpr hp'

private theorem DefFnGammaDiamondRep.value_reindexOfContinuous (φ : ΓBij S B A)
    (hB : MuVFObject.IsProperInvariantObject φ.toRV.inverse.targetWeight.object)
    (hc : ContinuousOn φ.map B) (R : ΓDRep S A) (b : Fin n → K) (hb : b ∈ B) :
    (R.reindexOfContinuous H cov φ hB hc).value b =
      (MutuallyGeneratedAt.base_eq H φ.toRV hb ▸ R.value (φ.map b)) := by
  let C := muGammaRVdb M₀ (baseAt S b)
  have e := φ.base_eq H hb
  have h : ∀ s, (baseAt S (φ.map b)).carrier s ⊆ (baseAt S b).carrier s := e ▸ fun _ => Subset.rfl
  unfold DefFnGammaDiamondRep.value DefFnGammaDiamondRep.fiberClass
  refine Eq.trans ?_ (transport_gamma_db_sum e h (fun J i =>
    ⟨(R.toDefFnGammaRep.patternPair J).fiberComponent (φ.map b) i,
      R.proper_fiberComponent_doublyBounded (φ.map b) J i⟩)).symm
  apply congrArg (gammaIspDbRingCon (baseAt S b)).mk'
  apply Finset.sum_congr rfl
  intro J _
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (C.cls (k := i.val))
  apply Subtype.ext
  refine gammaRVObject_eq_of_data rfl ?_ ?_ ?_
  · apply heq_of_eq
    ext t
    change (∃ _ : (b ∈ B ∧ (φ.map b, R.toDefFnGammaRep.unpackPattern J t) ∈ R.carrier) ∧
      (∀ j : Fin J.card, t (Fin.castAdd R.l j) ≠ 0),
      (RVLeObject.support (t ∘ Fin.castAdd R.l)).card = i.val) ↔
      ∃ _ : (φ.map b, R.toDefFnGammaRep.unpackPattern J t) ∈ R.carrier ∧
        (∀ j : Fin J.card, t (Fin.castAdd R.l j) ≠ 0),
        (RVLeObject.support (t ∘ Fin.castAdd R.l)).card = i.val
    simp only [hb, true_and]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ he
    cases eq_of_heq he
    rfl
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ he
    cases eq_of_heq he
    rfl

private def DefFnGammaDiamond.reindexOfContinuous (φ : ΓBij S B A)
    (hB : MuVFObject.IsProperInvariantObject φ.toRV.inverse.targetWeight.object)
    (hc : ContinuousOn φ.map B) : ΓDFn S A → ΓDFn S B :=
  Quotient.map (DefFnGammaDiamondRep.reindexOfContinuous H cov φ hB hc) fun {R T} he =>
    funext fun b : B => by
      change (R.reindexOfContinuous H cov φ hB hc).value b.val =
        (T.reindexOfContinuous H cov φ hB hc).value b.val
      have hv : R.value (φ.map b.val) = T.value (φ.map b.val) :=
        congrFun he ⟨φ.map b.val, φ.bijOn.mapsTo b.property⟩
      rw [R.value_reindexOfContinuous H cov φ hB hc _ b.property,
        T.value_reindexOfContinuous H cov φ hB hc _ b.property, hv]

private theorem DefFnGammaDiamond.value_reindexOfContinuous (φ : ΓBij S B A)
    (hB : MuVFObject.IsProperInvariantObject φ.toRV.inverse.targetWeight.object)
    (hc : ContinuousOn φ.map B) (f : ΓDFn S A) (b : B) :
    (f.reindexOfContinuous H cov φ hB hc).value b =
      (MutuallyGeneratedAt.base_eq H φ.toRV b.property ▸
        f.value ⟨φ.map b.val, φ.bijOn.mapsTo b.property⟩) :=
  Quotient.inductionOn f fun R => R.value_reindexOfContinuous H cov φ hB hc b.val b.property

private def DefFnGammaDiamond.reindexLinearEquivOfContinuous (φ : ΓBij S B A)
    (hB : MuVFObject.IsProperInvariantObject φ.toRV.inverse.targetWeight.object)
    (hA : MuVFObject.IsProperInvariantObject φ.toRV.targetWeight.object)
    (hc : ContinuousOn φ.map B) (hcInv : ContinuousOn φ.inverse.map A) :
    letI _quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
    let MA := diamondGammaFunctionModule H fibers cov Γ A
    let MB := diamondGammaFunctionModule H fibers cov Γ B
    letI _additionA := MA.addition
    letI _scalarsA := MA.scalars
    letI _additionB := MB.addition
    letI _scalarsB := MB.scalars
    ΓDFn S A ≃ₗ[(ΓQdb S)ᵐᵒᵖ] ΓDFn S B := by
  letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
  let MA := diamondGammaFunctionModule H fibers cov Γ A
  let MB := diamondGammaFunctionModule H fibers cov Γ B
  letI additionA := MA.addition
  letI scalarsA := MA.scalars
  letI additionB := MB.addition
  letI scalarsB := MB.scalars
  have cancel {D T : Set (Fin n → K)} (ψ : ΓBij S D T) (θ : ΓBij S T D)
      (h : LeftInvOn θ.map ψ.map D)
      (hD : MuVFObject.IsProperInvariantObject ψ.toRV.inverse.targetWeight.object)
      (hT : MuVFObject.IsProperInvariantObject θ.toRV.inverse.targetWeight.object)
      (hψ : ContinuousOn ψ.map D) (hθ : ContinuousOn θ.map T) (R : ΓDRep S D) :
      (⟦(R.reindexOfContinuous H cov θ hT hθ).reindexOfContinuous H cov ψ hD hψ⟧ : ΓDFn S D) = ⟦R⟧ := by
    apply Quotient.sound
    funext b
    change ((R.reindexOfContinuous H cov θ hT hθ).reindexOfContinuous H cov ψ hD hψ).value b.val =
      R.value b.val
    rw [DefFnGammaDiamondRep.value_reindexOfContinuous H cov ψ hD hψ _ _ b.property,
      DefFnGammaDiamondRep.value_reindexOfContinuous H cov θ hT hθ _ _ (ψ.bijOn.mapsTo b.property)]
    exact gammaReindex_transport_cancel (h b.property) _ _ R.value
  refine { toFun := reindexOfContinuous H cov φ hB hc
           invFun := reindexOfContinuous H cov φ.inverse hA hcInv
           left_inv := Quotient.ind (cancel φ.inverse φ φ.inverse_right hA hB hcInv hc)
           right_inv := Quotient.ind (cancel φ φ.inverse φ.inverse_left hB hA hc hcInv)
           map_add' := ?_
           map_smul' := ?_ }
  · intro f g
    apply DefFnGammaDiamond.ext
    intro b
    change ((MA.addition.add f g).reindexOfContinuous H cov φ hB hc).value b =
      (MB.addition.add (f.reindexOfContinuous H cov φ hB hc)
        (g.reindexOfContinuous H cov φ hB hc)).value b
    rw [MB.eval_add, value_reindexOfContinuous, value_reindexOfContinuous, value_reindexOfContinuous,
      MA.eval_add]
    exact transport_gamma_db_add (φ.base_eq H b.property) _ _
  · intro q f
    apply DefFnGammaDiamond.ext
    intro b
    change ((MA.scalars.smul q f).reindexOfContinuous H cov φ hB hc).value b =
      (MB.scalars.smul q (f.reindexOfContinuous H cov φ hB hc)).value b
    rw [MB.eval_smul H.rv, value_reindexOfContinuous, value_reindexOfContinuous, MA.eval_smul H.rv]
    exact transport_gamma_db_smul (φ.base_eq H b.property) (le_baseAt (φ.map b.val))
      (le_baseAt b.val) q.unop _

/-- Pullback of a proper signed representative along a geometric diamond reindexing. -/
@[expose] def DefFnGammaDiamondRep.reindexOfGeometric (φ : ΓBij S B A)
    (hd : IsGeometricDiamondReindex φ.toRV) (R : ΓDRep S A) : ΓDRep S B where
  toDefFnGammaRep := R.toDefFnGammaRep.reindex φ
  proper := by
    have h := hd.geometry cov
    exact (R.reindexOfContinuous H cov φ h.1 h.2.2.1).proper

/-- A geometric diamond reindexing induces an unweighted equivalence of proper signed functions. -/
def DefFnGammaDiamond.reindexLinearEquivOfGeometric (φ : ΓBij S B A)
    (hd : IsGeometricDiamondReindex φ.toRV) :
    letI _quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
    let MA := diamondGammaFunctionModule H fibers cov Γ A
    let MB := diamondGammaFunctionModule H fibers cov Γ B
    letI _additionA := MA.addition
    letI _scalarsA := MA.scalars
    letI _additionB := MB.addition
    letI _scalarsB := MB.scalars
    ΓDFn S A ≃ₗ[(ΓQdb S)ᵐᵒᵖ] ΓDFn S B :=
  let h := hd.geometry cov
  reindexLinearEquivOfContinuous H fibers cov Γ φ h.1 h.2.1 h.2.2.1 h.2.2.2

@[simp] theorem DefFnGammaDiamond.reindexLinearEquivOfGeometric_mk (φ : ΓBij S B A)
    (hd : IsGeometricDiamondReindex φ.toRV) (R : ΓDRep S A) :
    reindexLinearEquivOfGeometric H fibers cov Γ φ hd (⟦R⟧ : ΓDFn S A) =
      ⟦R.reindexOfGeometric H cov φ hd⟧ := by
  unfold reindexLinearEquivOfGeometric reindexLinearEquivOfContinuous
  rfl

/-- Pullback of a proper signed pair preserves its structural coordinates and volume form. -/
@[expose] def DefFnGammaPaperDiamondRep.reindexOfGeometric (φ : ΓBij S B A)
    (hd : IsGeometricDiamondReindex φ.toRV) (R : ΓPaperRep S A) : ΓPaperRep S B where
  toDefFnGammaRep := R.toDefFnGammaRep.reindex φ
  properCarrier := by
    have h := hd.geometry cov
    exact R.toDefFnGammaRep.reindex_properCarrier cov φ φ.toRV.inverse.targetWeight
      h.1 h.2.2.1 R.properCarrier
  structural_ne_zero p hp := R.structural_ne_zero (φ.map p.1, p.2) hp.2
  form_invariant := by
    have h := hd.geometry cov
    exact (R.toDefFnGammaRep.reindex_properForm cov φ φ.toRV.inverse.targetWeight
      h.1 h.2.2.1 R.form_invariant R.form_bounded).1
  form_bounded := by
    obtain ⟨δ, hδ⟩ := R.form_bounded
    exact ⟨δ, fun p => hδ ⟨_, p.property.2⟩⟩

theorem DefFnGammaPaperDiamondRep.toDiamondRep_reindexOfGeometric (φ : ΓBij S B A)
    (hd : IsGeometricDiamondReindex φ.toRV) (R : ΓPaperRep S A) :
    (R.reindexOfGeometric H cov φ hd).toDiamondRep = R.toDiamondRep.reindexOfGeometric H cov φ hd := rfl

namespace DefFnGammaPaperDiamond

/-- A geometric diamond reindexing induces an unweighted equivalence on finite sums of proper signed pairs. -/
@[expose] def reindexLinearEquivOfGeometric (φ : ΓBij S B A)
    (hd : IsGeometricDiamondReindex φ.toRV) :
    letI _quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
    letI _additionA := addition H fibers cov Γ (A := A)
    letI _scalarsA := scalars H fibers cov Γ (A := A)
    letI _additionB := addition H fibers cov Γ (A := B)
    letI _scalarsB := scalars H fibers cov Γ (A := B)
    ΓPaperFn H fibers cov Γ A ≃ₗ[(ΓQdb S)ᵐᵒᵖ] ΓPaperFn H fibers cov Γ B := by
  letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
  letI additionA := addition H fibers cov Γ (A := A)
  letI scalarsA := scalars H fibers cov Γ (A := A)
  letI additionB := addition H fibers cov Γ (A := B)
  letI scalarsB := scalars H fibers cov Γ (A := B)
  let MA := diamondGammaFunctionModule H fibers cov Γ A
  let MB := diamondGammaFunctionModule H fibers cov Γ B
  letI diamondAdditionA := MA.addition
  letI diamondScalarsA := MA.scalars
  letI diamondAdditionB := MB.addition
  letI diamondScalarsB := MB.scalars
  exact (toDiamondLinearEquiv H fibers cov Γ (A := A)).trans
    ((DefFnGammaDiamond.reindexLinearEquivOfGeometric H fibers cov Γ φ hd).trans
      (toDiamondLinearEquiv H fibers cov Γ (A := B)).symm)

theorem reindexLinearEquivOfGeometric_mk (φ : ΓBij S B A)
    (hd : IsGeometricDiamondReindex φ.toRV) (U : Multiset (ΓPaperRep S A)) :
    reindexLinearEquivOfGeometric H fibers cov Γ φ hd (mk H fibers cov Γ U) =
      mk H fibers cov Γ (U.map (DefFnGammaPaperDiamondRep.reindexOfGeometric H cov φ hd)) := by
  let _quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
  let _additionA := addition H fibers cov Γ (A := A)
  let _scalarsA := scalars H fibers cov Γ (A := A)
  let _additionB := addition H fibers cov Γ (A := B)
  let _scalarsB := scalars H fibers cov Γ (A := B)
  let MA := diamondGammaFunctionModule H fibers cov Γ A
  let MB := diamondGammaFunctionModule H fibers cov Γ B
  let _diamondAdditionA := MA.addition
  let _diamondScalarsA := MA.scalars
  let _diamondAdditionB := MB.addition
  let _diamondScalarsB := MB.scalars
  apply (toDiamondLinearEquiv H fibers cov Γ (A := B)).injective
  rw [reindexLinearEquivOfGeometric, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, toDiamondLinearEquiv_mk, toDiamondLinearEquiv_mk,
    map_multiset_sum, Multiset.map_map, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro R _
  simp only [Function.comp_apply, DefFnGammaPaperDiamondRep.cls,
    DefFnGammaDiamond.reindexLinearEquivOfGeometric_mk,
    DefFnGammaPaperDiamondRep.toDiamondRep_reindexOfGeometric]

end DefFnGammaPaperDiamond

end IntegrationTCVF.Section5

module

public import TCVFSection5.Integrals
public import TCVFSection5.IntegralsGamma
public import TCVFSection5.DefFnRight
public import TCVFSection5.DefinableFunctions
public import TCVFSection5.IntegralsSupplementsReindex
import all TCVFSection5.IntegralsPushforward
import all TCVFSection5.IntegralsFubiniEndpoints

/-! Unweighted pullback of proper RV-valued definable functions. -/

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

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "DbScalars" => RingCon.Quotient (ispDbRingCon S)

local instance instRVGeometricReindexTopology : TopologicalSpace K := Preorder.topology K

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)

private theorem unweightedPullbackPair {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (φ : DefFnBijection S B A)
    (hB : MuVFObject.IsProperInvariantObject φ.inverse.targetWeight.object)
    (hc : ContinuousOn φ.map B) {m k : ℕ} (U V : ContractionPair S n m k)
    (hp : IsProperInvariantPair (L := L) (P := P) U.carrier U.form)
    (hcar : ∀ b t, (b, t) ∈ V.carrier ↔ b ∈ B ∧ (φ.map b, t) ∈ U.carrier)
    (hform : ∀ b t, b ∈ B → (φ.map b, t) ∈ U.carrier → V.form (b, t) = U.form (φ.map b, t)) :
    IsProperInvariantPair (L := L) (P := P) V.carrier V.form := by
  let σ := φ.inverse.targetWeight
  exact φ.proper_pullback_pair cov σ (σ.bounded_of_proper hB) (σ.exists_form_radius cov hB)
    (fun _ => φ.exists_radius cov σ hB hc) U V hp hcar
    (fun b t hb ht => (hform b t hb ht).trans (mul_one (U.form (φ.map b, t))).symm)

private def reindexProperRVRep {F : OrderedFieldTerms L} (cov : CovarianceInputs (L := L) O P F)
    (φ : DefFnBijection S B A) (hB : MuVFObject.IsProperInvariantObject φ.inverse.targetWeight.object)
    (hc : ContinuousOn φ.map B) (R : DefFnDiamondRep S A) : DefFnDiamondRep S B where
  toDefFnRep := R.toDefFnRep.reindex φ
  proper J := unweightedPullbackPair cov φ hB hc (R.toDefFnRep.patternPair J)
    ((R.toDefFnRep.reindex φ).patternPair J) (R.proper J) (fun _ _ => and_assoc)
    (fun b t hb ht => ((R.toDefFnRep.reindex φ).patternPair_form_of_mem J (b, t) ⟨hb, ht.1⟩).trans
      (R.toDefFnRep.patternPair_form_of_mem J (φ.map b, t) ht.1).symm)

include fibers in
private theorem reindexProperRVRep_value (φ : DefFnBijection S B A)
    (hB : MuVFObject.IsProperInvariantObject φ.inverse.targetWeight.object) (hc : ContinuousOn φ.map B)
    (R : DefFnDiamondRep S A) (b : Fin n → K) (hb : b ∈ B) :
    (reindexProperRVRep cov φ hB hc R).value b =
      (MutuallyGeneratedAt.base_eq H φ hb ▸ R.value (φ.map b)) := by
  let a := φ.map b
  have hbase : baseAt S a = baseAt S b := MutuallyGeneratedAt.base_eq H φ hb
  let hle : ∀ s, (baseAt S a).carrier s ⊆ (baseAt S b).carrier s := hbase ▸ fun _ => Subset.rfl
  let Z := reindexProperRVRep cov φ hB hc R
  rw [ispDbQuotientBaseChange_of_eq hle (fibers a).rv hbase]
  simp only [DefFnDiamondRep.value, DefFnDiamondRep.fiberClass, map_sum]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun i _ => ?_
  let U := R.toDefFnRep.patternPair J
  let V : ContractionPair S n (J.card + R.l) J.card := Z.toDefFnRep.patternPair J
  let X : (muRVdb M₀ (baseAt S a)).Obj i.val :=
    ⟨U.fiberComponent a i.val, U.proper_fiberComponent_doublyBounded a (R.proper J) i.val⟩
  let Y : (muRVdb M₀ (baseAt S b)).Obj i.val :=
    ⟨V.fiberComponent b i.val, V.proper_fiberComponent_doublyBounded b (Z.proper J) i.val⟩
  change (ispDbRingCon (baseAt S b)).mk' ((muRVdb M₀ (baseAt S b)).cls Y) =
    ispDbQuotientBaseChange hle ((ispDbRingCon (baseAt S a)).mk' ((muRVdb M₀ (baseAt S a)).cls X))
  rw [ispDbQuotientBaseChange_cls hle X]
  refine congrArg (fun W : (muRVdb M₀ (baseAt S b)).Obj i.val =>
    (ispDbRingCon (baseAt S b)).mk' ((muRVdb M₀ (baseAt S b)).cls W)) (Subtype.ext ?_)
  have he (t : Fin (J.card + R.l + 1) → RV0 O) :
      t ∈ (V.fiberLe b).carrier ↔ t ∈ (U.fiberLe a).carrier := by
    refine (WeightPoint.mem_graphFiber V b t).trans
      (Iff.trans ?_ (WeightPoint.mem_graphFiber U a t).symm)
    have hc' : (b, Fin.init t) ∈ V.carrier ↔ (a, Fin.init t) ∈ U.carrier :=
      ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hb, h.1⟩, h.2⟩⟩
    have hform (ht : (a, Fin.init t) ∈ U.carrier) :
        V.form (b, Fin.init t) = U.form (a, Fin.init t) :=
      (Z.toDefFnRep.patternPair_form_of_mem J (b, Fin.init t) (hc'.mpr ht).1).trans
        (R.toDefFnRep.patternPair_form_of_mem J (a, Fin.init t) ht.1).symm
    exact ⟨fun ⟨hs, ht⟩ => ⟨hc'.mp hs, ht.trans (hform (hc'.mp hs))⟩,
      fun ⟨hs, ht⟩ => ⟨hc'.mpr hs, ht.trans (hform hs).symm⟩⟩
  change V.fiberComponent b i.val = baseChangeObj hle (U.fiberComponent a i.val)
  apply componentOfProj_congr (Nat.le.step V.head.le) (Fin.last (J.card + R.l)) (Set.ext he)
    (V.graphFiber_definable b) (SortedDefinableOver.mono (U.graphFiber_definable a) hle)
    (V.graphFamily.finiteFibers b) (U.graphFamily.finiteFibers a)
    (fun _ ht => V.graphFamily_form_ne_zero ht) (fun _ ht => U.graphFamily_form_ne_zero ht)

private def reindexProperRV (φ : DefFnBijection S B A)
    (hB : MuVFObject.IsProperInvariantObject φ.inverse.targetWeight.object) (hc : ContinuousOn φ.map B) :
    DefFnDiamond S A → DefFnDiamond S B :=
  Quotient.map (reindexProperRVRep cov φ hB hc) fun {R T} h => funext fun b : B => by
    change (fun a : A => R.value a.val) = (fun a : A => T.value a.val) at h
    change (reindexProperRVRep cov φ hB hc R).value b.val =
      (reindexProperRVRep cov φ hB hc T).value b.val
    have hv : R.value (φ.map b.val) = T.value (φ.map b.val) :=
      congrFun h ⟨φ.map b.val, φ.bijOn.mapsTo b.property⟩
    rw [reindexProperRVRep_value H fibers cov φ hB hc R b.val b.property,
      reindexProperRVRep_value H fibers cov φ hB hc T b.val b.property, hv]

private theorem reindexProperRV_value (φ : DefFnBijection S B A)
    (hB : MuVFObject.IsProperInvariantObject φ.inverse.targetWeight.object) (hc : ContinuousOn φ.map B)
    (f : DefFnDiamond S A) (b : B) : (reindexProperRV H fibers cov φ hB hc f).value b =
      (MutuallyGeneratedAt.base_eq H φ b.property ▸ f.value ⟨φ.map b.val, φ.bijOn.mapsTo b.property⟩) :=
  Quotient.inductionOn f fun R => reindexProperRVRep_value H fibers cov φ hB hc R b.val b.property

private def reindexProperRVLinearEquiv (φ : DefFnBijection S B A)
    (hB : MuVFObject.IsProperInvariantObject φ.inverse.targetWeight.object)
    (hA : MuVFObject.IsProperInvariantObject φ.targetWeight.object)
    (hc : ContinuousOn φ.map B) (hi : ContinuousOn φ.inverse.map A) :
    letI _scalarSemiring := RingCon.instSemiringQuotient (ispDbRingCon S)
    let MA := diamondFunctionModule H fibers cov A
    let MB := diamondFunctionModule H fibers cov B
    letI _sourceAddition := MA.addition
    letI _sourceModule := MA.scalars
    letI _targetAddition := MB.addition
    letI _targetModule := MB.scalars
    DefFnDiamond S A ≃ₗ[DbScalarsᵐᵒᵖ] DefFnDiamond S B := by
  letI _scalarSemiring := RingCon.instSemiringQuotient (ispDbRingCon S)
  let MA := diamondFunctionModule H fibers cov A
  let MB := diamondFunctionModule H fibers cov B
  letI _sourceAddition := MA.addition
  letI _sourceModule := MA.scalars
  letI _targetAddition := MB.addition
  letI _targetModule := MB.scalars
  let F := reindexProperRV H fibers cov φ hB hc
  let G := reindexProperRV H fibers cov φ.inverse hA hi
  have cancel {D D' : Set (Fin n → K)} (φ : DefFnBijection S D D') (ψ : DefFnBijection S D' D)
      (h : LeftInvOn ψ.map φ.map D) (hD : MuVFObject.IsProperInvariantObject φ.inverse.targetWeight.object)
      (hD' : MuVFObject.IsProperInvariantObject ψ.inverse.targetWeight.object)
      (hc : ContinuousOn φ.map D) (hi : ContinuousOn ψ.map D') (R : DefFnDiamondRep S D) :
      reindexProperRV H fibers cov φ hD hc (reindexProperRV H fibers cov ψ hD' hi ⟦R⟧) = ⟦R⟧ := by
    apply Quotient.sound
    funext b
    change (reindexProperRVRep cov φ hD hc (reindexProperRVRep cov ψ hD' hi R)).value b.val =
      R.value b.val
    rw [reindexProperRVRep_value H fibers cov φ hD hc _ b.val b.property,
      reindexProperRVRep_value H fibers cov ψ hD' hi _ _ (φ.bijOn.mapsTo b.property)]
    exact defFn_value_reindex_cancel (D := fun T => (ispDbRingCon T).Quotient)
      H R.value φ ψ h b.property
  refine
    { toFun := F
      invFun := G
      left_inv := Quotient.ind (cancel φ.inverse φ φ.inverse_right hA hB hi hc)
      right_inv := Quotient.ind (cancel φ φ.inverse φ.inverse_left hB hA hc hi)
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    apply DefFnDiamond.ext
    intro b
    change (F (MA.addition.add f g)).value b = (MB.addition.add (F f) (F g)).value b
    simp only [MB.eval_add, F, reindexProperRV_value, MA.eval_add, transport_ispDb_add]
  · intro q f
    apply DefFnDiamond.ext
    intro b
    change (F (MA.scalars.smul q f)).value b = (MB.scalars.smul q (F f)).value b
    simp only [MB.eval_smul H.rv, F, reindexProperRV_value, MA.eval_smul H.rv]
    exact transport_ispDb_smul_right (MutuallyGeneratedAt.base_eq H φ b.property)
      (le_baseAt (φ.map b.val)) (le_baseAt b.val) q.unop _

/-- The fiber over a source point is the original proper fiber at its image. -/
@[expose] def DefFnDiamondRep.reindexOfGeometric {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (φ : DefFnBijection S B A)
    (hd : IsGeometricDiamondReindex φ) (R : DefFnDiamondRep S A) : DefFnDiamondRep S B where
  toDefFnRep := R.toDefFnRep.reindex φ
  proper := by
    have h := hd.geometry cov
    exact (reindexProperRVRep cov φ h.1 h.2.2.1 R).proper

/-- Unweighted pullback along a geometric diamond reindexing is a right linear equivalence. -/
def DefFnDiamond.reindexLinearEquivOfGeometric (φ : DefFnBijection S B A)
    (hd : IsGeometricDiamondReindex φ) :
    letI _scalarSemiring := RingCon.instSemiringQuotient (ispDbRingCon S)
    let MA := diamondFunctionModule H fibers cov A
    let MB := diamondFunctionModule H fibers cov B
    letI _sourceAddition := MA.addition
    letI _sourceModule := MA.scalars
    letI _targetAddition := MB.addition
    letI _targetModule := MB.scalars
    DefFnDiamond S A ≃ₗ[DbScalarsᵐᵒᵖ] DefFnDiamond S B :=
  let h := hd.geometry cov
  reindexProperRVLinearEquiv H fibers cov φ h.1 h.2.1 h.2.2.1 h.2.2.2

@[simp] theorem DefFnDiamond.reindexLinearEquivOfGeometric_mk (φ : DefFnBijection S B A)
    (hd : IsGeometricDiamondReindex φ) (R : DefFnDiamondRep S A) :
    reindexLinearEquivOfGeometric H fibers cov φ hd (⟦R⟧ : DefFnDiamond S A) =
      ⟦R.reindexOfGeometric cov φ hd⟧ := by
  unfold reindexLinearEquivOfGeometric reindexProperRVLinearEquiv
  rfl

/-- Unweighted pullback of a proper RV pair keeps its structural coordinates and form. -/
@[expose] def DefFnPaperDiamondRep.reindexOfGeometric {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (φ : DefFnBijection S B A)
    (hd : IsGeometricDiamondReindex φ) (R : DefFnPaperDiamondRep S A) : DefFnPaperDiamondRep S B where
  toDefFnRep := R.toDefFnRep.reindex φ
  properPair := by
    obtain ⟨hB, _, hc, _⟩ := hd.geometry cov
    let Z := R.toDefFnRep.reindex φ
    let U := R.toDefFnRep.fullPair R.struct_ne_zero R.toDefFnRep.formExt
      (fun x => R.toDefFnRep.formExt_of_mem x.property)
    let V := Z.fullPair (fun p hp => R.struct_ne_zero (φ.map p.1, p.2) hp.2) Z.formExt
      (fun x => Z.formExt_of_mem x.property)
    exact unweightedPullbackPair cov φ hB hc U V R.properPair (fun _ _ => Iff.rfl)
      (fun b t hb ht => (Z.formExt_of_mem (p := (b, t)) ⟨hb, ht⟩).trans
        (R.toDefFnRep.formExt_of_mem (p := (φ.map b, t)) ht).symm)
  struct_ne_zero p hp := R.struct_ne_zero (φ.map p.1, p.2) hp.2

namespace DefFnPaperDiamond

/-- Geometric reindexing induces a right linear equivalence on finite sums of proper RV pairs. -/
@[expose] def reindexLinearEquivOfGeometric (φ : DefFnBijection S B A)
    (hd : IsGeometricDiamondReindex φ) :
    letI _scalarSemiring := RingCon.instSemiringQuotient (ispDbRingCon S)
    letI _additionA := addCommMonoid H fibers cov (A := A)
    letI _scalarsA := module H fibers cov (A := A)
    letI _additionB := addCommMonoid H fibers cov (A := B)
    letI _scalarsB := module H fibers cov (A := B)
    DefFnPaperDiamond H fibers cov A ≃ₗ[DbScalarsᵐᵒᵖ] DefFnPaperDiamond H fibers cov B := by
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
    ((DefFnDiamond.reindexLinearEquivOfGeometric H fibers cov φ hd).trans
      (toDiamondLinearEquiv H fibers cov (A := B)).symm)

theorem reindexLinearEquivOfGeometric_mk (φ : DefFnBijection S B A)
    (hd : IsGeometricDiamondReindex φ) (U : Multiset (DefFnPaperDiamondRep S A)) :
    reindexLinearEquivOfGeometric H fibers cov φ hd (mk H fibers cov U) =
      mk H fibers cov (U.map (DefFnPaperDiamondRep.reindexOfGeometric cov φ hd)) := by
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
  rw [reindexLinearEquivOfGeometric, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, toDiamondLinearEquiv_mk, toDiamondLinearEquiv_mk,
    map_multiset_sum, Multiset.map_map, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro R _
  simp only [Function.comp_apply, DefFnPaperDiamondRep.cls, DefFnDiamond.reindexLinearEquivOfGeometric_mk]
  rfl

end DefFnPaperDiamond

end IntegrationTCVF.Section5

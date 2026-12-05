module

public import TCVFSection5.IntegralsLinear
public import TCVFSection5.IntegralsDiamondChange
import all TCVFSection5.IntegralsFubiniRuns
import all TCVFSection5.StandardContractions
import all TCVFSection5.IntegralsLinear
import all TCVFSection5.IntegralsChangeVariables
import all TCVFSection5.IntegralsFubiniEndpoints

/-!
# Jacobian pushforward

The Jacobian transformation descends to linear equivalences of ordinary and
proper definable functions. Theorem 5.34 proves that these preserve integration.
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
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n : ℕ} {A B : Set (Fin n → K)}

attribute [local instance] instPreorderTopologyIntegrals

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)

local notation "dimS" => MuVFInputs.toVFDimensionInputs (IntegrationBaseInputs.dim H)
local notation "regs" => (fun a =>
  RVAlgebraInputs.toRVRegularityInputs (IntegrationBaseInputs.rv (fibers a)))

local notation "DbScalars" => RingCon.Quotient (ispDbRingCon S)

private theorem DefFnRep.value_jacobianTransform (φ : DefFnBijection S B A) (σ : DefFnWeight S B)
    (R : DefFnRep S A) (b : Fin n → K) (I : RVRegularityInputs (baseAt S b))
    (w : RV0 O) (hw₀ : w ≠ 0) (hw : isRVSet M₀ (baseAt S b) {t : Fin 1 → RV0 O | t 0 = w})
    (h : σ.val b = w) :
    (R.jacobianTransform φ σ).value b = (R.reindex φ).value b *
      (ispRingCon (baseAt S b)).mk' ((muRV M₀ (baseAt S b)).cls (weightPoint w hw₀ hw)) := by
  unfold DefFnRep.value
  rw [← map_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  refine WeightPoint.cls_eq_mul I ((R.reindex φ).fiberComponent b i)
    ((R.jacobianTransform φ σ).fiberComponent b i) rfl w hw₀ hw ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩ he
  have he' : x = y := eq_of_heq he
  subst y
  change (R.reindex φ).form ⟨(b, x), hx.1⟩ * w =
    (R.reindex φ).form ⟨(b, x), hy.1⟩ * σ.val b
  rw [h]

include H fibers cov in
/-- Changing either representative leaves the Jacobian transformation equivalent.
Both weights represent the same VF Jacobian off their exceptional sets. -/
theorem jacobianTransform_congr (φ : DefFnBijection S B A)
    {σ τ : DefFnWeight S B} (hs : RepresentsVFJacobian φ σ) (ht : RepresentsVFJacobian φ τ)
    {R T : DefFnRep S A} (h : R.Equiv T) :
    (R.jacobianTransform φ σ).Equiv (T.jacobianTransform φ τ) := by
  obtain ⟨N, hN, dN, he⟩ := h
  obtain ⟨U, hU, dU, hσ⟩ := hs
  obtain ⟨V, hV, dV, hτ⟩ := ht
  obtain ⟨hN', dN'⟩ := vfDimLT_pure_preimage dimS φ.map φ.bijOn φ.graph hN dN
  let N' := {b | b ∈ B ∧ φ.map b ∈ N}
  refine ⟨N' ∪ (U ∪ V), hN'.or (hU.or hV), DefFnRep.exceptional_union dimS
    hN' (hU.or hV) dN' (DefFnRep.exceptional_union dimS hU hV dU dV), ?_⟩
  intro b hb hbN
  obtain ⟨J, hJ, hs⟩ := hσ b hb (fun hu => hbN (Or.inr (Or.inl hu)))
  obtain ⟨J', hJ', ht⟩ := hτ b hb (fun hv => hbN (Or.inr (Or.inr hv)))
  have hw : τ.val b = σ.val b := ht.trans ((congrArg (rv O) (hasVFJacobianAt_unique hJ' hJ)).trans hs.symm)
  have he' := he (φ.map b) (φ.bijOn.mapsTo hb) (fun h => hbN (Or.inl ⟨hb, h⟩))
  rw [R.value_jacobianTransform φ σ b (regs b) _ (σ.nonzero b hb) (isRVSet_weightAt σ.graph hb) rfl,
    T.value_jacobianTransform φ τ b (regs b) _ (σ.nonzero b hb) (isRVSet_weightAt σ.graph hb) hw,
    R.value_reindex H φ b hb, T.value_reindex H φ b hb, he']

@[expose] def jacobianPush (φ : DefFnBijection S B A)
    (σ : DefFnWeight S B) (hs : RepresentsVFJacobian φ σ) : DefFn dimS A → DefFn dimS B :=
  Quotient.map (DefFnRep.jacobianTransform φ σ) fun {_ _} h =>
    jacobianTransform_congr H fibers cov φ hs hs h

include H fibers cov in
theorem jacobianPush_independent (φ : DefFnBijection S B A)
    {σ τ : DefFnWeight S B} (hs : RepresentsVFJacobian φ σ) (ht : RepresentsVFJacobian φ τ) :
    jacobianPush H fibers cov φ σ hs = jacobianPush H fibers cov φ τ ht := by
  funext f
  refine Quotient.inductionOn f fun R => ?_
  exact Quotient.sound (jacobianTransform_congr H fibers cov φ hs ht
    (DefFnRep.equiv_of_value_eq fun _ => rfl))

private theorem transport_isp_add {T T' : SortedSubstructure M₀} (e : T = T')
    (x y : IspQuotient T) :
    (e ▸ (x + y) : IspQuotient T') = (e ▸ x : IspQuotient T') + (e ▸ y : IspQuotient T') := by
  subst T'
  rfl

private theorem transport_isp_smul {T T' : SortedSubstructure M₀} (e : T = T')
    (h : ∀ s, S.carrier s ⊆ T.carrier s) (h' : ∀ s, S.carrier s ⊆ T'.carrier s)
    (q : IspQuotient S) (x : IspQuotient T) :
    (e ▸ (ispQuotientBaseChange h q * x) : IspQuotient T') =
      ispQuotientBaseChange h' q * (e ▸ x : IspQuotient T') := by
  subst T'
  rfl

private theorem transport_isp_smul_right {T T' : SortedSubstructure M₀} (e : T = T')
    (h : ∀ s, S.carrier s ⊆ T.carrier s) (h' : ∀ s, S.carrier s ⊆ T'.carrier s)
    (q : IspQuotient S) (x : IspQuotient T) :
    (e ▸ (x * ispQuotientBaseChange h q) : IspQuotient T') =
      (e ▸ x : IspQuotient T') * ispQuotientBaseChange h' q := by
  subst T'
  rfl

private theorem weightPoint_mem (H' : IntegrationBaseInputs S) {w : RV0 O}
    (hw : isRVSet M₀ S {t : Fin 1 → RV0 O | t 0 = w}) : w ∈ S.carrier .rv := by
  let q : Fin 1 → RV0 O := fun _ => w
  have he : {t : Fin 1 → RV0 O | t 0 = w} = {q} := by
    ext t
    exact ⟨fun h => Set.mem_singleton_iff.mpr (funext fun i => Fin.fin_one_eq_zero i ▸ h),
      fun h => congrFun (Set.mem_singleton_iff.mp h) 0⟩
  exact rv_tuple_mem_of_definable_singleton H'.lift.elemBase q (he ▸ hw) 0

private theorem weightPoint_commute (H' : IntegrationBaseInputs S) {w : RV0 O} (h₀ : w ≠ 0)
    (hw : isRVSet M₀ S {t : Fin 1 → RV0 O | t 0 = w}) (x : IspQuotient S) :
    Commute ((ispRingCon S).mk' ((muRV M₀ S).cls (weightPoint w h₀ hw))) x := by
  obtain ⟨y, rfl⟩ := (ispRingCon S).mk'_surjective x
  apply Commute.map ?_ (ispRingCon S).mk'
  apply GradedScissors.commute_of_cls (muRV M₀ S)
  intro k U
  exact cls_point_mul_comm_rv H'.rv.laws H'.rv.sat (weightPoint_mem H' hw) h₀ U

private theorem weightPoint_db_commute (H' : IntegrationBaseInputs S) {w : RV0 O} (h₀ : w ≠ 0)
    (hw : isRVSet M₀ S {t : Fin 1 → RV0 O | t 0 = w}) (x : DbScalars) :
    Commute ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls (WeightPoint.db w h₀ hw))) x := by
  obtain ⟨y, rfl⟩ := (ispDbRingCon S).mk'_surjective x
  apply Commute.map ?_ (ispDbRingCon S).mk'
  apply GradedScissors.commute_of_cls (muRVdb M₀ S)
  intro k U
  apply forgetBoundedClass_injective H'.rv
  simp only [forgetBoundedClass_mul, forgetBoundedClass_cls]
  exact cls_point_mul_comm_rv H'.rv.laws H'.rv.sat (weightPoint_mem H' hw) h₀ U.1

include H fibers cov in
theorem jacobianPush_linearEquiv (φ : DefFnBijection S B A)
    (σ : DefFnWeight S B) (hs : RepresentsVFJacobian φ σ) :
    letI _scalarSemiring := RingCon.instSemiringQuotient (ispRingCon S)
    letI _sourceAddition := DefFn.instAddCommMonoid dimS regs A
    letI _sourceModule := DefFn.instModuleOp dimS regs A
    letI _targetAddition := DefFn.instAddCommMonoid dimS regs B
    letI _targetModule := DefFn.instModuleOp dimS regs B
    ∃ e : DefFn dimS A ≃ₗ[(IspQuotient S)ᵐᵒᵖ] DefFn dimS B,
      ∀ f, e f = jacobianPush H fibers cov φ σ hs f := by
  letI _scalarSemiring := RingCon.instSemiringQuotient (ispRingCon S)
  letI _sourceAddition := DefFn.instAddCommMonoid dimS regs A
  letI _sourceModule := DefFn.instModuleOp dimS regs A
  letI _targetAddition := DefFn.instAddCommMonoid dimS regs B
  letI _targetModule := DefFn.instModuleOp dimS regs B
  let ψ := φ.inverse
  let τ := φ.inverseWeight σ
  have hpoint {D : Set (Fin n → K)} {R T : DefFnRep S D}
      (h : ∀ a ∈ D, R.value a = T.value a) : (⟦R⟧ : DefFn dimS D) = ⟦T⟧ :=
    Quotient.sound ⟨∅, ⟨.falsum, fun _ => Iff.rfl⟩, vfDimLT_empty n, fun a ha _ => h a ha⟩
  let inv : DefFn dimS B → DefFn dimS A :=
    Quotient.map (DefFnRep.jacobianTransform ψ τ) (fun {_ _} h => by
      obtain ⟨N, hN, dN, hf⟩ := h
      obtain ⟨hN', dN'⟩ := vfDimLT_pure_preimage dimS ψ.map ψ.bijOn ψ.graph hN dN
      refine ⟨{a | a ∈ A ∧ ψ.map a ∈ N}, hN', dN', fun a ha hNa => ?_⟩
      rw [DefFnRep.value_jacobianTransform ψ τ _ a (regs a) _ (τ.nonzero a ha)
          (isRVSet_weightAt τ.graph ha) rfl,
        DefFnRep.value_jacobianTransform ψ τ _ a (regs a) _ (τ.nonzero a ha)
          (isRVSet_weightAt τ.graph ha) rfl,
        DefFnRep.value_reindex H ψ _ a ha,
        DefFnRep.value_reindex H ψ _ a ha,
        hf _ (ψ.bijOn.mapsTo ha) (fun h => hNa ⟨ha, h⟩)])
  let e : DefFn dimS A ≃ DefFn dimS B := {
    toFun := jacobianPush H fibers cov φ σ hs
    invFun := inv
    left_inv := Quotient.ind fun R => by
      change (⟦(R.jacobianTransform φ σ).jacobianTransform ψ τ⟧ : DefFn dimS A) = ⟦R⟧
      apply hpoint
      refine fun a ha => DefFnRep.value_jacobianTransform_cancel ψ φ φ.inverse_right τ σ ?_ R ha
      exact fun a ha => mul_inv_cancel₀ (G₀ := RV0 O) (σ.nonzero _ (ψ.bijOn.mapsTo ha))
    right_inv := Quotient.ind fun R => by
      change (⟦(R.jacobianTransform ψ τ).jacobianTransform φ σ⟧ : DefFn dimS B) = ⟦R⟧
      apply hpoint
      refine fun b hb => DefFnRep.value_jacobianTransform_cancel φ ψ φ.inverse_left σ τ ?_ R hb
      intro b hb
      change (σ.val (φ.inverse.map (φ.map b)))⁻¹ * σ.val b = 1
      rw [φ.inverse_left hb, inv_mul_cancel₀ (G₀ := RV0 O) (σ.nonzero b hb)] }
  refine ⟨{ e with map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · refine fun f g => Quotient.inductionOn₂ f g fun R T => ?_
    change (⟦(R.add T).jacobianTransform φ σ⟧ : DefFn dimS B) =
      ⟦(R.jacobianTransform φ σ).add (T.jacobianTransform φ σ)⟧
    apply hpoint
    intro b hb
    letI _fiberScalars := RingCon.instSemiringQuotient (ispRingCon (baseAt S b))
    let w := σ.val b
    have hw₀ := σ.nonzero b hb
    have hw := isRVSet_weightAt σ.graph hb
    rw [DefFnRep.value_add _ _ b (regs b)]
    simp only [DefFnRep.value_jacobianTransform φ σ _ b (regs b) w hw₀ hw rfl,
      DefFnRep.value_reindex H φ _ b hb]
    rw [DefFnRep.value_add R T (φ.map b) (regs (φ.map b)),
      transport_isp_add (MutuallyGeneratedAt.base_eq H φ hb)]
    exact add_mul _ _ _
  · refine fun q f => Quotient.inductionOn f fun R => ?_
    change (⟦(DefFnRep.smulRepRight regs q.unop R).jacobianTransform φ σ⟧ : DefFn dimS B) =
      ⟦DefFnRep.smulRepRight regs q.unop (R.jacobianTransform φ σ)⟧
    apply hpoint
    intro b hb
    letI _fiberScalars := RingCon.instSemiringQuotient (ispRingCon (baseAt S b))
    let w := σ.val b
    have hw₀ := σ.nonzero b hb
    have hw := isRVSet_weightAt σ.graph hb
    rw [DefFnRep.value_smulRepRight regs q.unop _ b]
    simp only [DefFnRep.value_jacobianTransform φ σ _ b (regs b) w hw₀ hw rfl,
      DefFnRep.value_reindex H φ _ b hb]
    rw [DefFnRep.value_smulRepRight regs q.unop R (φ.map b),
      transport_isp_smul_right (MutuallyGeneratedAt.base_eq H φ hb) (le_baseAt (φ.map b)) (le_baseAt b),
      mul_assoc, mul_assoc]
    exact congrArg (_ * ·) (weightPoint_commute (fibers b) hw₀ hw _).eq.symm

include H fibers cov in
/-- Theorem 5.34 on equivalence classes. -/
theorem theorem_5_34 (φ : DefFnBijection S B A)
    (σ : DefFnWeight S B) (hs : RepresentsVFJacobian φ σ) (f : DefFn dimS A) :
    integralOn H fibers cov f = integralOn H fibers cov (jacobianPush H fibers cov φ σ hs f) := by
  classical
  refine Quotient.inductionOn f fun R => ?_
  obtain ⟨N, hN, hdim, hσ⟩ := hs
  change R.integral H fibers cov = (R.jacobianTransform φ σ).integral H fibers cov
  unfold DefFnRep.integral DefFnRep.liftClass
  congr 1
  apply Finset.sum_congr rfl
  intro J _
  symm
  apply GradedScissors.cls_eq_of_iso (C := muVF S)
  refine ContractionPair.sharp_isomorphic_of_change H.dim _ _ φ.map φ.bijOn φ.graph
    (fun p hp => R.subset _ hp.1) (fun b t => ?_) hN hdim ?_
  · change ((b ∈ B ∧ (φ.map b, R.unpackPattern J t) ∈ R.carrier) ∧ _) ↔
      b ∈ B ∧ (φ.map b, R.unpackPattern J t) ∈ R.carrier ∧ _
    exact and_assoc
  · rintro ⟨b, t⟩ ⟨⟨hb, hr⟩, hn⟩ hbN
    obtain ⟨J₀, hJ, hval⟩ := hσ b hb hbN
    refine ⟨J₀, hJ, ?_⟩
    calc
      _ = R.form ⟨(φ.map b, R.unpackPattern J t), hr⟩ * σ.val b :=
        (R.jacobianTransform φ σ).patternPair_form_of_mem J (b, t) ⟨hb, hr⟩
      _ = _ := congrArg₂ (· * ·) (R.patternPair_form_of_mem J (φ.map b, t) hr).symm hval

include H cov in
private theorem jacobianTransform_proper_of_radius (φ : DefFnBijection S B A)
    (σ ρ : DefFnWeight S B) (hp : MuVFObject.IsProperInvariantObject ρ.object)
    (hc : ContinuousOn φ.map B)
    (hσ : ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ a ∈ B, ∀ b ∈ openPolydisc O a γ,
      b ∈ B ∧ σ.val b = σ.val a)
    (R : DefFnDiamondRep S A) (J : Finset (Fin R.m)) :
    IsProperInvariantPair (L := L) (P := P)
      ((R.toDefFnRep.jacobianTransform φ σ).patternPair J).carrier
      ((R.toDefFnRep.jacobianTransform φ σ).patternPair J).form := by
  refine φ.proper_pullback_pair cov σ (ρ.bounded_of_proper hp) hσ (fun _ => φ.exists_radius cov ρ hp hc)
    (R.toDefFnRep.patternPair J) ((R.toDefFnRep.jacobianTransform φ σ).patternPair J)
    (R.proper J) (fun b t => ?_) (fun b t hb ht => ?_)
  · exact and_assoc
  · exact ((R.toDefFnRep.jacobianTransform φ σ).patternPair_form_of_mem J (b, t) ⟨hb, ht.1⟩).trans
      (congrArg (fun w : RV0 O => w * σ.val b)
        (R.toDefFnRep.patternPair_form_of_mem J (φ.map b, t) ht.1).symm)

include H cov in
theorem jacobianTransform_proper (φ : DefFnBijection S B A) (σ : DefFnWeight S B)
    (hd : IsDiamondChange φ σ) (R : DefFnDiamondRep S A) :
    ∀ J, IsProperInvariantPair (L := L) (P := P)
      ((R.toDefFnRep.jacobianTransform φ σ).patternPair J).carrier
      ((R.toDefFnRep.jacobianTransform φ σ).patternPair J).form :=
  jacobianTransform_proper_of_radius H cov φ σ σ hd.source_target_proper.1
    (hd.continuousOn cov) (σ.exists_form_radius cov hd.source_target_proper.1) R

@[expose] def DefFnDiamondRep.jacobianTransform (H : IntegrationBaseInputs S)
    (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
    (cov : CovarianceInputs (L := L) O P H.rv.terms)
    (φ : DefFnBijection S B A) (σ : DefFnWeight S B)
    (hd : IsDiamondChange φ σ) (R : DefFnDiamondRep S A) : DefFnDiamondRep S B :=
  ⟨R.toDefFnRep.jacobianTransform φ σ, jacobianTransform_proper H cov φ σ hd R⟩

include H fibers in
private theorem DefFnDiamondRep.value_jacobianTransform_of_proper (φ : DefFnBijection S B A)
    (σ : DefFnWeight S B) (R : DefFnDiamondRep S A)
    (hproper : ∀ J, IsProperInvariantPair (L := L) (P := P)
      ((R.toDefFnRep.jacobianTransform φ σ).patternPair J).carrier
      ((R.toDefFnRep.jacobianTransform φ σ).patternPair J).form)
    (b : Fin n → K) (hb : b ∈ B) (w : RV0 O) (h₀ : w ≠ 0)
    (hw : isRVSet M₀ (baseAt S b) {t : Fin 1 → RV0 O | t 0 = w}) (he : σ.val b = w) :
    (⟨R.toDefFnRep.jacobianTransform φ σ, hproper⟩ : DefFnDiamondRep S B).value b =
      (MutuallyGeneratedAt.base_eq H φ hb ▸ R.value (φ.map b)) *
        (ispDbRingCon (baseAt S b)).mk' ((muRVdb M₀ (baseAt S b)).cls (WeightPoint.db w h₀ hw)) := by
  let a := φ.map b
  have hbase : baseAt S a = baseAt S b := MutuallyGeneratedAt.base_eq H φ hb
  let hle : ∀ s, (baseAt S a).carrier s ⊆ (baseAt S b).carrier s := hbase ▸ fun _ => Subset.rfl
  letI _fiberScalars := RingCon.instSemiringQuotient (ispDbRingCon (baseAt S b))
  rw [ispDbQuotientBaseChange_of_eq hle (fibers a).rv hbase]
  simp only [value, fiberClass, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro J _
  apply Finset.sum_congr rfl
  intro i _
  let C := muRVdb M₀ (baseAt S b)
  let U : (muRVdb M₀ (baseAt S a)).Obj i.val :=
    ⟨(R.toDefFnRep.patternPair J).fiberComponent a i.val,
      (R.toDefFnRep.patternPair J).proper_fiberComponent_doublyBounded a (R.proper J) i.val⟩
  let W := WeightPoint.db w h₀ hw
  have hcar (t : Fin (J.card + R.l) → RV0 O) :
      (b, t) ∈ ((R.toDefFnRep.jacobianTransform φ σ).patternPair J).carrier ↔
        (a, t) ∈ (R.toDefFnRep.patternPair J).carrier := by
    change ((b ∈ B ∧ (a, R.toDefFnRep.unpackPattern J t) ∈ R.carrier) ∧
        (∀ j : Fin J.card, t (Fin.castAdd R.l j) ≠ 0)) ↔
      (a, R.toDefFnRep.unpackPattern J t) ∈ R.carrier ∧
        (∀ j : Fin J.card, t (Fin.castAdd R.l j) ≠ 0)
    simp only [hb, true_and]
  have hform (t : Fin (J.card + R.l) → RV0 O) (ht : (a, t) ∈ (R.toDefFnRep.patternPair J).carrier) :
      ((R.toDefFnRep.jacobianTransform φ σ).patternPair J).form (b, t) =
        (R.toDefFnRep.patternPair J).form (a, t) * w := by
    exact ((R.toDefFnRep.jacobianTransform φ σ).patternPair_form_of_mem J (b, t) ⟨hb, ht.1⟩).trans
      (congrArg₂ (· * ·) (R.toDefFnRep.patternPair_form_of_mem J (a, t) ht.1).symm he)
  have hcls := WeightPoint.cls_fiberComponent_db hle (regs b)
    (R.toDefFnRep.patternPair J) ((R.toDefFnRep.jacobianTransform φ σ).patternPair J)
    (R.proper J) (hproper J) w h₀ hw hcar hform i.val
  calc
    _ = (ispDbRingCon (baseAt S b)).mk' (C.cls (dbBaseChangeObj hle U) * C.cls W) :=
      congrArg (ispDbRingCon (baseAt S b)).mk' hcls
    _ = (ispDbRingCon (baseAt S b)).mk' (C.cls (dbBaseChangeObj hle U)) *
        (ispDbRingCon (baseAt S b)).mk' (C.cls W) := map_mul _ _ _
    _ = _ := congrArg (fun x => x * (ispDbRingCon (baseAt S b)).mk' (C.cls W))
      (ispDbQuotientBaseChange_cls hle U).symm

private theorem DefFnDiamondRep.value_jacobianTransform (φ : DefFnBijection S B A)
    (σ : DefFnWeight S B) (hd : IsDiamondChange φ σ) (R : DefFnDiamondRep S A)
    (b : Fin n → K) (hb : b ∈ B) (w : RV0 O) (h₀ : w ≠ 0)
    (hw : isRVSet M₀ (baseAt S b) {t : Fin 1 → RV0 O | t 0 = w}) (he : σ.val b = w) :
    (R.jacobianTransform H fibers cov φ σ hd).value b =
      (MutuallyGeneratedAt.base_eq H φ hb ▸ R.value (φ.map b)) *
        (ispDbRingCon (baseAt S b)).mk' ((muRVdb M₀ (baseAt S b)).cls (WeightPoint.db w h₀ hw)) :=
  R.value_jacobianTransform_of_proper H fibers φ σ
    (jacobianTransform_proper H cov φ σ hd R) b hb w h₀ hw he

include H fibers cov in
theorem jacobianTransform_congr_diamond (φ : DefFnBijection S B A)
    {σ τ : DefFnWeight S B} (hs : IsDiamondChange φ σ) (ht : IsDiamondChange φ τ)
    {R T : DefFnDiamondRep S A} (h : R.Equiv T) :
    (R.jacobianTransform H fibers cov φ σ hs).Equiv (T.jacobianTransform H fibers cov φ τ ht) := by
  obtain ⟨N, hN, dN, he⟩ := h
  obtain ⟨U, hU, dU, hσ⟩ := hs.representsVFJacobian H.dim
  obtain ⟨V, hV, dV, hτ⟩ := ht.representsVFJacobian H.dim
  obtain ⟨hN', dN'⟩ := vfDimLT_pure_preimage dimS φ.map φ.bijOn φ.graph hN dN
  let N' := {b | b ∈ B ∧ φ.map b ∈ N}
  refine ⟨N' ∪ (U ∪ V), hN'.or (hU.or hV), DefFnRep.exceptional_union dimS
    hN' (hU.or hV) dN' (DefFnRep.exceptional_union dimS hU hV dU dV), ?_⟩
  intro b hb hbN
  obtain ⟨J, hJ, hs⟩ := hσ b hb (fun hu => hbN (Or.inr (Or.inl hu)))
  obtain ⟨J', hJ', ht⟩ := hτ b hb (fun hv => hbN (Or.inr (Or.inr hv)))
  have hw : τ.val b = σ.val b := ht.trans ((congrArg (rv O) (hasVFJacobianAt_unique hJ' hJ)).trans hs.symm)
  have he' := he (φ.map b) (φ.bijOn.mapsTo hb) (fun h => hbN (Or.inl ⟨hb, h⟩))
  rw [R.value_jacobianTransform H fibers cov φ σ ‹_› b hb _ (σ.nonzero b hb)
      (isRVSet_weightAt σ.graph hb) rfl,
    T.value_jacobianTransform H fibers cov φ τ ‹_› b hb _ (σ.nonzero b hb)
      (isRVSet_weightAt σ.graph hb) hw, he']

@[expose] def jacobianPushDiamond (φ : DefFnBijection S B A)
    (σ : DefFnWeight S B) (hd : IsDiamondChange φ σ) : DefFnDiamond S A → DefFnDiamond S B :=
  Quotient.map (DefFnDiamondRep.jacobianTransform H fibers cov φ σ hd) fun {_ _} h =>
    funext fun a => (DefFnDiamondRep.equiv_iff_value H fibers cov).1
      (jacobianTransform_congr_diamond H fibers cov φ hd hd
        ((DefFnDiamondRep.equiv_iff_value H fibers cov).2 (fun b hb => congrFun h ⟨b, hb⟩))) a a.property

include H fibers cov in
theorem jacobianPushDiamond_independent (φ : DefFnBijection S B A)
    {σ τ : DefFnWeight S B} (hs : IsDiamondChange φ σ) (ht : IsDiamondChange φ τ) :
    jacobianPushDiamond H fibers cov φ σ hs = jacobianPushDiamond H fibers cov φ τ ht := by
  funext f
  refine Quotient.inductionOn f fun R => Quotient.sound (funext fun a => ?_)
  exact (DefFnDiamondRep.equiv_iff_value H fibers cov).1
    (jacobianTransform_congr_diamond H fibers cov φ hs ht
      ((DefFnDiamondRep.equiv_iff_value H fibers cov).2 fun _ _ => rfl)) a a.property

set_option maxHeartbeats 800000 in
private theorem DefFnDiamondRep.value_cancel
    (φ : DefFnBijection S B A) (ψ : DefFnBijection S A B) (hl : LeftInvOn ψ.map φ.map B)
    (σ : DefFnWeight S B) (τ : DefFnWeight S A)
    (hw : ∀ b ∈ B, τ.val (φ.map b) * σ.val b = 1) (R : DefFnDiamondRep S B)
    (hp : ∀ J, IsProperInvariantPair (L := L) (P := P)
      (((R.toDefFnRep.jacobianTransform ψ τ).jacobianTransform φ σ).patternPair J).carrier
      (((R.toDefFnRep.jacobianTransform ψ τ).jacobianTransform φ σ).patternPair J).form)
    {b : Fin n → K} (hb : b ∈ B) :
    (⟨(R.toDefFnRep.jacobianTransform ψ τ).jacobianTransform φ σ, hp⟩ : DefFnDiamondRep S B).value b =
      R.value b := by
  have ha := φ.bijOn.mapsTo hb
  have he := hl hb
  let C := muRVdb M₀ (baseAt S b)
  let Z : DefFnDiamondRep S B := ⟨(R.toDefFnRep.jacobianTransform ψ τ).jacobianTransform φ σ, hp⟩
  change (ispDbRingCon (baseAt S b)).mk' (Z.fiberClass b) =
    (ispDbRingCon (baseAt S b)).mk' (R.fiberClass b)
  apply congrArg (ispDbRingCon (baseAt S b)).mk'
  unfold DefFnDiamondRep.fiberClass
  apply Finset.sum_congr rfl
  intro J _
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (C.cls (k := i.val))
  apply Subtype.ext
  apply ContractionPair.fiberComponent_congr
  intro t
  refine (WeightPoint.mem_graphFiber (Z.toDefFnRep.patternPair J) b t).trans
    (Iff.trans ?_ (WeightPoint.mem_graphFiber (R.toDefFnRep.patternPair J) b t).symm)
  let x := Fin.init t
  let U := R.toDefFnRep
  let V := U.jacobianTransform ψ τ
  let W := V.jacobianTransform φ σ
  have hc : (b, x) ∈ (W.patternPair J).carrier ↔ (b, x) ∈ (U.patternPair J).carrier := by
    change ((b ∈ B ∧ φ.map b ∈ A ∧ (ψ.map (φ.map b), U.unpackPattern J x) ∈ U.carrier) ∧
        (∀ j : Fin J.card, x (Fin.castAdd U.l j) ≠ 0)) ↔
      (b, U.unpackPattern J x) ∈ U.carrier ∧ (∀ j : Fin J.card, x (Fin.castAdd U.l j) ≠ 0)
    rw [he]
    simp only [hb, ha, true_and]
  have hforms (h : (b, x) ∈ (U.patternPair J).carrier) :
      (W.patternPair J).form (b, x) = (U.patternPair J).form (b, x) := by
    have hx : (ψ.map (φ.map b), U.unpackPattern J x) ∈ U.carrier := by
      rw [he]
      exact h.1
    have hform := W.patternPair_form_of_mem J (b, x) ⟨hb, ha, hx⟩
    have ha' : (⟨(ψ.map (φ.map b), U.unpackPattern J x), hx⟩ : U.carrier) =
        ⟨(b, U.unpackPattern J x), he ▸ hx⟩ := Subtype.ext (Prod.ext he rfl)
    change (W.patternPair J).form (b, x) =
      U.form ⟨(ψ.map (φ.map b), U.unpackPattern J x), hx⟩ * τ.val (φ.map b) * σ.val b at hform
    calc
      _ = _ := hform
      _ = U.form ⟨(b, U.unpackPattern J x), h.1⟩ * τ.val (φ.map b) * σ.val b :=
        congrArg (fun p => U.form p * τ.val (φ.map b) * σ.val b) ha'
      _ = U.form ⟨(b, U.unpackPattern J x), h.1⟩ := by
        let w := U.form ⟨(b, U.unpackPattern J x), h.1⟩
        exact (mul_assoc w (τ.val (φ.map b)) (σ.val b)).trans
          ((congrArg (fun t : RV0 O => w * t) (hw b hb)).trans (mul_one (M := RV0 O) w))
      _ = _ := (U.patternPair_form_of_mem J (b, x) h.1).symm
  exact ⟨fun ⟨h, ht⟩ => ⟨hc.mp h, ht.trans (hforms (hc.mp h))⟩,
    fun ⟨h, ht⟩ => ⟨hc.mpr h, ht.trans (hforms h).symm⟩⟩

include H fibers cov in
theorem jacobianPushDiamond_linearEquiv (φ : DefFnBijection S B A)
    (σ : DefFnWeight S B) (hd : IsDiamondChange φ σ) :
    letI _scalarSemiring := RingCon.instSemiringQuotient (ispDbRingCon S)
    let MA := diamondFunctionModule H fibers cov A
    let MB := diamondFunctionModule H fibers cov B
    letI _sourceAddition := MA.addition
    letI _sourceModule := MA.scalars
    letI _targetAddition := MB.addition
    letI _targetModule := MB.scalars
    ∃ e : DefFnDiamond S A ≃ₗ[DbScalarsᵐᵒᵖ] DefFnDiamond S B,
      ∀ f, e f = jacobianPushDiamond H fibers cov φ σ hd f := by
  letI _scalarSemiring := RingCon.instSemiringQuotient (ispDbRingCon S)
  let MA := diamondFunctionModule H fibers cov A
  let MB := diamondFunctionModule H fibers cov B
  letI _sourceAddition := MA.addition
  letI _sourceModule := MA.scalars
  letI _targetAddition := MB.addition
  letI _targetModule := MB.scalars
  let ψ := φ.inverse
  let τ := φ.inverseWeight σ
  have hp := hd.source_target_proper
  have hcont : ContinuousOn ψ.map A := hd.continuousOn_inverse cov H.dim
  have hτ : ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ a ∈ A, ∀ b ∈ openPolydisc O a γ,
      b ∈ A ∧ τ.val b = τ.val a := by
    obtain ⟨δ, hδ, hσ⟩ := σ.exists_form_radius cov hp.1
    obtain ⟨γ, hγ, hψ⟩ := ψ.exists_radius cov φ.targetWeight hp.2 hcont hδ
    obtain ⟨ε, hε, hA⟩ := φ.targetWeight.exists_form_radius cov hp.2
    refine ⟨min γ ε, (lt_min (zero_lt_iff.mpr hγ) (zero_lt_iff.mpr hε)).ne', fun a ha b hb => ?_⟩
    have hbA := (hA a ha b (openPolydisc_mono a (min_le_right _ _) hb)).1
    exact ⟨hbA, congrArg Inv.inv ((hσ (ψ.map a) (ψ.bijOn.mapsTo ha) (ψ.map b)
      (hψ a ha b (openPolydisc_mono a (min_le_left _ _) hb))).2)⟩
  let F := jacobianPushDiamond H fibers cov φ σ hd
  let G (R : DefFnDiamondRep S B) : DefFnDiamondRep S A :=
    ⟨R.toDefFnRep.jacobianTransform ψ τ,
      jacobianTransform_proper_of_radius H cov ψ τ φ.targetWeight hp.2 hcont hτ R⟩
  let inv : DefFnDiamond S B → DefFnDiamond S A :=
    Quotient.map G fun {R T} h => funext fun a => by
      change (G R).value a.val = (G T).value a.val
      rw [R.value_jacobianTransform_of_proper H fibers ψ τ (G R).proper _ a.property _
          (τ.nonzero _ a.property) (isRVSet_weightAt τ.graph a.property) rfl,
        T.value_jacobianTransform_of_proper H fibers ψ τ (G T).proper _ a.property _
          (τ.nonzero _ a.property) (isRVSet_weightAt τ.graph a.property) rfl]
      rw [show R.value (ψ.map a.val) = T.value (ψ.map a.val) from
        congrFun h ⟨_, ψ.bijOn.mapsTo a.property⟩]
  let E : DefFnDiamond S A ≃ DefFnDiamond S B :=
    { toFun := F
      invFun := inv
      left_inv := Quotient.ind fun R => Quotient.sound (funext fun a => by
        apply DefFnDiamondRep.value_cancel ψ φ φ.inverse_right τ σ _ R _ a.property
        exact fun a ha => mul_inv_cancel₀ (G₀ := RV0 O) (σ.nonzero _ (ψ.bijOn.mapsTo ha)))
      right_inv := Quotient.ind fun R => Quotient.sound (funext fun b => by
        apply DefFnDiamondRep.value_cancel φ ψ φ.inverse_left σ τ _ R _ b.property
        intro b hb
        change (σ.val (ψ.map (φ.map b)))⁻¹ * σ.val b = 1
        rw [φ.inverse_left hb]
        exact inv_mul_cancel₀ (G₀ := RV0 O) (σ.nonzero _ hb)) }
  have ext {D : Set (Fin n → K)} {f g : DefFnDiamond S D} (h : ∀ a, f.value a = g.value a) :
      f = g := by
    revert h
    refine Quotient.inductionOn₂ f g fun _ _ h => Quotient.sound (funext h)
  have eval (f : DefFnDiamond S A) (b : B) :
      (F f).value b =
        (MutuallyGeneratedAt.base_eq H φ b.property ▸ f.value ⟨φ.map b.val, φ.bijOn.mapsTo b.property⟩) *
          (ispDbRingCon (baseAt S b.val)).mk' ((muRVdb M₀ (baseAt S b.val)).cls
            (WeightPoint.db (σ.val b.val) (σ.nonzero _ b.property) (isRVSet_weightAt σ.graph b.property))) := by
    refine Quotient.inductionOn f fun R => ?_
    exact R.value_jacobianTransform H fibers cov φ σ hd _ b.property _
      (σ.nonzero _ b.property) (isRVSet_weightAt σ.graph b.property) rfl
  have transport_add {T T' : SortedSubstructure M₀} (e : T = T')
      (x y : (ispDbRingCon T).Quotient) :
      (e ▸ (x + y) : (ispDbRingCon T').Quotient) = (e ▸ x) + (e ▸ y) := by
    subst T'
    rfl
  have transport_smul {T T' : SortedSubstructure M₀} (e : T = T')
      (h : ∀ s, S.carrier s ⊆ T.carrier s) (h' : ∀ s, S.carrier s ⊆ T'.carrier s)
      (q : DbScalars) (x : (ispDbRingCon T).Quotient) :
      (e ▸ (x * ispDbQuotientBaseChange h q) : (ispDbRingCon T').Quotient) =
        (e ▸ x) * ispDbQuotientBaseChange h' q := by
    subst T'
    rfl
  refine ⟨{ toEquiv := E, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro f g
    apply ext
    intro b
    letI _fiberScalars := RingCon.instSemiringQuotient (ispDbRingCon (baseAt S b.val))
    change (F (MA.addition.add f g)).value b = (MB.addition.add (F f) (F g)).value b
    rw [MB.eval_add, eval, eval, eval, MA.eval_add, transport_add]
    exact add_mul _ _ _
  · intro q f
    apply ext
    intro b
    letI _fiberScalars := RingCon.instSemiringQuotient (ispDbRingCon (baseAt S b.val))
    change (F (MA.scalars.smul q f)).value b = (MB.scalars.smul q (F f)).value b
    rw [MB.eval_smul H.rv, eval, eval, MA.eval_smul H.rv,
      transport_smul (MutuallyGeneratedAt.base_eq H φ b.property)
        (le_baseAt (φ.map b.val)) (le_baseAt b.val), mul_assoc, mul_assoc]
    exact congrArg (_ * ·) (weightPoint_db_commute (fibers b.val)
      (σ.nonzero _ b.property) (isRVSet_weightAt σ.graph b.property) _).eq.symm

include H fibers cov in
theorem theorem_5_34_diamond (φ : DefFnBijection S B A)
    (σ : DefFnWeight S B) (hd : IsDiamondChange φ σ) (f : DefFnDiamond S A) :
    integralOnDiamond H fibers cov f =
      integralOnDiamond H fibers cov (jacobianPushDiamond H fibers cov φ σ hd f) := by
  classical
  refine Quotient.inductionOn f fun R => ?_
  let T := R.jacobianTransform H fibers cov φ σ hd
  change R.integral H fibers cov = T.integral H fibers cov
  unfold DefFnDiamondRep.integral DefFnDiamondRep.liftClass
  congr 1
  apply Finset.sum_congr rfl
  intro J _
  symm
  refine ContractionPair.sharp_cls_eq_of_diamondChange cov H.dim
    (T.toDefFnRep.patternPair J) (R.toDefFnRep.patternPair J) φ σ hd _ _
    (fun p hp => R.subset _ hp.1) (fun b t => ?_) ?_
  · change ((b ∈ B ∧ (φ.map b, R.toDefFnRep.unpackPattern J t) ∈ R.carrier) ∧ _) ↔
      b ∈ B ∧ (φ.map b, R.toDefFnRep.unpackPattern J t) ∈ R.carrier ∧ _
    exact and_assoc
  · intro b t h
    obtain ⟨⟨hb, hr⟩, _⟩ := h
    exact (T.toDefFnRep.patternPair_form_of_mem J (b, t) ⟨hb, hr⟩).trans
      (congrArg (· * σ.val b)
        (R.toDefFnRep.patternPair_form_of_mem J (φ.map b, t) hr).symm)

/-! ## Unweighted reindexing -/

private theorem defFn_value_reindex_cancel {D : SortedSubstructure M₀ → Type u}
    (v : (a : Fin n → K) → D (baseAt S a)) (φ : DefFnBijection S B A)
    (ψ : DefFnBijection S A B) (h : LeftInvOn ψ.map φ.map B) {b : Fin n → K} (hb : b ∈ B) :
    (MutuallyGeneratedAt.base_eq H φ hb ▸
      (MutuallyGeneratedAt.base_eq H ψ (φ.bijOn.mapsTo hb) ▸ v (ψ.map (φ.map b))) :
        D (baseAt S b)) = v b := by
  apply eq_of_heq
  refine (eqRec_heq _ _).trans ((eqRec_heq _ _).trans ?_)
  have heq {x y : Fin n → K} (e : x = y) : HEq (v x) (v y) := by
    subst y
    rfl
  exact heq (h hb)

include H in
theorem DefFnRep.reindex_congr (φ : DefFnBijection S B A) {R T : DefFnRep S A}
    (h : R.Equiv T) : (R.reindex φ).Equiv (T.reindex φ) := by
  obtain ⟨N, hN, dN, he⟩ := h
  obtain ⟨hN', dN'⟩ := vfDimLT_pure_preimage dimS φ.map φ.bijOn φ.graph hN dN
  refine ⟨{b | b ∈ B ∧ φ.map b ∈ N}, hN', dN', fun b hb hn => ?_⟩
  rw [R.value_reindex H φ b hb, T.value_reindex H φ b hb,
    he _ (φ.bijOn.mapsTo hb) (fun h => hn ⟨hb, h⟩)]

theorem DefFnRep.equiv_of_value_eq_on {D : Set (Fin n → K)} {R T : DefFnRep S D}
    (h : ∀ a ∈ D, R.value a = T.value a) : R.Equiv T :=
  ⟨∅, ⟨.falsum, fun _ => Iff.rfl⟩, vfDimLT_empty n, fun a ha _ => h a ha⟩

/-- Unweighted pullback of ordinary definable functions along a definable bijection. -/
def DefFn.reindexLinearEquiv (φ : DefFnBijection S B A) :
    letI _scalarSemiring := RingCon.instSemiringQuotient (ispRingCon S)
    letI _sourceAddition := DefFn.instAddCommMonoid dimS regs A
    letI _sourceModule := DefFn.instModuleOp dimS regs A
    letI _targetAddition := DefFn.instAddCommMonoid dimS regs B
    letI _targetModule := DefFn.instModuleOp dimS regs B
    DefFn dimS A ≃ₗ[(IspQuotient S)ᵐᵒᵖ] DefFn dimS B := by
  letI _scalarSemiring := RingCon.instSemiringQuotient (ispRingCon S)
  letI _sourceAddition := DefFn.instAddCommMonoid dimS regs A
  letI _sourceModule := DefFn.instModuleOp dimS regs A
  letI _targetAddition := DefFn.instAddCommMonoid dimS regs B
  letI _targetModule := DefFn.instModuleOp dimS regs B
  refine {
    toFun := Quotient.map (DefFnRep.reindex φ) (fun {_ _} h => DefFnRep.reindex_congr H φ h)
    invFun := Quotient.map (DefFnRep.reindex φ.inverse) (fun {_ _} h => DefFnRep.reindex_congr H φ.inverse h)
    left_inv := Quotient.ind fun R => Quotient.sound (DefFnRep.equiv_of_value_eq_on fun a ha => ?_)
    right_inv := Quotient.ind fun R => Quotient.sound (DefFnRep.equiv_of_value_eq_on fun b hb => ?_)
    map_add' := fun f g => Quotient.inductionOn₂ f g fun R T =>
      Quotient.sound (DefFnRep.equiv_of_value_eq_on fun b hb => ?_)
    map_smul' := fun q f => Quotient.inductionOn f fun R =>
      Quotient.sound (DefFnRep.equiv_of_value_eq_on fun b hb => ?_) }
  · rw [DefFnRep.value_reindex H φ.inverse _ a ha,
      DefFnRep.value_reindex H φ _ _ (φ.inverse.bijOn.mapsTo ha)]
    exact defFn_value_reindex_cancel H R.value φ.inverse φ φ.inverse_right ha
  · rw [DefFnRep.value_reindex H φ _ b hb,
      DefFnRep.value_reindex H φ.inverse _ _ (φ.bijOn.mapsTo hb)]
    exact defFn_value_reindex_cancel H R.value φ φ.inverse φ.inverse_left hb
  · rw [DefFnRep.value_add _ _ b (regs b), DefFnRep.value_reindex H φ R b hb,
      DefFnRep.value_reindex H φ T b hb, DefFnRep.value_reindex H φ (R.add T) b hb,
      DefFnRep.value_add _ _ (φ.map b) (regs (φ.map b)), transport_isp_add]
  · change ((DefFnRep.smulRepRight regs q.unop R).reindex φ).value b =
      (DefFnRep.smulRepRight regs q.unop (R.reindex φ)).value b
    rw [DefFnRep.value_smulRepRight regs q.unop _ b,
      DefFnRep.value_reindex H φ R b hb, DefFnRep.value_reindex H φ _ b hb,
      DefFnRep.value_smulRepRight regs q.unop R (φ.map b),
      transport_isp_smul_right (MutuallyGeneratedAt.base_eq H φ hb)
        (le_baseAt (φ.map b)) (le_baseAt b)]

@[simp] theorem DefFn.reindexLinearEquiv_mk (φ : DefFnBijection S B A) (R : DefFnRep S A) :
    (DefFn.reindexLinearEquiv H fibers φ) (⟦R⟧ : DefFn dimS A) = ⟦R.reindex φ⟧ := by
  unfold DefFn.reindexLinearEquiv
  rfl

/-- A bijection underlying a diamond morphism, with arbitrary endpoint forms. -/
@[expose] def IsDiamondReindex (φ : DefFnBijection S B A) : Prop :=
  ∃ (σ : DefFnWeight S B) (τ : DefFnWeight S A) (f : DiamondHom σ.object τ.object),
    ∀ b ∈ B, (f.map (b, Fin.elim0)).1 = φ.map b

theorem IsDiamondChange.isDiamondReindex {φ : DefFnBijection S B A} {σ : DefFnWeight S B}
    (hd : IsDiamondChange φ σ) : IsDiamondReindex φ :=
  ⟨σ, φ.targetWeight, hd⟩

theorem IsDiamondReindex.geometry {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {φ : DefFnBijection S B A} (hd : IsDiamondReindex φ) :
    ∃ σ : DefFnWeight S B, MuVFObject.IsProperInvariantObject σ.object ∧ ContinuousOn φ.map B := by
  obtain ⟨σ, τ, f, hf⟩ := hd
  have hc := (IsDiamondChange.chain_geometry I f.chain).2.1 Fin.elim0 Fin.elim0
  have hD : fiberDom (fromSorted σ.object.carrier) f.map Fin.elim0 Fin.elim0 = B :=
    Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, funext fun j => Fin.elim0 j⟩⟩
  rw [hD] at hc
  exact ⟨σ, f.source_isProperInvariantObject, hc.congr fun b hb => (hf b hb).symm⟩

theorem IsDiamondReindex.inverse {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    (Idim : MuVFInputs S) {φ : DefFnBijection S B A} (hd : IsDiamondReindex φ) :
    IsDiamondReindex φ.inverse := by
  obtain ⟨σ, τ, f, hf⟩ := hd
  have hτ := IsDiamondChange.chain_target_proper f.chain
  let g := f.symm I Idim hτ
  refine ⟨τ, σ, g, fun a ha => ?_⟩
  have hg : f.map (g.map (a, Fin.elim0)) = (a, Fin.elim0) :=
    (DiamondHom.symm_map I Idim hτ f).2 (a, Fin.elim0) ha
  have hb : (g.map (a, Fin.elim0)).1 ∈ B := g.bijOn.mapsTo ha
  have ht : ((g.map (a, Fin.elim0)).1, Fin.elim0) = g.map (a, Fin.elim0) :=
    Prod.ext rfl (funext fun j => Fin.elim0 j)
  apply φ.bijOn.injOn hb (φ.inverse.bijOn.mapsTo ha)
  exact (hf _ hb).symm.trans (((congrArg (fun p => (f.map p).1) ht).trans
    (congrArg Prod.fst hg)).trans (φ.inverse_right ha).symm)

theorem DefFnBijection.unweighted_proper_pullback_pair {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) (φ : DefFnBijection S B A) (hd : IsDiamondReindex φ)
    {m k : ℕ} (U V : ContractionPair S n m k)
    (hp : IsProperInvariantPair (L := L) (P := P) U.carrier U.form)
    (hcar : ∀ b t, (b, t) ∈ V.carrier ↔ b ∈ B ∧ (φ.map b, t) ∈ U.carrier)
    (hform : ∀ b t, b ∈ B → (φ.map b, t) ∈ U.carrier → V.form (b, t) = U.form (φ.map b, t)) :
    IsProperInvariantPair (L := L) (P := P) V.carrier V.form := by
  obtain ⟨σ, hσ, hc⟩ := hd.geometry I
  obtain ⟨γ, hγ, hr⟩ := σ.exists_form_radius I hσ
  refine φ.proper_pullback_pair I φ.inverse.targetWeight (σ.bounded_of_proper hσ)
    ⟨γ, hγ, fun a ha b hb => ⟨(hr a ha b hb).1, rfl⟩⟩
    (fun _ => φ.exists_radius I σ hσ hc) U V hp hcar (fun b t hb ht => ?_)
  exact (hform b t hb ht).trans (mul_one (U.form (φ.map b, t))).symm

private def DefFnRep.fullPair (R : DefFnRep S A)
    (hn : ∀ x ∈ R.carrier, ∀ i : Fin R.m, x.2 (Fin.castAdd R.l i) ≠ 0)
    (ω : (Fin n → K) × (Fin (R.m + R.l) → RV0 O) → RV0 O)
    (hω : ∀ x : R.carrier, ω x.val = R.form x) : ContractionPair S n (R.m + R.l) R.m where
  carrier := R.carrier
  definable := R.definable.to_set
  head := ⟨Nat.le_add_right R.m R.l, hn, R.finiteFibers⟩
  form := ω
  nonzero x hx := (hω ⟨x, hx⟩).symm ▸ R.form_ne_zero ⟨x, hx⟩
  graph := by
    refine MixedPred.to_set (Q := fun v t => (v, t) ∈ formGraph ω '' R.carrier) ((R.form_graph.comap id
      (Sum.elim Fin.castSucc fun _ => Fin.last (R.m + R.l))).congr ?_)
    intro v t
    change (∃ h : (v, Fin.init t) ∈ R.carrier, R.form ⟨_, h⟩ = t (Fin.last _)) ↔
      (v, t) ∈ formGraph ω '' R.carrier
    constructor
    · rintro ⟨h, he⟩
      refine ⟨(v, Fin.init t), h, Prod.ext rfl ?_⟩
      change Fin.snoc (Fin.init t) (ω (v, Fin.init t)) = t
      rw [(hω ⟨_, h⟩).trans he, Fin.snoc_init_self]
    · rintro ⟨x, hx, e⟩
      have hx' : x = (v, Fin.init t) :=
        (dropLast_formGraph ω x).symm.trans (congrArg dropLast e)
      subst x
      refine ⟨hx, (hω ⟨_, hx⟩).symm.trans ?_⟩
      have he := congrFun (congrArg Prod.snd e) (Fin.last (R.m + R.l))
      simpa only [IntegrationTCVF.Section4.formGraph, Fin.snoc_last] using he

/-- Reindexing an everywhere nonzero formed carrier preserves its proper invariance. -/
theorem DefFnRep.reindex_properPair {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) (φ : DefFnBijection S B A) (hd : IsDiamondReindex φ)
    (R : DefFnRep S A) (hn : ∀ x ∈ R.carrier, ∀ i : Fin R.m, x.2 (Fin.castAdd R.l i) ≠ 0)
    {ω ω' : (Fin n → K) × (Fin (R.m + R.l) → RV0 O) → RV0 O}
    (hω : ∀ x : R.carrier, ω x.val = R.form x)
    (hω' : ∀ x : (R.reindex φ).carrier, ω' x.val = (R.reindex φ).form x)
    (hp : IsProperInvariantPair (L := L) (P := P) R.carrier ω) :
    IsProperInvariantPair (L := L) (P := P) (R.reindex φ).carrier ω' :=
  φ.unweighted_proper_pullback_pair I hd (R.fullPair hn ω hω)
    ((R.reindex φ).fullPair (fun p hp => hn (φ.map p.1, p.2) hp.2) ω' hω') hp
    (fun _ _ => Iff.rfl) fun b t hb ht =>
      (hω' ⟨(b, t), hb, ht⟩).trans (hω ⟨(φ.map b, t), ht⟩).symm

include H cov in
theorem DefFnRep.patternPair_reindex_proper (φ : DefFnBijection S B A) (hd : IsDiamondReindex φ)
    (R : DefFnRep S A) (J : Finset (Fin R.m))
    (hp : IsProperInvariantPair (L := L) (P := P) (R.patternPair J).carrier (R.patternPair J).form) :
    IsProperInvariantPair (L := L) (P := P) ((R.reindex φ).patternPair J).carrier
      ((R.reindex φ).patternPair J).form := by
  refine φ.unweighted_proper_pullback_pair cov hd (R.patternPair J) ((R.reindex φ).patternPair J) hp
    (fun _ _ => and_assoc) (fun b t hb ht => ?_)
  exact ((R.reindex φ).patternPair_form_of_mem J (b, t) ⟨hb, ht.1⟩).trans
    (R.patternPair_form_of_mem J (φ.map b, t) ht.1).symm

/-- Reindexing a proper representative keeps its fiber forms. -/
@[expose] def DefFnDiamondRep.reindex (φ : DefFnBijection S B A) (hd : IsDiamondReindex φ)
    (R : DefFnDiamondRep S A) : DefFnDiamondRep S B :=
  ⟨R.toDefFnRep.reindex φ, fun J => R.toDefFnRep.patternPair_reindex_proper H cov φ hd J (R.proper J)⟩

include H fibers in
/-- Evaluation of the unchanged proper fiber over the transported parameter base. -/
theorem DefFnDiamondRep.value_reindex (φ : DefFnBijection S B A) (hd : IsDiamondReindex φ)
    (R : DefFnDiamondRep S A) (b : Fin n → K) (hb : b ∈ B) :
    (R.reindex H cov φ hd).value b = (MutuallyGeneratedAt.base_eq H φ hb ▸ R.value (φ.map b)) := by
  let a := φ.map b
  have hbase : baseAt S a = baseAt S b := MutuallyGeneratedAt.base_eq H φ hb
  let hle : ∀ s, (baseAt S a).carrier s ⊆ (baseAt S b).carrier s := hbase ▸ fun _ => Subset.rfl
  let Z := R.reindex H cov φ hd
  rw [ispDbQuotientBaseChange_of_eq hle (fibers a).rv hbase]
  simp only [value, fiberClass, map_sum]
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
  refine congrArg
    (fun W : (muRVdb M₀ (baseAt S b)).Obj i.val =>
      (ispDbRingCon (baseAt S b)).mk' ((muRVdb M₀ (baseAt S b)).cls W)) (Subtype.ext ?_)
  have he (t : Fin (J.card + R.l + 1) → RV0 O) :
      t ∈ (V.fiberLe b).carrier ↔ t ∈ (U.fiberLe a).carrier := by
    refine (WeightPoint.mem_graphFiber V b t).trans
      (Iff.trans ?_ (WeightPoint.mem_graphFiber U a t).symm)
    have hc : (b, Fin.init t) ∈ V.carrier ↔ (a, Fin.init t) ∈ U.carrier := by
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hb, h.1⟩, h.2⟩⟩
    have hform (ht : (a, Fin.init t) ∈ U.carrier) :
        V.form (b, Fin.init t) = U.form (a, Fin.init t) := by
      exact (Z.toDefFnRep.patternPair_form_of_mem J (b, Fin.init t) (hc.mpr ht).1).trans
        (R.toDefFnRep.patternPair_form_of_mem J (a, Fin.init t) ht.1).symm
    exact ⟨fun ⟨hs, ht⟩ => ⟨hc.mp hs, ht.trans (hform (hc.mp hs))⟩,
      fun ⟨hs, ht⟩ => ⟨hc.mpr hs, ht.trans (hform hs).symm⟩⟩
  change V.fiberComponent b i.val = baseChangeObj hle (U.fiberComponent a i.val)
  apply componentOfProj_congr (Nat.le.step V.head.le) (Fin.last (J.card + R.l)) (Set.ext he)
    (V.graphFiber_definable b) (SortedDefinableOver.mono (U.graphFiber_definable a) hle)
    (V.graphFamily.finiteFibers b) (U.graphFamily.finiteFibers a)
    (fun _ ht => V.graphFamily_form_ne_zero ht) (fun _ ht => U.graphFamily_form_ne_zero ht)

/-- Unweighted reindexing descends to proper functions. -/
@[expose] def DefFnDiamond.reindex (φ : DefFnBijection S B A) (hd : IsDiamondReindex φ) :
    DefFnDiamond S A → DefFnDiamond S B :=
  Quotient.map (DefFnDiamondRep.reindex H cov φ hd) fun {R T} h => funext fun b => by
    change (R.reindex H cov φ hd).value b.val = (T.reindex H cov φ hd).value b.val
    rw [R.value_reindex H fibers cov φ hd _ b.property, T.value_reindex H fibers cov φ hd _ b.property,
      show R.value (φ.map b.val) = T.value (φ.map b.val) from
        congrFun h ⟨_, φ.bijOn.mapsTo b.property⟩]

theorem DefFnDiamond.value_reindex (φ : DefFnBijection S B A) (hd : IsDiamondReindex φ)
    (f : DefFnDiamond S A) (b : B) : (f.reindex H fibers cov φ hd).value b =
      (MutuallyGeneratedAt.base_eq H φ b.property ▸ f.value ⟨φ.map b.val, φ.bijOn.mapsTo b.property⟩) :=
  Quotient.inductionOn f fun R => R.value_reindex H fibers cov φ hd b.val b.property

private theorem transport_ispDb_add {T T' : SortedSubstructure M₀} (e : T = T')
    (x y : (ispDbRingCon T).Quotient) :
    (e ▸ (x + y) : (ispDbRingCon T').Quotient) = (e ▸ x) + (e ▸ y) := by
  subst T'
  rfl

private theorem transport_ispDb_smul_right {T T' : SortedSubstructure M₀} (e : T = T')
    (h : ∀ s, S.carrier s ⊆ T.carrier s) (h' : ∀ s, S.carrier s ⊆ T'.carrier s)
    (q : DbScalars) (x : (ispDbRingCon T).Quotient) :
    (e ▸ (x * ispDbQuotientBaseChange h q) : (ispDbRingCon T').Quotient) =
      (e ▸ x) * ispDbQuotientBaseChange h' q := by
  subst T'
  rfl

/-- Unweighted pullback is a right linear equivalence on proper definable functions. -/
def DefFnDiamond.reindexLinearEquiv (φ : DefFnBijection S B A) (hd : IsDiamondReindex φ) :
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
  let hd' := hd.inverse cov H.dim
  let F := DefFnDiamond.reindex H fibers cov φ hd
  let G := DefFnDiamond.reindex H fibers cov φ.inverse hd'
  let e : DefFnDiamond S A ≃ DefFnDiamond S B := {
    toFun := F
    invFun := G
    left_inv := Quotient.ind fun R => Quotient.sound (funext fun a => by
      change ((R.reindex H cov φ hd).reindex H cov φ.inverse hd').value a.val = R.value a.val
      rw [DefFnDiamondRep.value_reindex H fibers cov φ.inverse hd' _ _ a.property,
        DefFnDiamondRep.value_reindex H fibers cov φ hd _ _ (φ.inverse.bijOn.mapsTo a.property)]
      exact defFn_value_reindex_cancel (D := fun T => (ispDbRingCon T).Quotient)
        H R.value φ.inverse φ φ.inverse_right a.property)
    right_inv := Quotient.ind fun R => Quotient.sound (funext fun b => by
      change ((R.reindex H cov φ.inverse hd').reindex H cov φ hd).value b.val = R.value b.val
      rw [DefFnDiamondRep.value_reindex H fibers cov φ hd _ _ b.property,
        DefFnDiamondRep.value_reindex H fibers cov φ.inverse hd' _ _ (φ.bijOn.mapsTo b.property)]
      exact defFn_value_reindex_cancel (D := fun T => (ispDbRingCon T).Quotient)
        H R.value φ φ.inverse φ.inverse_left b.property) }
  refine { toEquiv := e, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    apply DefFnDiamond.ext
    intro b
    change (F (MA.addition.add f g)).value b = (MB.addition.add (F f) (F g)).value b
    simp only [MB.eval_add, F, DefFnDiamond.value_reindex, MA.eval_add, transport_ispDb_add]
  · intro q f
    apply DefFnDiamond.ext
    intro b
    change (F (MA.scalars.smul q f)).value b = (MB.scalars.smul q (F f)).value b
    simp only [MB.eval_smul H.rv, F, DefFnDiamond.value_reindex, MA.eval_smul H.rv]
    exact transport_ispDb_smul_right (MutuallyGeneratedAt.base_eq H φ b.property)
      (le_baseAt (φ.map b.val)) (le_baseAt b.val) q.unop _

@[simp] theorem DefFnDiamond.reindexLinearEquiv_mk (φ : DefFnBijection S B A)
    (hd : IsDiamondReindex φ) (R : DefFnDiamondRep S A) :
    (DefFnDiamond.reindexLinearEquiv H fibers cov φ hd) (⟦R⟧ : DefFnDiamond S A) =
      ⟦R.reindex H cov φ hd⟧ := by
  unfold DefFnDiamond.reindexLinearEquiv
  rfl

end IntegrationTCVF.Section5

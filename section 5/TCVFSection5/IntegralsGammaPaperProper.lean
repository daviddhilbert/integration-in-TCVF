module

public import TCVFSection5.IntegralsGammaLinear
public import TCVFSection5.IntegralsFiniteRepresentatives
import all TCVFSection5.IntegralsGammaRepresentatives
import all TCVFSection5.IntegralsGammaCongrRepresentatives

/-! Proper signed representatives and their finite graded presentations. -/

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
local notation "ΓRep" => DefFnGammaRep (L := L) (O := O) (P := P)
local notation "ΓDRep" => DefFnGammaDiamondRep (L := L) (O := O) (P := P)
local notation "ΓQdb" => GammaIspDbQuotient (L := L) (O := O) (P := P)
local notation "ΓDFn" => DefFnGammaDiamond (L := L) (O := O) (P := P)

variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n : ℕ} {A : Set (Fin n → K)}

/-- Proper invariance of a signed pair is a condition on its carrier and its form. -/
structure DefFnGammaPaperDiamondRep (S : SortedSubstructure M₀) (A : Set (Fin n → K))
    extends ΓRep S A where
  properCarrier : IsProperInvariant O carrier
  structural_ne_zero : ∀ p ∈ carrier, ∀ j : Fin m, p.2 (Fin.castAdd l j) ≠ 0
  form_invariant : ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ a t (ha : (a, t) ∈ carrier) b,
    b ∈ openPolydisc O a γ → ∀ hb : (b, t) ∈ carrier,
    form ⟨(b, t), hb⟩ = form ⟨(a, t), ha⟩
  form_bounded : ∃ δ : Additive O.ValueGroupˣ, ∀ p : carrier,
    |Additive.ofMul (WithZero.unzero (form_ne_zero p)).2| ≤ δ

local notation "ΓPaperRep" => DefFnGammaPaperDiamondRep (L := L) (O := O) (P := P)

private theorem gammaRep_eq_of_cast (R Q : ΓRep S A) (hm : Q.m = R.m) (hl : Q.l = R.l)
    (hc : ∀ p, p ∈ Q.carrier ↔
      (p.1, p.2 ∘ Fin.cast (congrArg₂ (· + ·) hm hl).symm) ∈ R.carrier)
    (hf : ∀ p : Q.carrier, Q.form p = R.form ⟨_, (hc p).mp p.property⟩) : Q = R := by
  cases R
  cases Q
  cases hm
  cases hl
  have hC := Set.ext hc
  cases hC
  exact (DefFnGammaRep.mk.injEq ..).mpr ⟨rfl, rfl, HEq.rfl, heq_of_eq (funext hf)⟩

namespace DefFnGammaPaperDiamondRep

/-- Supply the proper invariance of the original signed pair. -/
@[expose] def ofProperPair (R : ΓRep S A) (hc : IsProperInvariant O R.carrier)
    (hi : ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ a t (ha : (a, t) ∈ R.carrier) b,
      b ∈ openPolydisc O a γ → ∀ hb : (b, t) ∈ R.carrier,
      R.form ⟨(b, t), hb⟩ = R.form ⟨(a, t), ha⟩)
    (hb : ∃ δ : Additive O.ValueGroupˣ, ∀ p : R.carrier,
      |Additive.ofMul (WithZero.unzero (R.form_ne_zero p)).2| ≤ δ) : ΓPaperRep S A where
  toDefFnGammaRep := R
  properCarrier := hc
  structural_ne_zero := fun _ hp j => properInvariant_coord_ne_zero hc hp (Fin.castAdd R.l j)
  form_invariant := hi
  form_bounded := hb

/-- A formed pair can be supplied through the equivalent properness of its sharp lift. -/
@[expose] def ofSharp (R : ΓRep S A) (hp : MuGammaVFObject.IsProperInvariantObject R.sharp) : ΓPaperRep S A :=
  ofProperPair R (R.properCarrier_of_sharp hp) (R.properForm_of_sharp hp).1 (R.properForm_of_sharp hp).2

theorem sharp_proper (R : ΓPaperRep S A) :
    MuGammaVFObject.IsProperInvariantObject R.toDefFnGammaRep.sharp :=
  R.toDefFnGammaRep.sharp_proper_of_form R.properCarrier R.form_invariant R.form_bounded

private theorem patternPair_eq (R : ΓPaperRep S A) (J : Finset (Fin R.m))
    (hJ : J = Finset.univ) : R.toDefFnGammaRep.patternPair J = R.toDefFnGammaRep := by
  have hc : J.card = R.m := by rw [hJ, Finset.card_univ, Fintype.card_fin]
  have h := congrArg (· + R.l) hc
  have he (t : Fin (J.card + R.l) → RV0 O) :
      R.toDefFnGammaRep.unpackPattern J t = t ∘ Fin.cast h.symm :=
    R.toDefFnGammaRep.unitForm.unpackPattern_eq_cast_of_eq_univ J hJ hc t
  refine gammaRep_eq_of_cast R.toDefFnGammaRep _ hc rfl (fun p => ?_) (fun p => ?_)
  · change (Fin n → K) × (Fin (J.card + R.l) → RV0 O) at p
    change ((p.1, R.toDefFnGammaRep.unpackPattern J p.2) ∈ R.carrier ∧
      ∀ j : Fin J.card, p.2 (Fin.castAdd R.l j) ≠ 0) ↔
      (p.1, p.2 ∘ Fin.cast h.symm) ∈ R.carrier
    rw [he]
    exact ⟨And.left, fun hp => ⟨hp, fun j => by
      have hz := R.structural_ne_zero _ hp (Fin.cast hc j)
      change p.2 (Fin.cast h.symm (Fin.castAdd R.l (Fin.cast hc j))) ≠ 0 at hz
      rwa [show Fin.cast h.symm (Fin.castAdd R.l (Fin.cast hc j)) = Fin.castAdd R.l j from Fin.ext rfl] at hz⟩⟩
  · exact congrArg R.form (Subtype.ext (Prod.ext rfl (he p.val.2)))

private theorem patternPair_carrier_empty (R : ΓPaperRep S A) (J : Finset (Fin R.m))
    (hJ : J ≠ Finset.univ) : (R.toDefFnGammaRep.patternPair J).carrier = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨j, hj⟩ : ∃ j, j ∉ J := by
    by_contra! h
    exact hJ (Finset.eq_univ_of_forall h)
  exact R.structural_ne_zero _ hp.1 j (by simp [DefFnGammaRep.unpackPattern, hj])

/-- The zero-pattern test follows from proper invariance of the original pair. -/
theorem proper (R : ΓPaperRep S A) (J : Finset (Fin R.m)) :
    MuGammaVFObject.IsProperInvariantObject (R.toDefFnGammaRep.patternPair J).sharp := by
  by_cases hJ : J = Finset.univ
  · rw [R.patternPair_eq J hJ]
    exact R.sharp_proper
  · let Q := R.toDefFnGammaRep.patternPair J
    have hz : Q.carrier = ∅ := R.patternPair_carrier_empty J hJ
    have hp := (properInvariantPair_empty (L := L) (P := P)
      (fun _ : (Fin n → K) × (Fin (Q.m + Q.l) → RV0 O) => 1)).1
    have hfalse (p) (h : p ∈ Q.carrier) : False := by simp only [hz, Set.mem_empty_iff_false] at h
    exact Q.sharp_proper_of_form (hz.symm ▸ hp)
      ⟨1, one_ne_zero, fun a t ha => (hfalse (a, t) ha).elim⟩
      ⟨0, fun p => (hfalse p.val p.property).elim⟩

@[expose] def toDiamondRep (R : ΓPaperRep S A) : ΓDRep S A := ⟨R.toDefFnGammaRep, R.proper⟩

/-- The single proper pair associated to the indicated nonzero-coordinate chart. -/
@[expose] def chart (R : ΓDRep S A) (J : Finset (Fin R.m)) : ΓPaperRep S A :=
  ofSharp (R.toDefFnGammaRep.patternPair J) (R.proper J)

theorem fiberComponent_doublyBounded (R : ΓPaperRep S A) (a : Fin n → K) (i : ℕ) :
    (R.toDefFnGammaRep.fiberComponent a i).IsDoublyBounded := by
  obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedRV_iff _).mp R.properCarrier.doublyBounded
  exact component_isDoublyBounded_of_labels (R.toDefFnGammaRep.fiberLe a) i hδ
    (fun x j => hb x.val ⟨(a, x.val), x.property, rfl⟩ (Fin.castAdd R.l j))

/-- A genuine proper pair contributes only its top fiber degree. -/
@[expose] def fiberClass (R : ΓPaperRep S A) (a : Fin n → K) :
    (muGammaRVdb M₀ (baseAt S a)).Semiring :=
  (muGammaRVdb M₀ (baseAt S a)).cls
    ⟨R.toDefFnGammaRep.fiberComponent a R.m, R.fiberComponent_doublyBounded a R.m⟩

@[expose] def value (R : ΓPaperRep S A) (a : Fin n → K) : ΓQdb (baseAt S a) :=
  (gammaIspDbRingCon (baseAt S a)).mk' (R.fiberClass a)

private theorem fiberClass_eq_sum (R : ΓPaperRep S A) (a : Fin n → K) :
    (∑ i : Fin (R.m + 1), (muGammaRVdb M₀ (baseAt S a)).cls
      ⟨R.toDefFnGammaRep.fiberComponent a i, R.fiberComponent_doublyBounded a i⟩) = R.fiberClass a := by
  rw [Finset.sum_eq_single (Fin.last R.m)]
  · rfl
  · intro i _ hi
    apply GradedScissors.cls_eq_zero (C := muGammaRVdb M₀ (baseAt S a))
    exact (R.toDefFnGammaRep.fiberLe a).degreeSet_eq_empty_of_ne_zero
      (fun x j => R.structural_ne_zero (a, x.val) x.property j) (fun h => hi (Fin.ext h))
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem fiberClass_chart_sum (R : ΓDRep S A) (a : Fin n → K) :
    R.fiberClass a = ∑ J : Finset (Fin R.m), (chart R J).fiberClass a := by
  unfold DefFnGammaDiamondRep.fiberClass
  exact Finset.sum_congr rfl fun J _ => (chart R J).fiberClass_eq_sum a

private theorem chart_toDiamondRep_univ (R : ΓPaperRep S A) : chart R.toDiamondRep Finset.univ = R :=
  (DefFnGammaPaperDiamondRep.mk.injEq ..).mpr (R.patternPair_eq Finset.univ rfl)

theorem toDiamondRep_fiberClass (R : ΓPaperRep S A) (a : Fin n → K) :
    R.toDiamondRep.fiberClass a = R.fiberClass a := by
  rw [fiberClass_chart_sum, Finset.sum_eq_single Finset.univ, R.chart_toDiamondRep_univ]
  · intro J _ hJ
    apply GradedScissors.cls_eq_zero (C := muGammaRVdb M₀ (baseAt S a))
    exact Set.eq_empty_of_forall_notMem fun t ht => by
      have hm : (a, t) ∈ (R.toDefFnGammaRep.patternPair J).carrier := ht.1
      exact (Set.eq_empty_iff_forall_notMem.mp (R.patternPair_carrier_empty J hJ)) _ hm
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem toDiamondRep_value (R : ΓPaperRep S A) (a : Fin n → K) : R.toDiamondRep.value a = R.value a :=
  congrArg (gammaIspDbRingCon (baseAt S a)).mk' (R.toDiamondRep_fiberClass a)

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)
  (Γ : GammaLiftInputs S)

/-- Definition 5.31 on a proper signed pair. -/
@[expose] def integral (R : ΓPaperRep S A) : ΓQdb S :=
  (theorem_5_28_gamma_db H fibers cov Γ).choose
    ((muGammaVFDiamond S).cls ⟨R.toDefFnGammaRep.sharp, R.sharp_proper⟩)

theorem toDiamondRep_integral (R : ΓPaperRep S A) :
    R.toDiamondRep.integral H fibers cov Γ = R.integral H fibers cov Γ := by
  unfold DefFnGammaDiamondRep.integral DefFnGammaDiamondRep.liftClass integral
  congr 1
  rw [Finset.sum_eq_single Finset.univ]
  · have h (Q : ΓRep S A) (hp : MuGammaVFObject.IsProperInvariantObject Q.sharp)
        (he : Q = R.toDefFnGammaRep) :
        (muGammaVFDiamond S).cls ⟨Q.sharp, hp⟩ =
          (muGammaVFDiamond S).cls ⟨R.toDefFnGammaRep.sharp, R.sharp_proper⟩ := by
      subst Q
      rfl
    exact h _ _ (R.patternPair_eq Finset.univ rfl)
  · intro J _ hJ
    apply GradedScissors.cls_eq_zero (C := muGammaVFDiamond S)
    exact Set.eq_empty_of_forall_notMem fun x hx => by
      have hm : (x .vf ∘ Fin.castAdd J.card, x .rv) ∈ (R.toDefFnGammaRep.patternPair J).carrier := hx.1
      exact (Set.eq_empty_iff_forall_notMem.mp (R.patternPair_carrier_empty J hJ)) _ hm
  · exact fun h => (h (Finset.mem_univ _)).elim

end DefFnGammaPaperDiamondRep

namespace DefFnGammaPaperDiamondRep

/-- The class of one proper signed pair in the chartwise presentation. -/
@[expose] def cls (R : ΓPaperRep S A) : ΓDFn S A := Quotient.mk _ R.toDiamondRep

theorem cls_value (R : ΓPaperRep S A) (a : A) : R.cls.value a = R.value a.val :=
  R.toDiamondRep_value a.val

end DefFnGammaPaperDiamondRep

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)
  (Γ : GammaLiftInputs S)

local notation "M" => diamondGammaFunctionModule H fibers cov Γ A
local notation "γcls" => DefFnGammaPaperDiamondRep.cls (S := S) (A := A)

namespace DefFnGammaPaperDiamondRep

theorem sum_cls_surjective :
    letI _oldAddition := (M).addition
    Function.Surjective (fun U : Multiset (ΓPaperRep S A) => (U.map γcls).sum) := by
  let _oldAddition := (M).addition
  intro f
  refine Quotient.inductionOn f fun R => ?_
  refine ⟨Finset.univ.val.map (chart R), ?_⟩
  apply DefFnGammaDiamond.ext
  intro a
  let _fiberSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a.val))
  let ev : ΓDFn S A →+ ΓQdb (baseAt S a.val) :=
    { toFun := fun g => g.value a
      map_zero' := (M).eval_zero a
      map_add' := fun g h => (M).eval_add g h a }
  change ev (((Finset.univ.val.map (chart R)).map γcls).sum) =
    (gammaIspDbRingCon (baseAt S a.val)).mk' (R.fiberClass a.val)
  simp only [map_multiset_sum, Multiset.map_map, fiberClass_chart_sum, map_sum]
  change (∑ J : Finset (Fin R.m), ev ((chart R J).cls)) = _
  exact Finset.sum_congr rfl fun J _ => (chart R J).cls_value a

end DefFnGammaPaperDiamondRep

/-- The quotient of finite sums of proper signed pairs. -/
abbrev DefFnGammaPaperDiamond (A : Set (Fin n → K)) :=
  @FiniteRepresentativeQuotient (ΓPaperRep S A) (ΓDFn S A)
    (diamondGammaFunctionModule H fibers cov Γ A).addition
    (DefFnGammaPaperDiamondRep.cls (S := S) (A := A))

local notation "ΓPaper" => DefFnGammaPaperDiamond H fibers cov Γ A

namespace DefFnGammaPaperDiamond

@[expose] def mk (U : Multiset (ΓPaperRep S A)) : ΓPaper :=
  letI _oldAddition := (M).addition
  FiniteRepresentativeQuotient.mk γcls U

@[expose, instance_reducible] def addition : AddCommMonoid ΓPaper :=
  letI _oldAddition := (M).addition
  FiniteRepresentativeQuotient.addCommMonoid γcls
    (DefFnGammaPaperDiamondRep.sum_cls_surjective H fibers cov Γ)

@[expose, instance_reducible] def scalars :
    letI _quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
    letI _addition := addition H fibers cov Γ (A := A)
    Module (ΓQdb S)ᵐᵒᵖ ΓPaper :=
  letI _quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
  letI _oldAddition := (M).addition
  letI _oldScalars := (M).scalars
  FiniteRepresentativeQuotient.module γcls
    (DefFnGammaPaperDiamondRep.sum_cls_surjective H fibers cov Γ)

/-- The comparison with the chartwise quotient is linear for right multiplication. -/
@[expose] def toDiamondLinearEquiv :
    letI _quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
    letI _oldAddition := (M).addition
    letI _oldScalars := (M).scalars
    letI _addition := addition H fibers cov Γ (A := A)
    letI _scalars := scalars H fibers cov Γ (A := A)
    ΓPaper ≃ₗ[(ΓQdb S)ᵐᵒᵖ] ΓDFn S A :=
  letI _quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
  letI _oldAddition := (M).addition
  letI _oldScalars := (M).scalars
  FiniteRepresentativeQuotient.linearEquiv γcls
    (DefFnGammaPaperDiamondRep.sum_cls_surjective H fibers cov Γ)

@[simp] theorem toDiamondLinearEquiv_mk (U : Multiset (ΓPaperRep S A)) :
    letI _oldAddition := (M).addition
    toDiamondLinearEquiv H fibers cov Γ (mk H fibers cov Γ U) = (U.map γcls).sum := rfl

@[simp] theorem toDiamondLinearEquiv_singleton (R : ΓPaperRep S A) :
    toDiamondLinearEquiv H fibers cov Γ (mk H fibers cov Γ {R}) = R.cls := by
  let _oldAddition := (M).addition
  rw [toDiamondLinearEquiv_mk, Multiset.map_singleton, Multiset.sum_singleton]

@[expose] def value (f : ΓPaper) (a : A) : ΓQdb (baseAt S a.val) :=
  (toDiamondLinearEquiv H fibers cov Γ f).value a

theorem value_mk (U : Multiset (ΓPaperRep S A)) (a : A) :
    letI _fiberSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a.val))
    value H fibers cov Γ (mk H fibers cov Γ U) a = (U.map fun R => R.value a.val).sum := by
  let _fiberSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a.val))
  let _oldAddition := (M).addition
  let ev : ΓDFn S A →+ ΓQdb (baseAt S a.val) :=
    { toFun := fun g => g.value a
      map_zero' := (M).eval_zero a
      map_add' := fun g h => (M).eval_add g h a }
  change ev (toDiamondLinearEquiv H fibers cov Γ (mk H fibers cov Γ U)) = _
  rw [toDiamondLinearEquiv_mk, map_multiset_sum, Multiset.map_map]
  exact congrArg Multiset.sum (congrArg (fun f => U.map f) (funext fun R => R.cls_value a))

theorem mk_eq_iff (U V : Multiset (ΓPaperRep S A)) :
    mk H fibers cov Γ U = mk H fibers cov Γ V ↔ ∀ a : A,
      letI _fiberSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a.val))
      (U.map fun R => R.value a.val).sum = (V.map fun R => R.value a.val).sum := by
  constructor
  · intro h a
    rw [← value_mk H fibers cov Γ U a, ← value_mk H fibers cov Γ V a, h]
  · intro h
    let _quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
    let _oldAddition := (M).addition
    let _oldScalars := (M).scalars
    let _addition := addition H fibers cov Γ (A := A)
    let _scalars := scalars H fibers cov Γ (A := A)
    apply (toDiamondLinearEquiv H fibers cov Γ (A := A)).injective
    apply DefFnGammaDiamond.ext
    intro a
    change value H fibers cov Γ (mk H fibers cov Γ U) a = value H fibers cov Γ (mk H fibers cov Γ V) a
    rw [value_mk, value_mk]
    exact h a

/-- Integration on the quotient of finite sums of proper signed pairs. -/
@[expose] def integral (f : ΓPaper) : ΓQdb S :=
  integralOnGammaDiamond H fibers cov Γ (toDiamondLinearEquiv H fibers cov Γ f)

theorem integral_mk (U : Multiset (ΓPaperRep S A)) :
    letI _quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
    integral H fibers cov Γ (mk H fibers cov Γ U) =
      (U.map (DefFnGammaPaperDiamondRep.integral H fibers cov Γ)).sum := by
  let _quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
  let _oldAddition := (M).addition
  let _oldScalars := (M).scalars
  obtain ⟨I, hI⟩ := integralOnGammaDiamond_linear H fibers cov Γ (A := A)
  unfold integral
  rw [toDiamondLinearEquiv_mk, ← hI, map_multiset_sum, Multiset.map_map]
  apply congrArg Multiset.sum
  apply congrArg (fun f => U.map f)
  funext R
  rw [Function.comp_apply, hI]
  exact R.toDiamondRep_integral H fibers cov Γ

theorem integral_linear :
    letI _quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
    letI _addition := addition H fibers cov Γ (A := A)
    letI _scalars := scalars H fibers cov Γ (A := A)
    ∃ f : ΓPaper →ₗ[(ΓQdb S)ᵐᵒᵖ] ΓQdb S, ∀ x, f x = integral H fibers cov Γ x := by
  let _quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
  let _oldAddition := (M).addition
  let _oldScalars := (M).scalars
  let _addition := addition H fibers cov Γ (A := A)
  let _scalars := scalars H fibers cov Γ (A := A)
  obtain ⟨I, hI⟩ := integralOnGammaDiamond_linear H fibers cov Γ (A := A)
  exact ⟨I.comp (toDiamondLinearEquiv H fibers cov Γ).toLinearMap, fun x => hI _⟩

end DefFnGammaPaperDiamond

end IntegrationTCVF.Section5

module

public import TCVFSection5.IntegralsGammaPaperProper
public import TCVFSection5.IntegralsSupplementsSmul
public import TCVFSection5.IntegralsSupplementsSmulProper
import all TCVFSection5.IntegralsSupplementsSmul
import all TCVFSection5.DefinableFunctions
import all TCVFSection5.IntegralsGammaPaperProper
import all TCVFSection5.IntegralsGammaCongrRepresentatives
import all TCVFSection5.MainTheoremsLifts

/-! # Left products of signed definable functions -/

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
local notation "Γ₀" => WithZero (SignedValueGroup O)
local notation "sv" => signedValue O hO.out
local notation "ΓRep" => DefFnGammaRep (L := L) (O := O) (P := P)
local notation "ΓFn" => DefFnGamma (L := L) (O := O) (P := P)
local notation "MP" => MixedPred (J := L) (O := O) (P := P)
local notation "Base" => baseAt (L := L) (O := O) (P := P)

variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {n k : ℕ} {A : Set (Fin n → K)}

local instance instPreorderTopologyGammaLeftProduct : TopologicalSpace K := Preorder.topology K

namespace DefFnGammaRep

/-- Place the scalar label before the structural coordinates and encode the scalar point in
the tags. -/
@[expose] def smulTupleLeft (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    (w : W.carrier) (t : Fin (R.m + R.l) → RV0 O) :
    Fin ((k + R.m) + (R.l + (W.arity + W.arity))) → RV0 O :=
  R.unitForm.smulTuple (RVObject.withUnitForm W.toRVObject) w t

private abbrev leftUnitProduct (R : ΓRep S A) (W : MuGammaRVObject M₀ S k) :=
  R.unitForm.smulObj (RVObject.withUnitForm W.toRVObject)

/-- The product signed form on the underlying left-product carrier. -/
@[expose] def smulFormLeft (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    (p : (R.unitForm.smulObj (RVObject.withUnitForm W.toRVObject)).carrier) : Γ₀ :=
  (W.form p.property.choose : Γ₀) *
    R.form ⟨(p.val.1, p.property.choose_spec.choose), p.property.choose_spec.choose_spec.1⟩

private theorem leftForm_eq (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    (p : (R.leftUnitProduct W).carrier) (w : W.carrier) (t : Fin (R.m + R.l) → RV0 O)
    (ht : (p.val.1, t) ∈ R.carrier) (he : R.smulTupleLeft W w t = p.val.2) :
    R.smulFormLeft W p = (W.form w : Γ₀) * R.form ⟨_, ht⟩ := by
  obtain ⟨hw, hu⟩ := R.unitForm.smulTuple_inj (RVObject.withUnitForm W.toRVObject)
    (p.property.choose_spec.choose_spec.2.trans he.symm)
  unfold smulFormLeft
  exact congrArg₂ (· * ·) (congrArg (fun x => (W.form x : Γ₀)) hw)
    (congrArg R.form (Subtype.ext (Prod.ext rfl hu)))

private theorem leftForm_graph (R : ΓRep S A) (W : MuGammaRVObject M₀ S k) :
    MP S (fun a (u : Fin ((k + R.m) + (R.l + (W.arity + W.arity))) ⊕ Fin 1 → RV0 O) =>
      ∃ hp : (a, u ∘ Sum.inl) ∈ (R.leftUnitProduct W).carrier,
        sv (u (.inr 0)) = R.smulFormLeft W ⟨_, hp⟩) := by
  let D := Fin ((k + R.m) + (R.l + (W.arity + W.arity))) ⊕ Fin 1
  let Z := (Fin W.arity ⊕ Fin (R.m + R.l)) ⊕ (Fin 1 ⊕ Fin 1)
  let w : Fin W.arity → D ⊕ Z := Sum.inr ∘ Sum.inl ∘ Sum.inl
  let r : Fin (R.m + R.l) → D ⊕ Z := Sum.inr ∘ Sum.inl ∘ Sum.inr
  let i : Fin 1 → D ⊕ Z := Sum.inr ∘ Sum.inr ∘ Sum.inl
  let j : Fin 1 → D ⊕ Z := Sum.inr ∘ Sum.inr ∘ Sum.inr
  have hW := W.form_graph
  rw [IntegrationTCVF.Section3.DegreeZero.gammaGraph_eq] at hW
  have hW := (DefFnRep.mixedOfRV (I := Fin n) hW).comap id (Sum.elim w i)
  have hR := R.form_graph.comap id (Sum.elim r j)
  have hT := R.unitForm.smulTuple_definable (I := Fin n) (RVObject.withUnitForm W.toRVObject)
    w r (Sum.inl ∘ Sum.inl)
  refine (DefFnRep.mixedExistsRV
    (hT.and (hW.and (hR.and (mixedPred_signedValue_mul (i 0) (j 0) (.inl (.inr 0))))))).congr
    fun a u => ?_
  change (∃ z : Z → RV0 O,
    (∃ hw : z ∘ Sum.inl ∘ Sum.inl ∈ W.carrier,
      R.smulTupleLeft W ⟨_, hw⟩ (z ∘ Sum.inl ∘ Sum.inr) = u ∘ Sum.inl) ∧
    (∃ hw : z ∘ Sum.inl ∘ Sum.inl ∈ W.carrier,
      sv (z (.inr (.inl 0))) = (W.form ⟨_, hw⟩ : Γ₀)) ∧
    (∃ ht : (a, z ∘ Sum.inl ∘ Sum.inr) ∈ R.carrier,
      sv (z (.inr (.inr 0))) = R.form ⟨_, ht⟩) ∧
    sv (u (.inr 0)) = sv (z (.inr (.inl 0))) * sv (z (.inr (.inr 0)))) ↔ _
  constructor
  · rintro ⟨z, ⟨hw, he⟩, ⟨_, hW⟩, ⟨ht, hR⟩, hm⟩
    refine ⟨⟨⟨_, hw⟩, _, ht, he⟩, ?_⟩
    rw [hm, hW, hR, R.leftForm_eq W _ ⟨_, hw⟩ _ ht he]
  · rintro ⟨hp, hf⟩
    let p : (R.leftUnitProduct W).carrier := ⟨(a, u ∘ Sum.inl), hp⟩
    obtain ⟨x, t, ht, he⟩ := hp
    obtain ⟨xForm, hxForm⟩ := exists_signedValue_eq (W.form x)
    obtain ⟨tForm, htForm⟩ :=
      exists_signedValue_eq (WithZero.unzero (R.form_ne_zero ⟨_, ht⟩))
    let z : Z → RV0 O := Sum.elim (Sum.elim x.val t)
      (Sum.elim (fun _ => xForm) (fun _ => tForm))
    refine ⟨z, ⟨x.property, he⟩, ⟨x.property, hxForm⟩,
      ⟨ht, htForm.trans (WithZero.coe_unzero _)⟩, ?_⟩
    exact hf.trans ((R.leftForm_eq W p x t ht he).trans
      (congrArg₂ (· * ·) hxForm.symm (htForm.trans (WithZero.coe_unzero _)).symm))

/-- Multiply a signed representative by a scalar object on the left, with the scalar's
structural coordinates first and the product signed form. -/
@[expose] def smulObjLeft (W : MuGammaRVObject M₀ S k) (R : ΓRep S A) : ΓRep S A :=
  ofForm (R.unitForm.smulObj (RVObject.withUnitForm W.toRVObject)) (R.smulFormLeft W)
    (fun _ => mul_ne_zero WithZero.coe_ne_zero (R.form_ne_zero _)) (by exact leftForm_graph R W)

theorem mem_smulObjLeft_carrier (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    {a : Fin n → K} {u : Fin ((k + R.m) + (R.l + (W.arity + W.arity))) → RV0 O} :
    (a, u) ∈ (R.smulObjLeft W).carrier ↔
      ∃ (w : W.carrier) (t : Fin (R.m + R.l) → RV0 O),
        (a, t) ∈ R.carrier ∧ R.smulTupleLeft W w t = u :=
  Iff.rfl

theorem smulObjLeft_form (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    (p : (R.smulObjLeft W).carrier) (w : W.carrier) (t : Fin (R.m + R.l) → RV0 O)
    (ht : (p.val.1, t) ∈ R.carrier) (he : R.smulTupleLeft W w t = p.val.2) :
    (R.smulObjLeft W).form p = (W.form w : Γ₀) * R.form ⟨_, ht⟩ :=
  R.leftForm_eq W p w t ht he

end DefFnGammaRep

/-- Forgetting the RV form commutes with left multiplication of representatives. -/
theorem DefFnRep.toGamma_smulObj (R : DefFnRep S A) (W : MuRVObject M₀ S k) :
    (R.smulObj W).toGamma = R.toGamma.smulObjLeft W.toGamma := by
  refine (DefFnGammaRep.mk.injEq ..).mpr ⟨rfl, rfl, HEq.rfl, heq_of_eq (funext fun p => ?_)⟩
  obtain ⟨w, t, ht, he⟩ := p.property
  change sv (R.smulCarrierForm W p) = (R.toGamma.smulObjLeft W.toGamma).form p
  rw [R.smulCarrierForm_eq W p w t ht he, map_mul,
    R.toGamma.smulObjLeft_form W.toGamma p w t ht he]
  rw [show (W.toGamma.form w : Γ₀) = sv (W.form w) from
    signedLabel_coe O hO.out (W.form_ne_zero w)]
  rfl

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)
  (Γ : GammaLiftInputs S)

namespace DefFnGammaRep

include H Γ in
/-- The value of the left product is the base-changed scalar class times the fiber value. -/
theorem value_smulObjLeft (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    (a : Fin n → K) (I : RVRegularityInputs (Base S a)) :
    (R.smulObjLeft W).value a =
      gammaIspQuotientBaseChange (le_baseAt a)
        ((gammaIspRingCon S).mk' ((muGammaRV M₀ S).cls W)) * R.value a := by
  obtain ⟨U, rfl⟩ := R.exists_toGamma H.dim H.prep Γ
  obtain ⟨V, rfl⟩ := MuGammaRVObject.exists_toGamma_eq Γ W
  rw [← U.toGamma_smulObj V, DefFnRep.value_toGamma, U.value_smulObj V a I, map_mul,
    U.value_toGamma, ← ispQuotientToGamma_cls, gammaIspQuotientBaseChange_toGamma]

include H Γ in
/-- Equal scalar classes and equivalent representatives give equivalent left products. -/
theorem smulObjLeft_equiv {R T : ΓRep S A} {j : ℕ}
    {W : MuGammaRVObject M₀ S k} {V : MuGammaRVObject M₀ S j}
    (Ireg : ∀ a : Fin n → K, RVRegularityInputs (Base S a))
    (hWV : (gammaIspRingCon S).mk' ((muGammaRV M₀ S).cls W) =
      (gammaIspRingCon S).mk' ((muGammaRV M₀ S).cls V)) (hRT : R.Equiv T) :
    (R.smulObjLeft W).Equiv (T.smulObjLeft V) := by
  obtain ⟨N, hN, hdim, h⟩ := hRT
  exact ⟨N, hN, hdim, fun a ha hn => by
    rw [R.value_smulObjLeft H Γ W a (Ireg a), T.value_smulObjLeft H Γ V a (Ireg a),
      hWV, h a ha hn]⟩

/-- The integral of a signed left product includes the orientation sign of moving the scalar
coordinates past the field coordinates. -/
theorem integral_smulObjLeft (R : ΓRep S A) (W : MuGammaRVObject M₀ S k) :
    let neg := (H.toComparisonInputs cov).rv_neg_one_mem
    (R.smulObjLeft W).integral H fibers cov Γ =
      ((gammaIspRingCon S).mk' ((muGammaRV M₀ S).cls (minusOnePointRV neg).toGamma)) ^ (k * n) *
        ((gammaIspRingCon S).mk' ((muGammaRV M₀ S).cls W) * R.integral H fibers cov Γ) := by
  obtain ⟨U, rfl⟩ := R.exists_toGamma H.dim H.prep Γ
  obtain ⟨V, rfl⟩ := MuGammaRVObject.exists_toGamma_eq Γ W
  dsimp only
  rw [← U.toGamma_smulObj V, DefFnRep.integral_toGamma, U.integral_smulObj H fibers cov V]
  simp only [map_mul]
  rw [map_pow (ispQuotientToGamma S), ispQuotientToGamma_cls, ispQuotientToGamma_cls,
    DefFnRep.integral_toGamma]
  exact @mul_assoc (GammaIspQuotient S) _ _ _ _

end DefFnGammaRep

/-- Left multiplication by a signed scalar object descends to classes of definable functions. -/
@[expose] def DefFnGamma.smulObjLeft (I : VFDimensionInputs (J := L) (P := P) S)
    (Ireg : ∀ a : Fin n → K, RVRegularityInputs (Base S a))
    (W : MuGammaRVObject M₀ S k) : ΓFn I A → ΓFn I A :=
  Quotient.map (DefFnGammaRep.smulObjLeft W) fun {_ _} h =>
    DefFnGammaRep.smulObjLeft_equiv H Γ Ireg rfl h

theorem DefFnGamma.smulObjLeft_mk (I : VFDimensionInputs (J := L) (P := P) S)
    (Ireg : ∀ a : Fin n → K, RVRegularityInputs (Base S a))
    (W : MuGammaRVObject M₀ S k) (R : ΓRep S A) :
    DefFnGamma.smulObjLeft H Γ I Ireg W ⟦R⟧ = ⟦R.smulObjLeft W⟧ :=
  rfl

/-- The signed left-product rule holds on classes of definable functions. -/
theorem DefFnGamma.integral_smulObjLeft (W : MuGammaRVObject M₀ S k)
    (f : ΓFn H.dim.toVFDimensionInputs A) :
    let neg := (H.toComparisonInputs cov).rv_neg_one_mem
    integralOnGamma H fibers cov Γ
      (DefFnGamma.smulObjLeft H Γ H.dim.toVFDimensionInputs
        (fun a => (fibers a).rv.toRVRegularityInputs) W f) =
      ((gammaIspRingCon S).mk' ((muGammaRV M₀ S).cls (minusOnePointRV neg).toGamma)) ^ (k * n) *
        ((gammaIspRingCon S).mk' ((muGammaRV M₀ S).cls W) * integralOnGamma H fibers cov Γ f) := by
  refine Quotient.inductionOn f fun R => ?_
  exact R.integral_smulObjLeft H fibers cov Γ W

section ProperGammaLeft

open scoped BigOperators Classical

local notation "ΓPaperRep" => DefFnGammaPaperDiamondRep (L := L) (O := O) (P := P)
local notation "ΓPaper" => DefFnGammaPaperDiamond H fibers cov Γ A

private theorem gammaPatternPair_univ_eq (R : ΓRep S A)
    (hn : ∀ p ∈ R.carrier, ∀ j : Fin R.m, p.2 (Fin.castAdd R.l j) ≠ 0) :
    R.patternPair Finset.univ = R := by
  have hc : (Finset.univ : Finset (Fin R.m)).card = R.m := by simp
  have h := congrArg (· + R.l) hc
  have he (t : Fin ((Finset.univ : Finset (Fin R.m)).card + R.l) → RV0 O) :
      R.unpackPattern Finset.univ t = t ∘ Fin.cast h.symm :=
    R.unitForm.unpackPattern_eq_cast_of_eq_univ Finset.univ rfl hc t
  refine gammaRep_eq_of_cast R _ hc rfl (fun p => ?_) (fun p => ?_)
  · change (Fin n → K) × (Fin ((Finset.univ : Finset (Fin R.m)).card + R.l) → RV0 O) at p
    change ((p.1, R.unpackPattern Finset.univ p.2) ∈ R.carrier ∧
      ∀ j : Fin ((Finset.univ : Finset (Fin R.m)).card), p.2 (Fin.castAdd R.l j) ≠ 0) ↔
      (p.1, p.2 ∘ Fin.cast h.symm) ∈ R.carrier
    rw [he]
    exact ⟨And.left, fun hp => ⟨hp, fun j => by
      have hz := hn _ hp (Fin.cast hc j)
      change p.2 (Fin.cast h.symm (Fin.castAdd R.l (Fin.cast hc j))) ≠ 0 at hz
      rwa [show Fin.cast h.symm (Fin.castAdd R.l (Fin.cast hc j)) = Fin.castAdd R.l j from Fin.ext rfl] at hz⟩⟩
  · exact congrArg R.form (Subtype.ext (Prod.ext rfl (he p.val.2)))

private def properRepToGamma (R : DefFnPaperDiamondRep S A) : DefFnGammaPaperDiamondRep S A :=
  DefFnGammaPaperDiamondRep.ofSharp R.toDefFnRep.toGamma <| by
    have hp := (R.toDiamondRep.toGamma cov).proper Finset.univ
    change MuGammaVFObject.IsProperInvariantObject
      (R.toDefFnRep.toGamma.patternPair Finset.univ).sharp at hp
    rw [gammaPatternPair_univ_eq _ R.struct_ne_zero] at hp
    exact hp

private theorem properRepToGamma_toDiamondRep (R : DefFnPaperDiamondRep S A) :
    (properRepToGamma (H := H) cov R).toDiamondRep = R.toDiamondRep.toGamma cov :=
  (DefFnGammaDiamondRep.mk.injEq ..).mpr rfl

private theorem properRepToGamma_integral (R : DefFnPaperDiamondRep S A) :
    (properRepToGamma (H := H) cov R).integral H fibers cov Γ =
      ispDbQuotientToGamma S (R.integral H fibers cov) := by
  rw [← DefFnGammaPaperDiamondRep.toDiamondRep_integral, properRepToGamma_toDiamondRep,
    DefFnDiamondRep.integral_toGamma, DefFnPaperDiamondRep.toDiamondRep_integral]

private theorem properRepToGamma_value (R : DefFnPaperDiamondRep S A) (a : Fin n → K)
    (I : RVAlgebraInputs (baseAt S a)) :
    (properRepToGamma (H := H) cov R).value a = ispDbQuotientToGamma (baseAt S a) (R.value a) := by
  rw [← DefFnGammaPaperDiamondRep.toDiamondRep_value, properRepToGamma_toDiamondRep,
    DefFnDiamondRep.value_toGamma _ _ _ I.toRVRegularityInputs, DefFnPaperDiamondRep.toDiamondRep_value _ _ I]

include Γ in
private theorem exists_properRepToGamma_eq (R : DefFnGammaPaperDiamondRep S A) :
    ∃ U : DefFnPaperDiamondRep S A, properRepToGamma (H := H) cov U = R := by
  obtain ⟨w, hw, hg, hp⟩ :=
    DefFnGammaRep.exists_proper_form H cov Γ R.toDefFnGammaRep R.sharp_proper
  let U : DefFnRep S A :=
    { m := R.m, l := R.l, carrier := R.carrier, subset := R.subset, definable := R.definable
      tag_ne_zero := R.tag_ne_zero, finiteFibers := R.finiteFibers, form := fun p => w p.val
      form_ne_zero := fun p => (hw p.val p.property).1
      form_graph := hg.congr fun _ _ =>
        ⟨fun ⟨h, he⟩ => ⟨h, he.symm⟩, fun ⟨h, he⟩ => ⟨h, he.symm⟩⟩ }
  refine ⟨DefFnPaperDiamondRep.ofProperPair U w (fun _ => rfl) hp,
    (DefFnGammaPaperDiamondRep.mk.injEq ..).mpr ?_⟩
  exact (DefFnGammaRep.mk.injEq ..).mpr
    ⟨rfl, rfl, HEq.rfl, heq_of_eq (funext fun p => (hw p.val p.property).2)⟩

include Γ in
private theorem exists_properScalarToGamma_eq (W : (muGammaRVdb M₀ S).Obj k) :
    ∃ V : (muRVdb M₀ S).Obj k, dbToGammaObj V = W := by
  obtain ⟨V, hV⟩ := MuGammaRVObject.exists_toGamma_eq Γ W.1
  exact ⟨⟨V, show V.toGamma.IsDoublyBounded from hV ▸ W.2⟩, Subtype.ext hV⟩

namespace DefFnGammaPaperDiamondRep

include H cov Γ in
/-- Multiply a proper pair on the left by a signed object with doubly bounded coordinates. -/
@[expose] def smulObjLeft (R : ΓPaperRep S A) (W : (muGammaRVdb M₀ S).Obj k)
    (hc : IsDoublyBoundedRV O W.1.carrier) : ΓPaperRep S A :=
  ofSharp (R.toDefFnGammaRep.smulObjLeft W.1) <| by
    obtain ⟨V, rfl⟩ := exists_properScalarToGamma_eq Γ W
    obtain ⟨U, rfl⟩ := exists_properRepToGamma_eq H cov Γ R
    change MuGammaVFObject.IsProperInvariantObject
      (U.toDefFnRep.toGamma.smulObjLeft V.1.toGamma).sharp
    rw [← U.toDefFnRep.toGamma_smulObj V.1]
    exact (properRepToGamma (H := H) cov (U.smulObj cov V hc)).sharp_proper

private theorem smulObjLeft_properRepToGamma (U : DefFnPaperDiamondRep S A)
    (V : (muRVdb M₀ S).Obj k) (hc : IsDoublyBoundedRV O V.1.carrier) :
    (properRepToGamma (H := H) cov U).smulObjLeft H cov Γ (dbToGammaObj V) hc =
      properRepToGamma (H := H) cov (U.smulObj cov V hc) :=
  (DefFnGammaPaperDiamondRep.mk.injEq ..).mpr (U.toDefFnRep.toGamma_smulObj V.1).symm

/-- Evaluation of a left product multiplies the fiber class by the scalar class on the left. -/
theorem value_smulObjLeft (R : ΓPaperRep S A) (W : (muGammaRVdb M₀ S).Obj k)
    (hc : IsDoublyBoundedRV O W.1.carrier) (a : Fin n → K)
    (I : RVAlgebraInputs (baseAt S a)) :
    letI _fiberSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a))
    (R.smulObjLeft H cov Γ W hc).value a =
      gammaIspDbQuotientBaseChange (le_baseAt a) ((gammaIspDbRingCon S).mk' ((muGammaRVdb M₀ S).cls W)) *
        R.value a := by
  let _fiberSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a))
  obtain ⟨V, rfl⟩ := exists_properScalarToGamma_eq Γ W
  obtain ⟨U, rfl⟩ := exists_properRepToGamma_eq H cov Γ R
  rw [smulObjLeft_properRepToGamma H cov Γ U V hc,
    properRepToGamma_value H cov _ a I, properRepToGamma_value H cov U a I,
    DefFnPaperDiamondRep.value_smulObj cov U V hc a I, map_mul,
    ← gammaIspDbQuotientBaseChange_toGamma, ispDbQuotientToGamma_cls]

/-- A left product contributes the scalar class and one orientation sign for each
scalar coordinate moved across a field coordinate. -/
theorem integral_smulObjLeft (R : ΓPaperRep S A) (W : (muGammaRVdb M₀ S).Obj k)
    (hc : IsDoublyBoundedRV O W.1.carrier) :
    letI _semiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
    let neg := (H.toComparisonInputs cov).rv_neg_one_mem
    (R.smulObjLeft H cov Γ W hc).integral H fibers cov Γ =
      ((gammaIspDbRingCon S).mk' ((muGammaRVdb M₀ S).cls (dbToGammaObj (dbSignPoint neg (-1))))) ^
        (k * n) * ((gammaIspDbRingCon S).mk' ((muGammaRVdb M₀ S).cls W) *
          R.integral H fibers cov Γ) := by
  let _semiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
  obtain ⟨V, rfl⟩ := exists_properScalarToGamma_eq Γ W
  obtain ⟨U, rfl⟩ := exists_properRepToGamma_eq H cov Γ R
  change IsDoublyBoundedRV O V.1.carrier at hc
  rw [smulObjLeft_properRepToGamma H cov Γ U V hc, properRepToGamma_integral H fibers cov Γ,
    properRepToGamma_integral H fibers cov Γ U,
    DefFnPaperDiamondRep.integral_smulObj H fibers cov U V hc, map_mul,
    map_pow (ispDbQuotientToGamma S),
    map_mul, ispDbQuotientToGamma_cls, ispDbQuotientToGamma_cls]

include H cov Γ in
/-- Multiply a proper pair by using a doubly bounded presentation of the scalar object. -/
def smulObjLeftRecoded (R : ΓPaperRep S A) (W : (muGammaRVdb M₀ S).Obj k) : ΓPaperRep S A :=
  let V : ∃ V : (muGammaRVdb M₀ S).Obj k,
      IsDoublyBoundedRV O V.1.carrier ∧ (muGammaRVdb M₀ S).Iso W V := by
    exact gammaBoundedRecoding H Γ W
  R.smulObjLeft H cov Γ V.choose V.choose_spec.1

/-- Changing the scalar presentation preserves the signed left-product formula. -/
theorem integral_smulObjLeftRecoded (R : ΓPaperRep S A) (W : (muGammaRVdb M₀ S).Obj k) :
    letI _semiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
    let neg := (H.toComparisonInputs cov).rv_neg_one_mem
    (R.smulObjLeftRecoded H cov Γ W).integral H fibers cov Γ =
      ((gammaIspDbRingCon S).mk' ((muGammaRVdb M₀ S).cls (dbToGammaObj (dbSignPoint neg (-1))))) ^
        (k * n) * ((gammaIspDbRingCon S).mk' ((muGammaRVdb M₀ S).cls W) *
          R.integral H fibers cov Γ) := by
  let _semiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
  let V := gammaBoundedRecoding H Γ W
  have h := GradedScissors.cls_eq_of_iso (C := muGammaRVdb M₀ S) V.choose_spec.2
  change (R.smulObjLeft H cov Γ V.choose V.choose_spec.1).integral H fibers cov Γ = _
  rw [integral_smulObjLeft H fibers cov Γ, ← h]

end DefFnGammaPaperDiamondRep

namespace DefFnGammaPaperDiamond

private theorem value_smulObjLeft_on_mk (W : (muGammaRVdb M₀ S).Obj k)
    (hc : IsDoublyBoundedRV O W.1.carrier) (U : Multiset (ΓPaperRep S A)) (a : A) :
    letI _fiberSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a.val))
    (mk H fibers cov Γ (U.map fun R => R.smulObjLeft H cov Γ W hc)).value H fibers cov Γ a =
      gammaIspDbQuotientBaseChange (le_baseAt a.val) ((gammaIspDbRingCon S).mk' ((muGammaRVdb M₀ S).cls W)) *
        (mk H fibers cov Γ U).value H fibers cov Γ a := by
  let _fiberSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a.val))
  rw [value_mk, value_mk, Multiset.map_map]
  simp only [Function.comp_apply,
    DefFnGammaPaperDiamondRep.value_smulObjLeft H cov Γ _ W hc a.val (fibers a.val).rv,
    Multiset.sum_map_mul_left]

/-- Left multiplication acts on proper signed functions through finite sums of proper pairs. -/
@[expose] def smulObjLeft (W : (muGammaRVdb M₀ S).Obj k)
    (hc : IsDoublyBoundedRV O W.1.carrier) (f : ΓPaper) : ΓPaper :=
  Quotient.liftOn f (fun U => mk H fibers cov Γ (U.map fun R => R.smulObjLeft H cov Γ W hc))
    fun U V h => (mk_eq_iff H fibers cov Γ _ _).2 fun a => by
      let _fiberSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a.val))
      rw [← value_mk H fibers cov Γ, ← value_mk H fibers cov Γ, value_smulObjLeft_on_mk H fibers cov Γ,
        value_smulObjLeft_on_mk H fibers cov Γ,
        show mk H fibers cov Γ U = mk H fibers cov Γ V from Quotient.sound h]

/-- Left multiplication applies to every proper pair in a presentation. -/
@[simp] theorem smulObjLeft_mk (W : (muGammaRVdb M₀ S).Obj k)
    (hc : IsDoublyBoundedRV O W.1.carrier) (U : Multiset (ΓPaperRep S A)) :
    smulObjLeft H fibers cov Γ W hc (mk H fibers cov Γ U) =
      mk H fibers cov Γ (U.map fun R => R.smulObjLeft H cov Γ W hc) := rfl

/-- The value of a proper left product is pointwise left multiplication. -/
theorem value_smulObjLeft (W : (muGammaRVdb M₀ S).Obj k)
    (hc : IsDoublyBoundedRV O W.1.carrier) (f : ΓPaper) (a : A) :
    letI _fiberSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a.val))
    (smulObjLeft H fibers cov Γ W hc f).value H fibers cov Γ a =
      gammaIspDbQuotientBaseChange (le_baseAt a.val) ((gammaIspDbRingCon S).mk' ((muGammaRVdb M₀ S).cls W)) *
        f.value H fibers cov Γ a := by
  refine Quotient.inductionOn f fun U => ?_
  exact value_smulObjLeft_on_mk H fibers cov Γ W hc U a

/-- Integrating a left product on the proper quotient includes the orientation sign. -/
theorem integral_smulObjLeft (W : (muGammaRVdb M₀ S).Obj k)
    (hc : IsDoublyBoundedRV O W.1.carrier) (f : ΓPaper) :
    letI _semiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
    let neg := (H.toComparisonInputs cov).rv_neg_one_mem
    integral H fibers cov Γ (smulObjLeft H fibers cov Γ W hc f) =
      ((gammaIspDbRingCon S).mk' ((muGammaRVdb M₀ S).cls (dbToGammaObj (dbSignPoint neg (-1))))) ^
        (k * n) * ((gammaIspDbRingCon S).mk' ((muGammaRVdb M₀ S).cls W) *
          integral H fibers cov Γ f) := by
  let _semiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
  refine Quotient.inductionOn f fun U => ?_
  have hmk : (⟦U⟧ : ΓPaper) = mk H fibers cov Γ U := rfl
  rw [hmk, smulObjLeft_mk, integral_mk, integral_mk, Multiset.map_map]
  simp only [Function.comp_apply, DefFnGammaPaperDiamondRep.integral_smulObjLeft H fibers cov Γ,
    Multiset.sum_map_mul_left]

/-- A proper signed object acts on the left through a presentation with doubly bounded coordinates. -/
def smulObjLeftRecoded (W : (muGammaRVdb M₀ S).Obj k) (f : ΓPaper) : ΓPaper :=
  let V : ∃ V : (muGammaRVdb M₀ S).Obj k,
      IsDoublyBoundedRV O V.1.carrier ∧ (muGammaRVdb M₀ S).Iso W V := by
    exact gammaBoundedRecoding H Γ W
  smulObjLeft H fibers cov Γ V.choose V.choose_spec.1 f

/-- Evaluation depends on the class of the scalar object. -/
theorem value_smulObjLeftRecoded (W : (muGammaRVdb M₀ S).Obj k) (f : ΓPaper) (a : A) :
    letI _fiberSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a.val))
    (smulObjLeftRecoded H fibers cov Γ W f).value H fibers cov Γ a =
      gammaIspDbQuotientBaseChange (le_baseAt a.val) ((gammaIspDbRingCon S).mk' ((muGammaRVdb M₀ S).cls W)) *
        f.value H fibers cov Γ a := by
  let _fiberSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a.val))
  let V := gammaBoundedRecoding H Γ W
  have h := GradedScissors.cls_eq_of_iso (C := muGammaRVdb M₀ S) V.choose_spec.2
  change (smulObjLeft H fibers cov Γ V.choose V.choose_spec.1 f).value H fibers cov Γ a = _
  rw [value_smulObjLeft, ← h]

/-- Equal scalar classes act identically on the quotient of proper signed functions. -/
theorem smulObjLeftRecoded_congr {j : ℕ} (W : (muGammaRVdb M₀ S).Obj k)
    (V : (muGammaRVdb M₀ S).Obj j)
    (h : (gammaIspDbRingCon S).mk' ((muGammaRVdb M₀ S).cls W) =
      (gammaIspDbRingCon S).mk' ((muGammaRVdb M₀ S).cls V)) (f : ΓPaper) :
    smulObjLeftRecoded H fibers cov Γ W f = smulObjLeftRecoded H fibers cov Γ V f := by
  let M := diamondGammaFunctionModule H fibers cov Γ A
  let _quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
  let _oldAddition := M.addition
  let _oldScalars := M.scalars
  let _addition := addition H fibers cov Γ (A := A)
  let _scalars := scalars H fibers cov Γ (A := A)
  apply (toDiamondLinearEquiv H fibers cov Γ (A := A)).injective
  apply DefFnGammaDiamond.ext
  intro a
  change (smulObjLeftRecoded H fibers cov Γ W f).value H fibers cov Γ a =
    (smulObjLeftRecoded H fibers cov Γ V f).value H fibers cov Γ a
  rw [value_smulObjLeftRecoded H fibers cov Γ, value_smulObjLeftRecoded H fibers cov Γ, h]

/-- Integration of the left action contributes the orientation sign and the scalar class. -/
theorem integral_smulObjLeftRecoded (W : (muGammaRVdb M₀ S).Obj k) (f : ΓPaper) :
    letI _semiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
    let neg := (H.toComparisonInputs cov).rv_neg_one_mem
    integral H fibers cov Γ (smulObjLeftRecoded H fibers cov Γ W f) =
      ((gammaIspDbRingCon S).mk' ((muGammaRVdb M₀ S).cls (dbToGammaObj (dbSignPoint neg (-1))))) ^
        (k * n) * ((gammaIspDbRingCon S).mk' ((muGammaRVdb M₀ S).cls W) *
          integral H fibers cov Γ f) := by
  let _semiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
  let V := gammaBoundedRecoding H Γ W
  have h := GradedScissors.cls_eq_of_iso (C := muGammaRVdb M₀ S) V.choose_spec.2
  change integral H fibers cov Γ (smulObjLeft H fibers cov Γ V.choose V.choose_spec.1 f) = _
  rw [integral_smulObjLeft, ← h]

end DefFnGammaPaperDiamond

end ProperGammaLeft

end IntegrationTCVF.Section5

module

public import TCVFSection5.IntegralsGammaLinear
public import TCVFSection5.Integrals
public import TCVFSection5.IntegralsGammaBaseLifts
public import TCVFSection5.IntegralsGammaFiberComparison
public import TCVFSection4.DiamondMorphisms
public import Section5.NestedGeneratedBases
public import Mathlib.Algebra.Module.Opposite
import all TCVFSection5.MainTheorems
import all TCVFSection5.Integrals
import all TCVFSection5.DefinableFunctions
import all TCVFSection5.DefFnRight
import all TCVFSection5.IntegralsPatterns
import all TCVFSection5.IntegralsAddition
import all TCVFSection5.IntegralsCongr
import all TCVFSection5.IntegralsBoundedAddition
import all TCVFSection5.ContractionComparison
import all TCVFSection5.IntegralsChangeVariables
import all TCVFSection5.IntegralsRealization
import TCVFSection5.IntegralsProper
import all TCVFSection5.MainTheoremsAux
import all TCVFSection4.GammaDiamond
import all TCVFSection4.DiamondComposition
import all TCVFSection5.IntegralsDiamondChange

/-!
Definable changes of field variables and their signed Jacobian weights.
The Jacobian action on pseudo signed forms preserves the integral.
-/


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
local notation "Γ₀" => WithZero (SignedValueGroup O)
local notation "sv" => signedValue O hO.out

attribute [local instance] instPreorderTopologyGamma

variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n : ℕ} {A B : Set (Fin n → K)}

local notation "ΓRep" => DefFnGammaRep (L := L) (O := O) (P := P)
local notation "MP" => MixedPred (J := L) (O := O) (P := P)
local notation "ΓQ" => GammaIspQuotient (L := L) (O := O) (P := P)
local notation "ΓQdb" => GammaIspDbQuotient (L := L) (O := O) (P := P)
local notation "ΓDRep" => DefFnGammaDiamondRep (L := L) (O := O) (P := P)
local notation "ΓDFn" => DefFnGammaDiamond (L := L) (O := O) (P := P)
local notation "ΓFn" => DefFnGamma (L := L) (O := O) (P := P)

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)
  (Γ : GammaLiftInputs S)
  (gammaFibers : ∀ {r : ℕ} (a : Fin r → K), GammaLiftInputs (baseAt S a))

local notation "dimS" => MuVFInputs.toVFDimensionInputs (IntegrationBaseInputs.dim H)
local notation "regs" => (fun a =>
  RVAlgebraInputs.toRVRegularityInputs (IntegrationBaseInputs.rv (fibers a)))

structure DefFnGammaBijection (S : SortedSubstructure M₀) (B A : Set (Fin n → K)) where
  map : (Fin n → K) → Fin n → K
  bijOn : BijOn map B A
  graph : MP S (R := Empty) (fun (v : Fin n ⊕ Fin n → K) _ =>
    v ∘ Sum.inl ∈ B ∧ map (v ∘ Sum.inl) = v ∘ Sum.inr)

local notation "ΓBij" => DefFnGammaBijection (L := L) (O := O) (P := P)

@[expose] def DefFnGammaBijection.toRV (φ : ΓBij S B A) :
    DefFnBijection (L := L) (O := O) (P := P) S B A :=
  ⟨φ.map, φ.bijOn, φ.graph⟩

include H in
private theorem DefFnGammaBijection.base_eq (φ : ΓBij S B A)
    {b : Fin n → K} (hb : b ∈ B) : baseAt S (φ.map b) = baseAt S b :=
  MutuallyGeneratedAt.base_eq H φ.toRV hb

structure DefFnGammaWeight (S : SortedSubstructure M₀) (B : Set (Fin n → K)) where
  val : (Fin n → K) → Γ₀
  nonzero : ∀ b ∈ B, val b ≠ 0
  graph : MP S (fun v (t : Fin 1 → RV0 O) => v ∈ B ∧ sv (t 0) = val v)

local notation "ΓWeight" => DefFnGammaWeight (L := L) (O := O) (P := P)

/-- Definition 5.33. The weight agrees with the signed valuation of the Jacobian generically. -/
@[expose] def RepresentsVFJacobianGamma (φ : ΓBij S B A) (σ : ΓWeight S B) : Prop :=
  ∃ N : Set (Fin n → K), MP S (R := Empty) (fun v _ => v ∈ N) ∧
    VFDimLT (O := O) {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) |
      x .vf ∈ N} n ∧
    ∀ b ∈ B, b ∉ N → ∃ J : K, HasVFJacobianAt φ.map b J ∧ σ.val b = signedValuation O hO.out J

theorem DefFnGammaBijection.pullback_pred (φ : ΓBij S B A)
    {T : Type} {Q : (Fin n → K) → (T → RV0 O) → Prop} (hQ : MP S Q) :
    MP S (fun b t => b ∈ B ∧ Q (φ.map b) t) := by
  refine (((φ.graph.comap id (Empty.elim : Empty → T)).and
    (hQ.comap Sum.inr id)).exists_vf).congr ?_
  intro b t
  change (∃ a, (b ∈ B ∧ φ.map b = a) ∧ Q a t) ↔ _
  exact ⟨fun ⟨_, ⟨hb, rfl⟩, h⟩ => ⟨hb, h⟩, fun ⟨hb, h⟩ => ⟨_, ⟨hb, rfl⟩, h⟩⟩

@[expose] def MutuallyGeneratedAtGamma (φ : ΓBij S B A) : Prop :=
  ∀ b ∈ B, (∀ i, φ.map b i ∈ (baseAt S b).carrier .vf) ∧
    (∀ i, b i ∈ (baseAt S (φ.map b)).carrier .vf)

include H in
theorem mutuallyGeneratedAtGamma_of_inputs (φ : ΓBij S B A) : MutuallyGeneratedAtGamma φ := by
  exact mutuallyGeneratedAt_of_inputs H φ.toRV

@[expose] def DefFnGammaRep.reindex (φ : ΓBij S B A) (R : ΓRep S A) : ΓRep S B where
  m := R.m
  l := R.l
  carrier := {p | p.1 ∈ B ∧ (φ.map p.1, p.2) ∈ R.carrier}
  subset _ h := h.1
  definable := φ.pullback_pred R.definable
  tag_ne_zero p h := R.tag_ne_zero (φ.map p.1, p.2) h.2
  finiteFibers b y := (R.finiteFibers (φ.map b) y).subset fun _ h => ⟨h.1.2, h.2⟩
  form p := R.form ⟨_, p.property.2⟩
  form_ne_zero _ := R.form_ne_zero _
  form_graph := (φ.pullback_pred R.form_graph).congr fun _ _ =>
    ⟨fun ⟨hb, h, hw⟩ => ⟨⟨hb, h⟩, hw⟩, fun ⟨⟨hb, h⟩, hw⟩ => ⟨hb, h, hw⟩⟩

/-- The inverse of the field bijection on its designated domains. -/
@[expose] def DefFnGammaBijection.inverse (φ : ΓBij S B A) : ΓBij S A B where
  map := Function.invFunOn φ.map B
  bijOn := by
    have hinv := φ.bijOn.invOn_invFunOn
    refine ⟨φ.bijOn.surjOn.mapsTo_invFunOn, ?_, ?_⟩
    · intro a ha a' ha' he
      exact (hinv.2 ha).symm.trans ((congrArg φ.map he).trans (hinv.2 ha'))
    · intro b hb
      exact ⟨φ.map b, φ.bijOn.mapsTo hb, hinv.1 hb⟩
  graph := (φ.graph.comap (Sum.swap : Fin n ⊕ Fin n → _) id).congr fun v _ => by
    have hinv := φ.bijOn.invOn_invFunOn
    change (v ∘ Sum.inr ∈ B ∧ φ.map (v ∘ Sum.inr) = v ∘ Sum.inl) ↔
      v ∘ Sum.inl ∈ A ∧ Function.invFunOn φ.map B (v ∘ Sum.inl) = v ∘ Sum.inr
    constructor
    · rintro ⟨hb, h⟩
      exact ⟨h ▸ φ.bijOn.mapsTo hb, h ▸ hinv.1 hb⟩
    · rintro ⟨ha, h⟩
      exact ⟨h ▸ φ.bijOn.surjOn.mapsTo_invFunOn ha, h ▸ hinv.2 ha⟩

theorem DefFnGammaBijection.inverse_left (φ : ΓBij S B A) :
    LeftInvOn φ.inverse.map φ.map B :=
  φ.bijOn.invOn_invFunOn.1

theorem DefFnGammaBijection.inverse_right (φ : ΓBij S B A) :
    RightInvOn φ.inverse.map φ.map A :=
  φ.bijOn.invOn_invFunOn.2

theorem DefFnGammaBijection.inverseWeight_graph (φ : ΓBij S B A) (σ : ΓWeight S B) :
    MP S (fun v (t : Fin 1 → RV0 O) => v ∈ A ∧ sv (t 0) = (σ.val (φ.inverse.map v))⁻¹) := by
  let i : Fin 1 ⊕ Fin 2 := .inr 0
  let j : Fin 1 ⊕ Fin 2 := .inr 1
  have h := (φ.inverse.pullback_pred σ.graph).comap id (fun _ => i)
  have hm := DefFnRep.mixedOfRV (I := Fin n) (isRVSet_mul (S := S) i (.inl 0) j)
  have h1 := DefFnRep.mixedRVOne (S := S) (I := Fin n) j
  refine (DefFnRep.mixedExistsRV (h.and (hm.and h1))).congr fun a t => ?_
  change (∃ z : Fin 2 → RV0 O, (a ∈ A ∧ φ.inverse.map a ∈ B ∧
    sv (z 0) = σ.val (φ.inverse.map a)) ∧ z 1 = z 0 * t 0 ∧ z 1 = 1) ↔ _
  constructor
  · rintro ⟨z, ⟨ha, hb, hw⟩, hm, h1⟩
    have he : σ.val (φ.inverse.map a) * sv (t 0) = 1 := by
      rw [← hw, ← map_mul, ← hm, h1, map_one]
    have hn := σ.nonzero _ hb
    exact ⟨ha, mul_left_cancel₀ hn (he.trans (mul_inv_cancel₀ hn).symm)⟩
  · rintro ⟨ha, hw⟩
    have hb := φ.inverse.bijOn.mapsTo ha
    have h0 : t 0 ≠ 0 := by
      intro ht
      rw [ht, map_zero] at hw
      exact inv_ne_zero (σ.nonzero _ hb) hw.symm
    refine ⟨![(t 0)⁻¹, 1], ⟨ha, hb, ?_⟩, ?_, rfl⟩
    · change sv (t 0)⁻¹ = σ.val (φ.inverse.map a)
      rw [signedValue_inv, hw, inv_inv]
    · exact (inv_mul_cancel₀ (G₀ := RV0 O) h0).symm

@[expose] def DefFnGammaBijection.inverseWeight (φ : ΓBij S B A) (σ : ΓWeight S B) : ΓWeight S A where
  val a := (σ.val (φ.inverse.map a))⁻¹
  nonzero a ha := inv_ne_zero (σ.nonzero _ (φ.inverse.bijOn.mapsTo ha))
  graph := φ.inverseWeight_graph σ

theorem DefFnGammaRep.jacobianTransform_graph (φ : ΓBij S B A) (σ : ΓWeight S B) (R : ΓRep S A) :
    MP S (fun b (t : Fin (R.m + R.l) ⊕ Fin 1 → RV0 O) =>
      ∃ h : (b, t ∘ Sum.inl) ∈ (R.reindex φ).carrier,
        sv (t (.inr 0)) = (R.reindex φ).form ⟨_, h⟩ * σ.val b) := by
  let T := Fin (R.m + R.l) ⊕ Fin 1
  let i : T ⊕ Fin 3 := .inr 0
  let j : T ⊕ Fin 3 := .inr 1
  let k : T ⊕ Fin 3 := .inr 2
  have hR := (R.reindex φ).form_graph.comap id (Sum.elim (Sum.inl ∘ Sum.inl) fun _ => i)
  have hσ := σ.graph.comap id (fun _ => j)
  have hm := DefFnRep.mixedOfRV (I := Fin n) (isRVSet_mul (S := S) i j k)
  have hv := DefFnRep.mixedOfRV (I := Fin n) (isRVSet_signedValue_eq (S := S) (.inl (.inr 0)) k)
  refine (DefFnRep.mixedExistsRV (hR.and (hσ.and (hm.and hv)))).congr fun b t => ?_
  change (∃ z : Fin 3 → RV0 O, (∃ h : (b, t ∘ Sum.inl) ∈ (R.reindex φ).carrier,
    sv (z 0) = (R.reindex φ).form ⟨_, h⟩) ∧ (b ∈ B ∧ sv (z 1) = σ.val b) ∧
      z 2 = z 0 * z 1 ∧ sv (t (.inr 0)) = sv (z 2)) ↔ _
  constructor
  · rintro ⟨z, ⟨hr, her⟩, ⟨_, hes⟩, hm, hv⟩
    exact ⟨hr, hv.trans ((congrArg sv hm).trans ((map_mul sv _ _).trans (congrArg₂ (· * ·) her hes)))⟩
  · rintro ⟨hr, hw⟩
    obtain ⟨r, her⟩ := exists_signedValue_eq (WithZero.unzero ((R.reindex φ).form_ne_zero ⟨_, hr⟩))
    obtain ⟨s, hes⟩ := exists_signedValue_eq (WithZero.unzero (σ.nonzero b hr.1))
    have er := her.trans (WithZero.coe_unzero _)
    have es := hes.trans (WithZero.coe_unzero _)
    exact ⟨![r, s, r * s], ⟨hr, er⟩, ⟨hr.1, es⟩, rfl,
      hw.trans (((map_mul sv _ _).trans (congrArg₂ (· * ·) er es)).symm)⟩

/-- Definition 5.33. Pull back the family and multiply its form by the signed Jacobian weight. -/
@[expose] def DefFnGammaRep.jacobianTransform (φ : ΓBij S B A) (σ : ΓWeight S B)
    (R : ΓRep S A) : ΓRep S B :=
  { R.reindex φ with
    form := fun p => (R.reindex φ).form p * σ.val p.val.1
    form_ne_zero := fun p => mul_ne_zero ((R.reindex φ).form_ne_zero p) (σ.nonzero _ p.property.1)
    form_graph := R.jacobianTransform_graph φ σ }

private theorem gammaRVObject_eq_of_data {T : SortedSubstructure M₀} {k : ℕ}
    {U V : MuGammaRVObject M₀ T k} (ha : U.arity = V.arity) (hc : HEq U.carrier V.carrier)
    (hl : ∀ (x : U.carrier) (y : V.carrier), HEq x.val y.val → U.label x = V.label y)
    (hf : ∀ (x : U.carrier) (y : V.carrier), HEq x.val y.val → U.form x = V.form y) : U = V := by
  cases U with | mk U f hfg =>
  cases V with | mk V g hgg =>
  cases U
  cases V
  cases ha
  cases eq_of_heq hc
  have hl' := funext fun x => hl x x HEq.rfl
  dsimp at hl'
  cases hl'
  have hf' := funext fun x => hf x x HEq.rfl
  dsimp at hf'
  cases hf'
  rfl

private theorem transport_gamma_sum {T T' : SortedSubstructure M₀} {m : ℕ} (e : T = T')
    (h : ∀ s, T.carrier s ⊆ T'.carrier s) (U : (i : Fin m) → MuGammaRVObject M₀ T i) :
    (e ▸ (gammaIspRingCon T).mk' (∑ i, (muGammaRV M₀ T).cls (U i)) : ΓQ T') =
      (gammaIspRingCon T').mk' (∑ i, (muGammaRV M₀ T').cls (gammaBaseChangeObj h (U i))) := by
  subst T'
  rfl

include H in
private theorem DefFnGammaRep.value_reindex (φ : ΓBij S B A)
    (R : ΓRep S A) (b : Fin n → K) (hb : b ∈ B) :
    (R.reindex φ).value b = (φ.base_eq H hb ▸ R.value (φ.map b)) := by
  have e := φ.base_eq H hb
  have h : ∀ s, (baseAt S (φ.map b)).carrier s ⊆ (baseAt S b).carrier s := e ▸ fun _ => Subset.rfl
  unfold DefFnGammaRep.value DefFnGammaRep.fiberClass
  rw [transport_gamma_sum e h]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  refine gammaRVObject_eq_of_data rfl ?_ ?_ ?_
  · apply heq_of_eq
    ext t
    change (∃ _ : b ∈ B ∧ (φ.map b, t) ∈ R.carrier,
      (RVLeObject.support (t ∘ Fin.castAdd R.l)).card = i.val) ↔
        ∃ _ : (φ.map b, t) ∈ R.carrier, (RVLeObject.support (t ∘ Fin.castAdd R.l)).card = i.val
    simp only [hb, true_and]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ he
    have hxy : x = y := eq_of_heq he
    subst y
    rfl
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ he
    have hxy : x = y := eq_of_heq he
    subst y
    rfl

private theorem isRVSet_gammaWeightAt (σ : ΓWeight S B) {b : Fin n → K} (hb : b ∈ B) :
    isRVSet M₀ (baseAt S b) {t : Fin 1 → RV0 O | sv (t 0) = σ.val b} := by
  let p := fieldTupleAssignment (X := CanonicalSort O) b
  let ρ : ∀ s, VRVars (Fin n) (Fin 1) s →
      SumVariables (MixedVariables n Empty) (RVVariables (Fin 1)) s
    | .vf => Sum.inl
    | .rv => Sum.inr
  obtain ⟨ψ, hψ⟩ := definable_scheme_at_fiber p _ (SortedDefinableOver.pullback_relabel σ.graph ρ)
  exact ⟨ψ, fun t => (and_iff_right hb).symm.trans (hψ t)⟩

private def gammaWeightPoint {T : SortedSubstructure M₀} (w : Γ₀) (h₀ : w ≠ 0)
    (h : isRVSet M₀ T {t : Fin 1 → RV0 O | sv (t 0) = w}) : MuGammaRVObject M₀ T 0 where
  toRVObject := pointRVObject
  form _ := WithZero.unzero h₀
  form_graph := by
    obtain ⟨ψ, hψ⟩ := isRVSet_precomp (M := M₀) (S := T) (Sum.inr : Fin 1 → Fin 0 ⊕ Fin 1) h
    refine ⟨ψ, fun a => Iff.trans ?_ (hψ a)⟩
    change (∃ x : (univ : Set (Fin 0 → RV0 O)), x.val = a .rv ∘ Sum.inl ∧
      sv (a .rv (.inr 0)) = ((WithZero.unzero h₀ : SignedValueGroup O) : Γ₀)) ↔ sv (a .rv (.inr 0)) = w
    rw [WithZero.coe_unzero]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨⟨a .rv ∘ Sum.inl, mem_univ _⟩, rfl, h⟩⟩

private theorem gammaWeightPoint_prod_iso {T : SortedSubstructure M₀} {i : ℕ}
    (I : RVRegularityInputs T) (U V : MuGammaRVObject M₀ T i)
    (w : Γ₀) (h₀ : w ≠ 0) (hw : isRVSet M₀ T {t : Fin 1 → RV0 O | sv (t 0) = w})
    (ha : U.arity = V.arity) (hc : ∀ (x : Fin U.arity → RV0 O) (y : Fin V.arity → RV0 O),
      HEq x y → (x ∈ U.carrier ↔ y ∈ V.carrier))
    (hl : ∀ (x : U.carrier) (y : V.carrier), HEq x.val y.val → U.label x = V.label y)
    (hf : ∀ (x : U.carrier) (y : V.carrier), HEq x.val y.val → (U.form x : Γ₀) * w = V.form y) :
    (U.prod (gammaWeightPoint w h₀ hw)).Isomorphic V := by
  let W := gammaWeightPoint w h₀ hw
  let τ : Fin V.arity ≃ Fin (U.prod W).arity := finCongr ha.symm
  have hcast {a b : ℕ} (e : a = b) (x : Fin (a + 0) → RV0 O) :
      HEq (x ∘ finSumFinEquiv ∘ Sum.inl : Fin a → RV0 O) (x ∘ finCongr e.symm) := by
    subst b
    apply heq_of_eq
    funext j
    exact congrArg x (Fin.ext rfl)
  have he (x : Fin (U.prod W).arity → RV0 O) :
      HEq (x ∘ finSumFinEquiv ∘ Sum.inl : Fin U.arity → RV0 O) (x ∘ τ) := hcast ha x
  have hm (x : Fin (U.prod W).arity → RV0 O) : x ∈ (U.prod W).carrier ↔ x ∘ τ ∈ V.carrier :=
    ⟨fun h => (hc _ _ (he x)).mp h.1, fun h => ⟨(hc _ _ (he x)).mpr h, mem_univ _⟩⟩
  refine MuGammaRVObject.isomorphic_of_reindex I.laws I.sat (U.prod W) V τ hm 1
    (fun x => ?_) (fun x => ?_)
  · funext j
    change V.label ⟨x.val ∘ τ, _⟩ j =
      Sum.elim (U.label ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩) (fun j : Fin 0 => j.elim0)
        (finSumFinEquiv.symm j)
    rw [finSumFinEquiv_symm_add_zero, Sum.elim_inl]
    exact congrFun (hl ⟨_, x.property.1⟩ ⟨_, (hm _).mp x.property⟩ (he x.val)).symm j
  · rw [Equiv.Perm.sign_one, map_one, mul_one]
    apply WithZero.coe_injective
    change ((U.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ *
      WithZero.unzero h₀ : SignedValueGroup O) : Γ₀) = V.form ⟨x.val ∘ τ, (hm _).mp x.property⟩
    rw [WithZero.coe_mul, WithZero.coe_unzero]
    exact hf _ _ (he x.val)

private theorem DefFnGammaRep.value_jacobianTransform (φ : ΓBij S B A) (σ : ΓWeight S B)
    (R : ΓRep S A) (b : Fin n → K) (I : RVRegularityInputs (baseAt S b))
    (w : Γ₀) (h₀ : w ≠ 0) (hw : isRVSet M₀ (baseAt S b) {t : Fin 1 → RV0 O | sv (t 0) = w})
    (h : σ.val b = w) :
    (R.jacobianTransform φ σ).value b = (R.reindex φ).value b *
      (gammaIspRingCon (baseAt S b)).mk' ((muGammaRV M₀ (baseAt S b)).cls (gammaWeightPoint w h₀ hw)) := by
  unfold DefFnGammaRep.value DefFnGammaRep.fiberClass
  rw [← map_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← cls_prod I.laws I.sat]
  symm
  apply GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ (baseAt S b))
  refine gammaWeightPoint_prod_iso I _ _ w h₀ hw rfl ?_ ?_ ?_
  · intro x y e
    cases eq_of_heq e
    rfl
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    cases eq_of_heq e
    rfl
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    cases eq_of_heq e
    change ((WithZero.unzero ((R.reindex φ).form_ne_zero ⟨(b, x), hx.1⟩) : SignedValueGroup O) : Γ₀) * w =
      ((WithZero.unzero ((R.jacobianTransform φ σ).form_ne_zero ⟨(b, x), hy.1⟩) : SignedValueGroup O) : Γ₀)
    rw [WithZero.coe_unzero, WithZero.coe_unzero, ← h]
    rfl

include H fibers cov in
theorem jacobianTransformGamma_congr (φ : ΓBij S B A) {σ τ : ΓWeight S B}
    (hs : RepresentsVFJacobianGamma φ σ) (ht : RepresentsVFJacobianGamma φ τ)
    {R T : ΓRep S A} (h : R.Equiv T) :
    (R.jacobianTransform φ σ).Equiv (T.jacobianTransform φ τ) := by
  obtain ⟨N, hN, dN, he⟩ := h
  obtain ⟨U, hU, dU, hσ⟩ := hs
  obtain ⟨V, hV, dV, hτ⟩ := ht
  obtain ⟨hN', dN'⟩ := vfDimLT_pure_preimage dimS φ.map φ.bijOn φ.graph hN dN
  refine ⟨{b | b ∈ B ∧ φ.map b ∈ N} ∪ (U ∪ V), hN'.or (hU.or hV),
    DefFnRep.exceptional_union dimS hN' (hU.or hV) dN'
      (DefFnRep.exceptional_union dimS hU hV dU dV), ?_⟩
  intro b hb hbN
  obtain ⟨J, hJ, hs⟩ := hσ b hb (fun hu => hbN (Or.inr (Or.inl hu)))
  obtain ⟨J', hJ', ht⟩ := hτ b hb (fun hv => hbN (Or.inr (Or.inr hv)))
  have hw : τ.val b = σ.val b := ht.trans
    ((congrArg (signedValuation O hO.out) (hasVFJacobianAt_unique hJ' hJ)).trans hs.symm)
  have he' := he (φ.map b) (φ.bijOn.mapsTo hb) (fun h => hbN (Or.inl ⟨hb, h⟩))
  rw [R.value_jacobianTransform φ σ b (regs b) _ (σ.nonzero b hb) (isRVSet_gammaWeightAt σ hb) rfl,
    T.value_jacobianTransform φ τ b (regs b) _ (σ.nonzero b hb) (isRVSet_gammaWeightAt σ hb) hw,
    R.value_reindex H φ b hb, T.value_reindex H φ b hb, he']

@[expose] def jacobianPushGamma (φ : ΓBij S B A) (σ : ΓWeight S B)
    (hs : RepresentsVFJacobianGamma φ σ) : ΓFn dimS A → ΓFn dimS B :=
  Quotient.map (DefFnGammaRep.jacobianTransform φ σ) fun {_ _} h =>
    jacobianTransformGamma_congr H fibers cov φ hs hs h

theorem jacobianPushGamma_independent (φ : ΓBij S B A)
    {σ τ : ΓWeight S B} (hs : RepresentsVFJacobianGamma φ σ) (ht : RepresentsVFJacobianGamma φ τ) :
    jacobianPushGamma H fibers cov φ σ hs = jacobianPushGamma H fibers cov φ τ ht := by
  funext f
  refine Quotient.inductionOn f fun R => ?_
  exact Quotient.sound (jacobianTransformGamma_congr H fibers cov φ hs ht
    (DefFnGammaRep.equiv_of_value_eq fun _ => rfl))

private theorem transport_gamma_add {T T' : SortedSubstructure M₀} (e : T = T') (x y : ΓQ T) :
    (e ▸ (x + y) : ΓQ T') = (e ▸ x : ΓQ T') + (e ▸ y : ΓQ T') := by
  subst T'
  rfl

private theorem transport_gamma_smul {T T' : SortedSubstructure M₀} (e : T = T')
    (h : ∀ s, S.carrier s ⊆ T.carrier s) (h' : ∀ s, S.carrier s ⊆ T'.carrier s)
    (q : ΓQ S) (x : ΓQ T) :
    (e ▸ (x * gammaIspQuotientBaseChange h q) : ΓQ T') =
      (e ▸ x : ΓQ T') * gammaIspQuotientBaseChange h' q := by
  subst T'
  rfl

private theorem gammaReindex_transport_cancel {p q r : Fin n → K} (h : p = r)
    (e₁ : baseAt S p = baseAt S q) (e₂ : baseAt S q = baseAt S r)
    {F : SortedSubstructure M₀ → Type*} (f : ∀ a : Fin n → K, F (baseAt S a)) :
    (e₂ ▸ (e₁ ▸ f p : F (baseAt S q)) : F (baseAt S r)) = f r := by
  subst p
  exact eq_of_heq ((eqRec_heq e₂ _).trans (eqRec_heq e₁ _))

private theorem DefFnGammaRep.class_eq_of_value_on {R T : ΓRep S A}
    (h : ∀ a ∈ A, R.value a = T.value a) : (⟦R⟧ : ΓFn dimS A) = ⟦T⟧ :=
  Quotient.sound ⟨∅, ⟨.falsum, fun _ => Iff.rfl⟩, vfDimLT_empty n, fun a ha _ => h a ha⟩

/-- Unweighted pullback along a definable bijection. -/
@[expose] def DefFnGamma.reindex (φ : ΓBij S B A) : ΓFn dimS A → ΓFn dimS B :=
  Quotient.map (DefFnGammaRep.reindex φ) fun {R T} ⟨N, hN, dN, h⟩ => by
    obtain ⟨hN', dN'⟩ := vfDimLT_pure_preimage dimS φ.map φ.bijOn φ.graph hN dN
    refine ⟨{b | b ∈ B ∧ φ.map b ∈ N}, hN', dN', fun b hb hbN => ?_⟩
    rw [R.value_reindex H φ b hb, T.value_reindex H φ b hb,
      h _ (φ.bijOn.mapsTo hb) (fun he => hbN ⟨hb, he⟩)]

/-- Unweighted pullback is an equivalence of right semimodules for Γ-forms. -/
def DefFnGamma.reindexLinearEquiv (φ : ΓBij S B A) :
    letI _quotientSemiring := RingCon.instSemiringQuotient (gammaIspRingCon S)
    letI _additionA := DefFnGamma.instAddCommMonoid dimS regs A
    letI _scalarsA := DefFnGamma.instModule dimS regs A
    letI _additionB := DefFnGamma.instAddCommMonoid dimS regs B
    letI _scalarsB := DefFnGamma.instModule dimS regs B
    ΓFn dimS A ≃ₗ[(ΓQ S)ᵐᵒᵖ] ΓFn dimS B := by
  letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspRingCon S)
  letI additionA := DefFnGamma.instAddCommMonoid dimS regs A
  letI scalarsA := DefFnGamma.instModule dimS regs A
  letI additionB := DefFnGamma.instAddCommMonoid dimS regs B
  letI scalarsB := DefFnGamma.instModule dimS regs B
  have cancel {D E : Set (Fin n → K)} (φ : ΓBij S D E) (ψ : ΓBij S E D)
      (h : LeftInvOn ψ.map φ.map D) (R : ΓRep S D) :
      (⟦(R.reindex ψ).reindex φ⟧ : ΓFn dimS D) = ⟦R⟧ := by
    apply DefFnGammaRep.class_eq_of_value_on H
    intro b hb
    rw [DefFnGammaRep.value_reindex H φ _ b hb,
      DefFnGammaRep.value_reindex H ψ _ _ (φ.bijOn.mapsTo hb)]
    exact gammaReindex_transport_cancel (h hb) _ _ R.value
  refine { toFun := reindex H φ
           invFun := reindex H φ.inverse
           left_inv := Quotient.ind (cancel φ.inverse φ φ.inverse_right)
           right_inv := Quotient.ind (cancel φ φ.inverse φ.inverse_left)
           map_add' := ?_
           map_smul' := ?_ }
  · refine fun f g => Quotient.inductionOn₂ f g fun R T => ?_
    change (⟦(R.add T).reindex φ⟧ : ΓFn dimS B) = ⟦(R.reindex φ).add (T.reindex φ)⟧
    apply DefFnGammaRep.class_eq_of_value_on H
    intro b hb
    letI fiberSemiring := RingCon.instSemiringQuotient (gammaIspRingCon (baseAt S b))
    rw [DefFnGammaRep.value_add _ _ b (regs b), DefFnGammaRep.value_reindex H φ _ b hb,
      DefFnGammaRep.value_reindex H φ R b hb, DefFnGammaRep.value_reindex H φ T b hb,
      DefFnGammaRep.value_add R T _ (regs (φ.map b)), transport_gamma_add]
  · refine fun q f => Quotient.inductionOn f fun R => ?_
    change (⟦(DefFnGammaRep.smulRep regs q.unop R).reindex φ⟧ : ΓFn dimS B) =
      ⟦DefFnGammaRep.smulRep regs q.unop (R.reindex φ)⟧
    apply DefFnGammaRep.class_eq_of_value_on H
    intro b hb
    letI fiberSemiring := RingCon.instSemiringQuotient (gammaIspRingCon (baseAt S b))
    rw [DefFnGammaRep.value_smulRep regs q.unop _ b, DefFnGammaRep.value_reindex H φ _ b hb,
      DefFnGammaRep.value_reindex H φ R b hb, DefFnGammaRep.value_smulRep regs q.unop R (φ.map b),
      transport_gamma_smul (φ.base_eq H hb) (le_baseAt (φ.map b)) (le_baseAt b)]

theorem DefFnGamma.reindexLinearEquiv_mk (φ : ΓBij S B A) (R : ΓRep S A) :
    reindexLinearEquiv H fibers φ (⟦R⟧ : ΓFn dimS A) = ⟦R.reindex φ⟧ := by
  unfold reindexLinearEquiv
  rfl

theorem DefFnGammaRep.reindex_properCarrier {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) (φ : ΓBij S B A) (σ : DefFnWeight S B)
    (hσ : MuVFObject.IsProperInvariantObject σ.object) (hc : ContinuousOn φ.map B)
    (R : ΓRep S A) (hR : IsProperInvariant O R.carrier) :
    IsProperInvariant O (R.reindex φ).carrier := by
  refine ⟨?_, isDoublyBoundedRV_mono hR.doublyBounded ?_, ?_⟩
  · obtain ⟨γ, hγ, h⟩ := (isBoundedVF_iff _).mp (σ.bounded_of_proper hσ)
    exact (isBoundedVF_iff _).mpr ⟨γ, hγ, fun _ ⟨⟨_, _⟩, hp, rfl⟩ j => h _ hp.1 j⟩
  · rintro _ ⟨⟨b, t⟩, hb, rfl⟩
    exact ⟨(φ.map b, t), hb.2, rfl⟩
  · obtain ⟨γ, hγ, hR⟩ := hR.radius
    obtain ⟨δ, hδ, hφ⟩ := φ.toRV.exists_radius I σ hσ hc hγ
    obtain ⟨ε, hε, hB⟩ := hσ.1.radius
    have hn : min δ ε ≠ 0 := (lt_min (zero_lt_iff.mpr hδ) (zero_lt_iff.mpr hε)).ne'
    refine ⟨min δ ε, hn, fun t => (isInvariant_const_iff hn).mpr ?_⟩
    intro a ha b hab
    exact ⟨(isInvariant_const_iff hε).mp (hB Fin.elim0) a ha.1
        (openPolydisc_mono a (min_le_right _ _) hab),
      (isInvariant_const_iff hγ).mp (hR t) _ ha.2
        (hφ a ha.1 b (openPolydisc_mono a (min_le_left _ _) hab))⟩

theorem DefFnGammaRep.reindex_properForm {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) (φ : ΓBij S B A) (σ : DefFnWeight S B)
    (hσ : MuVFObject.IsProperInvariantObject σ.object) (hc : ContinuousOn φ.map B)
    (R : ΓRep S A)
    (hf : ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ a t (ha : (a,t) ∈ R.carrier) b,
      b ∈ openPolydisc O a γ → ∀ hb : (b,t) ∈ R.carrier,
      R.form ⟨(b,t), hb⟩ = R.form ⟨(a,t), ha⟩)
    (hd : ∃ δ : Additive O.ValueGroupˣ, ∀ p : R.carrier,
      |Additive.ofMul (WithZero.unzero (R.form_ne_zero p)).2| ≤ δ) :
    (∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ a t (ha : (a,t) ∈ (R.reindex φ).carrier) b,
      b ∈ openPolydisc O a γ → ∀ hb : (b,t) ∈ (R.reindex φ).carrier,
      (R.reindex φ).form ⟨(b,t), hb⟩ = (R.reindex φ).form ⟨(a,t), ha⟩) ∧
    ∃ δ : Additive O.ValueGroupˣ, ∀ p : (R.reindex φ).carrier,
      |Additive.ofMul (WithZero.unzero ((R.reindex φ).form_ne_zero p)).2| ≤ δ := by
  obtain ⟨γ, hγ, hf⟩ := hf
  obtain ⟨δ, hδ, hφ⟩ := φ.toRV.exists_radius I σ hσ hc hγ
  obtain ⟨ε, hε⟩ := hd
  exact ⟨⟨δ, hδ, fun a t ha b hab hb => hf _ t ha.2 _ (hφ a ha.1 b hab) hb.2⟩,
    ε, fun p => hε ⟨_, p.property.2⟩⟩

theorem DefFnGammaRep.reindex_patternPair (R : ΓRep S A) (φ : ΓBij S B A)
    (J : Finset (Fin R.m)) : (R.reindex φ).patternPair J = (R.patternPair J).reindex φ := by
  have hcar : ((R.reindex φ).patternPair J).carrier = ((R.patternPair J).reindex φ).carrier :=
    Set.ext fun _ => and_assoc
  refine (DefFnGammaRep.mk.injEq ..).mpr ⟨rfl, rfl, heq_of_eq hcar,
    Function.hfunext (congrArg (fun D : Set _ => ↥D) hcar) ?_⟩
  rintro ⟨p, hp⟩ ⟨q, hq⟩ h
  cases (Subtype.heq_iff_coe_eq (fun z => Iff.of_eq (congrArg (z ∈ ·) hcar))).mp h
  rfl

private theorem gammaPoint_mul_comm {T : SortedSubstructure M₀} (I : RVRegularityInputs T)
    (W : MuGammaRVObject M₀ T 0) (q : ΓQ T) :
    Commute ((gammaIspRingCon T).mk' ((muGammaRV M₀ T).cls W)) q := by
  obtain ⟨y, rfl⟩ := (gammaIspRingCon T).mk'_surjective q
  apply Commute.map ?_ (gammaIspRingCon T).mk'
  apply GradedScissors.commute_of_cls (muGammaRV M₀ T)
  intro k U
  have hs : signedLabel O hO.out 1 = signElement O (Equiv.Perm.sign (blockSwap 0 k)) := by
    rw [signedLabel_one, sign_blockSwap, Nat.zero_mul, pow_zero, map_one]
  have hi := exchange_isomorphic I.laws I.sat one_mem_base rv_one_ne_zero hs W U
  calc
    _ = (muGammaRV M₀ T).cls (W.prod U) := (cls_prod I.laws I.sat W U).symm
    _ = _ := GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ T) hi
    _ = (muGammaRV M₀ T).cls ((U.prod W).prod (MuGammaRVObject.point 1 one_mem_base rv_one_ne_zero)) :=
      cls_relabel_cast I.laws I.sat _ _
    _ = _ := by
      rw [cls_prod I.laws I.sat (U.prod W), cls_point_eq_one one_mem_base rv_one_ne_zero signedLabel_one,
        mul_one, cls_prod I.laws I.sat U W]

private theorem DefFnGammaRep.value_jacobianTransform_cancel
    (φ : ΓBij S B A) (ψ : ΓBij S A B) (hl : LeftInvOn ψ.map φ.map B)
    (σ : ΓWeight S B) (τ : ΓWeight S A) (hw : ∀ b ∈ B, τ.val (φ.map b) * σ.val b = 1)
    (R : ΓRep S B) {b : Fin n → K} (hb : b ∈ B) :
    ((R.jacobianTransform ψ τ).jacobianTransform φ σ).value b = R.value b := by
  have ha := φ.bijOn.mapsTo hb
  have he := hl hb
  unfold DefFnGammaRep.value DefFnGammaRep.fiberClass
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  refine gammaRVObject_eq_of_data rfl ?_ ?_ ?_
  · apply heq_of_eq
    ext t
    change (∃ _ : b ∈ B ∧ φ.map b ∈ A ∧ (ψ.map (φ.map b), t) ∈ R.carrier,
      (RVLeObject.support (t ∘ Fin.castAdd R.l)).card = i.val) ↔
      ∃ _ : (b, t) ∈ R.carrier, (RVLeObject.support (t ∘ Fin.castAdd R.l)).card = i.val
    rw [he]
    simp only [hb, ha, true_and]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    cases eq_of_heq e
    rfl
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    cases eq_of_heq e
    apply WithZero.coe_injective
    have hx' : (ψ.map (φ.map b), x) ∈ R.carrier := hx.1.2.2
    have hpt : (⟨(ψ.map (φ.map b), x), hx'⟩ : R.carrier) = ⟨(b, x), hy.1⟩ :=
      Subtype.ext (Prod.ext he rfl)
    change ((WithZero.unzero ((R.jacobianTransform ψ τ |>.jacobianTransform φ σ).form_ne_zero
      ⟨(b, x), hx.1⟩) : SignedValueGroup O) : Γ₀) =
      ((WithZero.unzero (R.form_ne_zero ⟨(b, x), hy.1⟩) : SignedValueGroup O) : Γ₀)
    rw [WithZero.coe_unzero, WithZero.coe_unzero]
    exact (congrArg (fun u => R.form u * τ.val (φ.map b) * σ.val b) hpt).trans
      (by rw [mul_assoc, hw b hb, mul_one])

theorem jacobianPushGamma_linearEquiv (φ : ΓBij S B A) (σ : ΓWeight S B)
    (hs : RepresentsVFJacobianGamma φ σ) :
    letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspRingCon S)
    letI additionA := DefFnGamma.instAddCommMonoid dimS regs A
    letI scalarsA := DefFnGamma.instModule dimS regs A
    letI additionB := DefFnGamma.instAddCommMonoid dimS regs B
    letI scalarsB := DefFnGamma.instModule dimS regs B
    ∃ e : ΓFn dimS A ≃ₗ[(ΓQ S)ᵐᵒᵖ] ΓFn dimS B, ∀ f, e f = jacobianPushGamma H fibers cov φ σ hs f := by
  letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspRingCon S)
  letI additionA := DefFnGamma.instAddCommMonoid dimS regs A
  letI scalarsA := DefFnGamma.instModule dimS regs A
  letI additionB := DefFnGamma.instAddCommMonoid dimS regs B
  letI scalarsB := DefFnGamma.instModule dimS regs B
  let ψ := φ.inverse
  let τ := φ.inverseWeight σ
  have hpoint {D : Set (Fin n → K)} {R T : ΓRep S D}
      (h : ∀ a ∈ D, R.value a = T.value a) : (⟦R⟧ : ΓFn dimS D) = ⟦T⟧ :=
    Quotient.sound ⟨∅, ⟨.falsum, fun _ => Iff.rfl⟩, vfDimLT_empty n, fun a ha _ => h a ha⟩
  let inv : ΓFn dimS B → ΓFn dimS A :=
    Quotient.map (DefFnGammaRep.jacobianTransform ψ τ) (fun {_ _} h => by
      obtain ⟨N, hN, dN, hf⟩ := h
      obtain ⟨hN', dN'⟩ := vfDimLT_pure_preimage dimS ψ.map ψ.bijOn ψ.graph hN dN
      refine ⟨{a | a ∈ A ∧ ψ.map a ∈ N}, hN', dN', fun a ha hNa => ?_⟩
      rw [DefFnGammaRep.value_jacobianTransform ψ τ _ a (regs a) _ (τ.nonzero a ha)
          (isRVSet_gammaWeightAt τ ha) rfl,
        DefFnGammaRep.value_jacobianTransform ψ τ _ a (regs a) _ (τ.nonzero a ha)
          (isRVSet_gammaWeightAt τ ha) rfl,
        DefFnGammaRep.value_reindex H ψ _ a ha, DefFnGammaRep.value_reindex H ψ _ a ha,
        hf _ (ψ.bijOn.mapsTo ha) (fun h => hNa ⟨ha, h⟩)])
  let e : ΓFn dimS A ≃ ΓFn dimS B := {
    toFun := jacobianPushGamma H fibers cov φ σ hs
    invFun := inv
    left_inv := Quotient.ind fun R => by
      change (⟦(R.jacobianTransform φ σ).jacobianTransform ψ τ⟧ : ΓFn dimS A) = ⟦R⟧
      apply hpoint
      refine fun a ha => DefFnGammaRep.value_jacobianTransform_cancel ψ φ φ.inverse_right τ σ ?_ R ha
      exact fun a ha => mul_inv_cancel₀ (σ.nonzero _ (ψ.bijOn.mapsTo ha))
    right_inv := Quotient.ind fun R => by
      change (⟦(R.jacobianTransform ψ τ).jacobianTransform φ σ⟧ : ΓFn dimS B) = ⟦R⟧
      apply hpoint
      refine fun b hb => DefFnGammaRep.value_jacobianTransform_cancel φ ψ φ.inverse_left σ τ ?_ R hb
      intro b hb
      change (σ.val (φ.inverse.map (φ.map b)))⁻¹ * σ.val b = 1
      rw [φ.inverse_left hb, inv_mul_cancel₀ (σ.nonzero b hb)] }
  refine ⟨{ e with map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · refine fun f g => Quotient.inductionOn₂ f g fun R T => ?_
    change (⟦(R.add T).jacobianTransform φ σ⟧ : ΓFn dimS B) =
      ⟦(R.jacobianTransform φ σ).add (T.jacobianTransform φ σ)⟧
    apply hpoint
    intro b hb
    letI fiberSemiring := RingCon.instSemiringQuotient (gammaIspRingCon (baseAt S b))
    let w := σ.val b
    have h₀ := σ.nonzero b hb
    have hw := isRVSet_gammaWeightAt σ hb
    rw [DefFnGammaRep.value_add _ _ b (regs b)]
    simp only [DefFnGammaRep.value_jacobianTransform φ σ _ b (regs b) w h₀ hw rfl,
      DefFnGammaRep.value_reindex H φ _ b hb]
    rw [DefFnGammaRep.value_add R T (φ.map b) (regs (φ.map b)),
      transport_gamma_add (φ.base_eq H hb)]
    exact add_mul _ _ _
  · refine fun q f => Quotient.inductionOn f fun R => ?_
    change (⟦(DefFnGammaRep.smulRep regs q.unop R).jacobianTransform φ σ⟧ : ΓFn dimS B) =
      ⟦DefFnGammaRep.smulRep regs q.unop (R.jacobianTransform φ σ)⟧
    apply hpoint
    intro b hb
    letI fiberSemiring := RingCon.instSemiringQuotient (gammaIspRingCon (baseAt S b))
    let w := σ.val b
    have h₀ := σ.nonzero b hb
    have hw := isRVSet_gammaWeightAt σ hb
    rw [DefFnGammaRep.value_smulRep regs q.unop _ b]
    simp only [DefFnGammaRep.value_jacobianTransform φ σ _ b (regs b) w h₀ hw rfl,
      DefFnGammaRep.value_reindex H φ _ b hb]
    rw [DefFnGammaRep.value_smulRep regs q.unop R (φ.map b),
      transport_gamma_smul (φ.base_eq H hb) (le_baseAt (φ.map b)) (le_baseAt b),
      mul_assoc, mul_assoc]
    exact congrArg (_ * ·) (gammaPoint_mul_comm (regs b) (gammaWeightPoint w h₀ hw) _).eq.symm

private theorem gammaSharpForm_of_mem (R : ΓRep S A)
    (x : (Fin (n + R.m) → K) × (Fin (R.m + R.l) → RV0 O))
    (hx : x ∈ fromSorted R.sharp.carrier) :
    MuGammaVFObject.formExt R.sharp x = R.form ⟨_, hx.1⟩ := by
  exact (extendFormByZero_eq (fun y : R.sharp.carrier => (R.sharp.form y : Γ₀))
    (mixedPoint x.1 x.2) hx).trans (WithZero.coe_unzero _)

private theorem gammaSharp_isomorphic_of_change (I : MuVFInputs S) (φ : ΓBij S B A)
    (σ : ΓWeight S B) (R : ΓRep S A) (J : Finset (Fin R.m)) (hs : RepresentsVFJacobianGamma φ σ) :
    ((R.jacobianTransform φ σ).patternPair J).sharp.Isomorphic (R.patternPair J).sharp := by
  let U := (R.jacobianTransform φ σ).patternPair J
  let V := R.patternPair J
  let k := J.card
  let m := k + R.l
  let src (v : Fin (n + k) → K) := v ∘ Fin.castAdd k
  let tail (v : Fin (n + k) → K) := v ∘ Fin.natAdd n
  let F (p : (Fin (n + k) → K) × (Fin m → RV0 O)) : (Fin (n + k) → K) × (Fin m → RV0 O) :=
    (Fin.append (φ.map (src p.1)) (tail p.1), p.2)
  have hsrc p : src (F p).1 = φ.map (src p.1) := funext (Fin.append_left _ _)
  have htail p : tail (F p).1 = tail p.1 := funext (Fin.append_right _ _)
  have hext {p q : (Fin (n + k) → K) × (Fin m → RV0 O)}
      (h₁ : src p.1 = src q.1) (h₂ : tail p.1 = tail q.1) (h₃ : p.2 = q.2) : p = q :=
    Prod.ext (funext fun i => Fin.addCases (congrFun h₁) (congrFun h₂) i) h₃
  have hU (p : (Fin (n + k) → K) × (Fin m → RV0 O)) :
      p ∈ fromSorted U.sharp.carrier ↔
      src p.1 ∈ B ∧ F p ∈ fromSorted V.sharp.carrier := by
    change ((src p.1, p.2) ∈ U.carrier ∧ rv O ∘ tail p.1 = p.2 ∘ Fin.castAdd R.l) ↔
      src p.1 ∈ B ∧ (src (F p).1, p.2) ∈ V.carrier ∧
        rv O ∘ tail (F p).1 = p.2 ∘ Fin.castAdd R.l
    rw [hsrc, htail]
    change (((src p.1 ∈ B ∧ (φ.map (src p.1), R.unpackPattern J p.2) ∈ R.carrier) ∧ _) ∧ _) ↔
      src p.1 ∈ B ∧ ((φ.map (src p.1), R.unpackPattern J p.2) ∈ R.carrier ∧ _) ∧ _
    exact ⟨fun ⟨⟨⟨hb, hr⟩, ht⟩, hl⟩ => ⟨hb, ⟨hr, ht⟩, hl⟩,
      fun ⟨hb, ⟨hr, ht⟩, hl⟩ => ⟨⟨⟨hb, hr⟩, ht⟩, hl⟩⟩
  have hto : MapsTo F (fromSorted U.sharp.carrier) (fromSorted V.sharp.carrier) :=
    fun p hp => ((hU p).mp hp).2
  have hinj : InjOn F (fromSorted U.sharp.carrier) := by
    intro p hp q hq he
    apply hext
    · refine φ.bijOn.injOn ((hU p).mp hp).1 ((hU q).mp hq).1 ?_
      simpa only [hsrc] using congrArg (fun z => src z.1) he
    · simpa only [htail] using congrArg (fun z => tail z.1) he
    · have ht := congrArg (fun z : (Fin (n + k) → K) × (Fin m → RV0 O) => z.2) he
      exact ht
  have himage : F '' fromSorted U.sharp.carrier = fromSorted V.sharp.carrier := by
    refine subset_antisymm (image_subset_iff.mpr hto) ?_
    intro q hq
    obtain ⟨b, hb, he⟩ := φ.bijOn.surjOn (V.subset _ (show (src q.1, q.2) ∈ V.carrier from hq.1))
    let p : (Fin (n + k) → K) × (Fin m → RV0 O) := (Fin.append b (tail q.1), q.2)
    have hpb : src p.1 = b := funext (Fin.append_left _ _)
    have hpq : F p = q := hext ((hsrc p).trans ((congrArg φ.map hpb).trans he))
      ((htail p).trans (funext (Fin.append_right _ _))) rfl
    exact ⟨p, (hU p).mpr ⟨hpb ▸ hb, hpq ▸ hq⟩, hpq⟩
  have hF : MP S (GraphOn (fromSorted U.sharp.carrier) F) := by
    have h₁ := U.sharpPred_definable.comap
      (Sum.inl : Fin (n + k) → Fin (n + k) ⊕ Fin (n + k)) (Sum.inl : Fin m → Fin m ⊕ Fin m)
    have h₂ := φ.graph.comap (Sum.map (Fin.castAdd k) (Fin.castAdd k)) (Empty.elim : Empty → Fin m ⊕ Fin m)
    have h₃ : MP S (fun (v : Fin (n + k) ⊕ Fin (n + k) → K) (_ : Fin m ⊕ Fin m → RV0 O) =>
        ∀ i : Fin k, v (.inl (Fin.natAdd n i)) = v (.inr (Fin.natAdd n i))) :=
      MixedPred.iInter fun _ => MixedPred.eq_vf _ _
    have h₄ : MP S (fun (_ : Fin (n + k) ⊕ Fin (n + k) → K) (t : Fin m ⊕ Fin m → RV0 O) =>
        ∀ i : Fin m, t (.inl i) = t (.inr i)) :=
      MixedPred.iInter fun _ => MixedPred.eq_rv _ _
    refine (h₁.and (h₂.and (h₃.and h₄))).congr fun v t => ?_
    let p := (v ∘ Sum.inl, t ∘ Sum.inl)
    let q := (v ∘ Sum.inr, t ∘ Sum.inr)
    change (p ∈ fromSorted U.sharp.carrier ∧ (src p.1 ∈ B ∧ φ.map (src p.1) = src q.1) ∧
      (∀ i, tail p.1 i = tail q.1 i) ∧ (∀ i, p.2 i = q.2 i)) ↔
      p ∈ fromSorted U.sharp.carrier ∧ F p = q
    constructor
    · rintro ⟨hp, ⟨_, he⟩, hr, ht⟩
      exact ⟨hp, hext ((hsrc p).trans he) ((htail p).trans (funext hr)) (funext ht)⟩
    · rintro ⟨hp, he⟩
      refine ⟨hp, ⟨((hU p).mp hp).1, (hsrc p).symm.trans (congrArg (fun z => src z.1) he)⟩,
        congrFun ((htail p).symm.trans (congrArg (fun z => tail z.1) he)), ?_⟩
      have ht := congrArg (fun z : (Fin (n + k) → K) × (Fin m → RV0 O) => z.2) he
      exact congrFun ht
  obtain ⟨N, hN, hdim, hσ⟩ := hs
  have hpres : DiamondJacobianOn (L := L) (P := P) (S := S) (A := U.sharp.carrier) (f := F)
      (signedValuation O hO.out) (MuGammaVFObject.formExt U.sharp) (MuGammaVFObject.formExt V.sharp) := by
    refine ⟨{x | src (x .vf) ∈ N}, (hN.comap (Fin.castAdd k) Empty.elim).to_set,
      vfDimLT_extendedHead hdim _ _, ?_⟩
    intro x hx hnx d hd
    let p := (x .vf, x .rv)
    have hp : p ∈ fromSorted U.sharp.carrier := (mem_fromSorted_iff x).mp hx
    obtain ⟨d₀, hd₀, hval⟩ := hσ (src p.1) ((hU p).mp hp).1 hnx
    have hdf : HasVFJacobianAt (fun a => (F (a, p.2)).1) p.1 d₀ := hasVFJacobianAt_extendedHead hd₀
    rw [hasVFJacobianAt_unique hd hdf, gammaSharpForm_of_mem U p hp, gammaSharpForm_of_mem V _ (hto hp)]
    have hf : V.form ⟨(src (F p).1, p.2), (hto hp).1⟩ =
        R.form ⟨(φ.map (src p.1), R.unpackPattern J p.2), hp.1.1.2⟩ := by
      apply congrArg R.form
      exact Subtype.ext (Prod.ext (hsrc p) rfl)
    exact (congrArg₂ (· * ·) hf.symm hval)
  let e := EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff
    U.sharp.definable V.sharp.definable hinj himage hF
  obtain ⟨N, hN, hNdim, hp⟩ :=
    diamond_regular_jacobian I (signedValuation O hO.out) U.sharp.definable V.sharp.definable
      hinj himage hF hpres
  refine ⟨⟨e, N, hN, hNdim, fun x hx => ?_⟩⟩
  obtain ⟨d, hd, _, hv⟩ := hp x hx
  refine ⟨d, hd, ?_⟩
  have hs : (x.val .vf, x.val .rv) ∈ fromSorted U.sharp.carrier :=
    (mem_fromSorted_iff x.val).mp x.property
  have ht := hto hs
  rw [gammaSharpForm_of_mem U _ hs, gammaSharpForm_of_mem V _ ht] at hv
  exact ((WithZero.coe_unzero _).trans hv).trans
    (congrArg (· * signedValuation O hO.out d) (WithZero.coe_unzero _).symm)

/-- Theorem 5.34, pseudo. -/
theorem theorem_5_34_gamma (φ : ΓBij S B A) (σ : ΓWeight S B)
    (hs : RepresentsVFJacobianGamma φ σ) (f : ΓFn dimS A) :
    integralOnGamma H fibers cov Γ f = integralOnGamma H fibers cov Γ (jacobianPushGamma H fibers cov φ σ hs f) := by
  refine Quotient.inductionOn f fun R => ?_
  change R.integral H fibers cov Γ = (R.jacobianTransform φ σ).integral H fibers cov Γ
  unfold DefFnGammaRep.integral DefFnGammaRep.liftClass
  congr 1
  apply Finset.sum_congr rfl
  intro J _
  symm
  exact GradedScissors.cls_eq_of_iso (C := muGammaVF S) (gammaSharp_isomorphic_of_change H.dim φ σ R J hs)

end IntegrationTCVF.Section5

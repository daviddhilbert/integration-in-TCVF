module

public import TCVFSection5.IntegralsGammaChange
import all TCVFSection5.IntegralsGammaChange
import all TCVFSection5.IntegralsGammaLinear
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
Change of variables for proper signed forms in the diamond category.
Proper covariant chains carry the signed forms and preserve the integral.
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
local notation "ΓBij" => DefFnGammaBijection (L := L) (O := O) (P := P)
local notation "ΓWeight" => DefFnGammaWeight (L := L) (O := O) (P := P)

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)
  (Γ : GammaLiftInputs S)
  (gammaFibers : ∀ {r : ℕ} (a : Fin r → K), GammaLiftInputs (baseAt S a))

local notation "dimS" => MuVFInputs.toVFDimensionInputs (IntegrationBaseInputs.dim H)
local notation "regs" => (fun a =>
  RVAlgebraInputs.toRVRegularityInputs (IntegrationBaseInputs.rv (fibers a)))

theorem DefFnGammaWeight.domain_definable (σ : ΓWeight S B) :
    MP S (fun v (_ : Fin 0 → RV0 O) => v ∈ B) := by
  refine (DefFnRep.mixedExistsRV (σ.graph.comap id (Sum.inr : Fin 1 → Fin 0 ⊕ Fin 1))).congr ?_
  intro v t
  refine ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ?_⟩
  obtain ⟨r, he⟩ := exists_signedValue_eq (WithZero.unzero (σ.nonzero v hv))
  exact ⟨fun _ => r, hv, he.trans (WithZero.coe_unzero _)⟩

/-- A pure VF object with its given signed form. -/
@[expose] def DefFnGammaWeight.object (σ : ΓWeight S B) : MuGammaVFObject M₀ S n where
  rvArity := 0
  carrier := {x | x .vf ∈ B}
  definable := σ.domain_definable.to_set
  dimension := vfDimension_le_arity _
  finiteFibers _ := Set.toFinite _
  form x := WithZero.unzero (σ.nonzero _ x.property)
  form_graph := (definableRelation_of_mixedPred_rv (Q := fun v (_ : Fin 0 → RV0 O) t =>
    v ∈ B ∧ sv t = σ.val v) (σ.graph.comap id Sum.inr)).congr fun _ _ =>
      ⟨fun ⟨h, he⟩ => ⟨h, he.trans (WithZero.coe_unzero _).symm⟩,
        fun ⟨h, he⟩ => ⟨h, he.trans (WithZero.coe_unzero _)⟩⟩

theorem DefFnGammaBijection.targetWeight_graph (φ : ΓBij S B A) :
    MP S (fun v (t : Fin 1 → RV0 O) => v ∈ A ∧ sv (t 0) = 1) := by
  have ha := (φ.graph.comap (Sum.swap : Fin n ⊕ Fin n → _)
    (Empty.elim : Empty → Fin 1)).exists_vf
  have h1 := DefFnRep.mixedOfRV (I := Fin n)
    (isRVSet_signedValue_eq_param (S := S) (I := Fin 1) 0 1 one_mem_base)
  refine (ha.and h1).congr fun a t => ?_
  change ((∃ b, b ∈ B ∧ φ.map b = a) ∧ sv (t 0) = sv 1) ↔ _
  rw [map_one]
  exact and_congr (⟨fun ⟨b, hb, h⟩ => h ▸ φ.bijOn.mapsTo hb, fun ha => φ.bijOn.surjOn ha⟩) Iff.rfl

@[expose] def DefFnGammaBijection.targetWeight (φ : ΓBij S B A) : ΓWeight S A where
  val _ := 1
  nonzero _ _ := one_ne_zero
  graph := φ.targetWeight_graph

/-- The proper Γ composite has endpoints (B, σ) and (A, 1) and induces φ on B. -/
@[expose] def IsDiamondChangeGamma (φ : ΓBij S B A) (σ : ΓWeight S B) : Prop :=
  ∃ f : GammaDiamondHom σ.object φ.targetWeight.object,
    ∀ b ∈ B, (f.map (b, Fin.elim0)).1 = φ.map b

private theorem IsDiamondChangeGamma.representsVFJacobian
    {φ : ΓBij S B A} {σ : ΓWeight S B} (h : IsDiamondChangeGamma φ σ) (I : MuVFInputs S) :
    RepresentsVFJacobianGamma φ σ := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨F, hF⟩ := f.exists_hom I
  obtain ⟨N, hN, hdim, hJ⟩ := F.generic
  let D := σ.object.carrier \ F.toEssential.domain
  let U := D ∪ N
  have hD := σ.object.definable.inter F.toEssential.domain_definable.compl
  have hU := hD.union hN
  have hUDim := I.union hD hN F.toEssential.domain_small hdim
  let e (a : Fin n → K) : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) :=
    mixedPoint a Fin.elim0
  have he (x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0))) : e (x .vf) = x := by
    funext s i
    cases s with
    | vf => rfl
    | rv => exact i.elim0
  refine ⟨{a | e a ∈ U}, ?_, ?_, ?_⟩
  · refine ((MixedPred.of_set hU).comap id (Fin.elim0 : Fin 0 → Empty)).congr fun v t => ?_
    change mixedPoint v (t ∘ Fin.elim0) ∈ U ↔ e v ∈ U
    rw [show t ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → RV0 O) from Subsingleton.elim _ _]
  · have hEq : {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) |
        x .vf ∈ {a | e a ∈ U}} = U := Set.ext fun x => by
      change e (x .vf) ∈ U ↔ x ∈ U
      rw [he]
    exact hEq.symm ▸ hUDim
  · intro b hb hbU
    have hx : e b ∈ F.toEssential.domain := by
      by_contra hh
      exact hbU (Or.inl ⟨hb, hh⟩)
    obtain ⟨J, ⟨W, g, hW, hbW, hmap, D', hD', rfl⟩, hweight⟩ :=
      hJ ⟨e b, hx⟩ (fun hbN => hbU (Or.inr hbN))
    refine ⟨D'.det, ⟨D', fun i j => ?_, rfl⟩, ?_⟩
    · refine hasOrderDerivativeAt_partial_congr hW hbW (fun a ha => ?_) (hD' i j)
      obtain ⟨hdom, _, hg⟩ := hmap a ha
      have haB : a ∈ B := F.toEssential.domain_subset hdom
      rw [← hg]
      exact (congrArg Prod.fst (hF _ hdom)).trans (hf a haB)
    · let x := F.toEssential.equiv ⟨e b, hx⟩
      have hxA : x.val .vf ∈ A := F.toEssential.range_subset x.property
      change ((WithZero.unzero (σ.nonzero b hb) : SignedValueGroup O) : Γ₀) =
        ((WithZero.unzero (φ.targetWeight.nonzero (x.val .vf) hxA) : SignedValueGroup O) : Γ₀) *
          signedValuation O hO.out D'.det at hweight
      rw [WithZero.coe_unzero, WithZero.coe_unzero] at hweight
      exact hweight.trans (one_mul _)

private theorem gammaDiamondChain_target_proper {X Y : MuGammaVFObject M₀ S n} {f}
    (p : GammaDiamondChain X Y f) : MuGammaVFObject.IsProperInvariantObject Y := by
  induction p with
  | refl _ h => exact h
  | cons _ _ _ ih => exact ih

private theorem gammaDiamondChain_source_proper {X Y : MuGammaVFObject M₀ S n} {f}
    (p : GammaDiamondChain X Y f) : MuGammaVFObject.IsProperInvariantObject X := by
  cases p <;> assumption

private theorem gammaDiamondChain_geometry {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {X Y : MuGammaVFObject M₀ S n} {f}
    (p : GammaDiamondChain X Y f) :
    MP S (GraphOn (fromSorted X.carrier) f) ∧
      (∀ t u, ContinuousOn (fiberMap f t) (fiberDom (fromSorted X.carrier) f t u)) ∧
      IsProperCovariant (L := L) O P (fromSorted X.carrier) f := by
  induction p with
  | refl X hX =>
    let s := gammaDiamondRefl I X hX
    have he : s.map = id := rfl
    exact he ▸ ⟨s.graph, s.cont, s.covariant⟩
  | @cons X Z Y g hX s q ih =>
    let h : GammaDiamondHom Z Y := ⟨g, q⟩
    obtain ⟨hi, himg, hgraph⟩ := diamond_graph_comp s.injOn h.bijOn.injOn s.image
      h.bijOn.image_eq s.graph ih.1
    exact ⟨hgraph, diamond_fibers_comp I (MixedPred.of_set X.definable)
      hX.1 (gammaDiamondChain_target_proper q).1 s.image himg ih.1 hgraph
      h.bijOn.injOn hi s.cont ih.2.1 s.covariant ih.2.2⟩

private theorem IsDiamondChangeGamma.continuousOn {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {φ : ΓBij S B A} {σ : ΓWeight S B}
    (hd : IsDiamondChangeGamma φ σ) : ContinuousOn φ.map B := by
  obtain ⟨f, hf⟩ := hd
  have hc := (gammaDiamondChain_geometry I f.chain).2.1 Fin.elim0 Fin.elim0
  have hD : fiberDom (fromSorted σ.object.carrier) f.map Fin.elim0 Fin.elim0 = B :=
    Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, funext fun j => Fin.elim0 j⟩⟩
  rw [hD] at hc
  exact hc.congr fun a ha => (hf a ha).symm

private theorem IsDiamondChangeGamma.inverse_proper {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) (Iμ : MuVFInputs S) {φ : ΓBij S B A} {σ : ΓWeight S B}
    (hd : IsDiamondChangeGamma φ σ) :
    ContinuousOn φ.inverse.map A ∧
      MuGammaVFObject.IsProperInvariantObject (φ.inverseWeight σ).object := by
  obtain ⟨f, hf⟩ := hd
  have htarget := gammaDiamondChain_target_proper f.chain
  have hsource := gammaDiamondChain_source_proper f.chain
  let g := f.symm I Iμ htarget
  have hc := (gammaDiamondChain_geometry I g.chain).2.1 Fin.elim0 Fin.elim0
  have hD : fiberDom (fromSorted φ.targetWeight.object.carrier) g.map Fin.elim0 Fin.elim0 = A :=
    Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, funext fun j => Fin.elim0 j⟩⟩
  rw [hD] at hc
  have hcont : ContinuousOn φ.inverse.map A := by
    refine hc.congr fun a ha => ?_
    have he := (GammaDiamondHom.symm_map I Iμ htarget f).2 (a, Fin.elim0) ha
    have hb : (g.map (a, Fin.elim0)).1 ∈ B := g.bijOn.mapsTo ha
    have ht : (g.map (a, Fin.elim0)).2 = (Fin.elim0 : Fin 0 → RV0 O) :=
      funext fun i => i.elim0
    have hpair : ((g.map (a, Fin.elim0)).1, Fin.elim0) = g.map (a, Fin.elim0) :=
      Prod.ext rfl ht.symm
    have he₀ : f.map (g.map (a, Fin.elim0)) = (a, Fin.elim0) := he
    have he' : φ.map (g.map (a, Fin.elim0)).1 = a :=
      (hf _ hb).symm.trans
        ((congrArg (fun x => (f.map x).1) hpair).trans (congrArg Prod.fst he₀))
    exact φ.bijOn.injOn (φ.inverse.bijOn.mapsTo ha) hb ((φ.inverse_right ha).trans he'.symm)
  refine ⟨hcont, htarget.1, ?_, ?_⟩
  · let ρ := φ.toRV.targetWeight
    have hρ : MuVFObject.IsProperInvariantObject ρ.object :=
      isProperInvariantObject_of_const I ρ.object htarget.1 ⟨1, one_ne_zero, fun x hx y _ hy => by
        rw [MuVFObject.formExt_of_mem ρ.object hy, MuVFObject.formExt_of_mem ρ.object hx]
        rfl⟩
    obtain ⟨γ, hγ, hσ⟩ := hsource.2.1
    obtain ⟨δ, hδ, hψ⟩ := φ.inverse.toRV.exists_radius I ρ hρ hcont hγ
    refine ⟨δ, hδ, ?_⟩
    rintro ⟨a, t⟩ ha b hab hb
    have h₁ : φ.inverse.map a ∈ B := φ.inverse.bijOn.mapsTo ha
    have h₂ : φ.inverse.map b ∈ B := φ.inverse.bijOn.mapsTo hb
    have h := hσ (φ.inverse.map a, Fin.elim0) h₁ (φ.inverse.map b) (hψ a ha b hab) h₂
    have hw (b : Fin n → K) (hb : b ∈ B) :
        MuGammaVFObject.formExt σ.object (b, Fin.elim0) = σ.val b :=
      (gammaFormExt_eq σ.object (mixedPoint b Fin.elim0) hb).trans (WithZero.coe_unzero _)
    have hτ (b : Fin n → K) (hb : b ∈ A) :
        MuGammaVFObject.formExt (φ.inverseWeight σ).object (b, t) = (σ.val (φ.inverse.map b))⁻¹ :=
      (gammaFormExt_eq (φ.inverseWeight σ).object (mixedPoint b t) hb).trans (WithZero.coe_unzero _)
    exact (hτ b hb).trans ((congrArg Inv.inv ((hw _ h₂).symm.trans (h.trans (hw _ h₁)))).trans (hτ a ha).symm)
  · obtain ⟨γ, hγ⟩ := hsource.2.2
    refine ⟨γ, fun x => ?_⟩
    have hx : x.val .vf ∈ A := x.property
    have hb := φ.inverse.bijOn.mapsTo hx
    have h := hγ ⟨mixedPoint (φ.inverse.map (x.val .vf)) Fin.elim0, hb⟩
    change |Additive.ofMul (WithZero.unzero ((φ.inverseWeight σ).nonzero _ hx)).2| ≤ γ
    have he : WithZero.unzero ((φ.inverseWeight σ).nonzero _ hx) =
        (WithZero.unzero (σ.nonzero _ hb))⁻¹ := by
      apply WithZero.coe_injective
      rw [WithZero.coe_unzero, WithZero.coe_inv, WithZero.coe_unzero]
      rfl
    rw [he]
    exact (abs_neg _).trans_le h

private theorem gammaSharp_proper_of_change {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) (φ : ΓBij S B A) (σ : ΓWeight S B)
    (hσ : MuGammaVFObject.IsProperInvariantObject σ.object) (hcont : ContinuousOn φ.map B)
    (R : ΓRep S A) (J : Finset (Fin R.m))
    (hV : MuGammaVFObject.IsProperInvariantObject (R.patternPair J).sharp) :
    MuGammaVFObject.IsProperInvariantObject ((R.jacobianTransform φ σ).patternPair J).sharp := by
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
  have hU (p : (Fin (n + k) → K) × (Fin m → RV0 O)) :
      p ∈ fromSorted U.sharp.carrier ↔ src p.1 ∈ B ∧ F p ∈ fromSorted V.sharp.carrier := by
    change ((src p.1, p.2) ∈ U.carrier ∧ rv O ∘ tail p.1 = p.2 ∘ Fin.castAdd R.l) ↔
      src p.1 ∈ B ∧ (src (F p).1, p.2) ∈ V.carrier ∧
        rv O ∘ tail (F p).1 = p.2 ∘ Fin.castAdd R.l
    rw [hsrc, htail]
    change (((src p.1 ∈ B ∧ (φ.map (src p.1), R.unpackPattern J p.2) ∈ R.carrier) ∧ _) ∧ _) ↔
      src p.1 ∈ B ∧ ((φ.map (src p.1), R.unpackPattern J p.2) ∈ R.carrier ∧ _) ∧ _
    exact ⟨fun ⟨⟨⟨hb, hr⟩, ht⟩, hl⟩ => ⟨hb, ⟨hr, ht⟩, hl⟩,
      fun ⟨hb, ⟨hr, ht⟩, hl⟩ => ⟨⟨⟨hb, hr⟩, ht⟩, hl⟩⟩
  let ρ := φ.inverse.toRV.targetWeight
  have hρ : MuVFObject.IsProperInvariantObject ρ.object :=
    isProperInvariantObject_of_const I ρ.object hσ.1 ⟨1, one_ne_zero, fun x hx y _ hy => by
      rw [MuVFObject.formExt_of_mem ρ.object hy, MuVFObject.formExt_of_mem ρ.object hx]
      rfl⟩
  have hφ γ (hγ : γ ≠ 0) := φ.toRV.exists_radius I ρ hρ hcont hγ
  have hform (p : (Fin (n + k) → K) × (Fin m → RV0 O))
      (hp : p ∈ fromSorted U.sharp.carrier) :
      MuGammaVFObject.formExt U.sharp p = MuGammaVFObject.formExt V.sharp (F p) * σ.val (src p.1) := by
    have hp' := ((hU p).mp hp).2
    rw [gammaSharpForm_of_mem U p hp, gammaSharpForm_of_mem V (F p) hp']
    have hf : V.form ⟨(src (F p).1, p.2), hp'.1⟩ =
        R.form ⟨(φ.map (src p.1), R.unpackPattern J p.2), hp.1.1.2⟩ := by
      apply congrArg R.form
      exact Subtype.ext (Prod.ext (hsrc p) rfl)
    exact congrArg (· * σ.val (src p.1)) hf.symm
  have hpush {a b : Fin (n + k) → K} {t : Fin m → RV0 O} {γ δ : O.ValueGroup} (hδ : δ ≤ γ)
      (ht : b ∈ openPolydisc O a δ) (hs : φ.map (src b) ∈ openPolydisc O (φ.map (src a)) γ) :
      (F (b, t)).1 ∈ openPolydisc O (F (a, t)).1 γ := by
    apply mem_openPolydisc.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [F, Fin.append_left] using (mem_openPolydisc.mp hs j)
    · simpa only [F, Fin.append_right, tail, Function.comp_apply] using
        (mem_openPolydisc.mp (openPolydisc_mono a hδ ht) (Fin.natAdd n j))
  have hsrcDisc {a b : Fin (n + k) → K} {γ : O.ValueGroup} (h : b ∈ openPolydisc O a γ) :
      src b ∈ openPolydisc O (src a) γ :=
    mem_openPolydisc.mpr fun j => mem_openPolydisc.mp h (Fin.castAdd k j)
  have hσform (b : Fin n → K) (hb : b ∈ B) :
      MuGammaVFObject.formExt σ.object (b, Fin.elim0) = σ.val b :=
    (gammaFormExt_eq σ.object (mixedPoint b Fin.elim0) hb).trans (WithZero.coe_unzero (σ.nonzero b hb))
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨α, hα, ha⟩ := (isBoundedVF_iff _).mp hσ.1.bounded
    obtain ⟨β, _, hb⟩ := (isBoundedVF_iff _).mp hV.1.bounded
    refine (isBoundedVF_iff _).mpr ⟨max α β, ((zero_lt_iff.mpr hα).trans_le (le_max_left _ _)).ne', ?_⟩
    rintro _ ⟨p, hp, rfl⟩ i
    obtain ⟨hpB, hpV⟩ := (hU p).mp hp
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (ha _ ⟨(src p.1, Fin.elim0), hpB, rfl⟩ j).trans (le_max_left _ _)
    · have hb' := hb _ ⟨F p, hpV, rfl⟩ (Fin.natAdd n j)
      change O.valuation (tail (F p).1 j) ≤ β at hb'
      exact ((congrFun (htail p) j) ▸ hb').trans (le_max_right _ _)
  · exact isDoublyBoundedRV_mono hV.1.doublyBounded (by
      rintro t ⟨p, hp, rfl⟩
      exact ⟨F p, ((hU p).mp hp).2, rfl⟩)
  · obtain ⟨α, hα, ha⟩ := hσ.1.radius
    obtain ⟨β, hβ, hb⟩ := hV.1.radius
    obtain ⟨δ, hδ, h⟩ := hφ β hβ
    let γ := min α (min β δ)
    have hγ : γ ≠ 0 := (lt_min (zero_lt_iff.mpr hα)
      (lt_min (zero_lt_iff.mpr hβ) (zero_lt_iff.mpr hδ))).ne'
    refine ⟨γ, hγ, fun t => (isInvariant_const_iff hγ).mpr ?_⟩
    intro a haU b hab
    obtain ⟨haB, haV⟩ := (hU (a, t)).mp haU
    apply (hU (b, t)).mpr
    have hbB := (isInvariant_const_iff hα).mp (ha Fin.elim0) (src a) haB
      (hsrcDisc (openPolydisc_mono a (min_le_left _ _) hab))
    have hbV := hpush (t := t) ((min_le_right _ _).trans (min_le_left _ _)) hab
      (h (src a) haB (src b) (hsrcDisc (openPolydisc_mono a ((min_le_right _ _).trans (min_le_right _ _)) hab)))
    exact ⟨hbB, (isInvariant_const_iff hβ).mp (hb t) (F (a, t)).1 haV hbV⟩
  · obtain ⟨α, hα, ha⟩ := hσ.2.1
    obtain ⟨β, hβ, hb⟩ := hV.2.1
    obtain ⟨δ, hδ, h⟩ := hφ β hβ
    let γ := min α (min β δ)
    have hγ : γ ≠ 0 := (lt_min (zero_lt_iff.mpr hα)
      (lt_min (zero_lt_iff.mpr hβ) (zero_lt_iff.mpr hδ))).ne'
    refine ⟨γ, hγ, ?_⟩
    rintro ⟨a, t⟩ haU b hab hbU
    obtain ⟨haB, haV⟩ := (hU (a, t)).mp haU
    obtain ⟨hbB, hbV⟩ := (hU (b, t)).mp hbU
    have hbdisc := hpush (t := t) ((min_le_right _ _).trans (min_le_left _ _)) hab
      (h (src a) haB (src b) (hsrcDisc (openPolydisc_mono a ((min_le_right _ _).trans (min_le_right _ _)) hab)))
    have hσ' := ha (src a, Fin.elim0) haB (src b)
      (hsrcDisc (openPolydisc_mono a (min_le_left _ _) hab)) hbB
    rw [hσform _ hbB, hσform _ haB] at hσ'
    exact (hform (b, t) hbU).trans
      ((congrArg₂ (· * ·) (hb (F (a, t)) haV (F (b, t)).1 hbdisc hbV) hσ').trans
        (hform (a, t) haU).symm)
  · obtain ⟨α, ha⟩ := hσ.2.2
    obtain ⟨β, hb⟩ := hV.2.2
    refine ⟨β + α, fun x => ?_⟩
    let p := (x.val .vf, x.val .rv)
    have hp : p ∈ fromSorted U.sharp.carrier := (mem_fromSorted_iff x.val).mp x.property
    obtain ⟨hpB, hpV⟩ := (hU p).mp hp
    have hx := (gammaFormExt_eq U.sharp x.val x.property).symm.trans (hform p hp)
    have hVf : MuGammaVFObject.formExt V.sharp (F p) = (V.sharp.form ⟨_, hpV⟩ : Γ₀) :=
      gammaFormExt_eq V.sharp (mixedPoint (F p).1 (F p).2) hpV
    have hσf : σ.val (src p.1) = (σ.object.form ⟨_, hpB⟩ : Γ₀) :=
      (hσform _ hpB).symm.trans (gammaFormExt_eq σ.object (mixedPoint (src p.1) Fin.elim0) hpB)
    rw [hVf, hσf, ← WithZero.coe_mul] at hx
    change |Additive.ofMul (U.sharp.form x).2| ≤ β + α
    rw [WithZero.coe_injective hx]
    exact (abs_add_le _ _).trans (add_le_add (hb ⟨_, hpV⟩) (ha ⟨_, hpB⟩))

include H fibers cov in
theorem jacobianTransformGamma_proper (φ : ΓBij S B A) (σ : ΓWeight S B)
    (hd : IsDiamondChangeGamma φ σ) (R : ΓDRep S A) :
    ∀ J, MuGammaVFObject.IsProperInvariantObject
      ((R.toDefFnGammaRep.jacobianTransform φ σ).patternPair J).sharp := by
  intro J
  have hcont := IsDiamondChangeGamma.continuousOn cov hd
  obtain ⟨f, _⟩ := hd
  exact gammaSharp_proper_of_change cov φ σ (gammaDiamondChain_source_proper f.chain)
    hcont R.toDefFnGammaRep J (R.proper J)

@[expose] def DefFnGammaDiamondRep.jacobianTransform (φ : ΓBij S B A) (σ : ΓWeight S B)
    (hd : IsDiamondChangeGamma φ σ) (R : ΓDRep S A) : ΓDRep S B :=
  ⟨R.toDefFnGammaRep.jacobianTransform φ σ, jacobianTransformGamma_proper H fibers cov φ σ hd R⟩

private theorem transport_gamma_db_sum {T T' : SortedSubstructure M₀} {m : ℕ}
    (e : T = T') (h : ∀ s, T.carrier s ⊆ T'.carrier s)
    (U : (J : Finset (Fin m)) → (i : Fin (J.card + 1)) → (muGammaRVdb M₀ T).Obj i.val) :
    (e ▸ (gammaIspDbRingCon T).mk' (∑ J, ∑ i, (muGammaRVdb M₀ T).cls (U J i)) : ΓQdb T') =
      (gammaIspDbRingCon T').mk' (∑ J, ∑ i,
        (muGammaRVdb M₀ T').cls ⟨gammaBaseChangeObj h (U J i).1, (U J i).2⟩) := by
  subst T'
  rfl

/-- Unweighted pullback along the underlying map of a proper VF morphism. -/
@[expose] def DefFnGammaDiamondRep.reindex (φ : ΓBij S B A)
    (hd : IsDiamondReindex φ.toRV) (R : ΓDRep S A) : ΓDRep S B where
  toDefFnGammaRep := R.toDefFnGammaRep.reindex φ
  proper J := by
    obtain ⟨σ, hσ, hc⟩ := hd.geometry cov
    let Q := R.toDefFnGammaRep.patternPair J
    have hp : MuGammaVFObject.IsProperInvariantObject Q.sharp := R.proper J
    obtain ⟨hf, hb⟩ := Q.properForm_of_sharp hp
    obtain ⟨hf', hb'⟩ := Q.reindex_properForm cov φ σ hσ hc hf hb
    have hp' := (Q.reindex φ).sharp_proper_of_form
      (Q.reindex_properCarrier cov φ σ hσ hc (Q.properCarrier_of_sharp hp)) hf' hb'
    exact (congrArg (fun T : ΓRep S B => MuGammaVFObject.IsProperInvariantObject T.sharp)
      (R.toDefFnGammaRep.reindex_patternPair φ J)).mpr hp'

theorem DefFnGammaDiamondRep.value_reindex (φ : ΓBij S B A) (hd : IsDiamondReindex φ.toRV)
    (R : ΓDRep S A) (b : Fin n → K) (hb : b ∈ B) :
    (R.reindex H cov φ hd).value b = (MutuallyGeneratedAt.base_eq H φ.toRV hb ▸ R.value (φ.map b)) := by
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

@[expose] def DefFnGammaDiamond.reindex (φ : ΓBij S B A) (hd : IsDiamondReindex φ.toRV) :
    ΓDFn S A → ΓDFn S B :=
  Quotient.map (DefFnGammaDiamondRep.reindex H cov φ hd) fun {R T} h => funext fun b : B => by
    change (R.reindex H cov φ hd).value b.val = (T.reindex H cov φ hd).value b.val
    have hv : R.value (φ.map b.val) = T.value (φ.map b.val) :=
      congrFun h ⟨φ.map b.val, φ.bijOn.mapsTo b.property⟩
    rw [R.value_reindex H cov φ hd _ b.property, T.value_reindex H cov φ hd _ b.property, hv]

theorem DefFnGammaDiamond.value_reindex (φ : ΓBij S B A) (hd : IsDiamondReindex φ.toRV)
    (f : ΓDFn S A) (b : B) :
    (f.reindex H cov φ hd).value b =
      (MutuallyGeneratedAt.base_eq H φ.toRV b.property ▸
        f.value ⟨φ.map b.val, φ.bijOn.mapsTo b.property⟩) :=
  Quotient.inductionOn f fun R => R.value_reindex H cov φ hd b.val b.property

private theorem transport_gamma_db_add {T T' : SortedSubstructure M₀} (e : T = T') (x y : ΓQdb T) :
    (e ▸ (x + y) : ΓQdb T') = (e ▸ x) + (e ▸ y) := by
  subst T'
  rfl

private theorem transport_gamma_db_smul {T T' : SortedSubstructure M₀} (e : T = T')
    (h : ∀ s, S.carrier s ⊆ T.carrier s) (h' : ∀ s, S.carrier s ⊆ T'.carrier s)
    (q : ΓQdb S) (x : ΓQdb T) :
    (e ▸ (x * gammaIspDbQuotientBaseChange h q) : ΓQdb T') =
      (e ▸ x) * gammaIspDbQuotientBaseChange h' q := by
  subst T'
  rfl

/-- Proper Γ-forms pull back along a proper VF morphism with its forms forgotten. -/
def DefFnGammaDiamond.reindexLinearEquiv (φ : ΓBij S B A) (hd : IsDiamondReindex φ.toRV) :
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
  let hdInv : IsDiamondReindex φ.inverse.toRV := hd.inverse cov H.dim
  have cancel {D E : Set (Fin n → K)} (φ : ΓBij S D E) (ψ : ΓBij S E D)
      (h : LeftInvOn ψ.map φ.map D) (hd : IsDiamondReindex φ.toRV)
      (he : IsDiamondReindex ψ.toRV) (R : ΓDRep S D) :
      (⟦(R.reindex H cov ψ he).reindex H cov φ hd⟧ : ΓDFn S D) = ⟦R⟧ := by
    apply Quotient.sound
    funext b
    change ((R.reindex H cov ψ he).reindex H cov φ hd).value b.val = R.value b.val
    rw [DefFnGammaDiamondRep.value_reindex H cov φ hd _ _ b.property,
      DefFnGammaDiamondRep.value_reindex H cov ψ he _ _ (φ.bijOn.mapsTo b.property)]
    exact gammaReindex_transport_cancel (h b.property) _ _ R.value
  refine { toFun := reindex H cov φ hd
           invFun := reindex H cov φ.inverse hdInv
           left_inv := Quotient.ind (cancel φ.inverse φ φ.inverse_right hdInv hd)
           right_inv := Quotient.ind (cancel φ φ.inverse φ.inverse_left hd hdInv)
           map_add' := ?_
           map_smul' := ?_ }
  · intro f g
    apply DefFnGammaDiamond.ext
    intro b
    let _fiberSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S b.val))
    change ((MA.addition.add f g).reindex H cov φ hd).value b =
      (MB.addition.add (f.reindex H cov φ hd) (g.reindex H cov φ hd)).value b
    rw [MB.eval_add, value_reindex, value_reindex, value_reindex, MA.eval_add]
    exact transport_gamma_db_add (φ.base_eq H b.property) _ _
  · intro q f
    apply DefFnGammaDiamond.ext
    intro b
    let _fiberSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S b.val))
    change ((MA.scalars.smul q f).reindex H cov φ hd).value b =
      (MB.scalars.smul q (f.reindex H cov φ hd)).value b
    rw [MB.eval_smul H.rv, value_reindex, value_reindex, MA.eval_smul H.rv]
    exact transport_gamma_db_smul (φ.base_eq H b.property) (le_baseAt (φ.map b.val))
      (le_baseAt b.val) q.unop _

theorem DefFnGammaDiamond.reindexLinearEquiv_mk (φ : ΓBij S B A) (hd : IsDiamondReindex φ.toRV)
    (R : ΓDRep S A) :
    reindexLinearEquiv H fibers cov Γ φ hd (⟦R⟧ : ΓDFn S A) = ⟦R.reindex H cov φ hd⟧ := by
  unfold reindexLinearEquiv
  rfl

private def gammaWeightPointDb {T : SortedSubstructure M₀} (w : Γ₀) (h₀ : w ≠ 0)
    (hw : isRVSet M₀ T {t : Fin 1 → RV0 O | sv (t 0) = w}) : (muGammaRVdb M₀ T).Obj 0 :=
  ⟨gammaWeightPoint w h₀ hw, MuGammaRVObject.isDoublyBounded_of_degree_zero _⟩

include H in
private theorem DefFnGammaDiamondRep.value_jacobianTransform_of_proper
    (φ : ΓBij S B A) (σ : ΓWeight S B) (R : ΓDRep S A)
    (hp : ∀ J, MuGammaVFObject.IsProperInvariantObject
      ((R.toDefFnGammaRep.jacobianTransform φ σ).patternPair J).sharp)
    (b : Fin n → K) (hb : b ∈ B) (I : RVRegularityInputs (baseAt S b))
    (w : Γ₀) (h₀ : w ≠ 0) (hw : isRVSet M₀ (baseAt S b) {t : Fin 1 → RV0 O | sv (t 0) = w})
    (h : σ.val b = w) :
    (⟨R.toDefFnGammaRep.jacobianTransform φ σ, hp⟩ : ΓDRep S B).value b =
      (φ.base_eq H hb ▸ R.value (φ.map b)) *
        (gammaIspDbRingCon (baseAt S b)).mk' ((muGammaRVdb M₀ (baseAt S b)).cls (gammaWeightPointDb w h₀ hw)) := by
  let T : ΓDRep S B := ⟨R.toDefFnGammaRep.jacobianTransform φ σ, hp⟩
  let C := muGammaRVdb M₀ (baseAt S b)
  have e := φ.base_eq H hb
  have hbChange : ∀ s, (baseAt S (φ.map b)).carrier s ⊆ (baseAt S b).carrier s := e ▸ fun _ => Subset.rfl
  unfold DefFnGammaDiamondRep.value DefFnGammaDiamondRep.fiberClass
  rw [transport_gamma_db_sum e hbChange
    (fun J i => ⟨(R.toDefFnGammaRep.patternPair J).fiberComponent (φ.map b) i,
      R.proper_fiberComponent_doublyBounded (φ.map b) J i⟩), ← map_mul]
  apply congrArg (gammaIspDbRingCon (baseAt S b)).mk'
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro J _
  apply Finset.sum_congr rfl
  intro i _
  let U : C.Obj i.val :=
    ⟨gammaBaseChangeObj hbChange ((R.toDefFnGammaRep.patternPair J).fiberComponent (φ.map b) i),
      R.proper_fiberComponent_doublyBounded (φ.map b) J i⟩
  let V : C.Obj i.val :=
    ⟨(T.toDefFnGammaRep.patternPair J).fiberComponent b i, T.proper_fiberComponent_doublyBounded b J i⟩
  let W : C.Obj 0 := gammaWeightPointDb w h₀ hw
  change C.cls V = C.cls U * C.cls W
  refine GradedScissors.cls_eq_mul (C := C) (U := U) (V := W) (W := V) ?_
  change (U.1.prod (gammaWeightPoint w h₀ hw)).Isomorphic V.1
  refine gammaWeightPoint_prod_iso I U.1 V.1 w h₀ hw rfl ?_ ?_ ?_
  · intro x y e
    cases eq_of_heq e
    change (∃ _ : (φ.map b, R.toDefFnGammaRep.unpackPattern J x) ∈ R.carrier ∧
      (∀ j : Fin J.card, x (Fin.castAdd R.l j) ≠ 0),
      (RVLeObject.support (x ∘ Fin.castAdd R.l)).card = i.val) ↔
      ∃ _ : (b ∈ B ∧ (φ.map b, R.toDefFnGammaRep.unpackPattern J x) ∈ R.carrier) ∧
          (∀ j : Fin J.card, x (Fin.castAdd R.l j) ≠ 0),
        (RVLeObject.support (x ∘ Fin.castAdd R.l)).card = i.val
    simp only [hb, true_and]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    cases eq_of_heq e
    rfl
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    cases eq_of_heq e
    have hx' : (φ.map b, R.toDefFnGammaRep.unpackPattern J x) ∈ R.carrier := hx.1.1
    have hy' : (φ.map b, R.toDefFnGammaRep.unpackPattern J x) ∈ R.carrier := hy.1.1.2
    change ((WithZero.unzero (R.form_ne_zero ⟨_, hx'⟩) : SignedValueGroup O) : Γ₀) * w =
      ((WithZero.unzero (mul_ne_zero (R.form_ne_zero ⟨_, hy'⟩) (σ.nonzero b hb)) :
        SignedValueGroup O) : Γ₀)
    rw [WithZero.coe_unzero, WithZero.coe_unzero, h]

include H fibers cov in
theorem jacobianTransformGamma_congr_diamond (φ : ΓBij S B A) {σ τ : ΓWeight S B}
    (hs : IsDiamondChangeGamma φ σ) (ht : IsDiamondChangeGamma φ τ)
    {R T : ΓDRep S A} (h : R.Equiv T) :
    (R.jacobianTransform H fibers cov φ σ hs).Equiv (T.jacobianTransform H fibers cov φ τ ht) := by
  obtain ⟨N, hN, dN, he⟩ := h
  obtain ⟨U, hU, dU, hσ⟩ := hs.representsVFJacobian H.dim
  obtain ⟨V, hV, dV, hτ⟩ := ht.representsVFJacobian H.dim
  obtain ⟨hN', dN'⟩ := vfDimLT_pure_preimage dimS φ.map φ.bijOn φ.graph hN dN
  refine ⟨{b | b ∈ B ∧ φ.map b ∈ N} ∪ (U ∪ V), hN'.or (hU.or hV),
    DefFnRep.exceptional_union dimS hN' (hU.or hV) dN'
      (DefFnRep.exceptional_union dimS hU hV dU dV), ?_⟩
  intro b hb hbN
  obtain ⟨J, hJ, hs'⟩ := hσ b hb (fun hu => hbN (Or.inr (Or.inl hu)))
  obtain ⟨J', hJ', ht'⟩ := hτ b hb (fun hv => hbN (Or.inr (Or.inr hv)))
  have hw : τ.val b = σ.val b := ht'.trans
    ((congrArg (signedValuation O hO.out) (hasVFJacobianAt_unique hJ' hJ)).trans hs'.symm)
  have he' := he (φ.map b) (φ.bijOn.mapsTo hb) (fun h => hbN (Or.inl ⟨hb, h⟩))
  change (⟨R.toDefFnGammaRep.jacobianTransform φ σ, _⟩ : ΓDRep S B).value b =
    (⟨T.toDefFnGammaRep.jacobianTransform φ τ, _⟩ : ΓDRep S B).value b
  rw [R.value_jacobianTransform_of_proper H φ σ _ b hb (regs b) _ (σ.nonzero b hb)
      (isRVSet_gammaWeightAt σ hb) rfl,
    T.value_jacobianTransform_of_proper H φ τ _ b hb (regs b) _ (σ.nonzero b hb)
      (isRVSet_gammaWeightAt σ hb) hw, he']

@[expose] def jacobianPushGammaDiamond (φ : ΓBij S B A) (σ : ΓWeight S B)
    (hd : IsDiamondChangeGamma φ σ) : ΓDFn S A → ΓDFn S B :=
  Quotient.map (DefFnGammaDiamondRep.jacobianTransform H fibers cov φ σ hd) fun {_ _} h =>
    funext fun b => (DefFnGammaDiamondRep.equiv_iff_value H fibers cov).1
      (jacobianTransformGamma_congr_diamond H fibers cov φ hd hd
        ((DefFnGammaDiamondRep.equiv_iff_value H fibers cov).2 fun a ha => congrFun h ⟨a, ha⟩)) b b.property

theorem jacobianPushGammaDiamond_independent (φ : ΓBij S B A)
    {σ τ : ΓWeight S B} (hs : IsDiamondChangeGamma φ σ) (ht : IsDiamondChangeGamma φ τ) :
    jacobianPushGammaDiamond H fibers cov φ σ hs = jacobianPushGammaDiamond H fibers cov φ τ ht := by
  funext f
  refine Quotient.inductionOn f fun R => Quotient.sound (funext fun b => ?_)
  exact (DefFnGammaDiamondRep.equiv_iff_value H fibers cov).1
    (jacobianTransformGamma_congr_diamond H fibers cov φ hs ht
      ((DefFnGammaDiamondRep.equiv_iff_value H fibers cov).2 fun _ _ => rfl)) b b.property

private theorem gammaDb_cls_prod {T : SortedSubstructure M₀} (I : RVRegularityInputs T) {k l : ℕ}
    (U : (muGammaRVdb M₀ T).Obj k) (V : (muGammaRVdb M₀ T).Obj l) :
    (muGammaRVdb M₀ T).cls ⟨U.1.prod V.1, MuGammaRVObject.prod_isDoublyBounded U.2 V.2⟩ =
      (muGammaRVdb M₀ T).cls U * (muGammaRVdb M₀ T).cls V :=
  by
    apply GradedScissors.cls_eq_mul (C := muGammaRVdb M₀ T)
    exact MuGammaRVObject.isomorphic_refl I.laws I.sat (U.1.prod V.1)

private theorem gammaDb_cls_relabel {T : SortedSubstructure M₀} (I : RVRegularityInputs T) {k l : ℕ}
    (e : k = l) (U : (muGammaRVdb M₀ T).Obj k) (h : (U.1.relabel (finCongr e)).IsDoublyBounded) :
    (muGammaRVdb M₀ T).cls ⟨U.1.relabel (finCongr e), h⟩ = (muGammaRVdb M₀ T).cls U := by
  subst l
  apply GradedScissors.cls_eq_of_iso (C := muGammaRVdb M₀ T)
  refine MuGammaRVObject.isomorphic_of_reindex I.laws I.sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
    (fun _ => rfl) (fun x => ?_)
  rw [Equiv.Perm.sign_one, map_one, mul_one]
  rfl

private theorem gammaPointDb_mul_comm {T : SortedSubstructure M₀} (I : RVRegularityInputs T)
    (W : (muGammaRVdb M₀ T).Obj 0) (q : ΓQdb T) :
    Commute ((gammaIspDbRingCon T).mk' ((muGammaRVdb M₀ T).cls W)) q := by
  obtain ⟨y, rfl⟩ := (gammaIspDbRingCon T).mk'_surjective q
  apply Commute.map ?_ (gammaIspDbRingCon T).mk'
  let C := muGammaRVdb M₀ T
  apply GradedScissors.commute_of_cls C
  intro k U
  let E : C.Obj 0 := ⟨onePoint, MuGammaRVObject.isDoublyBounded_of_degree_zero _⟩
  let A : C.Obj (0 + k) := ⟨W.1.prod U.1, MuGammaRVObject.prod_isDoublyBounded W.2 U.2⟩
  let B : C.Obj (k + 0) := ⟨U.1.prod W.1, MuGammaRVObject.prod_isDoublyBounded U.2 W.2⟩
  let D : C.Obj (k + 0 + 0) := ⟨B.1.prod E.1, MuGammaRVObject.prod_isDoublyBounded B.2 E.2⟩
  have hs : signedLabel O hO.out 1 = signElement O (Equiv.Perm.sign (blockSwap 0 k)) := by
    rw [signedLabel_one, sign_blockSwap, Nat.zero_mul, pow_zero, map_one]
  let e : k + 0 + 0 = 0 + k := by omega
  have hi : A.1.Isomorphic (D.1.relabel (finCongr e)) :=
    exchange_isomorphic I.laws I.sat one_mem_base rv_one_ne_zero hs W.1 U.1
  have hb : (D.1.relabel (finCongr e)).IsDoublyBounded := by
    obtain ⟨δ, hδ⟩ := D.2
    exact ⟨δ, fun x j => hδ x ((finCongr e).symm j)⟩
  calc
    _ = C.cls A := (gammaDb_cls_prod I W U).symm
    _ = C.cls ⟨D.1.relabel (finCongr e), hb⟩ := GradedScissors.cls_eq_of_iso (C := C) hi
    _ = C.cls D := gammaDb_cls_relabel I e D hb
    _ = C.cls B * C.cls E := gammaDb_cls_prod I B E
    _ = _ := by rw [GradedScissors.cls_eq_one (C := C) (U := E) onePoint_isUnit, mul_one, gammaDb_cls_prod I U W]

private theorem DefFnGammaDiamondRep.value_cancel
    (φ : ΓBij S B A) (ψ : ΓBij S A B) (hl : LeftInvOn ψ.map φ.map B)
    (σ : ΓWeight S B) (τ : ΓWeight S A) (hw : ∀ b ∈ B, τ.val (φ.map b) * σ.val b = 1)
    (R : ΓDRep S B) (hp : ∀ J, MuGammaVFObject.IsProperInvariantObject
      (((R.toDefFnGammaRep.jacobianTransform ψ τ).jacobianTransform φ σ).patternPair J).sharp)
    {b : Fin n → K} (hb : b ∈ B) :
    (⟨(R.toDefFnGammaRep.jacobianTransform ψ τ).jacobianTransform φ σ, hp⟩ : ΓDRep S B).value b =
      R.value b := by
  have ha := φ.bijOn.mapsTo hb
  have he := hl hb
  let C := muGammaRVdb M₀ (baseAt S b)
  unfold DefFnGammaDiamondRep.value DefFnGammaDiamondRep.fiberClass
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
    change (∃ _ : (b ∈ B ∧ φ.map b ∈ A ∧ (ψ.map (φ.map b), R.toDefFnGammaRep.unpackPattern J t) ∈
      R.carrier) ∧ (∀ j : Fin J.card, t (Fin.castAdd R.l j) ≠ 0),
      (RVLeObject.support (t ∘ Fin.castAdd R.l)).card = i.val) ↔
      ∃ _ : (b, R.toDefFnGammaRep.unpackPattern J t) ∈ R.carrier ∧
        (∀ j : Fin J.card, t (Fin.castAdd R.l j) ≠ 0),
          (RVLeObject.support (t ∘ Fin.castAdd R.l)).card = i.val
    rw [he]
    simp only [hb, ha, true_and]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    cases eq_of_heq e
    rfl
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    cases eq_of_heq e
    apply WithZero.coe_injective
    let t := R.toDefFnGammaRep.unpackPattern J x
    have hx' : (ψ.map (φ.map b), t) ∈ R.carrier := hx.1.1.2.2
    have hy' : (b, t) ∈ R.carrier := hy.1.1
    have hpt : (⟨(ψ.map (φ.map b), t), hx'⟩ : R.carrier) = ⟨(b, t), hy'⟩ :=
      Subtype.ext (Prod.ext he rfl)
    change ((WithZero.unzero (mul_ne_zero (mul_ne_zero (R.form_ne_zero ⟨_, hx'⟩)
      (τ.nonzero _ ha)) (σ.nonzero _ hb)) : SignedValueGroup O) : Γ₀) =
      ((WithZero.unzero (R.form_ne_zero ⟨_, hy'⟩) : SignedValueGroup O) : Γ₀)
    rw [WithZero.coe_unzero, WithZero.coe_unzero]
    exact (congrArg (fun u => R.form u * τ.val (φ.map b) * σ.val b) hpt).trans
      (by rw [mul_assoc, hw b hb, mul_one])

theorem jacobianPushGammaDiamond_linearEquiv (φ : ΓBij S B A) (σ : ΓWeight S B)
    (hd : IsDiamondChangeGamma φ σ) :
    letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
    let MA := diamondGammaFunctionModule H fibers cov Γ A
    let MB := diamondGammaFunctionModule H fibers cov Γ B
    letI additionA := MA.addition
    letI scalarsA := MA.scalars
    letI additionB := MB.addition
    letI scalarsB := MB.scalars
    ∃ e : ΓDFn S A ≃ₗ[(ΓQdb S)ᵐᵒᵖ] ΓDFn S B,
      ∀ f, e f = jacobianPushGammaDiamond H fibers cov φ σ hd f := by
  letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
  let MA := diamondGammaFunctionModule H fibers cov Γ A
  let MB := diamondGammaFunctionModule H fibers cov Γ B
  letI additionA := MA.addition
  letI scalarsA := MA.scalars
  letI additionB := MB.addition
  letI scalarsB := MB.scalars
  let ψ := φ.inverse
  let τ := φ.inverseWeight σ
  obtain ⟨hcont, hτ⟩ := hd.inverse_proper cov H.dim
  let F := jacobianPushGammaDiamond H fibers cov φ σ hd
  let G (R : ΓDRep S B) : ΓDRep S A :=
    ⟨R.toDefFnGammaRep.jacobianTransform ψ τ,
      fun J => gammaSharp_proper_of_change cov ψ τ hτ hcont R.toDefFnGammaRep J (R.proper J)⟩
  let inv : ΓDFn S B → ΓDFn S A :=
    Quotient.map G fun {R T} h => funext fun a => by
      change (G R).value a.val = (G T).value a.val
      have he := congrFun h ⟨ψ.map a.val, ψ.bijOn.mapsTo a.property⟩
      change R.value (ψ.map a.val) = T.value (ψ.map a.val) at he
      change (⟨R.toDefFnGammaRep.jacobianTransform ψ τ, (G R).proper⟩ : ΓDRep S A).value a.val =
        (⟨T.toDefFnGammaRep.jacobianTransform ψ τ, (G T).proper⟩ : ΓDRep S A).value a.val
      rw [R.value_jacobianTransform_of_proper H ψ τ _ _ a.property (regs a.val) _
          (τ.nonzero _ a.property) (isRVSet_gammaWeightAt τ a.property) rfl,
        T.value_jacobianTransform_of_proper H ψ τ _ _ a.property (regs a.val) _
          (τ.nonzero _ a.property) (isRVSet_gammaWeightAt τ a.property) rfl, he]
  let e : ΓDFn S A ≃ ΓDFn S B :=
    { toFun := F
      invFun := inv
      left_inv := Quotient.ind fun R => Quotient.sound (funext fun a => by
        apply DefFnGammaDiamondRep.value_cancel ψ φ φ.inverse_right τ σ _ R _ a.property
        exact fun a ha => mul_inv_cancel₀ (σ.nonzero _ (ψ.bijOn.mapsTo ha)))
      right_inv := Quotient.ind fun R => Quotient.sound (funext fun b => by
        apply DefFnGammaDiamondRep.value_cancel φ ψ φ.inverse_left σ τ _ R _ b.property
        intro b hb
        change (σ.val (ψ.map (φ.map b)))⁻¹ * σ.val b = 1
        rw [φ.inverse_left hb]
        exact inv_mul_cancel₀ (σ.nonzero _ hb)) }
  have eval (f : ΓDFn S A) (b : B) :
      (F f).value b =
        (φ.base_eq H b.property ▸ f.value ⟨φ.map b.val, φ.bijOn.mapsTo b.property⟩) *
        (gammaIspDbRingCon (baseAt S b.val)).mk' ((muGammaRVdb M₀ (baseAt S b.val)).cls
          (gammaWeightPointDb (σ.val b.val) (σ.nonzero _ b.property) (isRVSet_gammaWeightAt σ b.property))) := by
    refine Quotient.inductionOn f fun R => ?_
    exact R.value_jacobianTransform_of_proper H φ σ
      (jacobianTransformGamma_proper H fibers cov φ σ hd R) b.val b.property (regs b.val) _
      (σ.nonzero _ b.property) (isRVSet_gammaWeightAt σ b.property) rfl
  refine ⟨{ toEquiv := e, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro f g
    apply DefFnGammaDiamond.ext
    intro b
    letI fiberSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S b.val))
    change (F (MA.addition.add f g)).value b = (MB.addition.add (F f) (F g)).value b
    rw [MB.eval_add, eval, eval, eval, MA.eval_add, transport_gamma_db_add]
    exact add_mul _ _ _
  · intro q f
    apply DefFnGammaDiamond.ext
    intro b
    letI fiberSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S b.val))
    change (F (MA.scalars.smul q f)).value b = (MB.scalars.smul q (F f)).value b
    rw [MB.eval_smul H.rv, eval, eval, MA.eval_smul H.rv,
      transport_gamma_db_smul (φ.base_eq H b.property) (le_baseAt (φ.map b.val)) (le_baseAt b.val),
      mul_assoc, mul_assoc]
    exact congrArg (_ * ·) (gammaPointDb_mul_comm (regs b.val)
      (gammaWeightPointDb _ (σ.nonzero _ b.property) (isRVSet_gammaWeightAt σ b.property)) _).eq.symm

local notation "ΓPoint[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)

private theorem gammaSharpDiamond_cls_eq_of_tag {k : ℕ}
    {X Y : MuGammaVFObject M₀ S k} (hX : MuGammaVFObject.IsProperInvariantObject X)
    (hY : MuGammaVFObject.IsProperInvariantObject Y)
    {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    (e : Fin Y.rvArity → Fin X.rvArity)
    (he : BijOn (retainTags e) (fromSorted X.carrier) (fromSorted Y.carrier))
    (hform : ∀ x ∈ fromSorted X.carrier,
      MuGammaVFObject.formExt X x = MuGammaVFObject.formExt Y (retainTags e x)) :
    (muGammaVFDiamond S).cls ⟨X, hX⟩ = (muGammaVFDiamond S).cls ⟨Y, hY⟩ :=
  GradedScissors.cls_eq_of_iso (C := muGammaVFDiamond S)
    ⟨retainTagsGammaDiamondStep I e hX.1 hY.1 he.injOn he.image_eq hform⟩

private abbrev gammaCarriedObj {k s : ℕ} (X : MuGammaVFObject M₀ S n) (Y : MuVFObject M₀ S (n + k))
    (f : ΓPoint[n, X.rvArity] → ΓPoint[n, s])
    (hf : MP S (GraphOn (fromSorted X.carrier) f)) (j : Fin Y.rvArity)
    (hj : ∀ p ∈ fromSorted Y.carrier, p.2 j ≠ 0) : MuGammaVFObject M₀ S (n + k) where
  rvArity := X.rvArity + Y.rvArity
  carrier := {p | mixedTuple p ∈ carriedSet (fromSorted X.carrier) (fromSorted Y.carrier) f}
  definable := (carriedSet_definable (Y := fromSorted Y.carrier) hf (MixedPred.of_set Y.definable)).to_set
  dimension := vfDimension_le_arity _
  finiteFibers a := by
    let A := {u | (a ∘ Fin.castAdd k, u) ∈ fromSorted X.carrier}
    let B u := {v | (passiveField f u a, v) ∈ fromSorted Y.carrier}
    have hA : A.Finite := (X.finiteFibers _).subset fun u hu => (mem_mixedTuple_image_iff _ _).mpr hu
    have hB u : (B u).Finite := (Y.finiteFibers _).subset fun v hv => (mem_mixedTuple_image_iff _ _).mpr hv
    refine (hA.biUnion (fun u _ => (hB u).image (combine u))).subset fun t ht => ?_
    have h := (mem_mixedTuple_image_iff _ _).mp ht
    exact mem_iUnion₂.mpr ⟨t ∘ Fin.castAdd Y.rvArity, h.1,
      t ∘ Fin.natAdd X.rvArity, h.2, combine_eta _⟩
  form x := X.form ⟨mixedPoint (productLeft (mixedTuple x.val)).1 (productLeft (mixedTuple x.val)).2,
    x.property.1⟩ *
    signedLabel O hO.out (x.val .rv (Fin.natAdd X.rvArity j))
  form_graph := by
    let m := X.rvArity + Y.rvArity
    let C := carriedSet (fromSorted X.carrier) (fromSorted Y.carrier) f
    let T := Fin m ⊕ Fin 1
    let i : T ⊕ Fin 2 := .inr 0
    let o : T ⊕ Fin 2 := .inr 1
    let e : T ⊕ Fin 2 := .inl (.inl (Fin.natAdd X.rvArity j))
    let hC := carriedSet_definable (Y := fromSorted Y.carrier) hf (MixedPred.of_set Y.definable)
    have hω := (mixedPred_extendFormByZero (fun x => (X.form x : Γ₀)) sv X.form_graph).comap
      (Fin.castAdd k) (Sum.elim (Sum.inl ∘ Sum.inl ∘ Fin.castAdd Y.rvArity) fun _ => i)
    have hm := DefFnRep.mixedOfRV (I := Fin (n + k)) (isRVSet_mul (S := S) i e o)
    have hs := DefFnRep.mixedOfRV (I := Fin (n + k)) (isRVSet_signedValue_eq (S := S) (.inl (.inr 0)) o)
    have hQ : MP S (fun (v : Fin (n + k) → K) (t : T → RV0 O) =>
      (v, t ∘ Sum.inl) ∈ C ∧
        sv (t (.inr 0)) = MuGammaVFObject.formExt X (productLeft (v, t ∘ Sum.inl)) *
          sv (t (.inl (Fin.natAdd X.rvArity j)))) := by
      refine ((hC.comap id Sum.inl).and (DefFnRep.mixedExistsRV (hω.and (hm.and hs)))).congr fun v t => ?_
      change ((v, t ∘ Sum.inl) ∈ C ∧ ∃ z : Fin 2 → RV0 O, (productLeft (v, t ∘ Sum.inl) ∈
        fromSorted X.carrier ∧ sv (z 0) = MuGammaVFObject.formExt X (productLeft (v, t ∘ Sum.inl))) ∧
        z 1 = z 0 * t (.inl (Fin.natAdd X.rvArity j)) ∧ sv (t (.inr 0)) = sv (z 1)) ↔ _
      refine and_congr_right fun hp => ?_
      constructor
      · rintro ⟨z, ⟨_, h₀⟩, h₁, h₂⟩
        exact h₂.trans ((congrArg sv h₁).trans ((map_mul sv _ _).trans (congrArg (· * _) h₀)))
      · intro hw
        let p := productLeft (v, t ∘ Sum.inl)
        have hp' : mixedPoint p.1 p.2 ∈ X.carrier := hp.1
        obtain ⟨r, hr⟩ := exists_signedValue_eq (X.form ⟨_, hp'⟩)
        have hr' : sv r = MuGammaVFObject.formExt X p :=
          hr.trans (gammaFormExt_eq X (mixedPoint p.1 p.2) hp').symm
        exact ⟨![r, r * t (.inl (Fin.natAdd X.rvArity j))], ⟨hp.1, hr'⟩, rfl,
          hw.trans (((map_mul sv _ _).trans (congrArg (· * _) hr')).symm)⟩
    refine (definableRelation_of_mixedPred_rv (Q := fun v t z => (v, t) ∈ C ∧
      sv z = MuGammaVFObject.formExt X (productLeft (v, t)) * sv (t (Fin.natAdd X.rvArity j))) hQ).congr ?_
    intro a b
    let p := productLeft (mixedTuple a)
    have he (ha : mixedTuple a ∈ C) :
        MuGammaVFObject.formExt X p * sv (a .rv (Fin.natAdd X.rvArity j)) =
          ((X.form ⟨mixedPoint p.1 p.2, ha.1⟩ *
            signedLabel O hO.out (a .rv (Fin.natAdd X.rvArity j)) : SignedValueGroup O) : Γ₀) := by
      have h₀ : MuGammaVFObject.formExt X p = (X.form ⟨mixedPoint p.1 p.2, ha.1⟩ : Γ₀) :=
        gammaFormExt_eq X (mixedPoint p.1 p.2) ha.1
      have hn : a .rv (Fin.natAdd X.rvArity j) ≠ 0 := hj _ ha.2
      rw [h₀, WithZero.coe_mul, signedLabel_coe O hO.out hn]
    exact ⟨fun ⟨ha, hs⟩ => ⟨ha, hs.trans (he ha)⟩, fun ⟨ha, hs⟩ => ⟨ha, hs.trans (he ha).symm⟩⟩

private theorem gammaCarriedObj_form {k s : ℕ} (X : MuGammaVFObject M₀ S n)
    (Y : MuVFObject M₀ S (n + k)) (f : ΓPoint[n, X.rvArity] → ΓPoint[n, s])
    (hf : MP S (GraphOn (fromSorted X.carrier) f)) (j : Fin Y.rvArity)
    (hj : ∀ p ∈ fromSorted Y.carrier, p.2 j ≠ 0)
    {p : ΓPoint[n + k, X.rvArity + Y.rvArity]}
    (hp : p ∈ fromSorted (gammaCarriedObj X Y f hf j hj).carrier) :
    MuGammaVFObject.formExt (gammaCarriedObj X Y f hf j hj) p =
      MuGammaVFObject.formExt X (productLeft p) * sv ((productRight p).2 j) := by
  let q := productLeft p
  have h₀ : MuGammaVFObject.formExt X q = (X.form ⟨mixedPoint q.1 q.2, hp.1⟩ : Γ₀) :=
    gammaFormExt_eq X (mixedPoint q.1 q.2) hp.1
  have h₁ := gammaFormExt_eq (gammaCarriedObj X Y f hf j hj) (mixedPoint p.1 p.2) hp
  change MuGammaVFObject.formExt (gammaCarriedObj X Y f hf j hj) p =
    ((X.form ⟨mixedPoint q.1 q.2, hp.1⟩ *
      signedLabel O hO.out ((productRight p).2 j) : SignedValueGroup O) : Γ₀) at h₁
  change _ = MuGammaVFObject.formExt X q * _
  have hn : (productRight p).2 j ≠ 0 := hj _ hp.2
  rw [h₁, h₀, WithZero.coe_mul, signedLabel_coe O hO.out hn]

private theorem gammaCarriedObj_proper {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {k s : ℕ} (X : MuGammaVFObject M₀ S n)
    (Y : MuVFObject M₀ S (n + k)) (f : ΓPoint[n, X.rvArity] → ΓPoint[n, s])
    (hf : MP S (GraphOn (fromSorted X.carrier) f))
    (j : Fin Y.rvArity) (hj : ∀ p ∈ fromSorted Y.carrier, p.2 j ≠ 0)
    (hX : MuGammaVFObject.IsProperInvariantObject X) (hY : IsProperInvariant O (fromSorted Y.carrier))
    (hc : ∀ t u, ContinuousOn (fiberMap f t) (fiberDom (fromSorted X.carrier) f t u))
    (hcov : IsProperCovariant (L := L) O P (fromSorted X.carrier) f) :
    MuGammaVFObject.IsProperInvariantObject (gammaCarriedObj X Y f hf j hj) := by
  refine ⟨carriedSet_proper I hX.1 hY hf (MixedPred.of_set Y.definable) hc hcov, ?_, ?_⟩
  · obtain ⟨γ, hγ, hX⟩ := hX.2.1
    refine ⟨γ, hγ, fun p hp a ha hq => ?_⟩
    rw [gammaCarriedObj_form X Y f hf j hj hp, gammaCarriedObj_form X Y f hf j hj hq]
    exact congrArg (· * sv ((productRight p).2 j))
      (hX _ hp.1 _ (fun i => ha (Fin.castAdd k i)) hq.1)
  · obtain ⟨α, ha⟩ := hX.2.2
    obtain ⟨δ, hδ, hδb⟩ := (isDoublyBoundedRV_iff _).mp hY.doublyBounded
    refine ⟨α + Additive.ofMul (Units.mk0 δ hδ)⁻¹, fun x => ?_⟩
    let p := (x.val .vf, x.val .rv)
    have hv := hδb (productRight p).2 ⟨carriedPoint f p, x.property.2, rfl⟩ j
    have hn := hj (carriedPoint f p) x.property.2
    have he := signedLabel_snd hn
    have hb : |Additive.ofMul (signedLabel O hO.out ((productRight p).2 j)).2| ≤
        Additive.ofMul (Units.mk0 δ hδ)⁻¹ := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · change δ ≤ (((signedLabel O hO.out ((productRight p).2 j)).2 : O.ValueGroupˣ) : O.ValueGroup)
        exact he ▸ hv.1
      · change (((signedLabel O hO.out ((productRight p).2 j)).2 : O.ValueGroupˣ) : O.ValueGroup) ≤ δ⁻¹
        exact he ▸ hv.2
    let q := productLeft p
    exact (abs_add_le _ _).trans (add_le_add (ha ⟨mixedPoint q.1 q.2, x.property.1⟩) hb)

private def gammaCarriedStep {F : OrderedFieldTerms L} {k : ℕ} (cov : CovarianceInputs (L := L) O P F) (I : MuVFInputs S)
    {X U : MuGammaVFObject M₀ S n} {w : ℕ} (f : GammaDiamondStep X U)
    (Y : MuVFObject M₀ S (n + k)) (g : ΓPoint[n, U.rvArity] → ΓPoint[n, w])
    (hg : MixedPred S (GraphOn (fromSorted U.carrier) g))
    (hgf : MixedPred S (GraphOn (fromSorted X.carrier) (g ∘ f.map)))
    (j : Fin Y.rvArity) (hj : ∀ p ∈ fromSorted Y.carrier, p.2 j ≠ 0)
    (hX : IsProperInvariant O (fromSorted (gammaCarriedObj X Y (g ∘ f.map) hgf j hj).carrier))
    (hU : IsProperInvariant O (fromSorted (gammaCarriedObj U Y g hg j hj).carrier)) :
    GammaDiamondStep (gammaCarriedObj X Y (g ∘ f.map) hgf j hj) (gammaCarriedObj U Y g hg j hj) := by
  let C := gammaCarriedObj X Y (g ∘ f.map) hgf j hj
  let D := gammaCarriedObj U Y g hg j hj
  let M : ΓPoint[n + k, C.rvArity] → ΓPoint[n + k, D.rvArity] := passiveMap f.map
  let A := pointProduct (fromSorted X.carrier) (univ : Set ΓPoint[k, Y.rvArity])
  have hCA : fromSorted C.carrier ⊆ A := fun _ h => ⟨h.1, mem_univ _⟩
  have hi : InjOn M A := pointProductMap_injOn f.injOn (injOn_id _)
  have hfU : BijOn f.map (fromSorted X.carrier) (fromSorted U.carrier) :=
    f.image ▸ f.injOn.bijOn_image
  have hto : MapsTo M (fromSorted C.carrier) (fromSorted D.carrier) := by
    intro p hp
    change productLeft (M p) ∈ fromSorted U.carrier ∧
      carriedPoint g (M p) ∈ fromSorted Y.carrier
    rw [show M = passiveMap f.map from rfl, passiveMap_left, carriedPoint_passiveMap]
    exact ⟨hfU.mapsTo hp.1, hp.2⟩
  have himg : M '' fromSorted C.carrier = fromSorted D.carrier := by
    refine subset_antisymm (image_subset_iff.mpr hto) ?_
    intro p hp
    obtain ⟨x, hx, he⟩ := hfU.surjOn hp.1
    change f.map x = productLeft p at he
    let q := productJoin x (productRight p)
    have hpq : M q = p := by
      change productJoin (f.map (productLeft q)) (productRight q) = p
      rw [show productLeft q = x from productLeft_join _ _,
        show productRight q = productRight p from productRight_join _ _, he, productJoin_eta]
    refine ⟨q, ⟨productLeft_join x (productRight p) ▸ hx, ?_⟩, hpq⟩
    have h : carriedPoint g (M q) ∈ fromSorted Y.carrier := hpq.symm ▸ hp.2
    rw [show M = passiveMap f.map from rfl, carriedPoint_passiveMap] at h
    exact h
  have hG₀ : MixedPred S (GraphOn A M) := pointProductMap_graph f.graph idGraph_definable
  have hG : MixedPred S (GraphOn (fromSorted C.carrier) M) := by
    refine (((MixedPred.of_set C.definable).comap Sum.inl Sum.inl).and hG₀).congr fun _ _ =>
      ⟨fun ⟨h, _, he⟩ => ⟨h, he⟩, fun ⟨h, he⟩ => ⟨h, hCA h, he⟩⟩
  have hc₀ : ∀ t u, ContinuousOn (fiberMap M t) (fiberDom A M t u) :=
    pointProductMap_cont f.cont (fun _ _ => continuous_id.continuousOn)
  have hd t u : fiberDom (fromSorted C.carrier) M t u =
      fiberDom A M t u ∩ vfFiber (fromSorted C.carrier) t :=
    Set.ext fun _ => ⟨fun h => ⟨⟨hCA h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have hr t u : fiberRan (fromSorted C.carrier) M t u =
      fiberRan A M t u ∩ vfFiber (fromSorted D.carrier) u := by
    ext b
    constructor
    · rintro ⟨a, ha, hab⟩
      have h : M (a, t) = (b, u) := Prod.ext hab ha.2
      exact ⟨⟨a, ⟨hCA ha.1, ha.2⟩, hab⟩, show (b, u) ∈ fromSorted D.carrier from h ▸ hto ha.1⟩
    · rintro ⟨⟨a, ha, hab⟩, hD⟩
      have h : M (a, t) = (b, u) := Prod.ext hab ha.2
      obtain ⟨p, hp, he⟩ := himg.symm.subset hD
      have hap := hi ha.1 (hCA hp) (h.trans he.symm)
      exact ⟨a, ⟨hap.symm ▸ hp, ha.2⟩, hab⟩
  have hd₀ t u : IsOpen (fiberDom A M t u) := by
    unfold A M passiveMap
    rw [pointProductMap_fiberDom]
    exact ((diamond_fibers_clopen cov f.covariant _ _).1.isOpen.preimage
      (continuous_pi fun _ => continuous_apply _)).inter
      ((idFiber_open _ _).preimage (continuous_pi fun _ => continuous_apply _))
  have hr₀ t u : IsOpen (fiberRan A M t u) := by
    unfold A M passiveMap
    rw [pointProductMap_fiberRan]
    exact ((diamond_fibers_clopen cov f.covariant _ _).2.isOpen.preimage
      (continuous_pi fun _ => continuous_apply _)).inter
      ((show IsOpen (fiberRan (univ : Set ΓPoint[k, Y.rvArity]) id _ _) by
        change IsOpen (id '' fiberDom (univ : Set ΓPoint[k, Y.rvArity]) id _ _)
        rw [image_id]
        exact idFiber_open _ _).preimage (continuous_pi fun _ => continuous_apply _))
  have hc t u : ContinuousOn (fiberMap M t) (fiberDom (fromSorted C.carrier) M t u) :=
    (hc₀ t u).mono fun _ h => ⟨hCA h.1, h.2⟩
  have hunary : IsUnaryStepOn (fromSorted C.carrier) M := by
    have h := pointProductMap_unaryLeft (B := (univ : Set ΓPoint[k, Y.rvArity]))
      f.unary (show FieldFixedOn _ id from fun _ _ => rfl)
    rcases h with ⟨i, h⟩ | h
    · exact Or.inl ⟨i, fun _ hx => h _ (hCA hx)⟩
    · exact Or.inr fun _ hx => h _ (hCA hx)
  refine ⟨M, hunary, hi.mono hCA, himg, hG, hc, ?_, ?_⟩
  · obtain ⟨M', hM', _, hMdef⟩ := gammaDiamond_total_map cov.section2.terms hG
    apply diamond_covariant_of_eqOn hM'
    refine isProperCovariant_of_bijective cov (MixedPred.toTop (MixedPred.of_set C.definable))
      hMdef hX hU (hM'.image_eq.trans himg) ((hi.mono hCA).congr hM'.symm)
      (fun t u => ?_) (fun t u => ?_) (fun t u => ?_)
    · obtain ⟨he, hh, _⟩ := diamond_fiber_eqOn hM' t u
      exact he ▸ (hc t u).congr hh
    · rw [(diamond_fiber_eqOn hM' t u).1, hd]
      exact (hd₀ t u).inter (properFiber_clopen cov hX _).isOpen
    · rw [(diamond_fiber_eqOn hM' t u).2.2, hr]
      exact (hr₀ t u).inter (properFiber_clopen cov hU _).isOpen
  · obtain ⟨N, hN, hNk, hJ⟩ := diamond_regular_jacobian I (signedValuation O hO.out) X.definable U.definable
      f.injOn f.image f.graph f.jacobian
    let Z : MixedSet O k Y.rvArity := univ
    have hZ : SortedDefinableOver M₀ S.carrier Z := by
      simpa [Z] using (sortedDefinableOver_empty (S := S) (k := k) (r := Y.rvArity)).compl
    refine ⟨mixedProd N Z, mixedProd_definable hN hZ,
      vfDimLT_mixedProd_left Z hNk, fun p hp hpN J hJp => ?_⟩
    let q : ΓPoint[n + k, C.rvArity] := (p .vf, p .rv)
    have hq : q ∈ fromSorted C.carrier := (mem_fromSorted_iff p).mp hp
    have hp₀ : mixedLeft p ∈ X.carrier := by
      have hm : mixedPoint (productLeft q).1 (productLeft q).2 ∈ X.carrier := hq.1
      rwa [productLeft_mixedPoint, show mixedPoint q.1 q.2 = p from mixedPoint_eta p] at hm
    obtain ⟨J₀, _, hJ₀, hweight⟩ := hJ ⟨mixedLeft p, hp₀⟩
      (fun hp₀N => hpN ⟨hp₀N, mem_univ _⟩)
    have hId : HasVFJacobianAt (fun x => x) (p .vf ∘ Fin.natAdd n) (1 : K) := by
      simpa using hasVFJacobianAt_perm (1 : Equiv.Perm (Fin k)) (p .vf ∘ Fin.natAdd n)
    change HasVFJacobianAt (fun a => (f.map (a, p .rv ∘ Fin.castAdd Y.rvArity)).1)
      (p .vf ∘ Fin.castAdd k) J₀ at hJ₀
    have he := hasVFJacobianAt_combine hJ₀ hId
    rw [mul_one, combine_eta] at he
    have he' : HasVFJacobianAt (fun a => (M (a, p .rv)).1) (p .vf) J₀ := he
    rw [hasVFJacobianAt_unique hJp he', gammaCarriedObj_form X Y _ hgf j hj hq,
      gammaCarriedObj_form U Y g hg j hj (hto hq), show M = passiveMap f.map from rfl,
      passiveMap_left, passiveMap_right]
    change MuGammaVFObject.formExt X ((mixedLeft p) .vf, (mixedLeft p) .rv) * _ = _
    rw [hweight]
    have hleft : ((mixedLeft p) .vf, (mixedLeft p) .rv) = productLeft q := rfl
    rw [hleft]
    exact mul_right_comm (G := Γ₀) _ _ _

private abbrev gammaCarry {F : OrderedFieldTerms L} {k : ℕ} (cov : CovarianceInputs (L := L) O P F)
    {X U : MuGammaVFObject M₀ S n} {f} (p : GammaDiamondChain X U f)
    (Y : MuVFObject M₀ S (n + k)) (hY : IsProperInvariant O (fromSorted Y.carrier))
    (j : Fin Y.rvArity) (hj : ∀ p ∈ fromSorted Y.carrier, p.2 j ≠ 0) :
    (muGammaVFDiamond S).Obj (n + k) :=
  let h := gammaDiamondChain_geometry cov p
  ⟨gammaCarriedObj X Y f h.1 j hj, gammaCarriedObj_proper cov X Y f h.1 j hj
    (gammaDiamondChain_source_proper p) hY h.2.1 h.2.2⟩

private theorem gammaCarry_cls_eq {F : OrderedFieldTerms L} {k : ℕ} (cov : CovarianceInputs (L := L) O P F) (I : MuVFInputs S)
    {X U : MuGammaVFObject M₀ S n} {f} (p : GammaDiamondChain X U f)
    (Y : MuVFObject M₀ S (n + k)) (hY : IsProperInvariant O (fromSorted Y.carrier))
    (j : Fin Y.rvArity) (hj : ∀ p ∈ fromSorted Y.carrier, p.2 j ≠ 0) :
    (muGammaVFDiamond S).cls (gammaCarry cov p Y hY j hj) =
      (muGammaVFDiamond S).cls (gammaCarry cov (.refl U (gammaDiamondChain_target_proper p)) Y hY j hj) := by
  induction p with
  | refl => rfl
  | @cons X Z U g hX f q ih =>
    refine (GradedScissors.cls_eq_of_iso (C := muGammaVFDiamond S) ?_).trans ih
    exact ⟨gammaCarriedStep cov I f Y g (gammaDiamondChain_geometry cov q).1
      (gammaDiamondChain_geometry cov (.cons hX f q)).1 j hj
      (gammaCarry cov (.cons hX f q) Y hY j hj).2.1 (gammaCarry cov q Y hY j hj).2.1⟩

include H cov Γ in
private theorem gammaSharpDiamond_cls_eq_of_change (φ : ΓBij S B A) (σ : ΓWeight S B)
    (hd : IsDiamondChangeGamma φ σ) (R : ΓDRep S A) (J : Finset (Fin R.m))
    (hU : MuGammaVFObject.IsProperInvariantObject
      ((R.toDefFnGammaRep.jacobianTransform φ σ).patternPair J).sharp) :
    (muGammaVFDiamond S).cls ⟨((R.toDefFnGammaRep.jacobianTransform φ σ).patternPair J).sharp, hU⟩ =
      (muGammaVFDiamond S).cls ⟨(R.toDefFnGammaRep.patternPair J).sharp, R.proper J⟩ := by
  obtain ⟨f, hf⟩ := hd
  let k := J.card
  let m := k + R.l
  let U := (R.toDefFnGammaRep.jacobianTransform φ σ).patternPair J
  let V := R.toDefFnGammaRep.patternPair J
  obtain ⟨w, hw, hgw, hpw⟩ := V.exists_proper_form H cov Γ (R.proper J)
  let Q₀ := R.toDefFnGammaRep.unitForm.patternPair J
  have hgw' : SortedDefinableOver M₀ S.carrier {a | mixedTuple a ∈ formGraph w '' Q₀.carrier} := by
    refine MixedPred.to_set (Q := fun v t => (v, t) ∈ formGraph w '' Q₀.carrier)
      ((hgw.comap id (Sum.elim Fin.castSucc fun _ => Fin.last m)).congr fun v t => ?_)
    change ((v, Fin.init t) ∈ Q₀.carrier ∧ t (Fin.last m) = w (v, Fin.init t)) ↔
      (v, t) ∈ formGraph w '' Q₀.carrier
    constructor
    · rintro ⟨hv, he⟩
      refine ⟨(v, Fin.init t), hv, Prod.ext rfl ?_⟩
      change Fin.snoc (Fin.init t) (w (v, Fin.init t)) = t
      exact (congrArg (Fin.snoc (Fin.init t)) he.symm).trans (Fin.snoc_init_self t)
    · rintro ⟨⟨v', s⟩, hs, he⟩
      have hv : v' = v := congrArg Prod.fst he
      subst v'
      change (Fin m → RV0 O) at s
      change (Fin (m + 1) → RV0 O) at t
      have ht : Fin.snoc (α := fun _ : Fin (m + 1) => RV0 O) s (w (v, s)) = t :=
        congrArg Prod.snd he
      have hi : Fin.init t = s := by
        have hi' := congrArg (fun z : Fin (m + 1) → RV0 O => Fin.init z) ht
        exact hi'.symm.trans
          (Fin.init_snoc (α := fun _ : Fin (m + 1) => RV0 O) (w (v, s)) s)
      exact ⟨hi.symm ▸ hs, (congrFun ht (Fin.last m)).symm.trans
        ((Fin.snoc_last (α := fun _ => RV0 O) _ _).trans (congrArg (fun z => w (v, z)) hi.symm))⟩
  let Q : ContractionPair S n m k := { Q₀ with form := w, nonzero := fun p hp => (hw p hp).1, graph := hgw' }
  let Y := Q.sharp
  let j := Fin.last m
  have hY := Q.sharp_isProperInvariantObject cov (hpw.isProperInvariant_formGraph cov)
  have hj : ∀ p ∈ fromSorted Y.carrier, p.2 j ≠ 0 := fun p hp => Y.form_ne_zero ⟨mixedPoint p.1 p.2, hp⟩
  let target := GammaDiamondChain.refl φ.targetWeight.object (gammaDiamondChain_target_proper f.chain)
  let X := gammaCarry cov f.chain Y hY.1 j hj
  let Z := gammaCarry cov target Y hY.1 j hj
  let e : Fin m → Fin (0 + (m + 1)) := Fin.natAdd 0 ∘ Fin.castSucc
  let tail (t : Fin (0 + (m + 1)) → RV0 O) := t ∘ Fin.natAdd 0
  let src (a : Fin (n + k) → K) := a ∘ Fin.castAdd k
  have hc (a : Fin (n + k) → K) (t : Fin X.1.rvArity → RV0 O) :
      (a, t) ∈ fromSorted X.1.carrier ↔
        U.sharpPred a (Fin.init (tail t)) ∧ (tail t) j = w (φ.map (src a), Fin.init (tail t)) := by
    change (src a ∈ B ∧ (combine (f.map (src a, t ∘ Fin.castAdd (m + 1))).1
      (a ∘ Fin.natAdd n), tail t) ∈ fromSorted Y.carrier) ↔ _
    by_cases hb : src a ∈ B
    · have he : (f.map (src a, t ∘ Fin.castAdd (m + 1))).1 = φ.map (src a) := by
        have ht : t ∘ Fin.castAdd (m + 1) = (Fin.elim0 : Fin 0 → RV0 O) := funext fun i => i.elim0
        exact ht.symm ▸ hf _ hb
      rw [he, ContractionPair.mem_sharp_change Q, combine_comp_castAdd]
      change (src a ∈ B ∧ (φ.map (src a), Fin.init (tail t)) ∈ V.carrier ∧
        (∀ i : Fin k, rv O (combine (φ.map (src a)) (a ∘ Fin.natAdd n) (Fin.natAdd n i)) =
          Fin.init (tail t) (Fin.castAdd R.l i)) ∧ (tail t) j = w (φ.map (src a), Fin.init (tail t))) ↔ _
      simp only [combine_natAdd, Function.comp_apply]
      constructor
      · rintro ⟨hB, ⟨hV, hn⟩, hl, hw⟩
        exact ⟨⟨⟨⟨hB, hV⟩, hn⟩, funext hl⟩, hw⟩
      · rintro ⟨⟨⟨⟨hB, hV⟩, hn⟩, hl⟩, hw⟩
        exact ⟨hB, ⟨hV, hn⟩, congrFun hl, hw⟩
    · constructor
      · intro h
        exact (hb h.1).elim
      · intro h
        exact (hb h.1.1.1.1).elim
  have hd' (a : Fin (n + k) → K) (t : Fin Z.1.rvArity → RV0 O) :
      (a, t) ∈ fromSorted Z.1.carrier ↔
        V.sharpPred a (Fin.init (tail t)) ∧ (tail t) j = w (src a, Fin.init (tail t)) := by
    change (src a ∈ A ∧ (combine (src a) (a ∘ Fin.natAdd n), tail t) ∈ fromSorted Y.carrier) ↔ _
    rw [combine_eta, ContractionPair.mem_sharp_change Q]
    constructor
    · rintro ⟨_, h, hh, hs⟩
      exact ⟨⟨h, funext hh⟩, hs⟩
    · rintro ⟨⟨h, hh⟩, hs⟩
      exact ⟨V.subset _ h, h, congrFun hh, hs⟩
  have hx : BijOn (retainTags e) (fromSorted X.1.carrier) (fromSorted U.sharp.carrier) := by
    refine ⟨fun p hp => ((hc p.1 p.2).mp hp).1, ?_, ?_⟩
    · rintro ⟨a, t⟩ ht ⟨b, u⟩ hu he
      have hab : a = b := congrArg Prod.fst he
      subst b
      have hi : Fin.init (tail t) = Fin.init (tail u) := congrArg Prod.snd he
      have hl : tail t j = tail u j := ((hc a t).mp ht).2.trans (hi ▸ ((hc a u).mp hu).2).symm
      have htail : tail t = tail u := by rw [← Fin.snoc_init_self (tail t), ← Fin.snoc_init_self (tail u), hi, hl]
      exact Prod.ext rfl (funext fun i => Fin.addCases (fun j : Fin 0 => j.elim0) (congrFun htail) i)
    · rintro ⟨a, t⟩ ht
      let u := combine (Fin.elim0 : Fin 0 → RV0 O) (Fin.snoc t (w (φ.map (src a), t)))
      have hu : tail u = Fin.snoc t (w (φ.map (src a), t)) := combine_comp_natAdd _ _
      have hi : Fin.init (tail u) = t := hu ▸ Fin.init_snoc _ _
      exact ⟨(a, u), (hc a u).mpr ⟨hi.symm ▸ ht, by rw [hi, hu, Fin.snoc_last]⟩, Prod.ext rfl hi⟩
  have hz : BijOn (retainTags e) (fromSorted Z.1.carrier) (fromSorted V.sharp.carrier) := by
    refine ⟨fun p hp => ((hd' p.1 p.2).mp hp).1, ?_, ?_⟩
    · rintro ⟨a, t⟩ ht ⟨b, u⟩ hu he
      have hab : a = b := congrArg Prod.fst he
      subst b
      have hi : Fin.init (tail t) = Fin.init (tail u) := congrArg Prod.snd he
      have hl : tail t j = tail u j := ((hd' a t).mp ht).2.trans (hi ▸ ((hd' a u).mp hu).2).symm
      have htail : tail t = tail u := by rw [← Fin.snoc_init_self (tail t), ← Fin.snoc_init_self (tail u), hi, hl]
      exact Prod.ext rfl (funext fun i => Fin.addCases (fun j : Fin 0 => j.elim0) (congrFun htail) i)
    · rintro ⟨a, t⟩ ht
      let u := combine (Fin.elim0 : Fin 0 → RV0 O) (Fin.snoc t (w (src a, t)))
      have hu : tail u = Fin.snoc t (w (src a, t)) := combine_comp_natAdd _ _
      have hi : Fin.init (tail u) = t := hu ▸ Fin.init_snoc _ _
      exact ⟨(a, u), (hd' a u).mpr ⟨hi.symm ▸ ht, by rw [hi, hu, Fin.snoc_last]⟩, Prod.ext rfl hi⟩
  have hsrc : (muGammaVFDiamond S).cls X = (muGammaVFDiamond S).cls ⟨U.sharp, hU⟩ := by
    apply gammaSharpDiamond_cls_eq_of_tag X.2 hU cov e hx
    intro p hp
    have hb : src p.1 ∈ B := hp.1
    have hx' := ((hc p.1 p.2).mp hp).1.1
    let a : V.carrier := ⟨(φ.map (src p.1), Fin.init (tail p.2)), ⟨hx'.1.2, hx'.2⟩⟩
    have hω : sv (w a.val) = V.form a := (hw a.val a.property).2
    have hσ' : MuGammaVFObject.formExt σ.object (productLeft p) = σ.val (src p.1) :=
      (gammaFormExt_eq σ.object (mixedPoint (productLeft p).1 (productLeft p).2) hp.1).trans (WithZero.coe_unzero _)
    change MuGammaVFObject.formExt X.1 p = MuGammaVFObject.formExt U.sharp (retainTags e p)
    calc
      _ = σ.val (src p.1) * sv ((tail p.2) j) :=
        (gammaCarriedObj_form σ.object Y f.map (gammaDiamondChain_geometry cov f.chain).1 j hj hp).trans
          (congrArg (· * sv ((tail p.2) j)) hσ')
      _ = V.form a * σ.val (src p.1) :=
        (mul_comm _ _).trans (congrArg (· * σ.val (src p.1))
          ((congrArg sv ((hc p.1 p.2).mp hp).2).trans hω))
      _ = _ := (gammaSharpForm_of_mem U _ (hx.mapsTo hp)).symm
  have htgt : (muGammaVFDiamond S).cls Z = (muGammaVFDiamond S).cls ⟨V.sharp, R.proper J⟩ := by
    apply gammaSharpDiamond_cls_eq_of_tag Z.2 (R.proper J) cov e hz
    intro p hp
    have hz' := ((hd' p.1 p.2).mp hp).1.1
    let a : V.carrier := ⟨(src p.1, Fin.init (tail p.2)), hz'⟩
    have hω : sv (w a.val) = V.form a := (hw a.val a.property).2
    have hσ' : MuGammaVFObject.formExt φ.targetWeight.object (productLeft p) = 1 :=
      (gammaFormExt_eq φ.targetWeight.object (mixedPoint (productLeft p).1 (productLeft p).2) hp.1).trans
        (WithZero.coe_unzero (φ.targetWeight.nonzero (src p.1) hp.1))
    change MuGammaVFObject.formExt Z.1 p = MuGammaVFObject.formExt V.sharp (retainTags e p)
    calc
      _ = 1 * sv ((tail p.2) j) :=
        (gammaCarriedObj_form φ.targetWeight.object Y id (gammaDiamondChain_geometry cov target).1 j hj hp).trans
          (congrArg (· * sv ((tail p.2) j)) hσ')
      _ = V.form a := (one_mul _).trans ((congrArg sv ((hd' p.1 p.2).mp hp).2).trans hω)
      _ = _ := (gammaSharpForm_of_mem V _ (hz.mapsTo hp)).symm
  exact hsrc.symm.trans ((gammaCarry_cls_eq cov H.dim f.chain Y hY.1 j hj).trans htgt)

/-- Theorem 5.34, proper. -/
theorem theorem_5_34_gamma_diamond (φ : ΓBij S B A) (σ : ΓWeight S B)
    (hd : IsDiamondChangeGamma φ σ) (f : ΓDFn S A) :
    integralOnGammaDiamond H fibers cov Γ f =
      integralOnGammaDiamond H fibers cov Γ (jacobianPushGammaDiamond H fibers cov φ σ hd f) := by
  refine Quotient.inductionOn f fun R => ?_
  let T := R.jacobianTransform H fibers cov φ σ hd
  change R.integral H fibers cov Γ = T.integral H fibers cov Γ
  unfold DefFnGammaDiamondRep.integral DefFnGammaDiamondRep.liftClass
  congr 1
  apply Finset.sum_congr rfl
  intro J _
  symm
  exact gammaSharpDiamond_cls_eq_of_change H cov Γ φ σ hd R J (T.proper J)

end IntegrationTCVF.Section5

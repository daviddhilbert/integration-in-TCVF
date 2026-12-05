module

public import TCVFSection5.IntegralsGammaRepresentatives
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
import all TCVFSection5.Lemma516Unary
import all TCVFSection5.Lemma516PathOutputs
import all TCVFSection5.Lemma516PathSchemes
import all TCVFSection5.IntegralsLinear
import all TCVFSection4.DiamondSquare

/-!
Signed integration on representatives and compatibility with forgetting RV forms.
The fiber and integral comparisons use change of parameter base and proper RV lifts.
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

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)
  (Γ : GammaLiftInputs S)

local notation "regs" => (fun a =>
  RVAlgebraInputs.toRVRegularityInputs (IntegrationBaseInputs.rv (fibers a)))

include H fibers cov Γ in
theorem gammaMeasure_toGamma {k : ℕ} (U : MuVFObject M₀ S k) :
    (theorem_5_28_gamma H fibers cov Γ).choose ((muGammaVF S).cls (MuVFObject.toGamma U)) =
      ispQuotientToGamma S ((theorem_5_28_graded H fibers cov).choose ((muVF S).cls U)) := by
  let C := muVF S
  let G := muGammaVF S
  obtain ⟨x, hx⟩ := muLiftLevel_surjective H k (C.lpcls U)
  obtain ⟨V, rfl⟩ := rvLpcls_surjective H k x
  rw [muLiftLevel_lpcls] at hx
  have hg := congrArg (muVFToGammaLevel O L P S k) hx
  change muVFToGammaLevel O L P S k ((muVFLevels O L P S).lpcls (MuRVObject.lift V)) =
    muVFToGammaLevel O L P S k ((muVFLevels O L P S).lpcls U) at hg
  rw [muVFToGammaLevel_lpcls, muVFToGammaLevel_lpcls] at hg
  have hl := congrArg (fun X : G.Obj k => G.lpcls X) (MuRVObject.lift_toGamma V)
  have hg := hl.symm.trans hg
  change G.lpcls (MuGammaRVObject.lift V.toGamma) = G.lpcls (MuVFObject.toGamma U) at hg
  have he : G.cls (MuGammaRVObject.lift V.toGamma) = G.cls (MuVFObject.toGamma U) :=
    (G.levelPlusToSemiring_lpcls _).symm.trans
      ((congrArg (G.levelPlusToSemiring k) hg).trans (G.levelPlusToSemiring_lpcls _))
  have hf : C.cls (MuRVObject.lift V) = C.cls U :=
    (C.levelPlusToSemiring_lpcls _).symm.trans
      ((congrArg (C.levelPlusToSemiring k) hx).trans (C.levelPlusToSemiring_lpcls _))
  rw [← he, ← hf, (theorem_5_28_gamma H fibers cov Γ).choose_spec V.toGamma,
    (theorem_5_28_graded H fibers cov).choose_spec V]
  exact (ispQuotientToGamma_cls V).symm

include H fibers cov Γ in
theorem gammaMeasureDb_toGamma {k : ℕ} (U : (muVFDiamond S).Obj k) :
    (theorem_5_28_gamma_db H fibers cov Γ).choose ((muGammaVFDiamond S).cls (diamondToGammaObj cov U)) =
      ispDbQuotientToGamma S ((theorem_5_28_db_graded H fibers cov).choose ((muVFDiamond S).cls U)) := by
  let C := muVFDiamond S
  let G := muGammaVFDiamond S
  obtain ⟨x, hx⟩ := muDbLiftLevel_surjective H cov k (C.lpcls U)
  obtain ⟨V, rfl⟩ := dbLpcls_surjective H k x
  rw [muDbLiftLevel_lpcls] at hx
  obtain ⟨W, hw, hg⟩ := diamondLiftRepresentative H cov Γ V
  let sq := remark_4_29_diamond cov H.dim H.prep H.lift H.rv.laws H.rv.tsmooth H.rv.section_
    H.rv.separate H.rv.rdi Γ k
  let forget := sq.choose_spec.choose_spec.choose_spec.choose
  have hforget (X : C.Obj k) : forget (C.lpcls X) = G.lpcls (diamondToGammaObj cov X) := by
    obtain ⟨_, he⟩ := sq.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1 X
    exact he
  have he := hw.symm.trans hx
  have hg' := (hforget W).symm.trans ((congrArg forget he).trans (hforget U))
  have hΓ := hg.trans hg'
  change _ = G.lpcls (diamondToGammaObj cov U) at hΓ
  have hC := congrArg (C.levelPlusToSemiring k) hx
  have hG := congrArg (G.levelPlusToSemiring k) hΓ
  have hC := hC.trans (C.levelPlusToSemiring_lpcls U)
  have hG := hG.trans (G.levelPlusToSemiring_lpcls (diamondToGammaObj cov U))
  rw [← hG, ← hC, (theorem_5_28_gamma_db H fibers cov Γ).choose_spec (dbToGammaObj V),
    (theorem_5_28_db_graded H fibers cov).choose_spec V, ispDbQuotientToGamma_cls]

/-- Definition 5.31 on representatives. -/
@[expose] def DefFnGammaRep.integral (R : ΓRep S A) : ΓQ S :=
  (theorem_5_28_gamma H fibers cov Γ).choose R.liftClass

theorem DefFnRep.fiberClass_toGamma (R : DefFnRep S A) (a : Fin n → K) :
    R.toGamma.fiberClass a = muRVToGammaSemiring (baseAt S a)
      (∑ i : Fin (R.m + 1), (muRV M₀ (baseAt S a)).cls (R.fiberComponent a i)) := by
  simp only [DefFnGammaRep.fiberClass, map_sum, R.toGamma_fiberComponent]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [muRVToGammaSemiring, GradedScissors.semiringMap, GradedScissors.cls]

theorem DefFnRep.value_toGamma (R : DefFnRep S A) (a : Fin n → K) :
    R.toGamma.value a = ispQuotientToGamma (baseAt S a) (R.value a) := by
  unfold DefFnGammaRep.value DefFnRep.value
  exact congrArg (gammaIspRingCon (baseAt S a)).mk' (R.fiberClass_toGamma a)

theorem DefFnRep.integral_toGamma (R : DefFnRep S A) :
    R.toGamma.integral H fibers cov Γ = ispQuotientToGamma S (R.integral H fibers cov) := by
  simp only [DefFnGammaRep.integral, DefFnGammaRep.liftClass, DefFnRep.integral, DefFnRep.liftClass,
    map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  let Q := R.patternPair J
  let T := R.toGamma.patternPair J
  have hc : Q.carrier = T.carrier := rfl
  have hf (p) (hp : p ∈ Q.carrier) : sv (Q.form p) = T.form ⟨p, hc ▸ hp⟩ := by
    exact congrArg sv (R.patternPair_form_of_mem J p hp.1)
  rw [← GradedScissors.cls_eq_of_iso (C := muGammaVF S) (T.sharp_isomorphic_of_chart H.dim Q hc hf)]
  exact gammaMeasure_toGamma H fibers cov Γ Q.sharp

@[expose] def DefFnGammaDiamondRep.integral (R : ΓDRep S A) : ΓQdb S :=
  (theorem_5_28_gamma_db H fibers cov Γ).choose R.liftClass

theorem DefFnDiamondRep.integral_toGamma (R : DefFnDiamondRep S A) :
    (R.toGamma cov).integral H fibers cov Γ = ispDbQuotientToGamma S (R.integral H fibers cov) := by
  simp only [DefFnGammaDiamondRep.integral, DefFnGammaDiamondRep.liftClass,
    DefFnDiamondRep.integral, DefFnDiamondRep.liftClass, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  let Q := R.toDefFnRep.patternPair J
  let T := R.toDefFnRep.toGamma.patternPair J
  have hc : Q.carrier = T.carrier := rfl
  have hf (p) (hp : p ∈ Q.carrier) : sv (Q.form p) = T.form ⟨p, hc ▸ hp⟩ :=
    congrArg sv (R.toDefFnRep.patternPair_form_of_mem J p hp.1)
  have hQ := Q.sharp_isProperInvariantObject cov ((R.proper J).isProperInvariant_formGraph cov)
  have he := T.sharp_isomorphic_of_chart_diamond cov Q hc hf hQ ((R.toGamma cov).proper J)
  exact (congrArg (theorem_5_28_gamma_db H fibers cov Γ).choose
    (GradedScissors.cls_eq_of_iso (C := muGammaVFDiamond S) he).symm).trans
      (gammaMeasureDb_toGamma H fibers cov Γ ⟨Q.sharp, hQ⟩)

section BaseChange

variable {T : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  (h : ∀ s, S.carrier s ⊆ T.carrier s)

/-- View the same Γ object over a larger parameter base. -/
@[expose] def gammaBaseChangeObj {k : ℕ} (W : MuGammaRVObject M₀ S k) : MuGammaRVObject M₀ T k where
  toRVObject := { W.toRVObject with definable := W.definable.mono h, graph := W.graph.mono h }
  form := W.form
  form_graph := W.form_graph.mono h

@[expose] def gammaHomBaseChange {k : ℕ} {U V : FormedSet (O := O) k (SignedValueGroup O)}
    (f : FormedSet.GammaHom M₀ S U V) : FormedSet.GammaHom M₀ T U V where
  toEquiv := f.toEquiv
  definable := f.definable.mono h
  generic := by
    obtain ⟨B, hB, hdim, hf⟩ := f.generic
    exact ⟨B, hB.mono h, hdim, hf⟩
  everywhere := f.everywhere

theorem gammaBaseChangeObj_isomorphic {k : ℕ} {U V : MuGammaRVObject M₀ S k} (f : U.Isomorphic V) :
    (gammaBaseChangeObj h U).Isomorphic (gammaBaseChangeObj h V) :=
  f.elim fun f => ⟨gammaHomBaseChange h f⟩

@[expose] def muGammaRVBaseChange : (muGammaRV M₀ S).Semiring →+* (muGammaRV M₀ T).Semiring :=
  GradedScissors.semiringMap (muGammaRV M₀ S) (muGammaRV M₀ T)
    (gammaBaseChangeObj h) (gammaBaseChangeObj_isomorphic h) id id
    (by
      rintro k U V W ⟨A, B, hA, hB, hAU, hBU, hd, hu, hV, hW⟩
      exact ⟨A, B, hA.mono h, hB.mono h, hAU, hBU, hd, hu,
        gammaBaseChangeObj_isomorphic h hV, gammaBaseChangeObj_isomorphic h hW⟩)
    (by
      rintro k l U V W ⟨f⟩
      exact ⟨gammaHomBaseChange h f⟩)

theorem gammaIspRingCon_le_baseChange_ker :
    gammaIspRingCon S ≤ RingCon.ker ((gammaIspRingCon T).mk'.comp (muGammaRVBaseChange h)) := by
  letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspRingCon T)
  have hcomm : ((gammaIspRingCon T).mk'.comp (muGammaRVBaseChange h)).comp (muRVToGammaSemiring S) =
      ((ispQuotientToGamma T).comp (ispQuotientBaseChange h)).comp (ispRingCon S).mk' := by
    apply GradedScissors.semiringHom_ext (C := muRV M₀ S)
    intro k U
    change MuRVObject M₀ S k at U
    change (gammaIspRingCon T).mk' (muGammaRVBaseChange h (muRVToGammaSemiring S ((muRV M₀ S).cls U))) =
      ispQuotientToGamma T (ispQuotientBaseChange h ((ispRingCon S).mk' ((muRV M₀ S).cls U)))
    rw [ispQuotientBaseChange_cls, ispQuotientToGamma_cls]
    simp [muRVToGammaSemiring, muGammaRVBaseChange, GradedScissors.semiringMap,
      GradedScissors.cls, gammaBaseChangeObj, baseChangeObj, MuRVObject.toGamma]
  apply RingCon.ringConGen_le.mpr
  rintro _ _ ⟨a, b, hab, rfl, rfl⟩
  change (((gammaIspRingCon T).mk'.comp (muGammaRVBaseChange h)).comp (muRVToGammaSemiring S)) a =
    (((gammaIspRingCon T).mk'.comp (muGammaRVBaseChange h)).comp (muRVToGammaSemiring S)) b
  rw [hcomm]
  exact congrArg ((ispQuotientToGamma T).comp (ispQuotientBaseChange h)) ((ispRingCon S).eq.mpr hab)

@[expose] def gammaIspQuotientBaseChange : ΓQ S →+* ΓQ T :=
  (gammaIspRingCon S).lift _ (gammaIspRingCon_le_baseChange_ker h)

theorem gammaIspQuotientBaseChange_cls {k : ℕ} (U : MuGammaRVObject M₀ S k) :
    gammaIspQuotientBaseChange h ((gammaIspRingCon S).mk' ((muGammaRV M₀ S).cls U)) =
      (gammaIspRingCon T).mk' ((muGammaRV M₀ T).cls (gammaBaseChangeObj h U)) := by
  change (gammaIspRingCon T).mk' (muGammaRVBaseChange h ((muGammaRV M₀ S).cls U)) = _
  simp [muGammaRVBaseChange, GradedScissors.semiringMap, GradedScissors.cls]

theorem gammaIspQuotientBaseChange_toGamma (q : IspQuotient S) :
    gammaIspQuotientBaseChange h (ispQuotientToGamma S q) =
      ispQuotientToGamma T (ispQuotientBaseChange h q) := by
  letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspRingCon T)
  obtain ⟨x, rfl⟩ := (ispRingCon S).mk'_surjective q
  let f := (gammaIspQuotientBaseChange h).comp ((ispQuotientToGamma S).comp (ispRingCon S).mk')
  let g := (ispQuotientToGamma T).comp ((ispQuotientBaseChange h).comp (ispRingCon S).mk')
  suffices f = g from DFunLike.congr_fun this x
  apply GradedScissors.semiringHom_ext (C := muRV M₀ S)
  intro k U
  change MuRVObject M₀ S k at U
  change gammaIspQuotientBaseChange h (ispQuotientToGamma S ((ispRingCon S).mk' ((muRV M₀ S).cls U))) =
    ispQuotientToGamma T (ispQuotientBaseChange h ((ispRingCon S).mk' ((muRV M₀ S).cls U)))
  rw [ispQuotientToGamma_cls, ispQuotientBaseChange_cls, ispQuotientToGamma_cls,
    gammaIspQuotientBaseChange_cls]
  rfl

/-- Extend the parameter base of a doubly bounded Γ form. -/
@[expose] def gammaDbBaseChangeObj {k : ℕ} (U : (muGammaRVdb M₀ S).Obj k) :
    (muGammaRVdb M₀ T).Obj k := ⟨gammaBaseChangeObj h U.1, U.2⟩

@[expose] def muGammaRVdbBaseChange : (muGammaRVdb M₀ S).Semiring →+* (muGammaRVdb M₀ T).Semiring :=
  GradedScissors.semiringMap (muGammaRVdb M₀ S) (muGammaRVdb M₀ T)
    (gammaDbBaseChangeObj h) (gammaBaseChangeObj_isomorphic h) id id
    (by
      rintro k U V W ⟨A, B, hA, hB, hAU, hBU, hd, hu, hV, hW⟩
      exact ⟨A, B, hA.mono h, hB.mono h, hAU, hBU, hd, hu,
        gammaBaseChangeObj_isomorphic h hV, gammaBaseChangeObj_isomorphic h hW⟩)
    (by
      rintro k l U V W ⟨f⟩
      exact ⟨gammaHomBaseChange h f⟩)

theorem gammaIspDbRingCon_le_baseChange_ker :
    gammaIspDbRingCon S ≤ RingCon.ker ((gammaIspDbRingCon T).mk'.comp (muGammaRVdbBaseChange h)) := by
  letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon T)
  have hcomm : ((gammaIspDbRingCon T).mk'.comp (muGammaRVdbBaseChange h)).comp (muRVdbToGammaSemiring S) =
      ((ispDbQuotientToGamma T).comp (ispDbQuotientBaseChange h)).comp (ispDbRingCon S).mk' := by
    apply GradedScissors.semiringHom_ext (C := muRVdb M₀ S)
    intro k U
    simp only [RingHom.comp_apply, ispDbQuotientBaseChange_cls, ispDbQuotientToGamma_cls]
    simp [muRVdbToGammaSemiring, muGammaRVdbBaseChange, GradedScissors.semiringMap,
      GradedScissors.cls, gammaDbBaseChangeObj, gammaBaseChangeObj, dbToGammaObj,
      dbBaseChangeObj, baseChangeObj, MuRVObject.toGamma]
  apply RingCon.ringConGen_le.mpr
  rintro _ _ ⟨a, b, hab, rfl, rfl⟩
  change (((gammaIspDbRingCon T).mk'.comp (muGammaRVdbBaseChange h)).comp (muRVdbToGammaSemiring S)) a =
    (((gammaIspDbRingCon T).mk'.comp (muGammaRVdbBaseChange h)).comp (muRVdbToGammaSemiring S)) b
  rw [hcomm]
  exact congrArg ((ispDbQuotientToGamma T).comp (ispDbQuotientBaseChange h)) ((ispDbRingCon S).eq.mpr hab)

@[expose] def gammaIspDbQuotientBaseChange : ΓQdb S →+* ΓQdb T :=
  (gammaIspDbRingCon S).lift _ (gammaIspDbRingCon_le_baseChange_ker h)

theorem gammaIspDbQuotientBaseChange_cls {k : ℕ} (U : (muGammaRVdb M₀ S).Obj k) :
    gammaIspDbQuotientBaseChange h ((gammaIspDbRingCon S).mk' ((muGammaRVdb M₀ S).cls U)) =
      (gammaIspDbRingCon T).mk' ((muGammaRVdb M₀ T).cls (gammaDbBaseChangeObj h U)) := by
  change (gammaIspDbRingCon T).mk' (muGammaRVdbBaseChange h ((muGammaRVdb M₀ S).cls U)) = _
  simp [muGammaRVdbBaseChange, GradedScissors.semiringMap, GradedScissors.cls]

theorem gammaIspDbQuotientBaseChange_toGamma (q : (ispDbRingCon S).Quotient) :
    gammaIspDbQuotientBaseChange h (ispDbQuotientToGamma S q) =
      ispDbQuotientToGamma T (ispDbQuotientBaseChange h q) := by
  letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon T)
  obtain ⟨x, rfl⟩ := (ispDbRingCon S).mk'_surjective q
  let f := (gammaIspDbQuotientBaseChange h).comp ((ispDbQuotientToGamma S).comp (ispDbRingCon S).mk')
  let g := (ispDbQuotientToGamma T).comp ((ispDbQuotientBaseChange h).comp (ispDbRingCon S).mk')
  suffices f = g from DFunLike.congr_fun this x
  apply GradedScissors.semiringHom_ext (C := muRVdb M₀ S)
  intro k U
  simp only [f, g, RingHom.comp_apply, ispDbQuotientToGamma_cls, ispDbQuotientBaseChange_cls,
    gammaIspDbQuotientBaseChange_cls]
  rfl

end BaseChange

private theorem exists_named_point_same_invariant_fibers {ι : Type*} [Finite ι] {m : ι → ℕ}
    (G : ∀ i, Set ((Fin n → K) × (Fin (m i) → RV0 O)))
    (hG : ∀ i, MP S (fun v t => (v,t) ∈ G i))
    (hr : ∀ i, ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ t,
      IsInvariant O (fun _ => γ) (vfFiber (G i) t))
    {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    (a : Fin n → K) (pts : BaseVFPoints (L := L) (O := O) (P := P) (baseAt S a))
    {N : Set (Fin n → K)} (hN : MP S (R := Empty) (fun v _ => v ∈ N))
    (hsmall : VFDimLT (O := O) {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) |
      x .vf ∈ N} n) :
    ∃ b : Fin n → K, (∀ i, b i ∈ (baseAt S a).carrier .vf) ∧ b ∉ N ∧
      ∀ i t, (a,t) ∈ G i ↔ (b,t) ∈ G i := by
  letI orderTopologyNamedFibers : OrderTopology K := ⟨rfl⟩
  let C : Set (Fin n → K) := ⋂ i, {b | ∀ t, (a,t) ∈ G i ↔ (b,t) ∈ G i}
  have hC : IsOpen C := by
    apply isOpen_iInter_of_finite
    intro i
    obtain ⟨γ, hγ, hi⟩ := hr i
    apply IsInvariant.isOpen hO.out hc0 hc hγ
    exact isInvariant_iff.mpr fun b b' hb => forall_congr' fun t =>
      iff_congr Iff.rfl (isInvariant_iff.mp (hi t) b b' hb)
  have ha : a ∈ C := mem_iInter.mpr fun i t => Iff.rfl
  have hNint : interior N = ∅ := by
    let t : Fin 0 → RV0 O := Fin.elim0
    have h := IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT hsmall t
    have he : sortedFiber (mixedTuple '' {x : SortedAssignment (CanonicalSort O)
        (MixedVariables n (Fin 0)) | x .vf ∈ N}) t = N := by
      ext v
      change (v, t) ∈ mixedTuple '' _ ↔ v ∈ N
      refine ⟨?_, fun hv => ⟨mixedPoint v t, hv, rfl⟩⟩
      rintro ⟨u, hu, he⟩
      have huv : u .vf = v := congrArg Prod.fst he
      exact huv ▸ hu
    rwa [he] at h
  have hn : ∃ b ∈ C, b ∉ N := by
    by_contra! h
    have := interior_maximal h hC ha
    rw [hNint] at this
    exact this.elim
  have hN' : MP (baseAt S a) (R := Empty) (fun v _ => v ∈ N) :=
    SortedDefinableOver.mono hN (le_baseAt (S := S) a)
  exact exists_base_point pts (hN'.not.and (MixedPred.iInter fun i =>
    sameFiber_definable (hG i) a)) (by
      obtain ⟨b, hb, hbN⟩ := hn
      exact ⟨b, hbN, mem_iInter.mp hb⟩)

private def DefFnGammaRep.signedGraphFamily (Q : ΓRep S A) :
    Set ((Fin n → K) × ((Fin (Q.m + Q.l) ⊕ Fin 1) → RV0 O)) :=
  {p | ∃ h : (p.1,p.2 ∘ Sum.inl) ∈ Q.carrier, sv (p.2 (.inr 0)) = Q.form ⟨_, h⟩}

private theorem DefFnGammaRep.signedGraphFamily_radius (Q : ΓRep S A)
    (h : MuGammaVFObject.IsProperInvariantObject Q.sharp) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ t,
      IsInvariant O (fun _ => γ) (vfFiber Q.signedGraphFamily t) := by
  obtain ⟨α, hα, hA⟩ := (Q.properCarrier_of_sharp h).radius
  obtain ⟨δ, hδ, hF⟩ := (Q.properForm_of_sharp h).1
  have hmin := (lt_min (zero_lt_iff.mpr hα) (zero_lt_iff.mpr hδ)).ne'
  refine ⟨min α δ, hmin, fun t => (isInvariant_const_iff hmin).mpr ?_⟩
  rintro a ⟨ha, hform⟩ b hb
  have hb' : (b,t ∘ Sum.inl) ∈ Q.carrier :=
    (isInvariant_const_iff hα).mp (hA (t ∘ Sum.inl)) a ha
      (fun j => (hb j).trans_le (min_le_left _ _))
  exact ⟨hb', hform.trans (hF a _ ha b (fun j => (hb j).trans_le (min_le_right _ _)) hb').symm⟩

private theorem DefFnGammaRep.sameFiber_of_signedGraph (Q : ΓRep S A) {a b : Fin n → K}
    (h : ∀ t, (a,t) ∈ Q.signedGraphFamily ↔ (b,t) ∈ Q.signedGraphFamily) :
    (∀ t, (a,t) ∈ Q.carrier ↔ (b,t) ∈ Q.carrier) ∧
    ∀ t (ha : (a,t) ∈ Q.carrier) (hb : (b,t) ∈ Q.carrier), Q.form ⟨_, ha⟩ = Q.form ⟨_, hb⟩ := by
  have lift (a : Fin n → K) (t : Fin (Q.m + Q.l) → RV0 O) (ht : (a,t) ∈ Q.carrier) :
      ∃ u : RV0 O, sv u = Q.form ⟨_, ht⟩ := by
    obtain ⟨u, hu⟩ := exists_signedValue_eq (WithZero.unzero (Q.form_ne_zero ⟨_,ht⟩))
    exact ⟨u, hu.trans (WithZero.coe_unzero _)⟩
  refine ⟨fun t => ⟨?_, ?_⟩, fun t ha hb => ?_⟩
  · intro ha
    obtain ⟨u, hu⟩ := lift a t ha
    exact ((h (Sum.elim t (fun _ => u))).mp ⟨ha, hu⟩).choose
  · intro hb
    obtain ⟨u, hu⟩ := lift b t hb
    exact ((h (Sum.elim t (fun _ => u))).mpr ⟨hb, hu⟩).choose
  · obtain ⟨u, hu⟩ := lift a t ha
    obtain ⟨_, he⟩ := (h (Sum.elim t (fun _ => u))).mp ⟨ha, hu⟩
    exact hu.symm.trans he

private theorem DefFnGammaDiamondRep.value_baseChange_of_sameFiber (U : ΓDRep S A)
    {a b : Fin n → K} (I : RVRegularityInputs (baseAt S a))
    (hle : ∀ s, (baseAt S b).carrier s ⊆ (baseAt S a).carrier s)
    (he : ∀ J t, (a,t) ∈ (U.toDefFnGammaRep.patternPair J).signedGraphFamily ↔
      (b,t) ∈ (U.toDefFnGammaRep.patternPair J).signedGraphFamily) :
    gammaIspDbQuotientBaseChange hle (U.value b) = U.value a := by
  simp only [DefFnGammaDiamondRep.value, DefFnGammaDiamondRep.fiberClass, map_sum]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun i _ => ?_
  let Q := U.toDefFnGammaRep.patternPair J
  let C := muGammaRVdb M₀ (baseAt S a)
  let W : (muGammaRVdb M₀ (baseAt S b)).Obj i.val :=
    ⟨Q.fiberComponent b i, U.proper_fiberComponent_doublyBounded b J i⟩
  let V : C.Obj i.val := ⟨Q.fiberComponent a i, U.proper_fiberComponent_doublyBounded a J i⟩
  let X := gammaDbBaseChangeObj hle W
  obtain ⟨hC, hF⟩ := Q.sameFiber_of_signedGraph (he J)
  have hc : X.1.carrier = V.1.carrier := by
    ext t
    exact ⟨fun ⟨hb, hi⟩ => ⟨(hC t).mpr hb, hi⟩,
      fun ⟨ha, hi⟩ => ⟨(hC t).mp ha, hi⟩⟩
  let e : X.1.carrier ≃ V.1.carrier :=
    Equiv.subtypeEquivRight fun t => iff_of_eq (congrArg (t ∈ ·) hc)
  have hE : SortedDefinableOver M₀ (baseAt S a).carrier
      (rvGraph (fun x : X.1.carrier => (e x).val)) :=
    definable_identity_label M₀ (baseAt S a) X.1.definable
  have hIso : C.Iso X V := by
    refine gammaHom_of_perm I.laws I.sat X.1 V.1 e hE 1 ?_ ?_
    · intro x
      exact rfl
    · intro x
      rw [Equiv.Perm.sign_one, map_one, mul_one]
      exact WithZero.coe_injective (by
        change (↑(WithZero.unzero (Q.form_ne_zero ⟨(b,x.val), x.property.1⟩)) : Γ₀) =
          ↑(WithZero.unzero (Q.form_ne_zero ⟨(a,x.val), (e x).property.1⟩))
        rw [WithZero.coe_unzero, WithZero.coe_unzero]
        exact (hF x.val (e x).property.1 x.property.1).symm)
  exact (gammaIspDbQuotientBaseChange_cls hle W).trans
    (congrArg (gammaIspDbRingCon (baseAt S a)).mk' (GradedScissors.cls_eq_of_iso hIso))

include H fibers cov in
theorem DefFnGammaDiamondRep.equiv_iff_value {R T : ΓDRep S A} :
    R.Equiv T ↔ ∀ a ∈ A, R.value a = T.value a := by
  classical
  constructor
  · rintro ⟨N, hN, hn, he⟩ a ha
    let I := Finset (Fin R.m) ⊕ Finset (Fin T.m)
    let Q : ∀ i : I, ΓRep S A
      | .inl J => R.toDefFnGammaRep.patternPair J
      | .inr J => T.toDefFnGammaRep.patternPair J
    have hQ : ∀ i, MuGammaVFObject.IsProperInvariantObject (Q i).sharp
      | .inl J => R.proper J
      | .inr J => T.proper J
    -- The graph uses a sum index to keep the signed-form coordinate separate.
    let z (i : I) : Fin ((Q i).m + (Q i).l) ⊕ Fin 1 ≃ Fin ((Q i).m + (Q i).l + 1) := finSumFinEquiv
    let G (i : I) : Set ((Fin n → K) × (Fin ((Q i).m + (Q i).l + 1) → RV0 O)) :=
      {p | (p.1, p.2 ∘ z i) ∈ (Q i).signedGraphFamily}
    have hG (i : I) : MP S (fun v t => (v,t) ∈ G i) := (Q i).form_graph.comap id (z i)
    have hRad (i : I) : ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ t,
        IsInvariant O (fun _ => γ) (vfFiber (G i) t) := by
      obtain ⟨γ, hγ, hinv⟩ := (Q i).signedGraphFamily_radius (hQ i)
      exact ⟨γ, hγ, fun t => hinv (t ∘ z i)⟩
    obtain ⟨c, hc0, hc⟩ := cov.section2.nontrivial
    obtain ⟨b, hb, hbN, hsame⟩ := exists_named_point_same_invariant_fibers G hG hRad hc0 hc a
      (fibers a).lift.baseVFPoints hN hn
    have hsame' i t : (a,t) ∈ (Q i).signedGraphFamily ↔ (b,t) ∈ (Q i).signedGraphFamily := by
      have h := hsame i (t ∘ (z i).symm)
      have ht : t ∘ (z i).symm ∘ z i = t := funext fun j => congrArg t ((z i).symm_apply_apply j)
      change (a, t ∘ (z i).symm ∘ z i) ∈ (Q i).signedGraphFamily ↔
        (b, t ∘ (z i).symm ∘ z i) ∈ (Q i).signedGraphFamily at h
      rwa [ht] at h
    let hle := baseAt_le_of_vf_mem (S := S) (a := a) hb
    rw [← R.value_baseChange_of_sameFiber (regs a) hle (fun J => hsame' (.inl J)),
      ← T.value_baseChange_of_sameFiber (regs a) hle (fun J => hsame' (.inr J))]
    by_cases hbA : b ∈ A
    · rw [he b hbA hbN]
    · have hz (U : ΓDRep S A) : U.value b = 0 := by
        unfold DefFnGammaDiamondRep.value DefFnGammaDiamondRep.fiberClass
        rw [Finset.sum_eq_zero, map_zero]
        intro J _
        apply Finset.sum_eq_zero
        intro i _
        apply GradedScissors.cls_eq_zero (C := muGammaRVdb M₀ (baseAt S b))
        exact Set.eq_empty_of_forall_notMem fun t ht => hbA (U.subset _ ht.1.1)
      rw [hz R, hz T]
  · intro h
    exact ⟨∅, ⟨.falsum, fun _ => Iff.rfl⟩, vfDimLT_empty n, fun a ha _ => h a ha⟩

namespace DefFnGammaRep

theorem value_zero (a : Fin n → K) : (zero S A).value a = 0 := by
  unfold value fiberClass
  rw [Finset.sum_eq_zero, map_zero]
  intro i _
  apply GradedScissors.cls_eq_zero (C := muGammaRV M₀ (baseAt S a))
  exact Set.eq_empty_of_forall_notMem fun _ h => h.1

private theorem gammaIso_of_label_form {T : SortedSubstructure M₀} {i : ℕ}
    (I : RVRegularityInputs T) (U V : MuGammaRVObject M₀ T i) (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ T.carrier
      (rvGraph (X := CanonicalSort O) (fun x : U.carrier => (e x).val)))
    (hl : ∀ x, V.label (e x) = U.label x) (hf : ∀ x, U.form x = V.form (e x)) :
    U.Isomorphic V :=
  gammaHom_of_perm I.laws I.sat U V e he 1 hl fun x => by
    rw [Equiv.Perm.sign_one, map_one, mul_one]
    exact hf x

theorem topFiber_isomorphic_of_chart (R : ΓRep S A) (a : Fin n → K)
    (I : RVRegularityInputs (baseAt S a)) (Q : ContractionPair S n (R.m + R.l) R.m)
    (hc : Q.carrier = R.carrier)
    (hf : ∀ p (hp : p ∈ Q.carrier), sv (Q.form p) = R.form ⟨p, hc ▸ hp⟩)
    (hn : ∀ p ∈ R.carrier, ∀ j : Fin R.m, p.2 (Fin.castAdd R.l j) ≠ 0) :
    (Q.fiberComponent a R.m).toGamma.Isomorphic (R.fiberComponent a R.m) := by
  let U := (Q.fiberComponent a R.m).toGamma
  let V := R.fiberComponent a R.m
  let d := R.m + R.l
  have hpos (x : (R.fiberLe a).carrier) (j : Fin R.m) : (R.fiberLe a).label x j ≠ 0 :=
    hn _ x.property j
  have hfull (t : Fin d → RV0 O) : t ∈ V.carrier ↔ (a, t) ∈ R.carrier := by
    change t ∈ (R.unitForm.fiberLe a).degreeSet R.unitForm.m ↔ t ∈ (R.unitForm.fiberLe a).carrier
    exact Iff.of_eq (congrArg (t ∈ ·) ((R.fiberLe a).degreeSet_self_of_ne_zero hpos))
  have hp (x : U.carrier) : (a, Fin.init x.val) ∈ Q.carrier ∧
      x.val (Fin.last d) = Q.form (a, Fin.init x.val) := by
    obtain ⟨p, hmem, he⟩ := x.property.1
    have ha : p.1 = a := congrArg Prod.fst he
    have ht : Fin.snoc (α := fun _ => RV0 O) p.2 (Q.form p) = x.val := congrArg Prod.snd he
    rw [← ht, Fin.init_snoc, Fin.snoc_last, ← ha]
    exact ⟨hmem, rfl⟩
  let f (x : U.carrier) : V.carrier := ⟨Fin.init x.val, (hfull _).2 (hc ▸ (hp x).1)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      have he : Fin.init x.val = Fin.init y.val := congrArg Subtype.val h
      apply Subtype.ext
      rw [← Fin.snoc_init_self x.val, ← Fin.snoc_init_self y.val, (hp x).2, (hp y).2, he]
    · intro y
      have hy : (a, y.val) ∈ Q.carrier := hc.symm ▸ (hfull _).1 y.property
      let t : Fin (d + 1) → RV0 O := Fin.snoc y.val (Q.form (a, y.val))
      have ht : t ∈ (Q.fiberLe a).carrier := ⟨(a, y.val), hy, rfl⟩
      have ht' : t ∈ U.carrier := by
        change t ∈ (Q.fiberLe a).degreeSet R.m
        rwa [(Q.fiberLe a).degreeSet_self_of_ne_zero (ContractionPair.fiberLe_labels_ne_zero Q a)]
      refine ⟨⟨t, ht'⟩, Subtype.ext ?_⟩
      change Fin.init t = y.val
      exact Fin.init_snoc _ _
  let e := Equiv.ofBijective f hbij
  refine gammaIso_of_label_form I U V e ?_ ?_ ?_
  · exact rvGraph_comp_coords (fun t : U.carrier => t.val)
      (definable_identity_label M₀ (baseAt S a) U.definable) (Fin.castSucc (n := d))
  · intro x
    let y : (R.fiberLe a).carrier := ⟨(e x).val, (e x).property.1⟩
    have hs := RVLeObject.support_eq_univ (hpos y)
    have he := Finset.orderEmbOfFin_unique (s := RVLeObject.support ((R.fiberLe a).label y))
      (f := id) (e x).property.2 (fun j => hs.symm ▸ Finset.mem_univ j) strictMono_id
    change (R.fiberLe a).label y ∘ _ = (Q.fiberComponent a R.m).label x
    rw [← he]
    exact (Q.topFiber_label a x).symm
  · intro x
    apply WithZero.coe_injective
    have h0 := signedLabel_coe O hO.out ((Q.fiberComponent a R.m).form_ne_zero x)
    exact h0.trans ((congrArg sv (hp x).2).trans
      ((hf _ (hp x).1).trans (WithZero.coe_unzero _).symm))

end DefFnGammaRep

theorem DefFnDiamondRep.fiberClass_toGamma {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (R : DefFnDiamondRep S A) (a : Fin n → K)
    (I : RVRegularityInputs (baseAt S a)) :
    (R.toGamma cov).fiberClass a = muRVdbToGammaSemiring (baseAt S a) (R.fiberClass a) := by
  simp only [DefFnGammaDiamondRep.fiberClass, DefFnDiamondRep.fiberClass, map_sum]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun i _ => ?_
  let Q := R.toDefFnRep.patternPair J
  let T := R.toDefFnRep.toGamma.patternPair J
  let C := muGammaRVdb M₀ (baseAt S a)
  let U : (muRVdb M₀ (baseAt S a)).Obj i.val :=
    ⟨Q.fiberComponent a i, Q.proper_fiberComponent_doublyBounded a (R.proper J) i⟩
  let V : C.Obj i.val :=
    ⟨T.fiberComponent a i, (R.toGamma cov).proper_fiberComponent_doublyBounded a J i⟩
  have hu : muRVdbToGammaSemiring (baseAt S a) ((muRVdb M₀ (baseAt S a)).cls U) =
      C.cls (dbToGammaObj U) := by
    simp [muRVdbToGammaSemiring, GradedScissors.semiringMap, GradedScissors.cls, dbToGammaObj]
  change C.cls V = muRVdbToGammaSemiring _ ((muRVdb M₀ (baseAt S a)).cls U)
  rw [hu]
  have hn (p) (hp : p ∈ T.carrier) (j : Fin T.m) : p.2 (Fin.castAdd T.l j) ≠ 0 := hp.2 j
  by_cases hi : i.val = J.card
  · have he : i = Fin.last J.card := Fin.ext hi
    subst i
    apply (GradedScissors.cls_eq_of_iso (C := C) ?_).symm
    exact T.topFiber_isomorphic_of_chart a I Q rfl
      (fun p hp => congrArg sv (R.toDefFnRep.patternPair_form_of_mem J p hp.1)) hn
  · have hV : V.1.carrier = ∅ := (T.fiberLe a).degreeSet_eq_empty_of_ne_zero
      (fun x j => hn _ x.property j) hi
    have hU : (dbToGammaObj U).1.carrier = ∅ := Q.fiberComponent_eq_empty_of_ne a hi
    rw [GradedScissors.cls_eq_zero (C := C) (U := V) hV,
      GradedScissors.cls_eq_zero (C := C) (U := dbToGammaObj U) hU]

theorem DefFnDiamondRep.value_toGamma {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (R : DefFnDiamondRep S A) (a : Fin n → K)
    (I : RVRegularityInputs (baseAt S a)) :
    (R.toGamma cov).value a = ispDbQuotientToGamma (baseAt S a) (R.value a) := by
  unfold DefFnGammaDiamondRep.value DefFnDiamondRep.value
  exact congrArg (gammaIspDbRingCon (baseAt S a)).mk' (R.fiberClass_toGamma cov a I)

include H cov Γ in
private theorem DefFnGammaRep.exists_proper_form (Q : ΓRep S A)
    (hQ : MuGammaVFObject.IsProperInvariantObject Q.sharp) :
    ∃ w : (Fin n → K) × (Fin (Q.m + Q.l) → RV0 O) → RV0 O,
      (∀ p (hp : p ∈ Q.carrier), w p ≠ 0 ∧ sv (w p) = Q.form ⟨p, hp⟩) ∧
      MP S (fun v (t : Fin (Q.m + Q.l) ⊕ Fin 1 → RV0 O) =>
        (v, t ∘ Sum.inl) ∈ Q.carrier ∧ t (.inr 0) = w (v, t ∘ Sum.inl)) ∧
      IsProperInvariantPair (L := L) (P := P) Q.carrier w := by
  classical
  have hC := Q.properCarrier_of_sharp hQ
  obtain ⟨γ, hγ, hc⟩ := (Q.properForm_of_sharp hQ).1
  let σ (p : (Fin n → K) × (Fin (Q.m + Q.l) → RV0 O)) : Γ₀ :=
    if h : p ∈ Q.carrier then Q.form ⟨p, h⟩ else 0
  have hs (p) (hp : p ∈ Q.carrier) : σ p = Q.form ⟨p, hp⟩ := dite_eq_left hp
  have hΓ : MP S (fun v (t : Fin (Q.m + Q.l) ⊕ Fin 1 → RV0 O) =>
      (v, t ∘ Sum.inl) ∈ Q.carrier ∧ sv (t (.inr 0)) = σ (v, t ∘ Sum.inl)) :=
    Q.form_graph.congr fun v t => ⟨fun ⟨h, he⟩ => ⟨h, he.trans (hs _ h).symm⟩,
      fun ⟨h, he⟩ => ⟨h, he.trans (hs _ h)⟩⟩
  obtain ⟨w, hw0, hw, hg, hl⟩ := exists_proper_rvForm_of_mixedGammaForm cov H.prep H.lift.baseVFPoints Γ
    Q.definable hC σ (fun p hp => hs p hp ▸ Q.form_ne_zero ⟨p, hp⟩) hΓ
    ⟨γ, hγ, fun x hx b hb hb' => (hs _ hb').trans ((hc x.1 x.2 hx b hb hb').trans (hs _ hx).symm)⟩
  exact ⟨w, fun p hp => ⟨hw0 p hp, (hw p hp).trans (hs p hp)⟩, hg,
    properInvariantPair_of_form_const cov Q.definable hC w hw0 hg hl⟩

include H cov Γ in
theorem DefFnGammaDiamondRep.exists_toGamma (R : ΓDRep S A) :
    ∃ U : DefFnDiamondRep (L := L) (O := O) (P := P) S A, U.toGamma cov = R := by
  classical
  let V := R.toDefFnGammaRep
  let Q (J : Finset (Fin R.m)) := V.patternPair J
  choose w hw hg hp using fun J : Finset (Fin R.m) =>
    DefFnGammaRep.exists_proper_form H cov Γ (Q J) (R.proper J)
  let pattern (t : Fin (R.m + R.l) → RV0 O) := RVLeObject.support (t ∘ Fin.castAdd R.l)
  let pack (J : Finset (Fin R.m)) := V.unitForm.packPattern J
  let unpack (J : Finset (Fin R.m)) := V.unitForm.unpackPattern J
  have hunpack (t) : unpack (pattern t) (pack (pattern t) t) = t :=
    V.unitForm.unpack_packPattern _ _ rfl
  have hpack (p : V.carrier) : (p.val.1, pack (pattern p.val.2) p.val.2) ∈ (Q (pattern p.val.2)).carrier := by
    refine ⟨?_, fun j => ?_⟩
    · change (p.val.1, unpack (pattern p.val.2) (pack (pattern p.val.2) p.val.2)) ∈ V.carrier
      rw [hunpack]
      exact p.property
    · change pack (pattern p.val.2) p.val.2 (Fin.castAdd R.l j) ≠ 0
      rw [show pack (pattern p.val.2) p.val.2 (Fin.castAdd R.l j) =
        p.val.2 (Fin.castAdd R.l ((pattern p.val.2).orderEmbOfFin rfl j)) from Fin.append_left _ _ j]
      have hm : (pattern p.val.2).orderEmbOfFin rfl j ∈ pattern p.val.2 :=
        Finset.orderEmbOfFin_mem _ _ _
      exact (RVLeObject.mem_support (y := p.val.2 ∘ Fin.castAdd R.l)).mp hm
  let w' (p : (Fin n → K) × (Fin (R.m + R.l) → RV0 O)) :=
    w (pattern p.2) (p.1, pack (pattern p.2) p.2)
  have hw' (J : Finset (Fin R.m)) (p : _) (hp : p ∈ (Q J).carrier) :
      w' (p.1, unpack J p.2) = w J p := by
    have hJ : pattern (unpack J p.2) = J := V.unitForm.support_unpackPattern J _ hp.2
    have hh : pack J (unpack J p.2) = p.2 :=
      V.unitForm.unpackPattern_injective J (V.unitForm.unpack_packPattern J _ hJ)
    change w (pattern (unpack J p.2)) (p.1, pack (pattern (unpack J p.2)) (unpack J p.2)) = w J p
    rw [hJ, hh]
  let T := Fin (R.m + R.l) ⊕ Fin 1
  have hpiece (J : Finset (Fin R.m)) : MP S (fun v (t : T → RV0 O) =>
      ∃ z : Fin (J.card + R.l) → RV0 O,
        (v, z) ∈ (Q J).carrier ∧ t (.inr 0) = w J (v, z) ∧ t ∘ Sum.inl = unpack J z) := by
    have h₁ := (hg J).comap id (R' := T ⊕ Fin (J.card + R.l))
      (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))
    have h₂ := (V.unitForm.unpackPattern_pred (I := Fin n) J id).comap
      (R' := T ⊕ Fin (J.card + R.l)) id (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl))
    refine (DefFnRep.mixedExistsRV (h₁.and h₂)).congr fun v t => ?_
    exact ⟨fun ⟨z, ⟨h, he⟩, hz⟩ => ⟨z, h, he, hz⟩, fun ⟨z, h, he, hz⟩ => ⟨z, ⟨h, he⟩, hz⟩⟩
  have hgraph : MP S (fun v (t : T → RV0 O) =>
      ∃ h : (v, t ∘ Sum.inl) ∈ V.carrier, w' (v, t ∘ Sum.inl) = t (.inr 0)) := by
    refine (MixedPred.iInter fun J => (hpiece J).not).not.congr fun v t => ?_
    rw [not_forall]
    constructor
    · rintro ⟨J, hJ⟩
      obtain ⟨z, hz, hwz, he⟩ := not_not.mp hJ
      exact ⟨he.symm ▸ hz.1, (congrArg (fun u => w' (v, u)) he).trans
        ((hw' J (v, z) hz).trans hwz.symm)⟩
    · rintro ⟨h, he⟩
      let J := pattern (t ∘ Sum.inl)
      exact ⟨J, not_not.mpr ⟨pack J (t ∘ Sum.inl), hpack ⟨_, h⟩, he.symm, (hunpack _).symm⟩⟩
  let U : DefFnRep (L := L) (O := O) (P := P) S A :=
    { m := R.m, l := R.l, carrier := R.carrier, subset := R.subset, definable := R.definable,
      tag_ne_zero := R.tag_ne_zero, finiteFibers := R.finiteFibers, form := fun p => w' p.val,
      form_ne_zero := fun p => (hw _ _ (hpack p)).1, form_graph := hgraph }
  have hU : U.toGamma = V := by
    have he (p : V.carrier) : sv (w' p.val) = V.form p := by
      refine ((hw _ _ (hpack p)).2).trans (congrArg V.form (Subtype.ext (Prod.ext rfl ?_)))
      exact hunpack p.val.2
    change DefFnGammaRep.ofForm U _ _ _ = V
    refine (DefFnGammaRep.mk.injEq ..).mpr ⟨rfl, rfl, HEq.rfl, heq_of_eq (funext he)⟩
  let U' : DefFnDiamondRep (L := L) (O := O) (P := P) S A :=
    ⟨U, fun J => properInvariantPair_congr_form (hp J) fun p hx =>
      ((hw' J p hx).symm).trans ((U.patternPair_form_of_mem J p hx.1).symm)⟩
  exact ⟨U', (DefFnGammaDiamondRep.mk.injEq ..).mpr hU⟩

end IntegrationTCVF.Section5

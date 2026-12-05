module

public import TCVFSection5.IntegralsGammaCongrRepresentatives
import all TCVFSection5.IntegralsGammaCongrUniform

/-!
Degree-by-degree congruence for signed integration and its proper invariant variant.
The congruences descend to integrals on the quotients of signed definable functions.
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

local notation "dimS" => MuVFInputs.toVFDimensionInputs (IntegrationBaseInputs.dim H)

/-- Use the zero-pattern decomposition before forgetting the auxiliary RV forms. -/
private theorem DefFnGammaRep.exists_degree_charts (R : ΓRep S A) (b : ℕ) (hb : R.m ≤ b) :
    ∃ (r : Fin (b + 1) → ℕ) (Q : ∀ i : Fin (b + 1), ContractionPair S n (r i) i.val),
      (∀ i p, p ∈ (Q i).carrier → p.1 ∈ A) ∧
      R.integral H fibers cov Γ = ∑ i, (theorem_5_28_gamma H fibers cov Γ).choose
        ((muGammaVF S).cls (MuVFObject.toGamma (Q i).sharp)) ∧
      ∀ a, R.fiberClass a = ∑ i, (muGammaRV M₀ (baseAt S a)).cls
        ((Q i).fiberComponent a i.val).toGamma := by
  obtain ⟨U, rfl⟩ := R.exists_toGamma H.dim H.prep Γ
  obtain ⟨r, Q, hA, hQ, hQf, _⟩ := U.exists_degree_pairs H fibers cov b hb
  refine ⟨r, Q, hA, ?_, fun a => ?_⟩
  · rw [DefFnRep.integral_toGamma, DefFnRep.integral, show U.liftClass = U.sharpSum from rfl,
      hQ, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (gammaMeasure_toGamma H fibers cov Γ (Q i).sharp).symm
  · rw [DefFnRep.fiberClass_toGamma, ← DefFnRep.fiberSum, hQf a, map_sum]
    exact Finset.sum_congr rfl fun i _ => muRVToGammaSemiring_cls _

private theorem ContractionPair.gammaMeasure_restrictBase {k r : ℕ} (Q : ContractionPair S n r k)
    (N : Set (Fin n → K)) (hN : MP S (R := Empty) (fun v _ => v ∈ N))
    (hsmall : VFDimLT (O := O)
      {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) | x .vf ∈ N} n) :
    (theorem_5_28_gamma H fibers cov Γ).choose
      ((muGammaVF S).cls (MuVFObject.toGamma (Q.restrictBase Nᶜ hN.not).sharp)) =
    (theorem_5_28_gamma H fibers cov Γ).choose ((muGammaVF S).cls (MuVFObject.toGamma Q.sharp)) := by
  rw [gammaMeasure_toGamma H fibers cov Γ, gammaMeasure_toGamma H fibers cov Γ,
    Q.sharp_restrictBase_class N hN hsmall H.dim]

private theorem ContractionPair.restrictBase_fiberComponent_of_mem {k r : ℕ}
    (Q : ContractionPair S n r k) (D : Set (Fin n → K)) (hD : MP S (R := Empty) (fun v _ => v ∈ D))
    {a : Fin n → K} (ha : a ∈ D) :
    (Q.restrictBase D hD).fiberComponent a k = Q.fiberComponent a k :=
  (Q.restrictBase D hD).fiberComponent_congr Q a fun t =>
    (Q.restrictBase_graphFamily D hD (a, t)).trans (and_iff_left ha)

private theorem ContractionPair.fiberComponent_empty_of_notMem {k r : ℕ}
    (Q : ContractionPair S n r k) {a : Fin n → K} (ha : a ∉ Prod.fst '' Q.carrier) :
    (Q.fiberComponent a k).carrier = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  exact ha ((Q.mem_projection_iff a).mpr ⟨t, ht⟩)

theorem DefFnGammaRep.integral_congr {R T : ΓRep S A} (h : R.Equiv T) :
    R.integral H fibers cov Γ = T.integral H fibers cov Γ := by
  classical
  obtain ⟨N, hN, hsmall, hvalue⟩ := h
  let b := max R.m T.m
  obtain ⟨_, Q, hQA, hQ, hQf⟩ := R.exists_degree_charts H fibers cov Γ b (le_max_left _ _)
  obtain ⟨_, V, hVA, hV, hVf⟩ := T.exists_degree_charts H fibers cov Γ b (le_max_right _ _)
  rw [hQ, hV]
  refine Finset.sum_congr rfl fun i _ => ?_
  let Q' := (Q i).restrictBase Nᶜ hN.not
  let V' := (V i).restrictBase Nᶜ hN.not
  rw [← (Q i).gammaMeasure_restrictBase H fibers cov Γ N hN hsmall,
    ← (V i).gammaMeasure_restrictBase H fibers cov Γ N hN hsmall]
  apply congrArg (theorem_5_28_gamma H fibers cov Γ).choose
  apply GradedScissors.cls_eq_of_iso (C := muGammaVF S)
  apply ContractionPair.gammaSharp_isomorphic_of_fibers H (fun a => fibers a) Q' V'
  intro a
  apply (muGammaVF_lpcls_eq_iff_of_surjective (fibers a) (exists_vf_toGamma_eq_baseAt H Γ a)).mp
  by_cases ha : a ∈ A ∧ a ∉ N
  · have hv := hvalue a ha.1 ha.2
    rw [DefFnGammaRep.value, DefFnGammaRep.value, hQf, hVf] at hv
    have hQ' : Q'.fiberComponent a i.val = (Q i).fiberComponent a i.val :=
      (Q i).restrictBase_fiberComponent_of_mem Nᶜ hN.not ha.2
    have hV' : V'.fiberComponent a i.val = (V i).fiberComponent a i.val :=
      (V i).restrictBase_fiberComponent_of_mem Nᶜ hN.not ha.2
    rw [hQ', hV']
    exact gammaLift_lpcls_eq_of_sum_eq_baseAt H Γ a (fibers a)
      (fun j => ((Q j).fiberComponent a j.val).toGamma)
      (fun j => ((V j).fiberComponent a j.val).toGamma) hv i
  · have hq : (Q'.fiberComponent a i.val).carrier = ∅ :=
      Q'.fiberComponent_empty_of_notMem fun ⟨p, hp, he⟩ => ha ⟨he ▸ hQA i p hp.1, he ▸ hp.2⟩
    have hv : (V'.fiberComponent a i.val).carrier = ∅ :=
      V'.fiberComponent_empty_of_notMem fun ⟨p, hp, he⟩ => ha ⟨he ▸ hVA i p hp.1, he ▸ hp.2⟩
    exact (GradedScissors.lpcls_eq_zero (C := muGammaVF (baseAt S a))
      (MuGammaRVObject.lift_carrier_eq_empty _ hq)).trans
      (GradedScissors.lpcls_eq_zero (C := muGammaVF (baseAt S a))
        (MuGammaRVObject.lift_carrier_eq_empty _ hv)).symm

@[expose] def integralOnGamma : ΓFn dimS A → ΓQ S :=
  Quotient.lift (DefFnGammaRep.integral H fibers cov Γ)
    (fun _ _ => DefFnGammaRep.integral_congr H fibers cov Γ)

local notation "Base" => baseAt (L := L) (O := O) (P := P)
local notation "Pair" => ContractionPair (L := L) (O := O) (P := P)
local notation "RVDRep" => DefFnDiamondRep (L := L) (O := O) (P := P)

private abbrev ContractionPair.properSharpDb {m k : ℕ} (Q : Pair S n m k)
    (hQ : IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form) :
    (muVFDiamond (L := L) (O := O) (P := P) S).Obj (n + k) :=
  ⟨Q.sharp, Q.sharp_isProperInvariantObject cov (hQ.isProperInvariant_formGraph cov)⟩

include S in
private theorem rvFiberClass_eq_properFiberSum (U : RVDRep S A) (a : Fin n → K) :
    U.fiberClass a = U.toDefFnRep.properFiberSum U.proper a := by
  unfold DefFnDiamondRep.fiberClass DefFnRep.properFiberSum
  refine Finset.sum_congr rfl fun J _ => ?_
  refine (Finset.sum_eq_single (Fin.last J.card) ?_ ?_).trans rfl
  · intro i _ hi
    apply GradedScissors.cls_eq_zero (C := muRVdb M₀ (Base S a))
    exact (U.toDefFnRep.patternPair J).fiberComponent_eq_empty_of_ne a (fun h => hi (Fin.ext h))
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem DefFnGammaDiamondRep.exists_proper_degree_charts (R : ΓDRep S A)
    (b : ℕ) (hb : R.m ≤ b) :
    ∃ (r : Fin (b + 1) → ℕ) (Q : ∀ i : Fin (b + 1), Pair S n (r i) i.val)
      (hQ : ∀ i, IsProperInvariantPair (L := L) (P := P) (Q i).carrier (Q i).form),
      (∀ i p, p ∈ (Q i).carrier → p.1 ∈ A) ∧
      R.integral H fibers cov Γ = ∑ i, (theorem_5_28_gamma_db H fibers cov Γ).choose
        ((muGammaVFDiamond S).cls (diamondToGammaObj cov ((Q i).properSharpDb H cov (hQ i)))) ∧
      ∀ a, R.fiberClass a = ∑ i, (muGammaRVdb M₀ (Base S a)).cls
        (dbToGammaObj ((Q i).properTopFiberDb (hQ i) a)) := by
  obtain ⟨U, rfl⟩ := R.exists_toGamma H cov Γ
  obtain ⟨r, Q, hA, _, _, hQ⟩ := U.toDefFnRep.exists_degree_pairs H fibers cov b hb
  obtain ⟨hQp, hQs, hQf⟩ := hQ U.proper
  refine ⟨r, Q, hQp, hA, ?_, fun a => ?_⟩
  · rw [DefFnDiamondRep.integral_toGamma, DefFnDiamondRep.integral,
      show U.liftClass H cov = U.toDefFnRep.properSharpSum cov U.proper from rfl,
      hQs, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (gammaMeasureDb_toGamma H fibers cov Γ ((Q i).properSharpDb H cov (hQp i))).symm
  · rw [DefFnDiamondRep.fiberClass_toGamma cov U a (fibers a).rv.toRVRegularityInputs,
      rvFiberClass_eq_properFiberSum, hQf a, map_sum]
    exact Finset.sum_congr rfl fun i _ => muRVdbToGammaSemiring_cls _

include H cov in
private theorem ContractionPair.properTopFiber_carrier_bounded {m k : ℕ}
    (Q : Pair S n m k) (hQ : IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form)
    (a : Fin n → K) : IsDoublyBoundedRV O (Q.fiberComponent a k).carrier := by
  apply isDoublyBoundedRV_mono (hQ.isProperInvariant_formGraph cov).doublyBounded
  exact fun t ht => ⟨(a, t), ht.1, rfl⟩

include H fibers cov Γ in
private theorem proper_degree_lift_class_eq {b : ℕ} {r s : Fin (b + 1) → ℕ}
    (Q : ∀ i : Fin (b + 1), Pair S n (r i) i.val)
    (V : ∀ i : Fin (b + 1), Pair S n (s i) i.val)
    (hQ : ∀ i, IsProperInvariantPair (L := L) (P := P) (Q i).carrier (Q i).form)
    (hV : ∀ i, IsProperInvariantPair (L := L) (P := P) (V i).carrier (V i).form)
    (a : Fin n → K)
    (h : (gammaIspDbRingCon (Base S a)).mk'
        (∑ i, (muGammaRVdb M₀ (Base S a)).cls (dbToGammaObj ((Q i).properTopFiberDb (hQ i) a))) =
      (gammaIspDbRingCon (Base S a)).mk'
        (∑ i, (muGammaRVdb M₀ (Base S a)).cls (dbToGammaObj ((V i).properTopFiberDb (hV i) a))))
    (i : Fin (b + 1)) :
    ∃ hpQ hpV, (muGammaVFDiamond (Base S a)).lpcls
      ⟨MuGammaRVObject.lift ((Q i).fiberComponent a i.val).toGamma, hpQ⟩ =
      (muGammaVFDiamond (Base S a)).lpcls
        ⟨MuGammaRVObject.lift ((V i).fiberComponent a i.val).toGamma, hpV⟩ := by
  exact gammaDbLift_lpcls_eq_of_sum_eq_baseAt H Γ a (fibers a)
    ((fibers a).toComparisonInputs cov).covariance
    (fun j => dbToGammaObj ((Q j).properTopFiberDb (hQ j) a))
    (fun j => dbToGammaObj ((V j).properTopFiberDb (hV j) a))
    (fun j => (Q j).properTopFiber_carrier_bounded H cov (hQ j) a)
    (fun j => (V j).properTopFiber_carrier_bounded H cov (hV j) a)
    h i

include S in
private theorem proper_degree_value_zero_of_notMem {b : ℕ} {r : Fin (b + 1) → ℕ}
    (Q : ∀ i : Fin (b + 1), Pair S n (r i) i.val)
    (hQ : ∀ i, IsProperInvariantPair (L := L) (P := P) (Q i).carrier (Q i).form)
    (hQA : ∀ i p, p ∈ (Q i).carrier → p.1 ∈ A)
    {a : Fin n → K} (ha : a ∉ A) :
    (gammaIspDbRingCon (Base S a)).mk'
      (∑ i, (muGammaRVdb M₀ (Base S a)).cls (dbToGammaObj ((Q i).properTopFiberDb (hQ i) a))) =
      0 := by
  rw [Finset.sum_eq_zero, map_zero]
  intro i _
  apply GradedScissors.cls_eq_zero (C := muGammaRVdb M₀ (Base S a))
  change ((Q i).fiberComponent a i.val).carrier = ∅
  apply Set.eq_empty_of_forall_notMem
  intro t ht
  obtain ⟨u, hu⟩ := ((Q i).mem_projection_iff a).mpr ⟨t, ht⟩
  exact ha (hu.2 ▸ hQA i u hu.1)

private theorem proper_integral_congr_of_degree_gluing {R T : ΓDRep S A}
    (h : R.Equiv T)
    (glue : ∀ {k r s : ℕ} (Q : Pair S n r k) (V : Pair S n s k)
      (hQ : IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form)
      (hV : IsProperInvariantPair (L := L) (P := P) V.carrier V.form),
      (∀ a : Fin n → K, Nonempty (GammaDiamondHom
        (MuGammaRVObject.lift (Q.fiberComponent a k).toGamma)
        (MuGammaRVObject.lift (V.fiberComponent a k).toGamma))) →
      (muGammaVFDiamond S).lpcls (diamondToGammaObj cov (Q.properSharpDb H cov hQ)) =
        (muGammaVFDiamond S).lpcls (diamondToGammaObj cov (V.properSharpDb H cov hV))) :
    R.integral H fibers cov Γ = T.integral H fibers cov Γ := by
  let b := max R.m T.m
  obtain ⟨_, Q, hQ, hQA, hQI, hQf⟩ :=
    R.exists_proper_degree_charts H fibers cov Γ b (le_max_left _ _)
  obtain ⟨_, V, hV, hVA, hVI, hVf⟩ :=
    T.exists_proper_degree_charts H fibers cov Γ b (le_max_right _ _)
  rw [hQI, hVI]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply congrArg (theorem_5_28_gamma_db H fibers cov Γ).choose
  let D := muGammaVFDiamond S
  let X := diamondToGammaObj cov ((Q i).properSharpDb H cov (hQ i))
  let Y := diamondToGammaObj cov ((V i).properSharpDb H cov (hV i))
  change D.cls X = D.cls Y
  refine (D.levelPlusToSemiring_lpcls X).symm.trans
    ((congrArg (D.levelPlusToSemiring (n + i.val)) ?_).trans
      (D.levelPlusToSemiring_lpcls Y))
  apply glue (Q i) (V i) (hQ i) (hV i)
  intro a
  have hF : (gammaIspDbRingCon (Base S a)).mk'
        (∑ j, (muGammaRVdb M₀ (Base S a)).cls (dbToGammaObj ((Q j).properTopFiberDb (hQ j) a))) =
      (gammaIspDbRingCon (Base S a)).mk'
        (∑ j, (muGammaRVdb M₀ (Base S a)).cls (dbToGammaObj ((V j).properTopFiberDb (hV j) a))) := by
    by_cases ha : a ∈ A
    · have hv := (DefFnGammaDiamondRep.equiv_iff_value H fibers cov).mp h a ha
      rwa [DefFnGammaDiamondRep.value, DefFnGammaDiamondRep.value, hQf, hVf] at hv
    · exact (proper_degree_value_zero_of_notMem Q hQ hQA ha).trans
        (proper_degree_value_zero_of_notMem V hV hVA ha).symm
  obtain ⟨hpQ, hpV, he⟩ := proper_degree_lift_class_eq H fibers cov Γ Q V hQ hV a hF i
  let cova := ((fibers a).toComparisonInputs cov).covariance
  exact (muGammaVFDiamondLevels_lpcls_eq_iff_hom_of_surjective (fibers a) cova
    (fun U => by
      obtain ⟨W, hpW, hW⟩ := exists_proper_vf_toGamma_eq_baseAt H Γ a (fibers a) cova U.1 U.2
      exact ⟨⟨W, hpW⟩, hW⟩)
    (A := ⟨_, hpQ⟩) (B := ⟨_, hpV⟩)).mp he

private theorem ContractionPair.gammaMeasureDb_eq_zero_dimensional_fiber {m k : ℕ}
    (Q : Pair S 0 m k)
    (hQ : IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form)
    (back : ∀ s, (Base S (Fin.elim0 : Fin 0 → K)).carrier s ⊆ S.carrier s) :
    (theorem_5_28_gamma_db H fibers cov Γ).choose
        ((muGammaVFDiamond S).cls (diamondToGammaObj cov (Q.properSharpDb H cov hQ))) =
      gammaIspDbQuotientBaseChange back ((gammaIspDbRingCon _).mk'
        ((muGammaRVdb M₀ _).cls (dbToGammaObj (Q.properTopFiberDb hQ Fin.elim0)))) := by
  let a : Fin 0 → K := Fin.elim0
  obtain ⟨C⟩ := Q.lemma_5_14 cov H.prep H.lift.baseVFPoints hQ (Equiv.refl _)
  rw [gammaMeasureDb_toGamma H fibers cov Γ (Q.properSharpDb H cov hQ),
    Q.integral_sharp_db H fibers cov hQ C (Q.properSharpDb H cov hQ).2, ispDbQuotientToGamma_cls]
  let D := muRVdb M₀ (Base S a)
  let U (d : ℕ) : D.Obj d :=
    ⟨Q.fiberComponent a d, Q.proper_fiberComponent_doublyBounded a hQ d⟩
  have hi : D.Iso (dbBaseChangeObj (le_baseAt a) (Q.measuredDb C)) (U (0 + k)) :=
    Q.zeroFiber_isomorphic C ((fibers a).toComparisonInputs cov)
  have hsigned : (muGammaRVdb M₀ (Base S a)).Iso
      (dbToGammaObj (dbBaseChangeObj (le_baseAt a) (Q.measuredDb C)))
      (dbToGammaObj (U (0 + k))) := MuRVObject.isomorphic_toGamma hi
  have heq := congrArg
    (fun d => (muGammaRVdb M₀ (Base S a)).cls (dbToGammaObj (U d))) (Nat.zero_add k)
  change _ = gammaIspDbQuotientBaseChange back ((gammaIspDbRingCon (Base S a)).mk'
    ((muGammaRVdb M₀ (Base S a)).cls (dbToGammaObj (U k))))
  rw [← heq, ← GradedScissors.cls_eq_of_iso (C := muGammaRVdb M₀ (Base S a))
      hsigned, gammaIspDbQuotientBaseChange_cls]
  rfl

private theorem DefFnGammaDiamondRep.integral_eq_value_baseChange_zero_dimensional
    {A : Set (Fin 0 → K)} (R : ΓDRep S A)
    (back : ∀ s, (Base S (Fin.elim0 : Fin 0 → K)).carrier s ⊆ S.carrier s) :
    R.integral H fibers cov Γ = gammaIspDbQuotientBaseChange back (R.value Fin.elim0) := by
  obtain ⟨_, Q, hQ, _, hI, hF⟩ := R.exists_proper_degree_charts H fibers cov Γ R.m le_rfl
  rw [hI, DefFnGammaDiamondRep.value, hF, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (Q i).gammaMeasureDb_eq_zero_dimensional_fiber H fibers cov Γ (hQ i) back

private theorem DefFnGammaDiamondRep.integral_congr_zero_dimensional
    {A : Set (Fin 0 → K)} {R T : ΓDRep S A} (h : R.Equiv T) :
    R.integral H fibers cov Γ = T.integral H fibers cov Γ := by
  let a : Fin 0 → K := Fin.elim0
  have he : Base S a = S := baseAt_eq_of_mem a (fun i => i.elim0)
  let back : ∀ s, (Base S a).carrier s ⊆ S.carrier s := fun s x hx => he ▸ hx
  rw [R.integral_eq_value_baseChange_zero_dimensional H fibers cov Γ back,
    T.integral_eq_value_baseChange_zero_dimensional H fibers cov Γ back]
  apply congrArg (gammaIspDbQuotientBaseChange back)
  by_cases ha : a ∈ A
  · exact (DefFnGammaDiamondRep.equiv_iff_value H fibers cov).mp h a ha
  · have zero (U : ΓDRep S A) : U.value a = 0 := by
      obtain ⟨_, Q, hQ, hQA, _, hF⟩ :=
        U.exists_proper_degree_charts H fibers cov Γ U.m le_rfl
      rw [DefFnGammaDiamondRep.value, hF]
      exact proper_degree_value_zero_of_notMem Q hQ hQA ha
    exact (zero R).trans (zero T).symm

local notation "Pr" => IsProperInvariantPair (L := L) (P := P)

include H fibers cov in
private theorem gammaSharp_lpcls_of_ispDb {k r s : ℕ} (Q : Pair S n r k) (V : Pair S n s k)
    (hQ : Pr Q.carrier Q.form) (hV : Pr V.carrier V.form)
    (hc : ∀ a, IspDb (Q.properTopFiberDb hQ a) (V.properTopFiberDb hV a)) :
    (muGammaVFDiamond S).lpcls (diamondToGammaObj cov (Q.properSharpDb H cov hQ)) =
      (muGammaVFDiamond S).lpcls (diamondToGammaObj cov (V.properSharpDb H cov hV)) := by
  have hp : Prod.fst '' Q.carrier = Prod.fst '' V.carrier := by
    ext a
    rw [Q.mem_projection_iff, V.mem_projection_iff]
    exact ispDb_nonempty_iff (hc a) (exists_smallRV cov.section2.nontrivial)
  obtain ⟨C⟩ := Q.lemma_5_14 cov H.prep H.lift.baseVFPoints hQ (Equiv.refl _)
  obtain ⟨D⟩ := V.lemma_5_14 cov H.prep H.lift.baseVFPoints hV (Equiv.refl _)
  let I := H.toComparisonInputs cov
  have he := Q.lemma_5_16_db I (fun a => (fibers a).toComparisonInputs cov) V hp hQ hV
    (fun a _ => hc a) C D
  have h := prop_5_25_if_db I.algebra I.covariance I.vf I.preparation I.lift he
  rw [Q.diamondLiftClass_measuredDb C I hQ (Q.properSharpDb H cov hQ).2,
    V.diamondLiftClass_measuredDb D I hV (V.properSharpDb H cov hV).2] at h
  have g := congrArg (diamondVFToGammaLevel cov (S := S) (n + k)) h
  exact (diamondVFToGammaLevel_lpcls cov (Q.properSharpDb H cov hQ)).symm.trans
    (g.trans (diamondVFToGammaLevel_lpcls cov (V.properSharpDb H cov hV)))

include H cov in
private theorem gammaSharp_lpcls_of_same_chart {k : ℕ} (X Y : Pair S n (k + 1) k)
    (hX : Pr X.carrier X.form) (hY : Pr Y.carrier Y.form) (hc : X.carrier = Y.carrier)
    (hn : ∀ p ∈ X.carrier, p.2 (Fin.last k) ≠ 0)
    (hf : ∀ p ∈ X.carrier, sv (X.form p) = sv (Y.form p)) :
    (muGammaVFDiamond S).lpcls (diamondToGammaObj cov (X.properSharpDb H cov hX)) =
      (muGammaVFDiamond S).lpcls (diamondToGammaObj cov (Y.properSharpDb H cov hY)) := by
  let R : DefFnRep S (Set.univ : Set (Fin n → K)) :=
    { m := k, l := 1, carrier := X.carrier, subset := fun _ _ => mem_univ _
      definable := MixedPred.of_set X.definable
      tag_ne_zero := fun p hp j => by
        have he : Fin.natAdd k j = Fin.last k := Fin.ext (by rw [Fin.fin_one_eq_zero j]; simp)
        exact he ▸ hn p hp
      finiteFibers := fun a t => X.head.finite a t
      form := fun p => X.form p.val
      form_ne_zero := fun p => X.nonzero p.val p.property
      form_graph := by
        have hg := (MixedPred.of_set X.graph).comap id
          (Fin.lastCases (Sum.inr 0) Sum.inl : Fin (k + 1 + 1) → Fin (k + 1) ⊕ Fin 1)
        refine hg.congr fun v t => ?_
        have ht : t ∘ Fin.lastCases (Sum.inr 0) Sum.inl = Fin.snoc (t ∘ Sum.inl) (t (.inr 0)) := by
          funext i
          exact Fin.lastCases (by simp) (fun j => by simp) i
        change (v, t ∘ Fin.lastCases (Sum.inr 0) Sum.inl) ∈ X.graphFamily.carrier ↔ _
        rw [ht]
        have hm := mem_formGraph_image X.carrier X.form v (Fin.snoc (t ∘ Sum.inl) (t (.inr 0)))
        rw [Fin.init_snoc, Fin.snoc_last] at hm
        exact hm.trans ⟨fun ⟨h, he⟩ => ⟨h, he.symm⟩, fun ⟨h, he⟩ => ⟨h, he.symm⟩⟩ }
  let G := R.toGamma
  have hG := G.sharp_proper_of_rvChart cov X rfl (fun _ _ => rfl) hX
  have hix := G.sharp_isomorphic_of_chart_diamond cov X rfl (fun _ _ => rfl)
    (X.properSharpDb H cov hX).2 hG
  have hiy := G.sharp_isomorphic_of_chart_diamond cov Y hc.symm
    (fun p hp => (hf p (hc.symm ▸ hp)).symm) (Y.properSharpDb H cov hY).2 hG
  exact (GradedScissors.lpcls_eq_of_iso (C := muGammaVFDiamond S) hix).trans
    (GradedScissors.lpcls_eq_of_iso (C := muGammaVFDiamond S) hiy).symm

theorem DefFnGammaDiamondRep.integral_congr {R T : ΓDRep S A} (h : R.Equiv T) :
    R.integral H fibers cov Γ = T.integral H fibers cov Γ := by
  by_cases hn : n = 0
  · subst n
    exact DefFnGammaDiamondRep.integral_congr_zero_dimensional H fibers cov Γ h
  · apply proper_integral_congr_of_degree_gluing H fibers cov Γ h
    intro k r s Q V hQ hV hFiber
    let Ia {d : ℕ} (a : Fin d → K) := (fibers a).toComparisonInputs cov
    have hb (a : Fin n → K) : RVBridge (Q.properTopFiberDb hQ a) (V.properTopFiberDb hV a) :=
      rvBridge_of_gammaHom (Ia a) (comparisonInputs_baseAt_append (@Ia) a) _ _
        (Q.properTopFiber_carrier_bounded H cov hQ a) (V.properTopFiber_carrier_bounded H cov hV a)
        (hFiber a)
    obtain ⟨X, Y, hX, hY, hc, hn, hf, hx, hy⟩ := uniform_rvBridge H fibers cov Q V hQ hV hb
    exact (gammaSharp_lpcls_of_ispDb H fibers cov Q X hQ hX hx).trans
      ((gammaSharp_lpcls_of_same_chart H cov X Y hX hY hc hn hf).trans
        (gammaSharp_lpcls_of_ispDb H fibers cov V Y hV hY hy).symm)

@[expose] def integralOnGammaDiamond : ΓDFn S A → ΓQdb S :=
  Quotient.lift (DefFnGammaDiamondRep.integral H fibers cov Γ) fun _ _ h =>
    DefFnGammaDiamondRep.integral_congr H fibers cov Γ
      ((DefFnGammaDiamondRep.equiv_iff_value H fibers cov).2 fun a ha => congrFun h ⟨a, ha⟩)

end IntegrationTCVF.Section5

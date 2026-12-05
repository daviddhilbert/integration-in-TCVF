module

public import TCVFSection5.IntegralsGammaCongr
import all TCVFSection5.IntegralsGammaCongr
import all TCVFSection5.IntegralsGammaRepresentatives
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
Right semimodules of definable signed functions and linearity of integration.
Coordinate slices, orientation signs, and iterated integration give signed Fubini formulas.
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

namespace DefFnGammaRep

private theorem sum_gammaFiberComponents (R : ΓRep S A) (a : Fin n → K)
    (N : ℕ) (hN : R.m ≤ N) :
    (∑ i : Fin (N + 1), (muGammaRV M₀ (baseAt S a)).cls (R.fiberComponent a i)) = R.fiberClass a := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin (m + 1), (muGammaRV M₀ (baseAt S a)).cls (R.fiberComponent a i)) +
      (muGammaRV M₀ (baseAt S a)).cls (R.fiberComponent a (m + 1)) = _
    have hz : (muGammaRV M₀ (baseAt S a)).cls (R.fiberComponent a (m + 1)) = 0 :=
      GradedScissors.cls_eq_zero (C := muGammaRV M₀ (baseAt S a)) (U := R.fiberComponent a (m + 1))
        ((R.fiberLe a).degreeSet_eq_empty (Nat.lt_succ_of_le hm))
    rw [ih, hz, add_zero]

private theorem cls_add_gammaFiberComponent (R T : ΓRep S A) (a : Fin n → K) (i : ℕ)
    (I : RVRegularityInputs (baseAt S a)) :
    (muGammaRV M₀ (baseAt S a)).cls ((R.add T).fiberComponent a i) =
      (muGammaRV M₀ (baseAt S a)).cls (R.fiberComponent a i) +
        (muGammaRV M₀ (baseAt S a)).cls (T.fiberComponent a i) := by
  let m := max R.m T.m
  let l := max R.l T.l
  let Q := R.add T
  let U := Q.fiberComponent a i
  let left := R.unitForm.addBranch (le_max_left R.m T.m) (le_max_left R.l T.l) 1 a
  let right := T.unitForm.addBranch (le_max_right R.m T.m) (le_max_right R.l T.l) (rv O (-1)) a
  let B (p : (Fin (m + (l + 1)) → RV0 O) → Prop) := U.carrier ∩ {t | p t}
  have hsub (p) : B p ⊆ U.carrier := inter_subset_left
  have hd (V : ΓRep S A) (hm : V.m ≤ m) (hl : V.l ≤ l) (tag : RV0 O)
      (htag : ∀ j : Fin (m + (l + 1)), MP S (fun (_ : Fin n → K) t => t j = tag)) :
      isRVSet M₀ (baseAt S a) (B (V.unitForm.addBranch hm hl tag a)) :=
    isRVSet_inter U.definable (isRVSet_mixedFiber (V.unitForm.addBranch_definable hm hl tag htag) a)
  have hl := hd R (le_max_left _ _) (le_max_left _ _) 1 DefFnRep.mixedRVOne
  have hr := hd T (le_max_right _ _) (le_max_right _ _) _ DefFnRep.mixedRVNegOne
  have hdisj : Disjoint (B left) (B right) := Set.disjoint_left.mpr fun t ht hu =>
    DefFnRep.rvNegOne_ne_one ((T.unitForm.addBranch_last hu.2).symm.trans (R.unitForm.addBranch_last ht.2))
  have hsplit : B left ∪ B right = U.carrier := Set.ext fun _ =>
    ⟨fun h => h.elim And.left And.left, fun h => h.1.elim
      (fun hl => Or.inl ⟨h, hl⟩) (fun hr => Or.inr ⟨h, hr⟩)⟩
  have branchIso (V : ΓRep S A) (hm : V.m ≤ m) (hl : V.l ≤ l) (tag : RV0 O)
      (hdef : isRVSet M₀ (baseAt S a) (B (V.unitForm.addBranch hm hl tag a)))
      (hmem : ∀ t, V.unitForm.addBranch hm hl tag a t → (a, t) ∈ Q.carrier)
      (hform : ∀ t (ht : V.unitForm.addBranch hm hl tag a t),
        Q.form ⟨(a, t), hmem t ht⟩ = V.form ⟨(a, V.unitForm.addDecode hm hl t), ht.1⟩) :
      (U.restrict _ hdef (hsub _)).Isomorphic (V.fiberComponent a i) := by
    let W := V.unitForm
    let D := B (W.addBranch hm hl tag a)
    let Vf := V.fiberComponent a i
    have hpad (x : Fin (V.m + V.l) → RV0 O) :
        (∀ j : Fin V.m, W.addTuple (l := l) tag x (Fin.castAdd (l + 1) (Fin.castLE hm j)) =
          x (Fin.castAdd V.l j)) ∧
          ∀ j : Fin m, V.m ≤ j.val → W.addTuple tag x (Fin.castAdd (l + 1) j) = 0 :=
      ⟨fun j => by
        exact (W.addTuple_struct tag x (Fin.castLE hm j)).trans (dif_pos j.isLt),
        fun j hj => (W.addTuple_struct tag x j).trans (dif_neg (Nat.not_lt.mpr hj))⟩
    have hcard (x : Fin (V.m + V.l) → RV0 O) :
        (RVLeObject.support (W.addTuple (m := m) tag x ∘ Fin.castAdd (l + 1))).card =
          (RVLeObject.support (x ∘ Fin.castAdd V.l)).card := by
      simpa only [Finset.card_map] using congrArg Finset.card
        (DefFnRep.support_eq_map_of_padding hm (x ∘ Fin.castAdd V.l)
          (W.addTuple tag x ∘ Fin.castAdd (l + 1)) (hpad x).1 (hpad x).2)
    let f (t : D) : Vf.carrier := ⟨W.addDecode hm hl t.val, ⟨t.property.2.1, by
      have he := congrArg (fun z : Fin (m + (l + 1)) → RV0 O =>
        (RVLeObject.support (z ∘ Fin.castAdd (l + 1))).card) t.property.2.2
      exact (hcard _).symm.trans (he.trans t.property.1.2)⟩⟩
    let e : D ≃ Vf.carrier := Equiv.ofBijective f ⟨fun t u h => Subtype.ext (by
        exact t.property.2.2.symm.trans
          ((congrArg (W.addTuple tag) (congrArg Subtype.val h)).trans u.property.2.2)), fun x => by
      let t : Fin (m + (l + 1)) → RV0 O := W.addTuple tag x.val
      have ht := W.addBranch_tuple hm hl tag x.property.1
      have htu : t ∈ U.carrier := ⟨hmem t ht, (hcard x.val).trans x.property.2⟩
      exact ⟨⟨t, htu, ht⟩, Subtype.ext (W.addDecode_addTuple hm hl tag x.val)⟩⟩
    apply gammaIso_of_label_form I _ Vf e
    · exact rvGraph_comp_coords (fun t : D => t.val)
        (definable_identity_label M₀ (baseAt S a) hdef) (W.addIndex hm hl)
    · intro t
      let x := W.addDecode hm hl t.val
      have hp : ∀ j : Fin V.m, t.val (Fin.castAdd (l + 1) (Fin.castLE hm j)) =
          x (Fin.castAdd V.l j) := fun j =>
        (congrFun t.property.2.2 _).symm.trans ((hpad x).1 j)
      have hz : ∀ j : Fin m, V.m ≤ j.val → t.val (Fin.castAdd (l + 1) j) = 0 :=
        fun j hj => (congrFun t.property.2.2 _).symm.trans ((hpad x).2 j hj)
      exact (DefFnRep.support_label_eq_of_padding hm _ _ hp hz (e t).property.2 t.property.1.2).symm
    · intro t
      apply WithZero.coe_injective
      exact (WithZero.coe_unzero _).trans ((hform t.val t.property.2).trans (WithZero.coe_unzero _).symm)
  apply GradedScissors.cls_eq_add (C := muGammaRV M₀ (baseAt S a))
  exact ⟨B left, B right, hl, hr, hsub left, hsub right, hdisj, hsplit,
    branchIso R (le_max_left _ _) (le_max_left _ _) 1 hl (fun _ => Or.inl)
      (fun t ht => R.addForm_left T (p := ⟨(a, t), Or.inl ht⟩) ht),
    branchIso T (le_max_right _ _) (le_max_right _ _) _ hr (fun _ => Or.inr)
      (fun t ht => R.addForm_right T (p := ⟨(a, t), Or.inr ht⟩) ht)⟩

theorem value_add (R T : ΓRep S A) (a : Fin n → K)
    (I : RVRegularityInputs (baseAt S a)) : (R.add T).value a = R.value a + T.value a := by
  unfold value
  rw [← map_add, ← sum_gammaFiberComponents R a _ (le_max_left R.m T.m),
    ← sum_gammaFiberComponents T a _ (le_max_right R.m T.m), ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun (i : Fin (max R.m T.m + 1)) _ =>
    cls_add_gammaFiberComponent R T a i.val I)

private theorem rightTuple_struct {k : ℕ} (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    (t : Fin (R.m + R.l) → RV0 O) (w : W.carrier) :
    R.rightTuple W t w ∘ Fin.castAdd (R.l + (W.arity + W.arity)) =
      combine (t ∘ Fin.castAdd R.l) (W.label w) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [rightTuple]

private theorem rightTuple_degree {k : ℕ} (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    (t : Fin (R.m + R.l) → RV0 O) (w : W.carrier) :
    (RVLeObject.support (R.rightTuple W t w ∘ Fin.castAdd (R.l + (W.arity + W.arity)))).card =
      (RVLeObject.support (t ∘ Fin.castAdd R.l)).card + k := by
  rw [R.rightTuple_struct W t w, DefFnRep.card_support_combine, RVLeObject.support_eq_univ (W.nonzero w)]
  simp

private theorem fiberComponent_smulObj_iso {k : ℕ} (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    (a : Fin n → K) (i : ℕ) (I : RVRegularityInputs (baseAt S a)) :
    ((R.fiberComponent a i).prod (gammaBaseChangeObj (le_baseAt a) W)).Isomorphic
      ((R.smulObj W).fiberComponent a (i + k)) := by
  let U := R.fiberComponent a i
  let V := gammaBaseChangeObj (le_baseAt a) W
  let Q := (R.smulObj W).fiberComponent a (i + k)
  let B := U.prod V
  let left (x : B.carrier) : U.carrier := RVObject.productLeft U.toRVObject V.toRVObject x
  let right (x : B.carrier) : W.carrier := RVObject.productRight U.toRVObject V.toRVObject x
  let F (x : B.carrier) : Q.carrier := ⟨R.rightTuple W (left x).val (right x),
    ⟨(R.mem_rightCarrier W).mpr ⟨_, _, (left x).property.1, rfl⟩,
      (R.rightTuple_degree W (left x).val (right x)).trans (congrArg (· + k) (left x).property.2)⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · intro x y h
      have he := congrArg Subtype.val h
      have hL := congrArg (R.rightFiber (q := k) (d := W.arity + W.arity)) he
      have hR := congrArg (fun t => decodeScalar (R.rightTags (q := k) (d := W.arity + W.arity) t)) he
      change R.rightFiber (R.rightTuple W (left x).val (right x)) =
        R.rightFiber (R.rightTuple W (left y).val (right y)) at hL
      change decodeScalar (R.rightTags (R.rightTuple W (left x).val (right x))) =
        (decodeScalar (R.rightTags (R.rightTuple W (left y).val (right y))) : Fin W.arity → RV0 O) at hR
      have hl := (R.rightFiber_rightTuple W (left x).val (right x)).symm.trans
        (hL.trans (R.rightFiber_rightTuple W (left y).val (right y)))
      have hd (z : B.carrier) : decodeScalar (R.rightTags (R.rightTuple W (left z).val (right z))) =
          (right z).val :=
        (congrArg decodeScalar (R.rightTags_rightTuple W (left z).val (right z))).trans
          (decodeScalar_encodeScalar _)
      have hr := (hd x).symm.trans (hR.trans (hd y))
      exact Subtype.ext ((combine_split x.val).symm.trans ((congrArg₂ combine hl hr).trans (combine_split y.val)))
    · intro z
      obtain ⟨t, w, ht, he⟩ := (R.mem_rightCarrier W).mp z.property.1
      have hc := z.property.2
      change (RVLeObject.support (z.val ∘ Fin.castAdd (R.l + (W.arity + W.arity)))).card = i + k at hc
      rw [← he] at hc
      have ht' : t ∈ U.carrier := ⟨ht, Nat.add_right_cancel ((R.rightTuple_degree W t w).symm.trans hc)⟩
      let x : B.carrier := ⟨combine t w.val,
        combine_mem_productCarrier (U := U.toRVObject) (V := V.toRVObject) ht' w.property⟩
      have hL : left x = ⟨t, ht'⟩ := Subtype.ext (combine_comp_inl _ _)
      have hR : right x = w := Subtype.ext (combine_comp_inr _ _)
      refine ⟨x, Subtype.ext ?_⟩
      change R.rightTuple W (left x).val (right x) = z.val
      rwa [hL, hR]
  let e := Equiv.ofBijective F hF
  have hg : SortedDefinableOver M₀ (baseAt S a).carrier
      (rvGraph (X := CanonicalSort O) fun x : B.carrier => (e x).val) := by
    let f : Fin (R.m + R.l) → Fin B.arity ⊕ Fin Q.arity := Sum.inl ∘ finSumFinEquiv ∘ Sum.inl
    let g : Fin W.arity → Fin B.arity ⊕ Fin Q.arity := Sum.inl ∘ finSumFinEquiv ∘ Sum.inr
    have hd := isRVSet_mixedFiber (R.rightTuple_definable W (I := Fin n) f g Sum.inr) a
    have h := isRVSet_inter (isRVSet_precomp Sum.inl B.definable) hd
    change isRVSet M₀ (baseAt S a) {t : Fin B.arity ⊕ Fin Q.arity → RV0 O |
      ∃ x : B.carrier, x.val = t ∘ Sum.inl ∧ (F x).val = t ∘ Sum.inr}
    convert h using 1
    ext t
    constructor
    · rintro ⟨⟨x, hx⟩, rfl, he⟩
      exact ⟨hx, hx.2, he⟩
    · rintro ⟨hx, hw, he⟩
      exact ⟨⟨_, hx⟩, rfl, he⟩
  refine gammaIso_of_label_form I B Q e hg (fun x => ?_) (fun x => ?_)
  · have hlabel (t : U.carrier) (w : W.carrier) (z : Fin (R.m + k) → RV0 O)
        (hz : z = combine (t.val ∘ Fin.castAdd R.l) (W.label w))
        (hc : (RVLeObject.support z).card = i + k) :
        z ∘ (RVLeObject.support z).orderEmbOfFin hc = combine (U.label t) (W.label w) := by
      subst z
      exact DefFnRep.support_label_eq_of_combine_right _ _ (W.nonzero w) t.property.2 hc
    exact hlabel (left x) (right x) _ (R.rightTuple_struct W (left x).val (right x)) (F x).property.2
  · apply WithZero.coe_injective
    change ((U.form (left x) * W.form (right x) : SignedValueGroup O) : Γ₀) =
      (Q.form (F x) : Γ₀)
    rw [WithZero.coe_mul]
    exact ((congrArg (· * (W.form (right x) : Γ₀)) (WithZero.coe_unzero _)).trans
      (R.rightForm_rightTuple W (left x).property.1 (right x)).symm).trans
      (WithZero.coe_unzero _).symm

theorem fiberClass_smulObj {k : ℕ} (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    (a : Fin n → K) (I : RVRegularityInputs (baseAt S a)) :
    (R.smulObj W).fiberClass a = R.fiberClass a *
      (muGammaRV M₀ (baseAt S a)).cls (gammaBaseChangeObj (le_baseAt a) W) := by
  let C := muGammaRV M₀ (baseAt S a)
  let Q := R.smulObj W
  let f (i : ℕ) := C.cls (Q.fiberComponent a i)
  change (∑ i : Fin (R.m + k + 1), f i) = _
  rw [Fin.sum_univ_eq_sum_range f, show R.m + k + 1 = k + (R.m + 1) by omega,
    ← Fin.sum_univ_eq_sum_range f, Fin.sum_univ_add (a := k) (b := R.m + 1), fiberClass, Finset.sum_mul]
  have hzero : (∑ j : Fin k, C.cls (Q.fiberComponent a (Fin.castAdd (R.m + 1) j))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => GradedScissors.cls_eq_zero (C := C) ?_
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨t, w, ht, rfl⟩ := (R.mem_rightCarrier W).mp hz.1
    have hc := hz.2
    change (RVLeObject.support (R.rightTuple W t w ∘
      Fin.castAdd (R.l + (W.arity + W.arity)))).card = j.val at hc
    rw [R.rightTuple_degree] at hc
    have := j.isLt
    omega
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  change C.cls (Q.fiberComponent a (k + j.val)) = _
  rw [Nat.add_comm k j.val, ← cls_prod I.laws I.sat]
  exact (GradedScissors.cls_eq_of_iso (C := C) (R.fiberComponent_smulObj_iso W a j I)).symm

theorem value_smulObj {k : ℕ} (W : MuGammaRVObject M₀ S k) (R : ΓRep S A) (a : Fin n → K)
    (I : RVRegularityInputs (baseAt S a)) :
    (R.smulObj W).value a = R.value a *
      gammaIspQuotientBaseChange (le_baseAt a) ((gammaIspRingCon S).mk' ((muGammaRV M₀ S).cls W)) := by
  rw [gammaIspQuotientBaseChange_cls, value, R.fiberClass_smulObj W a I, map_mul, value]

theorem add_equiv (I : VFDimensionInputs (J := L) (P := P) S)
    (Ireg : ∀ a : Fin n → K, RVRegularityInputs (baseAt S a))
    {R R' T T' : ΓRep S A} (h : R.Equiv R') (h' : T.Equiv T') :
    (R.add T).Equiv (R'.add T') := by
  obtain ⟨N, hN, dN, h⟩ := h
  obtain ⟨M, hM, dM, h'⟩ := h'
  refine ⟨N ∪ M, hN.or hM, DefFnRep.exceptional_union I hN hM dN dM, fun a ha hn => ?_⟩
  rw [value_add _ _ _ (Ireg a), value_add _ _ _ (Ireg a),
    h a ha fun hn' => hn (Or.inl hn'), h' a ha fun hm => hn (Or.inr hm)]

theorem smul_representable (Ireg : ∀ a : Fin n → K, RVRegularityInputs (baseAt S a))
    (q : ΓQ S) (R : ΓRep S A) :
    ∃ T : ΓRep S A, ∀ a, T.value a = R.value a * gammaIspQuotientBaseChange (le_baseAt a) q := by
  revert R
  obtain ⟨q, rfl⟩ := (gammaIspRingCon S).mk'_surjective q
  obtain ⟨f, rfl⟩ := (ringConGen ((muGammaRV M₀ S).Rel ℕ)).mk'_surjective q
  let π := (gammaIspRingCon S).mk'.comp (ringConGen ((muGammaRV M₀ S).Rel ℕ)).mk'
  change ∀ R : ΓRep S A, ∃ T : ΓRep S A, ∀ a,
    T.value a = R.value a * gammaIspQuotientBaseChange (le_baseAt a) (π f)
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    intro R
    rw [eq_natCast (algebraMap ℕ (FreeAlgebra ℕ (muGammaRV M₀ S).Generator)) r, map_natCast]
    induction r with
    | zero =>
      exact ⟨zero S A, fun a => by
        letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspRingCon (baseAt S a))
        simp [value_zero]⟩
    | succ r ih =>
      obtain ⟨T, hT⟩ := ih
      exact ⟨T.add R, fun a => by
        letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspRingCon (baseAt S a))
        rw [T.value_add R a (Ireg a), hT a, Nat.cast_succ, map_add, map_one, mul_add, mul_one]⟩
  | grade1 g =>
    intro R
    exact ⟨R.smulObj g.2, fun a => R.value_smulObj g.2 a (Ireg a)⟩
  | mul f g hf hg =>
    intro R
    obtain ⟨T, hT⟩ := hf R
    obtain ⟨U, hU⟩ := hg T
    exact ⟨U, fun a => by
      letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspRingCon (baseAt S a))
      rw [hU a, hT a, map_mul, map_mul, mul_assoc]⟩
  | add f g hf hg =>
    intro R
    obtain ⟨T, hT⟩ := hf R
    obtain ⟨U, hU⟩ := hg R
    exact ⟨T.add U, fun a => by
      letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspRingCon (baseAt S a))
      rw [T.value_add U a (Ireg a), hT a, hU a, map_add, map_add, mul_add]⟩

@[expose] def smulRep (Ireg : ∀ a : Fin n → K, RVRegularityInputs (baseAt S a))
    (q : ΓQ S) (R : ΓRep S A) : ΓRep S A :=
  (smul_representable Ireg q R).choose

theorem value_smulRep (Ireg : ∀ a : Fin n → K, RVRegularityInputs (baseAt S a))
    (q : ΓQ S) (R : ΓRep S A) (a : Fin n → K) :
    (R.smulRep Ireg q).value a = R.value a * gammaIspQuotientBaseChange (le_baseAt a) q :=
  (smul_representable Ireg q R).choose_spec a

end DefFnGammaRep

@[expose, instance_reducible] def DefFnGamma.instAddCommMonoid (I : VFDimensionInputs (J := L) (P := P) S)
    (Ireg : ∀ a : Fin n → K, RVRegularityInputs (baseAt S a)) (A : Set (Fin n → K)) :
    AddCommMonoid (ΓFn I A) :=
  let zero : ΓFn I A := ⟦DefFnGammaRep.zero S A⟧
  let add : ΓFn I A → ΓFn I A → ΓFn I A :=
    Quotient.map₂ DefFnGammaRep.add fun {_ _} h {_ _} h' => DefFnGammaRep.add_equiv I Ireg h h'
  { zero := zero
    add := add
    nsmul := @nsmulRec _ ⟨zero⟩ ⟨add⟩
    zero_add := Quotient.ind fun R => Quotient.sound <| DefFnGammaRep.equiv_of_value_eq fun a => by
      letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspRingCon (baseAt S a))
      rw [DefFnGammaRep.value_add _ _ _ (Ireg a), DefFnGammaRep.value_zero, zero_add]
    add_zero := Quotient.ind fun R => Quotient.sound <| DefFnGammaRep.equiv_of_value_eq fun a => by
      letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspRingCon (baseAt S a))
      rw [DefFnGammaRep.value_add _ _ _ (Ireg a), DefFnGammaRep.value_zero, add_zero]
    add_assoc x y z := Quotient.inductionOn₃ x y z fun R T U =>
      Quotient.sound <| DefFnGammaRep.equiv_of_value_eq fun a => by
        letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspRingCon (baseAt S a))
        rw [(R.add T).value_add U a (Ireg a), R.value_add T a (Ireg a),
          R.value_add (T.add U) a (Ireg a), T.value_add U a (Ireg a), add_assoc]
    add_comm x y := Quotient.inductionOn₂ x y fun R T =>
      Quotient.sound <| DefFnGammaRep.equiv_of_value_eq fun a => by
        letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspRingCon (baseAt S a))
        rw [R.value_add T a (Ireg a), T.value_add R a (Ireg a), add_comm] }

/-- A right semimodule is a Lean module over the opposite semiring. -/
@[expose, instance_reducible] def DefFnGamma.instModule (I : VFDimensionInputs (J := L) (P := P) S)
    (Ireg : ∀ a : Fin n → K, RVRegularityInputs (baseAt S a)) (A : Set (Fin n → K)) :
    letI addition := DefFnGamma.instAddCommMonoid I Ireg A
    Module (ΓQ S)ᵐᵒᵖ (ΓFn I A) := by
  letI addition := DefFnGamma.instAddCommMonoid I Ireg A
  let smul (q : (ΓQ S)ᵐᵒᵖ) : ΓFn I A → ΓFn I A :=
    Quotient.map (DefFnGammaRep.smulRep Ireg q.unop) fun {_ _} ⟨B, hB, dB, h⟩ =>
      ⟨B, hB, dB, fun a ha hn => by
        rw [DefFnGammaRep.value_smulRep, DefFnGammaRep.value_smulRep, h a ha hn]⟩
  refine
    { smul := smul
      one_smul := Quotient.ind fun R => Quotient.sound <| DefFnGammaRep.equiv_of_value_eq fun a => ?_
      mul_smul := fun q p => Quotient.ind fun R =>
        Quotient.sound <| DefFnGammaRep.equiv_of_value_eq fun a => ?_
      smul_zero := fun q => Quotient.sound <| DefFnGammaRep.equiv_of_value_eq fun a => ?_
      smul_add := fun q x y => Quotient.inductionOn₂ x y fun R T =>
        Quotient.sound <| DefFnGammaRep.equiv_of_value_eq fun a => ?_
      add_smul := fun q p => Quotient.ind fun R =>
        Quotient.sound <| DefFnGammaRep.equiv_of_value_eq fun a => ?_
      zero_smul := Quotient.ind fun R => Quotient.sound <| DefFnGammaRep.equiv_of_value_eq fun a => ?_ }
  all_goals
    letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspRingCon (baseAt S a))
    simp only [DefFnGammaRep.value_smulRep, DefFnGammaRep.value_zero, DefFnGammaRep.value_add _ _ _ (Ireg a),
      MulOpposite.unop_one, MulOpposite.unop_zero, MulOpposite.unop_mul, MulOpposite.unop_add,
      map_one, map_zero, map_add, map_mul, one_mul, zero_mul, mul_zero, mul_one, mul_assoc, mul_add, add_mul]

theorem DefFnGamma.zero_def (I : VFDimensionInputs (J := L) (P := P) S)
    (Ireg : ∀ a : Fin n → K, RVRegularityInputs (baseAt S a)) (A : Set (Fin n → K)) :
    letI addition := DefFnGamma.instAddCommMonoid I Ireg A
    (0 : ΓFn I A) = ⟦DefFnGammaRep.zero S A⟧ := rfl

theorem DefFnGamma.add_mk (I : VFDimensionInputs (J := L) (P := P) S)
    (Ireg : ∀ a : Fin n → K, RVRegularityInputs (baseAt S a)) (R T : ΓRep S A) :
    letI addition := DefFnGamma.instAddCommMonoid I Ireg A
    (⟦R⟧ + ⟦T⟧ : ΓFn I A) = ⟦R.add T⟧ := rfl

theorem DefFnGamma.subsingleton (I : VFDimensionInputs (J := L) (P := P) S)
    (hA : MP S (R := Empty) (fun v _ => v ∈ A))
    (hdim : VFDimLT (O := O) {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) |
      x .vf ∈ A} n) : Subsingleton (ΓFn I A) :=
  ⟨fun x y => Quotient.inductionOn₂ x y fun _ _ =>
    Quotient.sound ⟨A, hA, hdim, fun _ ha hn => (hn ha).elim⟩⟩

theorem DefFnGamma.smul_mk (I : VFDimensionInputs (J := L) (P := P) S)
    (Ireg : ∀ a : Fin n → K, RVRegularityInputs (baseAt S a)) {k : ℕ}
    (W : MuGammaRVObject M₀ S k) (R : ΓRep S A) :
    letI addition := DefFnGamma.instAddCommMonoid I Ireg A
    letI scalars := DefFnGamma.instModule I Ireg A
    (MulOpposite.op ((gammaIspRingCon S).mk' ((muGammaRV M₀ S).cls W)) • ⟦R⟧ : ΓFn I A) =
      ⟦R.smulObj W⟧ := by
  let q := (gammaIspRingCon S).mk' ((muGammaRV M₀ S).cls W)
  change (Quotient.mk _ (R.smulRep Ireg q) : ΓFn I A) = ⟦R.smulObj W⟧
  exact Quotient.sound (DefFnGammaRep.equiv_of_value_eq fun a => by
    rw [R.value_smulRep, R.value_smulObj W a (Ireg a)])

structure DiamondGammaFunctionModule (S : SortedSubstructure M₀) (A : Set (Fin n → K)) where
  addition : AddCommMonoid (ΓDFn S A)
  scalars : letI _addInstance := addition
            Module (ΓQdb S)ᵐᵒᵖ (ΓDFn S A)
  eval_zero (a : A) : DefFnGammaDiamond.value addition.zero a = 0
  eval_add (f g : ΓDFn S A) (a : A) : DefFnGammaDiamond.value (addition.add f g) a = f.value a + g.value a
  eval_scalar {k : ℕ} (W : (muGammaRVdb M₀ S).Obj k) (f : ΓDFn S A) (a : A) :
    DefFnGammaDiamond.value
      (scalars.smul (MulOpposite.op ((gammaIspDbRingCon S).mk' ((muGammaRVdb M₀ S).cls W))) f) a =
      f.value a * (gammaIspDbRingCon (baseAt S a.val)).mk' ((muGammaRVdb M₀ (baseAt S a.val)).cls
        ⟨gammaBaseChangeObj (le_baseAt a.val) W.1, W.2⟩)

theorem DiamondGammaFunctionModule.eval_smul (M : DiamondGammaFunctionModule S A)
    (I : RVAlgebraInputs S) (q : (ΓQdb S)ᵐᵒᵖ) (f : ΓDFn S A) (a : A) :
    (M.scalars.smul q f).value a =
      f.value a * gammaIspDbQuotientBaseChange (le_baseAt a.val) q.unop := by
  letI _fiberScalars := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a.val))
  let C := muGammaRVdb M₀ S
  let π := (gammaIspDbRingCon S).mk'
  let F : C.Semiring →+ ΓQdb (baseAt S a.val) :=
    { toFun := fun c => (M.scalars.smul (MulOpposite.op (π c)) f).value a
      map_zero' := by
        rw [map_zero, MulOpposite.op_zero]
        exact (congrArg (fun y : ΓDFn S A => y.value a) (M.scalars.zero_smul f)).trans (M.eval_zero a)
      map_add' := fun c d => by
        rw [map_add, MulOpposite.op_add]
        exact (congrArg (fun y : ΓDFn S A => y.value a)
          (M.scalars.add_smul (MulOpposite.op (π c))
            (MulOpposite.op (π d)) f)).trans (M.eval_add _ _ a) }
  let G : C.Semiring →+ ΓQdb (baseAt S a.val) :=
    { toFun := fun c => f.value a * gammaIspDbQuotientBaseChange (le_baseAt a.val) (π c)
      map_zero' := by rw [map_zero, map_zero, mul_zero]
      map_add' := fun c d => by rw [map_add, map_add, mul_add] }
  have he : F = G := (muGammaRVdbPlusProducts I.laws I.sat).semiring_addHom_ext
    (f := F) (g := G) fun U => by
    change _ = f.value a * gammaIspDbQuotientBaseChange (le_baseAt a.val) (π (C.cls U))
    rw [gammaIspDbQuotientBaseChange_cls]
    exact M.eval_scalar U f a
  obtain ⟨c, hc⟩ := (gammaIspDbRingCon S).mk'_surjective q.unop
  have hh := DFunLike.congr_fun he c
  change (M.scalars.smul (MulOpposite.op (π c)) f).value a =
    f.value a * gammaIspDbQuotientBaseChange (le_baseAt a.val) (π c) at hh
  rw [show π c = q.unop from hc, MulOpposite.op_unop] at hh
  exact hh

@[expose] def DefFnDiamond.toGamma (f : DefFnDiamond S A) : ΓDFn S A :=
  Quotient.map (DefFnDiamondRep.toGamma cov) (fun {R T} h => funext fun a : A => by
    change (R.toGamma cov).value a.val = (T.toGamma cov).value a.val
    rw [R.value_toGamma cov a.val (regs a.val), T.value_toGamma cov a.val (regs a.val)]
    exact congrArg (ispDbQuotientToGamma (baseAt S a.val)) (congrFun h a)) f

theorem DefFnDiamond.value_toGamma (f : DefFnDiamond S A) (a : A) :
    (f.toGamma H fibers cov).value a = ispDbQuotientToGamma (baseAt S a.val) (f.value a) :=
  Quotient.inductionOn f fun R => R.value_toGamma cov a.val (regs a.val)

theorem DefFnDiamond.integral_toGamma (f : DefFnDiamond S A) :
    integralOnGammaDiamond H fibers cov Γ (f.toGamma H fibers cov) =
      ispDbQuotientToGamma S (integralOnDiamond H fibers cov f) :=
  Quotient.inductionOn f fun R => R.integral_toGamma H fibers cov Γ

include Γ in
theorem ispDbQuotientToGamma_surjective : Function.Surjective (ispDbQuotientToGamma S) := by
  intro y
  obtain ⟨y, rfl⟩ := (gammaIspDbRingCon S).mk'_surjective y
  obtain ⟨x, rfl⟩ := remark_5_26_db_surjective (S := S) Γ y
  exact ⟨(ispDbRingCon S).mk' x, rfl⟩

include H fibers cov Γ in
theorem DefFnDiamond.toGamma_surjective : Function.Surjective (DefFnDiamond.toGamma H fibers cov (A := A)) := by
  intro f
  refine Quotient.inductionOn f fun R => ?_
  obtain ⟨U, rfl⟩ := DefFnGammaDiamondRep.exists_toGamma H cov Γ R
  exact ⟨⟦U⟧, rfl⟩

include H fibers cov Γ in
theorem exists_diamondGammaFunctionModule (A : Set (Fin n → K)) : Nonempty (DiamondGammaFunctionModule S A) := by
  let M := diamondFunctionModule H fibers cov A
  let F := DefFnDiamond.toGamma H fibers cov (A := A)
  let π := ispDbQuotientToGamma S
  let lift (f : ΓDFn S A) := (DefFnDiamond.toGamma_surjective H fibers cov Γ f).choose
  let scalar (q : ΓQdb S) := (ispDbQuotientToGamma_surjective (S := S) Γ q).choose
  have hl (f : ΓDFn S A) : F (lift f) = f :=
    (DefFnDiamond.toGamma_surjective H fibers cov Γ f).choose_spec
  have hq (q : ΓQdb S) : π (scalar q) = q :=
    (ispDbQuotientToGamma_surjective (S := S) Γ q).choose_spec
  let zero := F M.addition.zero
  let add (f g : ΓDFn S A) := F (M.addition.add (lift f) (lift g))
  let smul (q : (ΓQdb S)ᵐᵒᵖ) (f : ΓDFn S A) :=
    F (M.scalars.smul (MulOpposite.op (scalar q.unop)) (lift f))
  have hzero (a : A) : zero.value a = 0 := by
    dsimp only [zero, F]
    rw [DefFnDiamond.value_toGamma, M.eval_zero, map_zero]
  have hadd (f g : ΓDFn S A) (a : A) : (add f g).value a = f.value a + g.value a := by
    dsimp only [add, F]
    rw [DefFnDiamond.value_toGamma, M.eval_add, map_add,
      ← DefFnDiamond.value_toGamma H fibers cov (lift f),
      ← DefFnDiamond.value_toGamma H fibers cov (lift g)]
    change (F (lift f)).value a + (F (lift g)).value a = _
    rw [hl f, hl g]
  have hsmul (q : (ΓQdb S)ᵐᵒᵖ) (f : ΓDFn S A) (a : A) :
      (smul q f).value a = f.value a * gammaIspDbQuotientBaseChange (le_baseAt a.val) q.unop := by
    dsimp only [smul, F]
    rw [DefFnDiamond.value_toGamma, M.eval_smul H.rv, MulOpposite.unop_op, map_mul,
      ← DefFnDiamond.value_toGamma H fibers cov (lift f),
      ← gammaIspDbQuotientBaseChange_toGamma, show π (scalar q.unop) = q.unop from hq _]
    change (F (lift f)).value a * _ = _
    rw [hl f]
  let addition : AddCommMonoid (ΓDFn S A) :=
    { zero := zero, add := add, nsmul := @nsmulRec _ ⟨zero⟩ ⟨add⟩
      zero_add := fun f => DefFnGammaDiamond.ext fun a => by
        letI _fiberScalars := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a.val))
        change (add zero f).value a = f.value a
        rw [hadd, hzero, zero_add]
      add_zero := fun f => DefFnGammaDiamond.ext fun a => by
        letI _fiberScalars := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a.val))
        change (add f zero).value a = f.value a
        rw [hadd, hzero, add_zero]
      add_assoc := fun f g h => DefFnGammaDiamond.ext fun a => by
        letI _fiberScalars := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a.val))
        change (add (add f g) h).value a = (add f (add g h)).value a
        simp only [hadd, add_assoc]
      add_comm := fun f g => DefFnGammaDiamond.ext fun a => by
        letI _fiberScalars := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a.val))
        change (add f g).value a = (add g f).value a
        rw [hadd, hadd, add_comm] }
  refine ⟨{ addition := addition
            scalars := { smul := smul
                         one_smul := fun f => DefFnGammaDiamond.ext fun a => ?one
                         mul_smul := fun q p f => DefFnGammaDiamond.ext fun a => ?mul
                         smul_zero := fun q => DefFnGammaDiamond.ext fun a => ?smulZero
                         smul_add := fun q f g => DefFnGammaDiamond.ext fun a => ?smulAdd
                         add_smul := fun q p f => DefFnGammaDiamond.ext fun a => ?addSmul
                         zero_smul := fun f => DefFnGammaDiamond.ext fun a => ?zeroSmul }
            eval_zero := hzero
            eval_add := hadd
            eval_scalar := fun W f a => ?evalScalar }⟩
  all_goals letI _fiberScalars := RingCon.instSemiringQuotient (gammaIspDbRingCon (baseAt S a.val))
  case one =>
    change (smul 1 f).value a = f.value a
    rw [hsmul, MulOpposite.unop_one, map_one, mul_one]
  case mul =>
    change (smul (q * p) f).value a = (smul q (smul p f)).value a
    simp only [hsmul, MulOpposite.unop_mul, map_mul, mul_assoc]
  case smulZero =>
    change (smul q zero).value a = zero.value a
    rw [hsmul, hzero, zero_mul]
  case smulAdd =>
    change (smul q (add f g)).value a = (add (smul q f) (smul q g)).value a
    simp only [hsmul, hadd, add_mul]
  case addSmul =>
    change (smul (q + p) f).value a = (add (smul q f) (smul p f)).value a
    simp only [hsmul, hadd, MulOpposite.unop_add, map_add, mul_add]
  case zeroSmul =>
    change (smul 0 f).value a = zero.value a
    rw [hsmul, hzero, MulOpposite.unop_zero, map_zero, mul_zero]
  case evalScalar =>
    exact (hsmul _ f a).trans (congrArg _ (gammaIspDbQuotientBaseChange_cls (le_baseAt a.val) W))

@[expose] def diamondGammaFunctionModule (A : Set (Fin n → K)) : DiamondGammaFunctionModule S A :=
  Classical.choice (exists_diamondGammaFunctionModule H fibers cov Γ A)

theorem integralOnGamma_zero :
    letI addition := DefFnGamma.instAddCommMonoid dimS regs A
    integralOnGamma H fibers cov Γ (0 : ΓFn dimS A) = 0 := by
  letI _addition := DefFnGamma.instAddCommMonoid dimS regs A
  change (DefFnGammaRep.zero S A).integral H fibers cov Γ = 0
  unfold DefFnGammaRep.integral DefFnGammaRep.liftClass
  rw [Finset.sum_eq_zero, map_zero]
  intro J _
  apply GradedScissors.cls_eq_zero (C := muGammaVF S)
  exact Set.eq_empty_of_forall_notMem fun _ h => h.1.1

theorem DefFnGammaRep.integral_add (R T : ΓRep S A) :
    (R.add T).integral H fibers cov Γ = R.integral H fibers cov Γ + T.integral H fibers cov Γ := by
  obtain ⟨U, rfl⟩ := R.exists_toGamma H.dim H.prep Γ
  obtain ⟨V, rfl⟩ := T.exists_toGamma H.dim H.prep Γ
  rw [← U.toGamma_add V, DefFnRep.integral_toGamma, U.integral_add H fibers cov V,
    map_add, DefFnRep.integral_toGamma, DefFnRep.integral_toGamma]

theorem integralOnGamma_add :
    letI addition := DefFnGamma.instAddCommMonoid dimS regs A
    ∀ f g : ΓFn dimS A, integralOnGamma H fibers cov Γ (f + g) =
      integralOnGamma H fibers cov Γ f + integralOnGamma H fibers cov Γ g := by
  letI _addition := DefFnGamma.instAddCommMonoid dimS regs A
  intro f g
  exact Quotient.inductionOn₂ f g fun R T => R.integral_add H fibers cov Γ T

theorem integralOnGamma_linear :
    letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspRingCon S)
    letI addition := DefFnGamma.instAddCommMonoid dimS regs A
    letI scalars := DefFnGamma.instModule dimS regs A
    ∃ f : ΓFn dimS A →ₗ[(ΓQ S)ᵐᵒᵖ] ΓQ S, ∀ x, f x = integralOnGamma H fibers cov Γ x := by
  letI _quotientSemiring := RingCon.instSemiringQuotient (gammaIspRingCon S)
  letI _addition := DefFnGamma.instAddCommMonoid dimS regs A
  letI _scalars := DefFnGamma.instModule dimS regs A
  refine ⟨{ toFun := integralOnGamma H fibers cov Γ
            map_add' := integralOnGamma_add H fibers cov Γ
            map_smul' := ?_ }, fun _ => rfl⟩
  intro q f
  let C := muGammaRV M₀ S
  let π := (gammaIspRingCon S).mk'
  let F : C.Semiring →+ ΓQ S :=
    { toFun := fun x => integralOnGamma H fibers cov Γ (MulOpposite.op (π x) • f)
      map_zero' := by rw [map_zero, MulOpposite.op_zero, zero_smul, integralOnGamma_zero]
      map_add' := fun x y => by
        rw [map_add, MulOpposite.op_add, add_smul, integralOnGamma_add] }
  let G := (AddMonoidHom.mulLeft (integralOnGamma H fibers cov Γ f)).comp π.toAddMonoidHom
  have h : F = G := (muGammaRVPlusProducts H.rv.laws H.rv.sat).semiring_addHom_ext
    (f := F) (g := G) fun W => by
    change integralOnGamma H fibers cov Γ (MulOpposite.op (π (C.cls W)) • f) =
      integralOnGamma H fibers cov Γ f * π (C.cls W)
    refine Quotient.inductionOn f fun R => ?_
    obtain ⟨U, rfl⟩ := R.exists_toGamma H.dim H.prep Γ
    obtain ⟨V, rfl⟩ := MuGammaRVObject.exists_toGamma_eq Γ W
    have hvalue : (U.toGamma.smulObj V.toGamma).Equiv (U.smulRight V).toGamma :=
      DefFnGammaRep.equiv_of_value_eq fun a => by
        rw [DefFnGammaRep.value_smulObj _ _ _ (regs a), U.value_toGamma a,
          (U.smulRight V).value_toGamma a, U.value_smulRight V a (regs a), map_mul,
          ← gammaIspQuotientBaseChange_toGamma, ispQuotientToGamma_cls]
    change integralOnGamma H fibers cov Γ (MulOpposite.op (π (C.cls V.toGamma)) •
      (⟦U.toGamma⟧ : ΓFn dimS A)) = U.toGamma.integral H fibers cov Γ * π (C.cls V.toGamma)
    rw [DefFnGamma.smul_mk dimS regs]
    change (U.toGamma.smulObj V.toGamma).integral H fibers cov Γ = _
    rw [DefFnGammaRep.integral_congr H fibers cov Γ hvalue, DefFnRep.integral_toGamma,
      U.integral_smulRight H fibers cov V, map_mul, DefFnRep.integral_toGamma,
      ispQuotientToGamma_cls]
  obtain ⟨x, hx⟩ := (gammaIspRingCon S).mk'_surjective q.unop
  have he := DFunLike.congr_fun h x
  change integralOnGamma H fibers cov Γ (MulOpposite.op (π x) • f) =
    integralOnGamma H fibers cov Γ f * π x at he
  rw [show π x = q.unop from hx, MulOpposite.op_unop] at he
  exact he

theorem integralOnGammaDiamond_zero (M : DiamondGammaFunctionModule S A) :
    integralOnGammaDiamond H fibers cov Γ M.addition.zero = 0 := by
  have hz : (⟦DefFnGammaDiamondRep.zero S A⟧ : ΓDFn S A) = M.addition.zero := by
    apply DefFnGammaDiamond.ext
    intro a
    rw [M.eval_zero]
    change (DefFnGammaDiamondRep.zero S A).value a.val = 0
    unfold DefFnGammaDiamondRep.value DefFnGammaDiamondRep.fiberClass
    rw [Finset.sum_eq_zero, map_zero]
    intro J _
    apply Finset.sum_eq_zero
    intro i _
    apply GradedScissors.cls_eq_zero (C := muGammaRVdb M₀ (baseAt S a.val))
    exact Set.eq_empty_of_forall_notMem fun _ h => h.1.1
  rw [← hz]
  change (DefFnGammaDiamondRep.zero S A).integral H fibers cov Γ = 0
  unfold DefFnGammaDiamondRep.integral DefFnGammaDiamondRep.liftClass
  rw [Finset.sum_eq_zero, map_zero]
  intro J _
  apply GradedScissors.cls_eq_zero (C := muGammaVFDiamond S)
  exact Set.eq_empty_of_forall_notMem fun _ h => h.1.1

theorem integralOnGammaDiamond_linear :
    letI quotientSemiring := RingCon.instSemiringQuotient (gammaIspDbRingCon S)
    let M := diamondGammaFunctionModule H fibers cov Γ A
    letI addition := M.addition
    letI scalars := M.scalars
    ∃ f : ΓDFn S A →ₗ[(ΓQdb S)ᵐᵒᵖ] ΓQdb S,
      ∀ x, f x = integralOnGammaDiamond H fibers cov Γ x := by
  let M := diamondGammaFunctionModule H fibers cov Γ A
  let MRV := diamondFunctionModule H fibers cov A
  let F := DefFnDiamond.toGamma H fibers cov (A := A)
  let π := ispDbQuotientToGamma S
  letI _addition := M.addition
  letI _scalars := M.scalars
  letI _rvAddition := MRV.addition
  letI _rvScalars := MRV.scalars
  obtain ⟨e, he⟩ := integralOnDiamond_linear H fibers cov (A := A)
  refine ⟨{ toFun := integralOnGammaDiamond H fibers cov Γ
            map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro f g
    obtain ⟨u, rfl⟩ := DefFnDiamond.toGamma_surjective H fibers cov Γ f
    obtain ⟨v, rfl⟩ := DefFnDiamond.toGamma_surjective H fibers cov Γ g
    have h : F (MRV.addition.add u v) = M.addition.add (F u) (F v) := DefFnGammaDiamond.ext fun a => by
      rw [DefFnDiamond.value_toGamma, MRV.eval_add, map_add, M.eval_add,
        DefFnDiamond.value_toGamma, DefFnDiamond.value_toGamma]
    change integralOnGammaDiamond H fibers cov Γ (M.addition.add (F u) (F v)) = _
    rw [← h, DefFnDiamond.integral_toGamma, DefFnDiamond.integral_toGamma, DefFnDiamond.integral_toGamma]
    change π (integralOnDiamond H fibers cov (u + v)) =
      π (integralOnDiamond H fibers cov u) + π (integralOnDiamond H fibers cov v)
    rw [← he, ← he, ← he, map_add, map_add]
  · intro q f
    obtain ⟨u, rfl⟩ := DefFnDiamond.toGamma_surjective H fibers cov Γ f
    obtain ⟨p, hp⟩ := ispDbQuotientToGamma_surjective (S := S) Γ q.unop
    have h : F (MRV.scalars.smul (MulOpposite.op p) u) = M.scalars.smul q (F u) :=
      DefFnGammaDiamond.ext fun a => by
        rw [DefFnDiamond.value_toGamma, MRV.eval_smul H.rv, MulOpposite.unop_op, map_mul,
          ← gammaIspDbQuotientBaseChange_toGamma, hp, M.eval_smul H.rv, DefFnDiamond.value_toGamma]
    change integralOnGammaDiamond H fibers cov Γ (M.scalars.smul q (F u)) =
      integralOnGammaDiamond H fibers cov Γ (F u) * q.unop
    rw [← h, DefFnDiamond.integral_toGamma, DefFnDiamond.integral_toGamma, ← hp, ← map_mul]
    congr 1
    change integralOnDiamond H fibers cov (MulOpposite.op p • u) = integralOnDiamond H fibers cov u * p
    rw [← he, ← he]
    exact e.map_smul (MulOpposite.op p) u

/-! Coordinate slices and Fubini. These coordinate maps are shared with the RV convention. -/

@[expose] def coordProjectionGamma (D : Finset (Fin n)) (x : Fin n → K) : Fin D.card → K :=
  x ∘ D.orderEmbOfFin rfl

@[expose] def projectedDomainGamma (D : Finset (Fin n)) (A : Set (Fin n → K)) :=
  coordProjectionGamma D '' A

@[expose] def joinCoordsGamma (D : Finset (Fin n)) (a : Fin D.card → K) (x : Fin Dᶜ.card → K) :
    Fin n → K :=
  fun j => if h : j ∈ D then a ((D.orderIsoOfFin rfl).symm ⟨j, h⟩)
    else x ((Dᶜ.orderIsoOfFin rfl).symm ⟨j, Finset.mem_compl.mpr h⟩)

@[expose] def fiberDomainGamma (D : Finset (Fin n)) (A : Set (Fin n → K)) (a : Fin D.card → K) :=
  joinCoordsGamma D a ⁻¹' A

include S in
private theorem gammaMixedPred_fixNamed {I J R : Type} {r : ℕ} {Q : (I → K) → (R → RV0 O) → Prop}
    (h : MixedPred (O := O) (J := L) (P := P) S Q) (a : Fin r → K) (f : I → Fin r ⊕ J) :
    MixedPred (baseAt S a) (fun x t => Q (Sum.elim a x ∘ f) t) := by
  let U := VRVars J R
  let W := SumVariables (MixedVariables r Empty) U
  let ρ : ∀ s, VRVars I R s → W s
    | .vf => f
    | .rv => Sum.inr
  obtain ⟨φ, hφ⟩ := definable_scheme_at_fiber (M := M₀) (S := S)
    (fieldTupleAssignment a) _ (h.pullback_relabel ρ)
  exact ⟨φ, hφ⟩

include S in
theorem mixedPred_joinCoordsGamma {I : Type} {Q : (Fin n → K) → (I → RV0 O) → Prop}
    (h : MixedPred (O := O) (J := L) (P := P) S Q) (D : Finset (Fin n)) (a : Fin D.card → K) :
    MixedPred (O := O) (J := L) (P := P) (baseAt (L := L) (O := O) (P := P) S a)
      (fun x t => Q (joinCoordsGamma D a x) t) := by
  let ρ : Fin n → Fin D.card ⊕ Fin Dᶜ.card := fun j =>
    if hj : j ∈ D then .inl ((D.orderIsoOfFin rfl).symm ⟨j, hj⟩)
    else .inr ((Dᶜ.orderIsoOfFin rfl).symm ⟨j, Finset.mem_compl.mpr hj⟩)
  refine (gammaMixedPred_fixNamed h a ρ).congr fun x t => ?_
  have he : Sum.elim a x ∘ ρ = joinCoordsGamma D a x := by
    funext j
    by_cases hj : j ∈ D <;> simp [ρ, joinCoordsGamma, hj]
  rw [he]

include S in
@[expose] def DefFnGammaRep.slice (R : ΓRep S A) (D : Finset (Fin n)) (a : Fin D.card → K) :
    ΓRep (baseAt S a) (fiberDomainGamma D A a) where
  m := R.m
  l := R.l
  carrier := {p | (joinCoordsGamma D a p.1, p.2) ∈ R.carrier}
  subset _ h := R.subset _ h
  definable := mixedPred_joinCoordsGamma R.definable D a
  tag_ne_zero _ h := R.tag_ne_zero _ h
  finiteFibers x := R.finiteFibers (joinCoordsGamma D a x)
  form p := R.form ⟨_, p.property⟩
  form_ne_zero _ := R.form_ne_zero _
  form_graph := mixedPred_joinCoordsGamma R.form_graph D a

theorem DefFnGammaDiamondRep.slice_proper (R : ΓDRep S A) (D : Finset (Fin n)) (a : Fin D.card → K)
    (J : Finset (Fin R.m)) :
    MuGammaVFObject.IsProperInvariantObject ((R.toDefFnGammaRep.slice D a).patternPair J).sharp := by
  let V := R.toDefFnGammaRep.patternPair J
  let W := (R.toDefFnGammaRep.slice D a).patternPair J
  let f (v : Fin (Dᶜ.card + J.card) → K) : Fin (n + J.card) → K :=
    Fin.append (joinCoordsGamma D a (v ∘ Fin.castAdd J.card)) (v ∘ Fin.natAdd Dᶜ.card)
  have he (v : _) (t : _) : W.sharpPred v t ↔ V.sharpPred (f v) t := by
    have hl : f v ∘ Fin.castAdd J.card = joinCoordsGamma D a (v ∘ Fin.castAdd J.card) :=
      funext fun i => Fin.append_left _ _ i
    have hr : f v ∘ Fin.natAdd n = v ∘ Fin.natAdd Dᶜ.card :=
      funext fun i => Fin.append_right _ _ i
    change ((v ∘ Fin.castAdd J.card, t) ∈ W.carrier ∧
      rv O ∘ (v ∘ Fin.natAdd Dᶜ.card) = t ∘ Fin.castAdd R.l) ↔
      ((f v ∘ Fin.castAdd J.card, t) ∈ V.carrier ∧
      rv O ∘ (f v ∘ Fin.natAdd n) = t ∘ Fin.castAdd R.l)
    rw [hl, hr]
    rfl
  have hdisc {v b : Fin (Dᶜ.card + J.card) → K} {γ : O.ValueGroup} (hγ : γ ≠ 0)
      (hb : b ∈ openPolydisc O v γ) : f b ∈ openPolydisc O (f v) γ := by
    refine mem_openPolydisc.mpr fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [f, Fin.append_left, joinCoordsGamma]
      split
      · simpa using (zero_lt_iff.mpr hγ)
      · exact mem_openPolydisc.mp hb _
    · simpa only [f, Fin.append_right, Function.comp_apply] using
        mem_openPolydisc.mp hb (Fin.natAdd Dᶜ.card j)
  have hform (v : _) (t : _) (h : W.sharpPred v t) :
      MuGammaVFObject.formExt W.sharp (v, t) = MuGammaVFObject.formExt V.sharp (f v, t) := by
    refine (W.sharp_formExt_of_mem (p := (v, t)) h).trans (?_ : W.form _ = _)
    refine (Eq.trans ?_ (V.sharp_formExt_of_mem (p := (f v, t)) ((he _ _).1 h)).symm)
    exact congrArg R.form (Subtype.ext (Prod.ext (funext fun i => (Fin.append_left _ _ i).symm) rfl))
  have hp := R.proper J
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨γ, hγ, hbound⟩ := (isBoundedVF_iff _).mp hp.1.bounded
    refine (isBoundedVF_iff _).mpr ⟨γ, hγ, ?_⟩
    rintro _ ⟨⟨v, t⟩, hv, rfl⟩ i
    have hv' := (he v t).1 hv
    have h := hbound (f v) ⟨(f v, t), hv', rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have hj := h (Fin.castAdd J.card (Dᶜ.orderEmbOfFin rfl j))
      rw [show f v (Fin.castAdd J.card (Dᶜ.orderEmbOfFin rfl j)) = v (Fin.castAdd J.card j) from
        (Fin.append_left _ _ _).trans (congrFun (coordProjection_compl_joinCoords D a _) j)] at hj
      exact hj
    · have hj := h (Fin.natAdd n j)
      change O.valuation (f v (Fin.natAdd n (j : Fin J.card))) ≤ γ at hj
      rw [show f v (Fin.natAdd n (j : Fin J.card)) = v (Fin.natAdd Dᶜ.card j) from
        Fin.append_right _ _ j] at hj
      exact hj
  · refine isDoublyBoundedRV_mono hp.1.doublyBounded ?_
    rintro _ ⟨⟨v, t⟩, hv, rfl⟩
    exact ⟨(f v, t), (he v t).1 hv, rfl⟩
  · obtain ⟨γ, hγ, h⟩ := hp.1.radius
    refine ⟨γ, hγ, fun t => (isInvariant_const_iff hγ).2 ?_⟩
    intro v hv b hb
    exact (he b t).2 ((isInvariant_const_iff hγ).1 (h t) _ ((he v t).1 hv) (hdisc hγ hb))
  · obtain ⟨γ, hγ, h⟩ := hp.2.1
    refine ⟨γ, hγ, ?_⟩
    rintro ⟨v, t⟩ hv b hb hb'
    change MuGammaVFObject.formExt W.sharp (b, t) = MuGammaVFObject.formExt W.sharp (v, t)
    exact (hform b t hb').trans ((h (f v, t) ((he v t).1 hv) (f b) (hdisc hγ hb)
      ((he b t).1 hb')).trans (hform v t hv).symm)
  · obtain ⟨δ, hδ⟩ := hp.2.2
    refine ⟨δ, fun x => ?_⟩
    have hx : W.sharpPred (x.val .vf) (x.val .rv) := x.property
    let y : V.sharp.carrier := ⟨mixedPoint (f (x.val .vf)) (x.val .rv), (he _ _).1 hx⟩
    have hxy : W.sharp.form x = V.sharp.form y := by
      apply WithZero.coe_injective
      exact (gammaFormExt_eq W.sharp x.val x.property).symm.trans
        ((hform _ _ hx).trans (gammaFormExt_eq V.sharp y.val y.property))
    rw [hxy]
    exact hδ y

@[expose] def DefFnGammaDiamondRep.slice (R : ΓDRep S A) (D : Finset (Fin n)) (a : Fin D.card → K) :
    ΓDRep (baseAt S a) (fiberDomainGamma D A a) :=
  ⟨R.toDefFnGammaRep.slice D a, R.slice_proper D a⟩

include S in
theorem baseAt_appendGamma {k l : ℕ} (a : Fin k → K) (x : Fin l → K) :
    baseAt (L := L) (O := O) (P := P) (baseAt (L := L) (O := O) (P := P) S a) x =
      baseAt (L := L) (O := O) (P := P) S (Fin.append a x) := by
  unfold baseAt
  rw [generated_base_append]
  let U := WithBase S.carrier (SumVariables (MixedVariables k Empty) (MixedVariables l Empty))
  let V := WithBase S.carrier (MixedVariables (k + l) Empty)
  let f : ∀ s, U s → V s
    | .vf => Sum.map id (Sum.elim (Fin.castAdd l) (Fin.natAdd k))
    | .rv => Sum.elim Sum.inl (Sum.elim Empty.elim Empty.elim)
  let g : ∀ s, V s → U s
    | .vf => Sum.map id (Fin.addCases Sum.inl Sum.inr)
    | .rv => Sum.elim Sum.inl Empty.elim
  apply termGenerated_eq_of_generator_relabel _ _ f g
  · intro s i
    cases s with
    | vf =>
      rcases i with c | (j | j)
      · rfl
      · exact (Fin.append_left _ _ j).symm
      · exact (Fin.append_right _ _ j).symm
    | rv => rcases i with c | (j | j) <;> first | rfl | exact j.elim
  · intro s i
    cases s with
    | vf =>
      rcases i with c | j
      · rfl
      · refine Fin.addCases (motive := fun j => Fin.append a x j = namedTuple S
          (appendAssignments (fieldTupleAssignment a) (fieldTupleAssignment x)) .vf (g .vf (.inr j)))
          ?_ ?_ j
        · intro i
          simp [g, namedTuple, appendAssignments, fieldTupleAssignment]
        · intro i
          simp [g, namedTuple, appendAssignments, fieldTupleAssignment]
    | rv => rcases i with c | j <;> first | rfl | exact j.elim


@[expose] def integrationFibersAtGamma {k l : ℕ} (a : Fin k → K) (x : Fin l → K) :
    IntegrationBaseInputs (baseAt (baseAt S a) x) :=
  (baseAt_appendGamma (S := S) a x).symm ▸ fibers (Fin.append a x)

abbrev integrationCovAtGamma {k : ℕ} (a : Fin k → K) :
    CovarianceInputs (L := L) O P (fibers a).rv.terms :=
  ((fibers a).toComparisonInputs cov).covariance

/-- One order and one definable parameter family of contractions for each zero-pattern chart.
An RV form lifting the Γ form supplies the retained form coordinate of each contraction. -/
structure FiberContractionsGamma (kind : SpecialKind) (R : ΓRep S A) (D : Finset (Fin n)) where
  order : Equiv.Perm (Fin Dᶜ.card)
  arity : Finset (Fin R.m) → ℕ
  chart (a : Fin D.card → K) (J : Finset (Fin R.m)) :
    ContractionPair (baseAt S a) Dᶜ.card (J.card + R.l) J.card
  carrier_eq (a J) : (chart a J).carrier = ((R.slice D a).patternPair J).carrier
  form_eq (a J) (p) (hp : p ∈ (chart a J).carrier) :
    sv ((chart a J).form p) = ((R.slice D a).patternPair J).form ⟨p, carrier_eq a J ▸ hp⟩
  run (a J) : StandardContraction kind (chart a J).graphFamily order
  size_eq (a J) : (run a J).arity = arity J
  uniform (J : Finset (Fin R.m)) : MP S (fun (v : Fin n → K)
      (t : Fin (J.card + R.l + 1) ⊕ Fin (arity J) → RV0 O) =>
    let a := coordProjectionGamma D v
    let x := (coordProjectionGamma Dᶜ v, t ∘ Sum.inl)
    x ∈ (chart a J).graphFamily.carrier ∧
      ∀ j, (run a J).contract x j = t (.inr (Fin.cast (size_eq a J) j)))

@[expose] def FiberContractions.toGamma {kind : SpecialKind}
    {U : DefFnRep (L := L) (O := O) (P := P) S A} {D : Finset (Fin n)}
    (C : FiberContractions kind U D) : FiberContractionsGamma kind U.toGamma D where
  order := C.order
  arity := C.arity
  chart a J := (U.slice D a).patternPair J
  carrier_eq _ _ := rfl
  form_eq a J p hp := congrArg sv ((U.slice D a).patternPair_form_of_mem J p hp.1)
  run := C.run
  size_eq := C.size_eq
  uniform := C.uniform

@[expose] def FiberContractionsGamma.terminalClass {R : ΓRep S A} {D : Finset (Fin n)}
    (C : FiberContractionsGamma .pseudo R D) (a : Fin D.card → K) :
    (muGammaRV M₀ (baseAt S a)).Semiring :=
  ∑ J : Finset (Fin R.m), (muGammaRV M₀ (baseAt S a)).cls ((C.chart a J).measured (C.run a J)).toGamma

@[expose] def FiberContractionsGamma.terminalClassDb {R : ΓRep S A} {D : Finset (Fin n)}
    (C : FiberContractionsGamma .proper R D) (a : Fin D.card → K) :
    (muGammaRVdb M₀ (baseAt S a)).Semiring :=
  ∑ J : Finset (Fin R.m), (muGammaRVdb M₀ (baseAt S a)).cls
    (dbToGammaObj ((C.chart a J).measuredDb (C.run a J)))

theorem FiberContractionsGamma.integral_slice {R : ΓRep S A} {D : Finset (Fin n)}
    (C : FiberContractionsGamma .pseudo R D) (a : Fin D.card → K) :
    (R.slice D a).integral (fibers a) (integrationFibersAtGamma fibers a)
        (integrationCovAtGamma H fibers cov a) (gammaFibers a) =
      (gammaIspRingCon (baseAt S a)).mk' (C.terminalClass a) := by
  rw [DefFnGammaRep.integral, DefFnGammaRep.liftClass, FiberContractionsGamma.terminalClass,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  let T := (R.slice D a).patternPair J
  let Q := C.chart a J
  let F := fun {l : ℕ} => integrationFibersAtGamma (l := l) fibers a
  let I := integrationCovAtGamma H fibers cov a
  have hi := T.sharp_isomorphic_of_chart (fibers a).dim Q (C.carrier_eq a J) (C.form_eq a J)
  change (theorem_5_28_gamma (fibers a) F I (gammaFibers a)).choose
      ((muGammaVF (baseAt S a)).cls T.sharp) = _
  calc
    _ = (theorem_5_28_gamma (fibers a) F I (gammaFibers a)).choose
        ((muGammaVF (baseAt S a)).cls (MuVFObject.toGamma Q.sharp)) :=
      congrArg (theorem_5_28_gamma (fibers a) F I (gammaFibers a)).choose
        (GradedScissors.cls_eq_of_iso (C := muGammaVF (baseAt S a)) hi).symm
    _ = _ := (gammaMeasure_toGamma (fibers a) F I (gammaFibers a) Q.sharp).trans
      ((congrArg (ispQuotientToGamma (baseAt S a))
        (ContractionPair.integral_sharp (fibers a) F I Q (C.run a J))).trans
          (ispQuotientToGamma_cls _))

theorem FiberContractionsGamma.integral_slice_diamond {R : ΓDRep S A} {D : Finset (Fin n)}
    (C : FiberContractionsGamma .proper R.toDefFnGammaRep D) (a : Fin D.card → K) :
    (R.slice D a).integral (fibers a) (integrationFibersAtGamma fibers a)
        (integrationCovAtGamma H fibers cov a) (gammaFibers a) =
      (gammaIspDbRingCon (baseAt S a)).mk' (C.terminalClassDb a) := by
  rw [DefFnGammaDiamondRep.integral, DefFnGammaDiamondRep.liftClass,
    FiberContractionsGamma.terminalClassDb, map_sum, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  let T := ((R.slice D a).toDefFnGammaRep.patternPair J)
  let Q := C.chart a J
  let F := fun {l : ℕ} => integrationFibersAtGamma (l := l) fibers a
  let I := integrationCovAtGamma H fibers cov a
  have hdom := (C.run a J).properDomain rfl
  have hQ := Q.sharp_isProperInvariantObject I hdom
  have hi := T.sharp_isomorphic_of_chart_diamond I Q (C.carrier_eq a J) (C.form_eq a J)
    hQ ((R.slice D a).proper J)
  change (theorem_5_28_gamma_db (fibers a) F I (gammaFibers a)).choose
    ((muGammaVFDiamond (baseAt S a)).cls ⟨T.sharp, (R.slice D a).proper J⟩) = _
  rw [← GradedScissors.cls_eq_of_iso (C := muGammaVFDiamond (baseAt S a)) hi]
  exact (gammaMeasureDb_toGamma (fibers a) F I (gammaFibers a) ⟨Q.sharp, hQ⟩).trans
    ((congrArg (ispDbQuotientToGamma (baseAt S a))
      (ContractionPair.integral_sharp_db (fibers a) F I Q (Q.proper_of_graphFamily I hdom)
        (C.run a J) hQ)).trans (ispDbQuotientToGamma_cls _))

@[expose] def IsFiberIntegralGamma (R : ΓRep S A) (D : Finset (Fin n))
    (g : ΓFn dimS (projectedDomainGamma D A)) : Prop :=
  ∃ (T : ΓRep S (projectedDomainGamma D A)) (C : FiberContractionsGamma .pseudo R D),
    g = ⟦T⟧ ∧ ∀ a ∈ projectedDomainGamma D A,
      T.fiberClass a = C.terminalClass a ∧
      T.value a = (R.slice D a).integral (fibers a) (integrationFibersAtGamma fibers a)
        (integrationCovAtGamma H fibers cov a) (gammaFibers a)

@[expose] def IsFiberIntegralGammaDiamond (R : ΓDRep S A) (D : Finset (Fin n))
    (g : ΓDFn S (projectedDomainGamma D A)) : Prop :=
  ∃ (T : ΓDRep S (projectedDomainGamma D A)) (C : FiberContractionsGamma .proper R.toDefFnGammaRep D),
    g = Quotient.mk (gammaDiamondSetoid S _) T ∧ ∀ a ∈ projectedDomainGamma D A,
      T.fiberClass a = C.terminalClassDb a ∧
      T.value a = (R.slice D a).integral (fibers a) (integrationFibersAtGamma fibers a)
        (integrationCovAtGamma H fibers cov a) (gammaFibers a)

/-- The permutation lists retained coordinates first, in the same order as the RV version. -/
@[expose] def shufflePermGamma (D : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  (finCongr (by rw [Finset.card_add_card_compl, Fintype.card_fin] : D.card + Dᶜ.card = n)).symm.trans
    (finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (D.orderIsoOfFin rfl).toEquiv
        ((Dᶜ.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight fun _ => Finset.mem_compl))).trans
        (Equiv.sumCompl (· ∈ D))))

@[expose] def shuffleSignGamma (D : Finset (Fin n)) : ℤˣ := Equiv.Perm.sign (shufflePermGamma D)

@[expose] def gammaSign (O : ValuationSubring K) [Fact (IsOrderConvex O)] (ε : ℤˣ) :
    WithZero (SignedValueGroup O) :=
  signedValuation O Fact.out ((ε : ℤ) : K)

theorem gammaSign_ne_zero (ε : ℤˣ) : gammaSign O ε ≠ 0 := by
  unfold gammaSign
  exact (map_ne_zero _).2 (Int.cast_ne_zero.mpr ε.ne_zero)

theorem DefFnGammaRep.signTwist_graph (R : ΓRep S A) (ε : ℤˣ) :
    MP S (fun v (t : Fin (R.m + R.l) ⊕ Fin 1 → RV0 O) =>
      ∃ h : (v, t ∘ Sum.inl) ∈ R.carrier, sv (t (.inr 0)) = R.form ⟨_, h⟩ * gammaSign O ε) := by
  let I := Fin (R.m + R.l) ⊕ Fin 1
  let i : I ⊕ Unit := .inr ()
  have hf := R.form_graph.comap id (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => i))
  have hm := mixedRVMulSign (S := S) (I := Fin n) ε i (.inl (.inr 0))
  refine (DefFnRep.mixedExistsRV (hf.and hm)).congr fun v t => ?_
  have hε : sv (rv O ((ε : ℤ) : K)) = gammaSign O ε :=
    (signedValuation_eq_signedValue_rv hO.out _).symm
  constructor
  · rintro ⟨z, ⟨h, hf⟩, hm⟩
    change (v, t ∘ Sum.inl) ∈ R.carrier at h
    refine ⟨h, ?_⟩
    change sv (z ()) = R.form ⟨_, h⟩ at hf
    change z () * rv O ((ε : ℤ) : K) = t (.inr 0) at hm
    rw [← hm, map_mul, hf, hε]
  · rintro ⟨h, hf⟩
    let c := rv O ((ε : ℤ) : K)
    have hc : c * c = 1 := rv_intUnit_mul_self (O := O) ε
    have hs : gammaSign O ε * gammaSign O ε = 1 := by
      rw [← hε, ← map_mul]
      exact (congrArg sv hc).trans (map_one _)
    refine ⟨fun _ => t (.inr 0) * c, ⟨h, ?_⟩, ?_⟩
    · change sv (t (.inr 0) * c) = R.form ⟨_, h⟩
      rw [map_mul, hf, show sv c = gammaSign O ε from hε, mul_assoc, hs, mul_one]
    · change t (.inr 0) * c * c = t (.inr 0)
      exact (mul_assoc (G := RV0 O) _ _ _).trans
        ((congrArg (fun y : RV0 O => t (.inr 0) * y) hc).trans (mul_one (M := RV0 O) _))

@[expose] def DefFnGammaRep.signTwist (R : ΓRep S A) (ε : ℤˣ) : ΓRep S A :=
  DefFnGammaRep.ofForm R.unitForm (fun p => R.form p * gammaSign O ε)
    (fun p => mul_ne_zero (R.form_ne_zero p) (gammaSign_ne_zero ε)) (R.signTwist_graph ε)

theorem DefFnRep.toGamma_signTwist (R : DefFnRep (L := L) (O := O) (P := P) S A) (ε : ℤˣ) :
    (R.signTwist ε).toGamma = R.toGamma.signTwist ε := by
  refine (DefFnGammaRep.mk.injEq ..).mpr ⟨rfl, rfl, HEq.rfl, heq_of_eq (funext fun p : R.carrier => ?_)⟩
  change sv (R.form p * rv O ((ε : ℤ) : K)) = sv (R.form p) * gammaSign O ε
  rw [map_mul, gammaSign, signedValuation_eq_signedValue_rv]

theorem DefFnGammaDiamondRep.signTwist_proper (R : ΓDRep S A) (ε : ℤˣ) (J : Finset (Fin R.m)) :
    MuGammaVFObject.IsProperInvariantObject
      ((R.toDefFnGammaRep.signTwist ε).patternPair J).sharp := by
  let U : MuGammaVFObject M₀ S (n + J.card) := (R.toDefFnGammaRep.patternPair J).sharp
  let V : MuGammaVFObject M₀ S (n + J.card) := ((R.toDefFnGammaRep.signTwist ε).patternPair J).sharp
  have hp := R.proper J
  have hf (x : V.carrier) : (V.form x : Γ₀) = (U.form ⟨x.val, x.property⟩ : Γ₀) *
      gammaSign O ε := by
    let T := (R.toDefFnGammaRep.signTwist ε).patternPair J
    let Q := R.toDefFnGammaRep.patternPair J
    have hT : T.sharpPred (x.val .vf) (x.val .rv) := x.property
    have hQ : Q.sharpPred (x.val .vf) (x.val .rv) := x.property
    let p : T.carrier := ⟨(x.val .vf ∘ Fin.castAdd T.m, x.val .rv), hT.1⟩
    let q : Q.carrier := ⟨(x.val .vf ∘ Fin.castAdd Q.m, x.val .rv), hQ.1⟩
    exact (WithZero.coe_unzero (T.form_ne_zero p)).trans
      (congrArg (· * gammaSign O ε) (WithZero.coe_unzero (Q.form_ne_zero q)).symm)
  have hsign : (WithZero.unzero (gammaSign_ne_zero (O := O) ε)).2 = 1 := by
    let c := rv O ((ε : ℤ) : K)
    have hc : c ≠ 0 := (map_ne_zero (rv O)).2 (Int.cast_ne_zero.mpr ε.ne_zero)
    have hs : WithZero.unzero (gammaSign_ne_zero (O := O) ε) = signedLabel O hO.out c := by
      apply WithZero.coe_injective
      rw [WithZero.coe_unzero, signedLabel_coe O hO.out hc]
      exact signedValuation_eq_signedValue_rv hO.out _
    apply Units.val_eq_one.mp
    rw [hs, signedLabel_snd hc, show unsignedValue O c = O.valuation ((ε : ℤ) : K) from unsignedValue_rv O _]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  refine ⟨hp.1, ?_, ?_⟩
  · obtain ⟨γ, hγ, h⟩ := hp.2.1
    refine ⟨γ, hγ, fun x hx b hb hx' => ?_⟩
    have hU (p : _) (hp : p ∈ fromSorted V.carrier) :
        MuGammaVFObject.formExt V p = MuGammaVFObject.formExt U p * gammaSign O ε := by
      exact (gammaFormExt_eq V (mixedPoint p.1 p.2) hp).trans
        ((hf ⟨_, hp⟩).trans (congrArg (· * gammaSign O ε)
          (gammaFormExt_eq U (mixedPoint p.1 p.2) hp).symm))
    exact (hU (b, x.2) hx').trans ((congrArg (· * gammaSign O ε) (h x hx b hb hx')).trans (hU x hx).symm)
  · obtain ⟨δ, hδ⟩ := hp.2.2
    refine ⟨δ, fun x => ?_⟩
    have hx : V.form x = U.form ⟨x.val, x.property⟩ *
        WithZero.unzero (gammaSign_ne_zero (O := O) ε) := by
      apply WithZero.coe_injective
      rw [WithZero.coe_mul, WithZero.coe_unzero]
      exact hf x
    have hvalue : (V.form x).2 = (U.form ⟨x.val, x.property⟩).2 := by
      rw [hx, Prod.snd_mul, hsign, mul_one]
    have hvalue' : (((R.toDefFnGammaRep.signTwist ε).patternPair J).sharp.form x).2 = _ := hvalue
    rw [hvalue']
    exact hδ ⟨x.val, x.property⟩

@[expose] def DefFnGammaDiamondRep.signTwist (R : ΓDRep S A) (ε : ℤˣ) : ΓDRep S A :=
  ⟨R.toDefFnGammaRep.signTwist ε, R.signTwist_proper ε⟩

theorem DefFnDiamondRep.toGamma_signTwist (R : DefFnDiamondRep (L := L) (O := O) (P := P) S A)
    (ε : ℤˣ) : (R.signTwist ε).toGamma cov = (R.toGamma cov).signTwist ε :=
  (DefFnGammaDiamondRep.mk.injEq ..).mpr (R.toDefFnRep.toGamma_signTwist ε)

theorem shuffleSignGamma_eq_one_of_initial {D : Finset (Fin n)}
    (hD : ∀ i ∈ D, ∀ j ∉ D, i < j) : shuffleSignGamma D = 1 := by
  exact shuffleSign_eq_one_of_initial hD

theorem DefFnGammaRep.signTwist_one (R : ΓRep S A) : R.signTwist 1 = R := by
  cases R
  simp only [signTwist, gammaSign, Units.val_one, Int.cast_one, map_one, mul_one]
  rfl

theorem DefFnGammaDiamondRep.signTwist_one (R : ΓDRep S A) : R.signTwist 1 = R := by
  cases R with
  | mk R hR =>
    change DefFnGammaDiamondRep.mk (R.signTwist 1) _ = DefFnGammaDiamondRep.mk R hR
    congr
    exact R.signTwist_one

/-- Theorem 5.32 with Γ-forms: existence of the inner integral, pseudo. -/
theorem theorem_5_32_inner_gamma (hA : MP S (R := Empty) (fun v _ => v ∈ A))
    (R : ΓRep S A) (D : Finset (Fin n)) (_ : D.Nonempty) :
    ∃ g, IsFiberIntegralGamma H fibers cov gammaFibers R D g := by
  have G : GammaLiftInputs S :=
    generated_base_emptyField S (fieldTupleAssignment Fin.elim0) ▸ gammaFibers (Fin.elim0 : Fin 0 → K)
  obtain ⟨U, rfl⟩ := R.exists_toGamma H.dim H.prep G
  obtain ⟨g, T, C, _, hT⟩ := theorem_5_32_inner H fibers cov hA U D ‹D.Nonempty›
  refine ⟨⟦T.toGamma⟧, T.toGamma, C.toGamma, rfl, fun a ha => ?_⟩
  have hf : T.toGamma.fiberClass a = C.toGamma.terminalClass a := by
    rw [T.fiberClass_toGamma]
    change muRVToGammaSemiring (baseAt S a)
      (∑ i : Fin (T.m + 1), (muRV M₀ (baseAt S a)).cls (T.fiberComponent a i)) = _
    rw [(hT a ha).1, FiberContractions.terminalClass, FiberContractionsGamma.terminalClass, map_sum]
    exact Finset.sum_congr rfl fun J _ => muRVToGammaSemiring_cls _
  exact ⟨hf, (congrArg (gammaIspRingCon (baseAt S a)).mk' hf).trans
    (C.toGamma.integral_slice H fibers cov gammaFibers a).symm⟩

/-- Theorem 5.32 with Γ-forms: the total integral, pseudo. -/
theorem theorem_5_32_total_gamma (R : ΓRep S A) (D : Finset (Fin n)) (_ : D.Nonempty)
    {g} (hg : IsFiberIntegralGamma H fibers cov gammaFibers (R.signTwist (shuffleSignGamma D)) D g) :
    integralOnGamma H fibers cov Γ g = R.integral H fibers cov Γ := by
  obtain ⟨U, rfl⟩ := R.exists_toGamma H.dim H.prep Γ
  obtain ⟨_, _, _, hT, _⟩ :=
    exists_pseudoFiberIntegral_with_charts H fibers cov (U.signTwist (shuffleSign D)) D
      (fun _ _ => True) (by intros; trivial)
  obtain ⟨T', C, _, hvals⟩ := hT
  obtain ⟨W, _, rfl, hW⟩ := hg
  have he : (⟦W⟧ : ΓFn dimS _) = ⟦T'.toGamma⟧ := by
    apply Quotient.sound
    refine ⟨∅, ⟨.falsum, fun _ => Iff.rfl⟩, vfDimLT_empty D.card, fun a ha _ => ?_⟩
    refine (hW a ha).2.trans ?_
    have hs : ((U.signTwist (shuffleSign D)).slice D a).toGamma =
        (U.toGamma.signTwist (shuffleSignGamma D)).slice D a := by
      have h := congrArg (fun R : ΓRep S A => R.slice D a) (U.toGamma_signTwist (shuffleSign D))
      exact h
    exact (congrArg (DefFnGammaRep.integral (fibers a) (integrationFibersAtGamma fibers a)
      (integrationCovAtGamma H fibers cov a) (gammaFibers a)) hs.symm).trans
      ((DefFnRep.integral_toGamma (fibers a) (integrationFibersAt fibers a)
          (integrationCovAt H fibers cov a) (gammaFibers a) _).trans
        ((congrArg (ispQuotientToGamma (baseAt S a)) (hvals a ha).2.symm).trans
          (T'.value_toGamma a).symm))
  rw [he]
  change T'.toGamma.integral H fibers cov Γ = U.toGamma.integral H fibers cov Γ
  rw [T'.integral_toGamma, U.integral_toGamma]
  exact congrArg (ispQuotientToGamma S) (theorem_5_32_total H fibers cov U D ‹D.Nonempty›
    ⟨T', C, rfl, hvals⟩)

theorem theorem_5_32_total_initial_gamma (R : ΓRep S A) (D : Finset (Fin n)) (hne : D.Nonempty)
    (hD : ∀ i ∈ D, ∀ j ∉ D, i < j) {g} (hg : IsFiberIntegralGamma H fibers cov gammaFibers R D g) :
    integralOnGamma H fibers cov Γ g = R.integral H fibers cov Γ := by
  exact theorem_5_32_total_gamma H fibers cov Γ gammaFibers R D hne
    (by rwa [shuffleSignGamma_eq_one_of_initial hD, DefFnGammaRep.signTwist_one])

/-- Theorem 5.32 with Γ-forms: comparison of two projections, pseudo. -/
theorem theorem_5_32_gamma (R : ΓRep S A) (D D' : Finset (Fin n)) (_ : D.Nonempty) (_ : D'.Nonempty)
    {g g'} (hg : IsFiberIntegralGamma H fibers cov gammaFibers (R.signTwist (shuffleSignGamma D)) D g)
    (hg' : IsFiberIntegralGamma H fibers cov gammaFibers (R.signTwist (shuffleSignGamma D')) D' g') :
    integralOnGamma H fibers cov Γ g = integralOnGamma H fibers cov Γ g' := by
  exact (theorem_5_32_total_gamma H fibers cov Γ gammaFibers R D ‹D.Nonempty› hg).trans
    (theorem_5_32_total_gamma H fibers cov Γ gammaFibers R D' ‹D'.Nonempty› hg').symm

include H in
/-- Theorem 5.32 with Γ-forms: existence of the inner integral, proper. -/
theorem theorem_5_32_inner_gamma_diamond (hA : MP S (R := Empty) (fun v _ => v ∈ A))
    (R : ΓDRep S A) (D : Finset (Fin n)) (_ : D.Nonempty) :
    ∃ g, IsFiberIntegralGammaDiamond H fibers cov gammaFibers R D g := by
  have G : GammaLiftInputs S :=
    generated_base_emptyField S (fieldTupleAssignment Fin.elim0) ▸ gammaFibers (Fin.elim0 : Fin 0 → K)
  obtain ⟨U, rfl⟩ := R.exists_toGamma H cov G
  obtain ⟨g, T, C, _, hT⟩ := theorem_5_32_inner_diamond H fibers cov hA U D ‹D.Nonempty›
  refine ⟨Quotient.mk (gammaDiamondSetoid S _) (T.toGamma cov), T.toGamma cov, C.toGamma,
    rfl, fun a ha => ?_⟩
  have hf : (T.toGamma cov).fiberClass a = C.toGamma.terminalClassDb a := by
    rw [T.fiberClass_toGamma cov a (regs a), (hT a ha).1, FiberContractions.terminalClassDb,
      FiberContractionsGamma.terminalClassDb, map_sum]
    exact Finset.sum_congr rfl fun J _ => muRVdbToGammaSemiring_cls _
  exact ⟨hf, (congrArg (gammaIspDbRingCon (baseAt S a)).mk' hf).trans
    (FiberContractionsGamma.integral_slice_diamond H fibers cov gammaFibers
      (R := U.toGamma cov) C.toGamma a).symm⟩

/-- Theorem 5.32 with Γ-forms: the total integral, proper. -/
theorem theorem_5_32_total_gamma_diamond (R : ΓDRep S A) (D : Finset (Fin n)) (_ : D.Nonempty)
    {g} (hg : IsFiberIntegralGammaDiamond H fibers cov gammaFibers (R.signTwist (shuffleSignGamma D)) D g) :
    integralOnGammaDiamond H fibers cov Γ g = R.integral H fibers cov Γ := by
  classical
  obtain ⟨U, rfl⟩ := R.exists_toGamma H cov Γ
  let U' := U.signTwist (shuffleSign D)
  obtain ⟨C, T, _, hT⟩ := exists_properFiberTerminals H fibers cov U' D
    (fun _ _ => True) (by intros; trivial)
  obtain ⟨V, hV⟩ := DefFnDiamondRep.exists_sum_fiberClass cov T Finset.univ (fun a => (fibers a).rv)
  have hvalues (a : Fin D.card → K) : V.fiberClass a = C.terminalClassDb a :=
    (hV a).trans (Finset.sum_congr rfl fun J _ => hT a J)
  have hval (a : Fin D.card → K) : V.value a = (U'.slice D a).integral (fibers a)
      (integrationFibersAt fibers a) (integrationCovAt H fibers cov a) :=
    (congrArg (ispDbRingCon (baseAt S a)).mk' (hvalues a)).trans
      (C.integral_slice_diamond H fibers cov a).symm
  obtain ⟨W, _, rfl, hW⟩ := hg
  have he : Quotient.mk (gammaDiamondSetoid S _) W =
      Quotient.mk (gammaDiamondSetoid S _) (V.toGamma cov) := by
    apply DefFnGammaDiamond.ext
    intro a
    refine (hW a.val a.property).2.trans ?_
    have hs : ((U'.slice D a.val).toGamma (integrationCovAt H fibers cov a.val)) =
        (((U.toGamma cov).signTwist (shuffleSignGamma D)).slice D a.val) := by
      have h := congrArg (fun R : ΓDRep S A => R.slice D a.val) (U.toGamma_signTwist H cov (shuffleSign D))
      exact h
    exact (congrArg (DefFnGammaDiamondRep.integral (fibers a.val) (integrationFibersAtGamma fibers a.val)
      (integrationCovAtGamma H fibers cov a.val) (gammaFibers a.val)) hs.symm).trans
      ((DefFnDiamondRep.integral_toGamma (fibers a.val) (integrationFibersAt fibers a.val)
          (integrationCovAt H fibers cov a.val) (gammaFibers a.val) _).trans
        ((congrArg (ispDbQuotientToGamma (baseAt S a.val)) (hval a.val).symm).trans
          (V.value_toGamma cov a.val (regs a.val)).symm))
  rw [he]
  change (V.toGamma cov).integral H fibers cov Γ = (U.toGamma cov).integral H fibers cov Γ
  rw [V.integral_toGamma H fibers cov Γ, U.integral_toGamma H fibers cov Γ]
  exact congrArg (ispDbQuotientToGamma S) (theorem_5_32_total_diamond H fibers cov U D ‹D.Nonempty›
    ⟨V, C, rfl, fun a _ => ⟨hvalues a, hval a⟩⟩)

theorem theorem_5_32_total_initial_gamma_diamond (R : ΓDRep S A) (D : Finset (Fin n)) (hne : D.Nonempty)
    (hD : ∀ i ∈ D, ∀ j ∉ D, i < j) {g} (hg : IsFiberIntegralGammaDiamond H fibers cov gammaFibers R D g) :
    integralOnGammaDiamond H fibers cov Γ g = R.integral H fibers cov Γ := by
  exact theorem_5_32_total_gamma_diamond H fibers cov Γ gammaFibers R D hne
    (by rwa [shuffleSignGamma_eq_one_of_initial hD, DefFnGammaDiamondRep.signTwist_one])

/-- Theorem 5.32 with Γ-forms: comparison of two projections, proper. -/
theorem theorem_5_32_gamma_diamond (R : ΓDRep S A) (D D' : Finset (Fin n)) (_ : D.Nonempty) (_ : D'.Nonempty)
    {g g'} (hg : IsFiberIntegralGammaDiamond H fibers cov gammaFibers (R.signTwist (shuffleSignGamma D)) D g)
    (hg' : IsFiberIntegralGammaDiamond H fibers cov gammaFibers (R.signTwist (shuffleSignGamma D')) D' g') :
    integralOnGammaDiamond H fibers cov Γ g = integralOnGammaDiamond H fibers cov Γ g' := by
  exact (theorem_5_32_total_gamma_diamond H fibers cov Γ gammaFibers R D ‹D.Nonempty› hg).trans
    (theorem_5_32_total_gamma_diamond H fibers cov Γ gammaFibers R D' ‹D'.Nonempty› hg').symm

end IntegrationTCVF.Section5

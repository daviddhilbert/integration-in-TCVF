module

public import TCVFSection5.IntegralsPaperProper
public import TCVFSection5.IntegralsSupplementsSmul
import all TCVFSection5.IntegralsSupplementsSmul
import all TCVFSection5.IntegralsChangeVariables
import all TCVFSection5.IntegralsBoundedArithmetic
import all TCVFSection5.IntegralsRepresentatives
import all TCVFSection5.IntegralsLinear
import TCVFSection4.DiamondPreparation

/-! Left multiplication by a doubly bounded RV-form object. -/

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
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {n k : ℕ} {A : Set (Fin n → K)}
  {F : OrderedFieldTerms L}

local instance instPreorderTopologyProperLeftProduct : TopologicalSpace K := Preorder.topology K

namespace DefFnRep

private def asContractionPair (R : DefFnRep S A)
    (hn : ∀ p ∈ R.carrier, ∀ i : Fin R.m, p.2 (Fin.castAdd R.l i) ≠ 0) :
    ContractionPair S n (R.m + R.l) R.m where
  carrier := R.carrier
  definable := R.definable.to_set
  head :=
    { le := Nat.le_add_right _ _
      nonzero := hn
      finite := R.finiteFibers }
  form := R.formExt
  nonzero x hx := by rw [R.formExt_of_mem hx]; exact R.form_ne_zero ⟨x, hx⟩
  graph := by
    have hd := R.form_graph.comap id (Sum.elim Fin.castSucc (fun _ => Fin.last (R.m + R.l)))
    refine MixedPred.to_set (Q := fun v t => (v, t) ∈ formGraph R.formExt '' R.carrier)
      (hd.congr ?_)
    intro v t
    change (∃ h : (v, t ∘ Fin.castSucc) ∈ R.carrier,
        R.form ⟨_, h⟩ = t (Fin.last _)) ↔ (v, t) ∈ formGraph R.formExt '' R.carrier
    constructor
    · rintro ⟨h, hw⟩
      refine ⟨(v, Fin.init t), h, Prod.ext rfl ?_⟩
      have hω := (R.formExt_of_mem h).trans hw
      exact (congrArg (Fin.snoc (α := fun _ => RV0 O) (Fin.init t)) hω).trans (Fin.snoc_init_self t)
    · rintro ⟨⟨a, u⟩, ht, he⟩
      have ha : a = v := congrArg Prod.fst he
      have hs : Fin.snoc (α := fun _ => RV0 O) u (R.formExt (a, u)) = t :=
        congrArg Prod.snd he
      subst v
      rw [← hs]
      have hu : Fin.snoc (α := fun _ => RV0 O) u (R.formExt (a, u)) ∘ Fin.castSucc = u :=
        funext fun j => Fin.snoc_castSucc _ _ j
      rw [hu, Fin.snoc_last, R.formExt_of_mem ht]
      exact ⟨ht, rfl⟩

end DefFnRep

namespace DefFnPaperDiamondRep

variable (cov : CovarianceInputs (L := L) O P F)

private theorem smulObj_struct_ne_zero (R : DefFnPaperDiamondRep S A) (W : MuRVObject M₀ S k)
    (p) (hp : p ∈ (R.toDefFnRep.smulObj W).carrier) (i : Fin (R.toDefFnRep.smulObj W).m) :
    p.2 (Fin.castAdd (R.toDefFnRep.smulObj W).l i) ≠ 0 := by
  obtain ⟨w, t, ht, he⟩ := hp
  rw [← he]
  change (R.toDefFnRep.smulTuple W w t ∘ Fin.castAdd (R.l + (W.arity + W.arity))) i ≠ 0
  rw [R.toDefFnRep.smulTuple_struct]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [combine_castAdd]
    exact W.nonzero w j
  · rw [combine_natAdd]
    exact R.struct_ne_zero _ ht j

include cov in
/-- Left multiplication in doubly bounded coordinates preserves proper invariance. -/
theorem smulObj_proper (R : DefFnPaperDiamondRep S A) (W : (muRVdb M₀ S).Obj k)
    (hc : IsDoublyBoundedRV O W.1.carrier) :
    IsProperInvariantPair (L := L) (P := P) (R.toDefFnRep.smulObj W.1).carrier
      (R.toDefFnRep.smulObj W.1).formExt := by
  classical
  let U := R.toDefFnRep
  let V := U.smulObj W.1
  have hn := smulObj_struct_ne_zero R W.1
  refine (DefFnRep.asContractionPair V hn).proper_of_form_radius cov ?_ ?_ ?_
  · obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp R.properPair.1.bounded
    refine (isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩
    rintro _ ⟨⟨a, s⟩, ⟨w, t, ht, he⟩, rfl⟩ i
    exact hb _ ⟨(a, t), ht, rfl⟩ i
  · obtain ⟨d₀, hd₀, h₀⟩ := (isDoublyBoundedRV_iff _).mp R.properPair.1.doublyBounded
    obtain ⟨d₁, hd₁, h₁⟩ := RVObject.exists_label_bound (U := W.1.toRVObject) W.2
    obtain ⟨d₂, hd₂, h₂⟩ := (isDoublyBoundedRV_iff _).mp hc
    let d := min (min d₀ d₁) (min d₂ 1)
    have hd := lt_min (lt_min (zero_lt_iff.mpr hd₀) (zero_lt_iff.mpr hd₁))
      (lt_min (zero_lt_iff.mpr hd₂) (zero_lt_one' O.ValueGroup))
    have weaken {e v : O.ValueGroup} (h : d ≤ e) (hv : e ≤ v ∧ v ≤ e⁻¹) :
        d ≤ v ∧ v ≤ d⁻¹ := ⟨h.trans hv.1, hv.2.trans (inv_anti₀ hd h)⟩
    have hunit {v : O.ValueGroup} (hv : v = 1) : d ≤ v ∧ v ≤ d⁻¹ := by
      subst v
      exact weaken ((min_le_right _ _).trans (min_le_right _ _)) (by simp)
    refine (isDoublyBoundedRV_iff _).mpr ⟨d, hd.ne', ?_⟩
    rintro _ ⟨⟨a, s⟩, ⟨w, t, ht, rfl⟩, rfl⟩ i
    have hR (j) := weaken ((min_le_left _ _).trans (min_le_left _ _)) (h₀ _ ⟨(a, t), ht, rfl⟩ j)
    let bounded (r : RV0 O) := d ≤ unsignedValue O r ∧ unsignedValue O r ≤ d⁻¹
    change Fin ((k + U.m) + (U.l + (W.1.arity + W.1.arity))) at i
    change bounded (U.smulTuple W.1 w t i)
    unfold DefFnRep.smulTuple
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [combine_castAdd]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · rw [combine_castAdd]
        exact weaken ((min_le_left _ _).trans (min_le_right _ _)) (h₁ w j)
      · simpa only [combine_natAdd, Function.comp_apply] using hR (Fin.castAdd R.l j)
    · rw [combine_natAdd]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [combine_castAdd, Function.comp_apply] using hR (Fin.natAdd R.m j)
      · rw [combine_natAdd]
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · rw [combine_castAdd]
          apply hunit
          split
          · simp [unsignedValue_rv]
          · exact map_one _
        · rw [combine_natAdd]
          split
          · exact hunit (map_one _)
          · exact weaken ((min_le_right _ _).trans (min_le_left _ _)) (h₂ _ w.property _)
  · obtain ⟨γ, hγ, hγf⟩ := R.properPair.2.exists_uniform cov
    refine ⟨γ, hγ, ?_⟩
    rintro ⟨a, s⟩ hs b hb
    obtain ⟨w, t, ht, rfl⟩ := hs
    let f := formValue U.formExt
    have ha : a ∈ fiberDom U.carrier f t (f (a, t)).2 := ⟨ht, rfl⟩
    obtain ⟨_, _, _, hI, _⟩ := hγf t (f (a, t)).2 ⟨a, ha⟩
    have hbt := (isInvariant_const_iff hγ).mp hI a ha hb
    have ha' : (a, U.smulTuple W.1 w t) ∈ V.carrier := ⟨w, t, ht, rfl⟩
    have hb' : (b, U.smulTuple W.1 w t) ∈ V.carrier := ⟨w, t, hbt.1, rfl⟩
    refine ⟨hb', ?_⟩
    change V.formExt (b, U.smulTuple W.1 w t) = V.formExt (a, U.smulTuple W.1 w t)
    erw [V.formExt_of_mem hb', V.formExt_of_mem ha']
    change U.smulCarrierForm W.1 _ = U.smulCarrierForm W.1 _
    erw [U.smulCarrierForm_eq W.1 _ w t hbt.1 rfl, U.smulCarrierForm_eq W.1 _ w t ht rfl]
    apply congrArg (W.1.form w * ·)
    erw [← U.formExt_of_mem hbt.1, ← U.formExt_of_mem ht]
    exact congrFun hbt.2 0

/-- Multiply a proper pair by a left factor in doubly bounded coordinates. -/
@[expose] def smulObj (R : DefFnPaperDiamondRep S A) (W : (muRVdb M₀ S).Obj k)
    (hc : IsDoublyBoundedRV O W.1.carrier) : DefFnPaperDiamondRep S A :=
  let V := R.toDefFnRep.smulObj W.1
  ofProperPair V V.formExt (fun p => V.formExt_of_mem p.property) (R.smulObj_proper cov W hc)

/-- On each fiber the class of a proper left product is the product of the two classes. -/
theorem fiberClass_smulObj (R : DefFnPaperDiamondRep S A) (W : (muRVdb M₀ S).Obj k)
    (hc : IsDoublyBoundedRV O W.1.carrier) (a : Fin n → K) (I : RVAlgebraInputs (L := L) (O := O) (P := P) (baseAt S a)) :
    (R.smulObj cov W hc).fiberClass a =
      (muRVdb M₀ (baseAt S a)).cls (dbBaseChangeObj (le_baseAt a) W) * R.fiberClass a := by
  apply forgetBoundedClass_injective I
  rw [forgetBoundedClass_mul, forgetBoundedClass_cls,
    ← (R.smulObj cov W hc).toDiamondRep_fiberClass a I, ← R.toDiamondRep_fiberClass a I,
    DefFnDiamondRep.forget_fiberClass, DefFnDiamondRep.forget_fiberClass]
  exact R.toDefFnRep.fiberSum_smulObj W.1 a I.toRVRegularityInputs

/-- Evaluation of a proper left product is left multiplication by the extended scalar class. -/
theorem value_smulObj (R : DefFnPaperDiamondRep S A) (W : (muRVdb M₀ S).Obj k)
    (hc : IsDoublyBoundedRV O W.1.carrier) (a : Fin n → K) (I : RVAlgebraInputs (L := L) (O := O) (P := P) (baseAt S a)) :
    (R.smulObj cov W hc).value a =
      ispDbQuotientBaseChange (le_baseAt a) ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls W)) *
        R.value a := by
  rw [value, R.fiberClass_smulObj cov W hc a I, map_mul, ispDbQuotientBaseChange_cls]
  rfl

end DefFnPaperDiamondRep

/-- The point of degree zero with volume form given by an integral sign. -/
@[expose] def dbSignPoint (neg : rv O (-1) ∈ S.carrier .rv) (s : ℤˣ) :
    (muRVdb M₀ S).Obj 0 :=
  ⟨rvSignPoint neg s, ⟨0, fun _ i => i.elim0⟩⟩

private theorem dbSignPoint_bounded (neg : rv O (-1) ∈ S.carrier .rv) (s : ℤˣ) :
    IsDoublyBoundedRV O (dbSignPoint neg s).1.carrier :=
  (isDoublyBoundedRV_iff _).mpr ⟨1, one_ne_zero, fun _ _ i => i.elim0⟩

private theorem dbBaseChangeObj_signPoint {T : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
    (h : ∀ c, S.carrier c ⊆ T.carrier c) (neg : rv O (-1) ∈ S.carrier .rv) (s : ℤˣ) :
    dbBaseChangeObj h (dbSignPoint neg s) = dbSignPoint (h _ neg) s := by
  rfl

private def forgetBoundedRingHom (I : RVAlgebraInputs (L := L) (O := O) (P := P) S) :
    (muRVdb M₀ S).Semiring →+* (muRV M₀ S).Semiring where
  toAddMonoidHom := forgetBoundedClass I
  map_one' := by
    let Q := muRVdbPlusProducts I.laws I.sat
    change forgetBoundedClass I 1 = 1
    rw [← Q.cls_unit, forgetBoundedClass_cls]
    exact (muRVPlusProducts I.laws I.sat).cls_unit
  map_mul' := forgetBoundedClass_mul I

private theorem forgetBoundedRingHom_cls (I : RVAlgebraInputs (L := L) (O := O) (P := P) S)
    {i : ℕ} (U : (muRVdb M₀ S).Obj i) :
    forgetBoundedRingHom I ((muRVdb M₀ S).cls U) = (muRV M₀ S).cls U.1 :=
  forgetBoundedClass_cls I U

private theorem dbSignPoint_class_pow (I : RVAlgebraInputs (L := L) (O := O) (P := P) S)
    (neg : rv O (-1) ∈ S.carrier .rv) (r : ℕ) :
    (muRVdb M₀ S).cls (dbSignPoint neg (-1)) ^ r =
      (muRVdb M₀ S).cls (dbSignPoint neg ((-1) ^ r)) := by
  apply forgetBoundedClass_injective I
  change forgetBoundedRingHom I (_ ^ _) = forgetBoundedRingHom I _
  rw [map_pow, forgetBoundedRingHom_cls, forgetBoundedRingHom_cls]
  exact cls_minusOnePointRV_pow I.laws I.sat neg r

private theorem dbSignPoint_class_sq (I : RVAlgebraInputs (L := L) (O := O) (P := P) S)
    (neg : rv O (-1) ∈ S.carrier .rv) :
    (muRVdb M₀ S).cls (dbSignPoint neg (-1)) ^ 2 = 1 := by
  apply forgetBoundedClass_injective I
  change forgetBoundedRingHom I (_ ^ _) = forgetBoundedRingHom I 1
  rw [map_pow, map_one, forgetBoundedRingHom_cls]
  exact cls_minusOnePointRV_sq I.laws I.sat neg

private theorem exchange_db (I : RVAlgebraInputs (L := L) (O := O) (P := P) S) (neg : rv O (-1) ∈ S.carrier .rv)
    {i j : ℕ} (U : (muRVdb M₀ S).Obj i) (V : (muRVdb M₀ S).Obj j) :
    (muRVdb M₀ S).cls U * (muRVdb M₀ S).cls V =
      (muRVdb M₀ S).cls (dbSignPoint neg (-1)) ^ (i * j) *
        ((muRVdb M₀ S).cls V * (muRVdb M₀ S).cls U) := by
  apply forgetBoundedClass_injective I
  change forgetBoundedRingHom I (_ * _) = forgetBoundedRingHom I (_ * _)
  simp only [map_mul, map_pow, forgetBoundedRingHom_cls]
  exact exchange_rv I.laws I.sat neg U.1 V.1

private theorem dbSignPoint_class_comm (I : RVAlgebraInputs (L := L) (O := O) (P := P) S)
    (neg : rv O (-1) ∈ S.carrier .rv) (s : ℤˣ) {i : ℕ} (U : (muRVdb M₀ S).Obj i) :
    (muRVdb M₀ S).cls (dbSignPoint neg s) * (muRVdb M₀ S).cls U =
      (muRVdb M₀ S).cls U * (muRVdb M₀ S).cls (dbSignPoint neg s) := by
  simpa only [Nat.zero_mul, pow_zero, one_mul] using exchange_db I neg (dbSignPoint neg s) U

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)

include H in
private theorem exists_boundedScalarRep (W : (muRVdb M₀ S).Obj k) :
    ∃ V : (muRVdb M₀ S).Obj k,
      IsDoublyBoundedRV O V.1.carrier ∧ (muRVdb M₀ S).cls V = (muRVdb M₀ S).cls W := by
  obtain ⟨V, _, hV, hc, _, _, _, hiso⟩ :=
    exists_diamond_recoding H.rv.interpret H.rv.laws H.rv.sat W.1 W.2
  let V' : (muRVdb M₀ S).Obj k := ⟨V, hV⟩
  have he : (muRVdb M₀ S).Iso W V' := hiso
  exact ⟨V', hc, (GradedScissors.cls_eq_of_iso he).symm⟩

namespace DefFnPaperDiamondRep

private theorem exists_integral_eq_cls (R : DefFnPaperDiamondRep S A) :
    ∃ V : (muRVdb M₀ S).Obj (n + R.m),
      R.integral H fibers cov = (ispDbRingCon S).mk' ((muRVdb M₀ S).cls V) := by
  classical
  let e := (theorem_5_28_db_graded H fibers cov).choose
  let Q := R.toDefFnRep.patternPair (Finset.univ : Finset (Fin R.m))
  have h : R.liftClass H cov ∈ (muVFDiamond S).homogeneous (n + R.m) := by
    have hh : R.liftClass H cov ∈ (muVFDiamond S).homogeneous (n + (Finset.univ : Finset (Fin R.m)).card) :=
      GradedScissors.cls_mem_homogeneous (C := muVFDiamond S)
        ⟨Q.sharp, Q.sharp_isProperInvariantObject cov ((R.patternPair_proper Finset.univ).isProperInvariant_formGraph cov)⟩
    simpa only [Finset.card_univ, Fintype.card_fin] using hh
  have he : e (R.liftClass H cov) ∈
      e '' ((muVFDiamond S).homogeneous (n + R.m) : Set _) := ⟨_, h, rfl⟩
  have himg := theorem_5_28_db_graded_homogeneous H fibers cov (n + R.m)
  change e '' _ = _ at himg
  rw [himg] at he
  obtain ⟨x, hx, hxe⟩ := he
  rw [← GradedScissors.levelPlusToSemiring_mrange] at hx
  obtain ⟨y, hy⟩ := hx
  obtain ⟨V, rfl⟩ := boundedLevel_hasRepresentative H.rv (n + R.m) y
  rw [GradedScissors.levelPlusToSemiring_lpcls] at hy
  exact ⟨V, hxe.symm.trans (congrArg (ispDbRingCon S).mk' hy.symm)⟩

/-- The proper integral of a left product acquires the sign from crossing the field coordinates. -/
theorem integral_smulObj (R : DefFnPaperDiamondRep S A) (W : (muRVdb M₀ S).Obj k)
    (hc : IsDoublyBoundedRV O W.1.carrier) :
    let neg := (H.toComparisonInputs cov).rv_neg_one_mem
    (R.smulObj cov W hc).integral H fibers cov =
      ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls (dbSignPoint neg (-1)))) ^ (k * n) *
        ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls W) * R.integral H fibers cov) := by
  let neg := (H.toComparisonInputs cov).rv_neg_one_mem
  let N := dbSignPoint neg ((-1) ^ (k * R.m))
  let hN := dbSignPoint_bounded neg ((-1) ^ (k * R.m))
  let T := R.toDiamondRep.smulRight H cov W hc
  have he : (R.smulObj cov W hc).toDiamondRep.Equiv (T.smulRight H cov N hN) := by
    apply (DefFnDiamondRep.equiv_iff_value H fibers cov).2
    intro a _
    let I := (fibers a).rv
    let V : (muRVdb M₀ (baseAt S a)).Obj R.m :=
      ⟨R.toDefFnRep.fiberComponent a R.m, R.fiberComponent_doublyBounded a R.m⟩
    let U := dbBaseChangeObj (le_baseAt a) W
    let neg' := le_baseAt a _ neg
    let C := muRVdb M₀ (baseAt S a)
    let π := (ispDbRingCon (baseAt S a)).mk'
    rw [(R.smulObj cov W hc).toDiamondRep_value a I, R.value_smulObj cov W hc a I,
      T.value_smulRight H cov N hN a I, R.toDiamondRep.value_smulRight H cov W hc a I,
      R.toDiamondRep_value a I]
    simp only [ispDbQuotientBaseChange_cls]
    change π (C.cls U) * π (C.cls V) =
      (π (C.cls V) * π (C.cls U)) * π (C.cls (dbBaseChangeObj (le_baseAt a) N))
    rw [← map_mul, ← map_mul, ← map_mul]
    apply congrArg π
    rw [exchange_db I neg' U V, dbSignPoint_class_pow I, dbBaseChangeObj_signPoint]
    rw [← mul_assoc, dbSignPoint_class_comm I neg' _ V, mul_assoc,
      dbSignPoint_class_comm I neg' _ U]
    exact (mul_assoc (C.cls V) (C.cls U) (C.cls (dbSignPoint neg' ((-1) ^ (k * R.m))))).symm
  rw [← (R.smulObj cov W hc).toDiamondRep_integral H fibers cov,
    DefFnDiamondRep.integral_congr H fibers cov he, DefFnDiamondRep.integral_smulRight,
    DefFnDiamondRep.integral_smulRight, R.toDiamondRep_integral H fibers cov]
  obtain ⟨V, hV⟩ := R.exists_integral_eq_cls H fibers cov
  rw [hV]
  let C := muRVdb M₀ S
  let π := (ispDbRingCon S).mk'
  let c := C.cls (dbSignPoint neg (-1))
  change (π (C.cls V) * π (C.cls W)) * π (C.cls N) =
    π c ^ (k * n) * (π (C.cls W) * π (C.cls V))
  have hc' : C.cls N * (C.cls V * C.cls W) = (C.cls V * C.cls W) * C.cls N := by
    rw [← mul_assoc, dbSignPoint_class_comm H.rv neg _ V, mul_assoc,
      dbSignPoint_class_comm H.rv neg _ W]
    exact (mul_assoc (C.cls V) (C.cls W) (C.cls N)).symm
  have hswap : (C.cls V * C.cls W) * C.cls N = c ^ (k * n) * (C.cls W * C.cls V) := by
    rw [← hc', exchange_db H.rv neg V W]
    change C.cls (dbSignPoint neg ((-1) ^ (k * R.m))) *
      (c ^ ((n + R.m) * k) * (C.cls W * C.cls V)) = _
    rw [← dbSignPoint_class_pow H.rv neg, ← mul_assoc, ← pow_add]
    rw [show k * R.m + (n + R.m) * k = 2 * (k * R.m) + k * n by ring,
      pow_add, pow_mul, dbSignPoint_class_sq H.rv neg, one_pow, one_mul]
  simpa only [map_mul, map_pow] using congrArg π hswap

/-- Multiply by a doubly bounded scalar after coding its carrier in doubly bounded coordinates. -/
def smulObjRecoded (R : DefFnPaperDiamondRep S A) (W : (muRVdb M₀ S).Obj k) :
    DefFnPaperDiamondRep S A :=
  let h := exists_boundedScalarRep H W
  R.smulObj cov h.choose h.choose_spec.1

/-- The proper integral after recoding uses the class of the original scalar. -/
theorem integral_smulObjRecoded (R : DefFnPaperDiamondRep S A) (W : (muRVdb M₀ S).Obj k) :
    let neg := (H.toComparisonInputs cov).rv_neg_one_mem
    (R.smulObjRecoded H cov W).integral H fibers cov =
      ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls (dbSignPoint neg (-1)))) ^ (k * n) *
        ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls W) * R.integral H fibers cov) := by
  dsimp only [smulObjRecoded]
  rw [R.integral_smulObj H fibers cov, (exists_boundedScalarRep H W).choose_spec.2]

end DefFnPaperDiamondRep

namespace DefFnPaperDiamond

private theorem sum_value_smulObj (W : (muRVdb M₀ S).Obj k)
    (hc : IsDoublyBoundedRV O W.1.carrier) (U : Multiset (DefFnPaperDiamondRep S A))
    (a : Fin n → K) (I : RVAlgebraInputs (L := L) (O := O) (P := P) (baseAt S a)) :
    (U.map fun R => (R.smulObj cov W hc).value a).sum =
      ispDbQuotientBaseChange (le_baseAt a) ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls W)) *
        (U.map fun R => R.value a).sum := by
  let _fiberScalars := RingCon.instSemiringQuotient (ispDbRingCon (baseAt S a))
  induction U using Multiset.induction_on with
  | empty => simp
  | cons R U ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, ih,
      R.value_smulObj cov W hc a I]

/-- Multiply a finite sum of proper pairs by the same left factor on each summand. -/
@[expose] def smulObj (W : (muRVdb M₀ S).Obj k) (hc : IsDoublyBoundedRV O W.1.carrier) :
    DefFnPaperDiamond H fibers cov A → DefFnPaperDiamond H fibers cov A :=
  Quotient.lift (fun U => mk H fibers cov (U.map fun R => R.smulObj cov W hc)) fun U V he => by
    have h := (mk_eq_mk_iff H fibers cov U V).mp (Quotient.sound he)
    apply (mk_eq_mk_iff H fibers cov _ _).mpr
    intro a
    rw [Multiset.map_map, Multiset.map_map]
    exact (sum_value_smulObj H cov W hc U a.val (fibers a.val).rv).trans
      ((congrArg (_ * ·) (h a)).trans
        (sum_value_smulObj H cov W hc V a.val (fibers a.val).rv).symm)

@[simp] theorem smulObj_mk (W : (muRVdb M₀ S).Obj k) (hc : IsDoublyBoundedRV O W.1.carrier)
    (U : Multiset (DefFnPaperDiamondRep S A)) :
    smulObj H fibers cov W hc (mk H fibers cov U) =
      mk H fibers cov (U.map fun R => R.smulObj cov W hc) := rfl

/-- The integral of a finite sum of left products is the signed scalar times the integral. -/
theorem integral_smulObj (W : (muRVdb M₀ S).Obj k) (hc : IsDoublyBoundedRV O W.1.carrier)
    (f : DefFnPaperDiamond H fibers cov A) :
    let neg := (H.toComparisonInputs cov).rv_neg_one_mem
    (smulObj H fibers cov W hc f).integral H fibers cov =
      ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls (dbSignPoint neg (-1)))) ^ (k * n) *
        ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls W) * f.integral H fibers cov) := by
  refine Quotient.inductionOn f fun U => ?_
  let neg := (H.toComparisonInputs cov).rv_neg_one_mem
  let sign := ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls (dbSignPoint neg (-1)))) ^ (k * n)
  let coeff := (ispDbRingCon S).mk' ((muRVdb M₀ S).cls W)
  change (smulObj H fibers cov W hc (mk H fibers cov U)).integral H fibers cov =
    sign * (coeff * (mk H fibers cov U).integral H fibers cov)
  let _scalarSemiring := RingCon.instSemiringQuotient (ispDbRingCon S)
  simp only [smulObj_mk, integral_mk, Multiset.map_map, Function.comp_apply]
  induction U using Multiset.induction_on with
  | empty => simp
  | cons R U ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, ih,
      R.integral_smulObj H fibers cov W hc]
    rfl

/-- Left multiplication by a doubly bounded object on finite sums of proper pairs. -/
def smulObjRecoded (W : (muRVdb M₀ S).Obj k) :
    DefFnPaperDiamond H fibers cov A → DefFnPaperDiamond H fibers cov A :=
  let h := exists_boundedScalarRep H W
  smulObj H fibers cov h.choose h.choose_spec.1

/-- The signed integral formula holds for any doubly bounded scalar class. -/
theorem integral_smulObjRecoded (W : (muRVdb M₀ S).Obj k) (f : DefFnPaperDiamond H fibers cov A) :
    let neg := (H.toComparisonInputs cov).rv_neg_one_mem
    (smulObjRecoded H fibers cov W f).integral H fibers cov =
      ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls (dbSignPoint neg (-1)))) ^ (k * n) *
        ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls W) * f.integral H fibers cov) := by
  dsimp only [smulObjRecoded]
  rw [integral_smulObj, (exists_boundedScalarRep H W).choose_spec.2]

end DefFnPaperDiamond

namespace DefFnDiamond

/-- Multiply a proper function on the left using its finite sum of proper pairs. -/
def smulObj (W : (muRVdb M₀ S).Obj k) (f : DefFnDiamond S A) : DefFnDiamond S A :=
  let M := diamondFunctionModule H fibers cov A
  let _addition := M.addition
  let _scalars := M.scalars
  let _paperAddition := DefFnPaperDiamond.addCommMonoid (A := A) H fibers cov
  let _paperScalars := DefFnPaperDiamond.module (A := A) H fibers cov
  let e := DefFnPaperDiamond.toDiamondLinearEquiv (A := A) H fibers cov
  e (DefFnPaperDiamond.smulObjRecoded H fibers cov W (e.symm f))

/-- Integrating a proper function multiplied on the left gives the signed scalar product. -/
theorem integral_smulObj (W : (muRVdb M₀ S).Obj k) (f : DefFnDiamond S A) :
    let neg := (H.toComparisonInputs cov).rv_neg_one_mem
    integralOnDiamond H fibers cov (smulObj H fibers cov W f) =
      ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls (dbSignPoint neg (-1)))) ^ (k * n) *
        ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls W) * integralOnDiamond H fibers cov f) := by
  let M := diamondFunctionModule H fibers cov A
  let _addition := M.addition
  let _scalars := M.scalars
  let _paperAddition := DefFnPaperDiamond.addCommMonoid (A := A) H fibers cov
  let _paperScalars := DefFnPaperDiamond.module (A := A) H fibers cov
  let e := DefFnPaperDiamond.toDiamondLinearEquiv (A := A) H fibers cov
  let neg := (H.toComparisonInputs cov).rv_neg_one_mem
  let sign := ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls (dbSignPoint neg (-1)))) ^ (k * n)
  let coeff := (ispDbRingCon S).mk' ((muRVdb M₀ S).cls W)
  have h := DefFnPaperDiamond.integral_smulObjRecoded H fibers cov W (e.symm f)
  change integralOnDiamond H fibers cov (smulObj H fibers cov W f) =
    sign * (coeff * integralOnDiamond H fibers cov (e (e.symm f))) at h
  rwa [e.apply_symm_apply] at h

end DefFnDiamond

namespace DefFnDiamondRep

/-- A representative of the proper left product obtained from the proper charts. -/
def smulObj (R : DefFnDiamondRep S A) (W : (muRVdb M₀ S).Obj k) : DefFnDiamondRep S A :=
  (Quotient.exists_rep (DefFnDiamond.smulObj H fibers cov W
    (Quotient.mk (diamondSetoid S A) R))).choose

/-- The chartwise product represents left multiplication on the proper quotient. -/
theorem smulObj_cls (R : DefFnDiamondRep S A) (W : (muRVdb M₀ S).Obj k) :
    Quotient.mk (diamondSetoid S A) (R.smulObj H fibers cov W) =
      DefFnDiamond.smulObj H fibers cov W (Quotient.mk (diamondSetoid S A) R) :=
  (Quotient.exists_rep (DefFnDiamond.smulObj H fibers cov W
    (Quotient.mk (diamondSetoid S A) R))).choose_spec

/-- The integral of a proper chartwise left product satisfies the signed scalar formula. -/
theorem integral_smulObj (R : DefFnDiamondRep S A) (W : (muRVdb M₀ S).Obj k) :
    let neg := (H.toComparisonInputs cov).rv_neg_one_mem
    (R.smulObj H fibers cov W).integral H fibers cov =
      ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls (dbSignPoint neg (-1)))) ^ (k * n) *
        ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls W) * R.integral H fibers cov) := by
  change integralOnDiamond H fibers cov (Quotient.mk (diamondSetoid S A) (R.smulObj H fibers cov W)) = _
  rw [R.smulObj_cls H fibers cov W]
  exact DefFnDiamond.integral_smulObj H fibers cov W _

end DefFnDiamondRep

end IntegrationTCVF.Section5

module

public import TCVFSection5.DefinableFunctions
public import Mathlib.Algebra.Module.Opposite
public import TCVFSection5.MainTheoremsAux
public import TCVFSection5.IntegralsRepresentatives
import TCVFSection3.VFExchange
import all TCVFSection5.DefinableFunctions
import all TCVFSection5.MainTheoremsAux
import all TCVFSection5.IntegralsRepresentatives
import all TCVFSection5.IntegralsChangeVariables
import all TCVFSection5.IntegralsBoundedArithmetic

/-!
# Right products of definable functions

Products with RV objects act on representatives and their integral classes.
Proper products also preserve the boundedness of the lifted families.
-/

public section
noncomputable section

/-! ## Right multiplication on ordinary representatives -/

section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {n : ℕ} {A : Set (Fin n → K)}

namespace DefFnRep

@[expose] def smulRightTuple {k : ℕ} (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (t : Fin (R.m + R.l) → RV0 O) (w : W.carrier) :
    Fin ((R.m + k) + (R.l + (W.arity + W.arity))) → RV0 O := by
  classical
  exact combine (combine (t ∘ Fin.castAdd R.l) (W.label w))
    (combine (t ∘ Fin.natAdd R.m) (combine
      (fun j => if w.val j = 0 then rv O (-1) else 1)
      (fun j => if w.val j = 0 then 1 else w.val j)))

@[simp] theorem smulRightTuple_struct {k : ℕ} (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (t : Fin (R.m + R.l) → RV0 O) (w : W.carrier) :
    R.smulRightTuple W t w ∘ Fin.castAdd (R.l + (W.arity + W.arity)) =
      combine (t ∘ Fin.castAdd R.l) (W.label w) := by
  funext i
  simp [smulRightTuple]

@[expose] def smulRightOrder (m k l : ℕ) : Fin ((m + k) + l) ≃ Fin ((k + m) + l) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr finAddFlip (Equiv.refl (Fin l))).trans finSumFinEquiv)

private theorem smulRightOrder_symm_struct (m k l : ℕ) (i : Fin (k + m)) :
    (smulRightOrder m k l).symm (Fin.castAdd l i) = Fin.castAdd l ((@finAddFlip m k).symm i) := by
  apply (smulRightOrder m k l).injective
  rw [Equiv.apply_symm_apply]
  simp only [smulRightOrder, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, Equiv.apply_symm_apply]

private theorem smulRightTuple_reindex {k : ℕ} (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (t : Fin (R.m + R.l) → RV0 O) (w : W.carrier) :
    R.smulRightTuple W t w = R.smulTuple W w t ∘ smulRightOrder R.m k _ := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [smulRightOrder, smulRightTuple, smulTuple, finAddFlip_apply_castAdd]
    · simp [smulRightOrder, smulRightTuple, smulTuple, finAddFlip_apply_natAdd]
  · simp [smulRightOrder, smulRightTuple, smulTuple]

theorem smulRightTuple_inj {k : ℕ} (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    {t t' : Fin (R.m + R.l) → RV0 O} {w w' : W.carrier}
    (h : R.smulRightTuple W t w = R.smulRightTuple W t' w') : t = t' ∧ w = w' := by
  rw [smulRightTuple_reindex, smulRightTuple_reindex] at h
  exact (R.smulTuple_inj W ((smulRightOrder R.m k _).surjective.injective_comp_right h)).symm

theorem smulRightTuple_definable {k : ℕ} (R : DefFnRep S A) (W : MuRVObject M₀ S k) {I J : Type}
    (f : Fin (R.m + R.l) → J) (g : Fin W.arity → J)
    (e : Fin ((R.m + k) + (R.l + (W.arity + W.arity))) → J) :
    MixedPred S (fun (_ : I → K) (u : J → RV0 O) =>
      ∃ h : u ∘ g ∈ W.carrier, R.smulRightTuple W (u ∘ f) ⟨_, h⟩ = u ∘ e) := by
  let d := smulRightOrder R.m k (R.l + (W.arity + W.arity))
  refine (R.smulTuple_definable W g f (e ∘ d.symm)).congr fun _ u => ?_
  simp only [smulRightTuple_reindex]
  exact exists_congr fun _ => ⟨fun h => by rw [h]; simp [d, Function.comp_def], fun h =>
    d.surjective.injective_comp_right (h.trans (by simp [d, Function.comp_def]))⟩

/-- The product of each fiber of `R` with `W`, with the structural coordinates of `R` first. -/
@[expose] def smulRight {k : ℕ} (R : DefFnRep S A) (W : MuRVObject M₀ S k) : DefFnRep S A := by
  let Q := R.smulObj W
  let d := smulRightOrder R.m k (R.l + (W.arity + W.arity))
  let decode (p : (Fin n → K) × (Fin ((R.m + k) + (R.l + (W.arity + W.arity))) → RV0 O)) :=
    (p.1, p.2 ∘ d.symm)
  exact
    { m := R.m + k
      l := R.l + (W.arity + W.arity)
      carrier := decode ⁻¹' Q.carrier
      subset := fun p hp => Q.subset (decode p) hp
      definable := Q.definable.comap id d.symm
      tag_ne_zero := by
        intro p hp j
        have h := Q.tag_ne_zero (decode p) hp j
        change p.2 (d.symm (Fin.natAdd (k + R.m) j)) ≠ 0 at h
        simpa [d, smulRightOrder] using h
      finiteFibers := by
        intro a y
        refine ((Q.finiteFibers a (y ∘ (@finAddFlip R.m k).symm)).preimage
          d.symm.surjective.injective_comp_right.injOn).subset ?_
        rintro t ⟨ht, hy⟩
        refine ⟨ht, ?_⟩
        change (t ∘ d.symm) ∘ Fin.castAdd (R.l + (W.arity + W.arity)) = y ∘ (@finAddFlip R.m k).symm
        funext i
        simp only [Function.comp_apply, d, smulRightOrder_symm_struct]
        exact congrFun hy ((@finAddFlip R.m k).symm i)
      form := fun p => Q.form ⟨decode p.val, p.property⟩
      form_ne_zero := fun p => Q.form_ne_zero ⟨decode p.val, p.property⟩
      form_graph := (Q.form_graph.comap id (Sum.map d.symm id)).congr fun _ _ => Iff.rfl }

theorem mem_smulRight {k : ℕ} (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    {a : Fin n → K} {z : Fin ((R.m + k) + (R.l + (W.arity + W.arity))) → RV0 O} :
    (a, z) ∈ (R.smulRight W).carrier ↔ ∃ (t : Fin (R.m + R.l) → RV0 O) (w : W.carrier),
      (a, t) ∈ R.carrier ∧ R.smulRightTuple W t w = z := by
  let d := smulRightOrder R.m k (R.l + (W.arity + W.arity))
  change (∃ w : W.carrier, ∃ t, (a, t) ∈ R.carrier ∧ R.smulTuple W w t = z ∘ d.symm) ↔ _
  constructor
  · rintro ⟨w, t, ht, h⟩
    exact ⟨t, w, ht, by rw [smulRightTuple_reindex, h]; simp [d, Function.comp_def]⟩
  · rintro ⟨t, w, ht, h⟩
    rw [smulRightTuple_reindex] at h
    exact ⟨w, t, ht, d.surjective.injective_comp_right (h.trans (by simp [d, Function.comp_def]))⟩

theorem smulRight_form {k : ℕ} (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    {a : Fin n → K} (t : Fin (R.m + R.l) → RV0 O) (w : W.carrier) (ht : (a, t) ∈ R.carrier) :
    (R.smulRight W).form ⟨(a, R.smulRightTuple W t w), (R.mem_smulRight W).mpr ⟨t, w, ht, rfl⟩⟩ =
      R.form ⟨_, ht⟩ * W.form w := by
  let d := smulRightOrder R.m k (R.l + (W.arity + W.arity))
  have he : R.smulTuple W w t = R.smulRightTuple W t w ∘ d.symm := by
    rw [smulRightTuple_reindex]
    simp [d, Function.comp_def]
  let p : R.smulCarrier W := ⟨(a, R.smulRightTuple W t w ∘ d.symm), ⟨w, t, ht, he⟩⟩
  exact (R.smulCarrierForm_eq W p w t ht he).trans
    (mul_comm (G := RV0 O) (W.form w) (R.form ⟨(a, t), ht⟩))

theorem smulRightTuple_degree {k : ℕ} (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (t : Fin (R.m + R.l) → RV0 O) (w : W.carrier) :
    (RVLeObject.support (R.smulRightTuple W t w ∘ Fin.castAdd (R.l + (W.arity + W.arity)))).card =
      (RVLeObject.support (t ∘ Fin.castAdd R.l)).card + k := by
  rw [R.smulRightTuple_struct, card_support_combine, RVLeObject.support_eq_univ (W.nonzero w)]
  simp

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem support_label_eq_of_combine_right {m k i : ℕ} (x : Fin m → RV0 O)
    (y : Fin k → RV0 O) (hnz : ∀ j, y j ≠ 0)
    (hx : (RVLeObject.support x).card = i)
    (hxy : (RVLeObject.support (combine x y)).card = i + k) :
    combine x y ∘ (RVLeObject.support (combine x y)).orderEmbOfFin hxy =
      combine (x ∘ (RVLeObject.support x).orderEmbOfFin hx) y := by
  let p := (RVLeObject.support x).orderEmbOfFin hx
  let e : Fin (i + k) → Fin (m + k) := combine (Fin.castAdd k ∘ p) (Fin.natAdd m)
  have hm : StrictMono e := by
    intro u v
    refine Fin.addCases (fun u => ?_) (fun u => ?_) u
    · refine Fin.addCases (fun v h => ?_) (fun v _ => ?_) v
      · simpa [e] using (Fin.strictMono_castAdd k) (p.strictMono (show u < v from h))
      · simpa [e] using castAdd_lt_natAdd (p u) v
    · refine Fin.addCases (fun v h => ?_) (fun v h => ?_) v
      · exact ((castAdd_lt_natAdd v u).asymm h).elim
      · simpa [e] using (Fin.strictMono_natAdd m) (by
          simpa only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left] using h : u < v)
  have hs : ∀ j, e j ∈ RVLeObject.support (combine x y) := by
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [e, RVLeObject.mem_support] using
        (RVLeObject.mem_support.mp (Finset.orderEmbOfFin_mem _ hx j))
    · simpa [e, RVLeObject.mem_support] using hnz j
  rw [← Finset.orderEmbOfFin_unique hxy hs hm]
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [e, p]

theorem fiberComponent_smulRight_iso {k : ℕ} (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (a : Fin n → K) (i : ℕ) (I : RVRegularityInputs (baseAt S a)) :
    ((R.fiberComponent a i).prod (baseChangeObj (le_baseAt a) W)).Isomorphic
      ((R.smulRight W).fiberComponent a (i + k)) := by
  let U := R.fiberComponent a i
  let V := baseChangeObj (le_baseAt a) W
  let Q := (R.smulRight W).fiberComponent a (i + k)
  let B := U.prod V
  let left (x : B.carrier) : U.carrier := RVObject.productLeft U.toRVObject V.toRVObject x
  let right (x : B.carrier) : W.carrier := RVObject.productRight U.toRVObject V.toRVObject x
  let F (x : B.carrier) : Q.carrier := ⟨R.smulRightTuple W (left x).val (right x),
    (mem_fiberComponent _ _ _ _).mpr
      ⟨(R.mem_smulRight W).mpr ⟨_, _, (left x).property.1, rfl⟩,
        (R.smulRightTuple_degree W (left x).val (right x)).trans
          (congrArg (· + k) (left x).property.2)⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · intro x y h
      obtain ⟨hL, hR⟩ := R.smulRightTuple_inj W (congrArg Subtype.val h)
      exact Subtype.ext ((combine_split x.val).symm.trans
        ((congrArg₂ combine hL (congrArg Subtype.val hR)).trans (combine_split y.val)))
    · intro z
      obtain ⟨hz, hc⟩ := (mem_fiberComponent _ _ _ _).mp z.property
      obtain ⟨t, w, ht, he⟩ := (R.mem_smulRight W).mp hz
      change (RVLeObject.support (z.val ∘ Fin.castAdd (R.l + (W.arity + W.arity)))).card = i + k at hc
      rw [← he] at hc
      have ht' : t ∈ U.carrier := (mem_fiberComponent _ _ _ _).mpr
        ⟨ht, Nat.add_right_cancel ((R.smulRightTuple_degree W t w).symm.trans hc)⟩
      let x : B.carrier := ⟨combine t w.val,
        combine_mem_productCarrier (U := U.toRVObject) (V := V.toRVObject) ht' w.property⟩
      have hL : left x = ⟨t, ht'⟩ := Subtype.ext (combine_comp_inl _ _)
      have hR : right x = w := Subtype.ext (combine_comp_inr _ _)
      refine ⟨x, Subtype.ext ?_⟩
      change R.smulRightTuple W (left x).val (right x) = z.val
      rw [hL, hR]
      exact he
  let e := Equiv.ofBijective F hF
  have hg : SortedDefinableOver M₀ (baseAt S a).carrier
      (rvGraph (X := CanonicalSort O) fun x : B.carrier => (e x).val) := by
    let f : Fin (R.m + R.l) → Fin B.arity ⊕ Fin Q.arity := Sum.inl ∘ finSumFinEquiv ∘ Sum.inl
    let g : Fin W.arity → Fin B.arity ⊕ Fin Q.arity := Sum.inl ∘ finSumFinEquiv ∘ Sum.inr
    have hd := isRVSet_mixedFiber (R.smulRightTuple_definable W (I := Fin n) f g Sum.inr) a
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
  have hlabel (t : U.carrier) (w : W.carrier) (z : Fin (R.m + k) → RV0 O)
      (hz : z = combine (t.val ∘ Fin.castAdd R.l) (W.label w))
      (hc : (RVLeObject.support z).card = i + k) :
      z ∘ (RVLeObject.support z).orderEmbOfFin hc = combine (U.label t) (W.label w) := by
    subst z
    exact support_label_eq_of_combine_right _ _ (W.nonzero w) t.property.2 hc
  refine isomorphic_of_label_form I B Q e hg (fun x => ?_) (fun x => ?_)
  · exact hlabel (left x) (right x) _ (R.smulRightTuple_struct W (left x).val (right x)) (F x).property.2
  · exact (R.smulRight_form W (left x).val (right x) (left x).property.1).symm

theorem fiberClass_smulRight {k : ℕ} (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (a : Fin n → K) (I : RVRegularityInputs (baseAt S a)) :
    (∑ i : Fin ((R.smulRight W).m + 1), (muRV M₀ (baseAt S a)).cls ((R.smulRight W).fiberComponent a i)) =
      (∑ i : Fin (R.m + 1), (muRV M₀ (baseAt S a)).cls (R.fiberComponent a i)) *
        (muRV M₀ (baseAt S a)).cls (baseChangeObj (le_baseAt a) W) := by
  let C := muRV M₀ (baseAt S a)
  let Q := R.smulRight W
  let f (i : ℕ) := C.cls (Q.fiberComponent a i)
  change (∑ i : Fin (R.m + k + 1), f i) = _
  rw [Fin.sum_univ_eq_sum_range f, show R.m + k + 1 = k + (R.m + 1) by omega,
    ← Fin.sum_univ_eq_sum_range f, Fin.sum_univ_add (a := k) (b := R.m + 1), Finset.sum_mul]
  have hzero : (∑ j : Fin k, C.cls (Q.fiberComponent a (Fin.castAdd (R.m + 1) j))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => GradedScissors.cls_eq_zero (C := C) ?_
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hp, hc⟩ := (mem_fiberComponent _ _ _ _).mp hz
    obtain ⟨t, w, ht, rfl⟩ := (R.mem_smulRight W).mp hp
    change (RVLeObject.support (R.smulRightTuple W t w ∘
      Fin.castAdd (R.l + (W.arity + W.arity)))).card = j.val at hc
    rw [R.smulRightTuple_degree] at hc
    have := j.isLt
    omega
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  change C.cls (Q.fiberComponent a (k + j.val)) = _
  rw [Nat.add_comm k j.val, ← cls_prod_rv I.laws I.sat]
  exact (GradedScissors.cls_eq_of_iso (C := C) (R.fiberComponent_smulRight_iso W a j I)).symm

theorem value_smulRight {k : ℕ} (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (a : Fin n → K) (I : RVRegularityInputs (baseAt S a)) :
    (R.smulRight W).value a = R.value a *
      ispQuotientBaseChange (le_baseAt a) ((ispRingCon S).mk' ((muRV M₀ S).cls W)) := by
  rw [ispQuotientBaseChange_cls, value, R.fiberClass_smulRight W a I, map_mul, value]

end DefFnRep

theorem DefFnRep.smulRight_representable (Ireg : ∀ a : Fin n → K, RVRegularityInputs (baseAt S a))
    (A : Set (Fin n → K)) (q : IspQuotient S) (R : DefFnRep S A) :
    ∃ T : DefFnRep S A, ∀ a, T.value a = R.value a * ispQuotientBaseChange (le_baseAt a) q := by
  revert R
  obtain ⟨q, rfl⟩ := (ispRingCon S).mk'_surjective q
  obtain ⟨f, rfl⟩ := (ringConGen ((muRV M₀ S).Rel ℕ)).mk'_surjective q
  let π := (ispRingCon S).mk'.comp (ringConGen ((muRV M₀ S).Rel ℕ)).mk'
  change ∀ R : DefFnRep S A, ∃ T : DefFnRep S A, ∀ a,
    T.value a = R.value a * ispQuotientBaseChange (le_baseAt a) (π f)
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    intro R
    rw [eq_natCast (algebraMap ℕ (FreeAlgebra ℕ (muRV M₀ S).Generator)) r, map_natCast]
    induction r with
    | zero =>
      refine ⟨DefFnRep.zero A, fun a => ?_⟩
      let fiberScalars := RingCon.instSemiringQuotient (ispRingCon (baseAt S a))
      simp [DefFnRep.value_zero]
    | succ r ih =>
      obtain ⟨T, hT⟩ := ih
      refine ⟨T.add R, fun a => ?_⟩
      let fiberScalars := RingCon.instSemiringQuotient (ispRingCon (baseAt S a))
      rw [T.value_add R a (Ireg a), hT a, Nat.cast_succ, map_add, map_one, mul_add, mul_one]
  | grade1 g =>
    intro R
    exact ⟨R.smulRight g.2, fun a => R.value_smulRight g.2 a (Ireg a)⟩
  | mul f g hf hg =>
    intro R
    obtain ⟨T, hT⟩ := hf R
    obtain ⟨U, hU⟩ := hg T
    refine ⟨U, fun a => ?_⟩
    let fiberScalars := RingCon.instSemiringQuotient (ispRingCon (baseAt S a))
    rw [hU a, hT a, map_mul, map_mul, mul_assoc]
  | add f g hf hg =>
    intro R
    obtain ⟨T, hT⟩ := hf R
    obtain ⟨U, hU⟩ := hg R
    refine ⟨T.add U, fun a => ?_⟩
    let fiberScalars := RingCon.instSemiringQuotient (ispRingCon (baseAt S a))
    rw [T.value_add U a (Ireg a), hT a, hU a, map_add, map_add, mul_add]

@[expose] def DefFnRep.smulRepRight (Ireg : ∀ a : Fin n → K, RVRegularityInputs (baseAt S a))
    (q : IspQuotient S) (R : DefFnRep S A) : DefFnRep S A :=
  (DefFnRep.smulRight_representable Ireg A q R).choose

theorem DefFnRep.value_smulRepRight (Ireg : ∀ a : Fin n → K, RVRegularityInputs (baseAt S a))
    (q : IspQuotient S) (R : DefFnRep S A) (a : Fin n → K) :
    (DefFnRep.smulRepRight Ireg q R).value a = R.value a * ispQuotientBaseChange (le_baseAt a) q :=
  (DefFnRep.smulRight_representable Ireg A q R).choose_spec a

/-- The right action on definable functions induced by multiplying their fiber values. -/
@[expose, instance_reducible] def DefFn.instModuleOp (I : VFDimensionInputs (J := L) (P := P) S)
    (Ireg : ∀ a : Fin n → K, RVRegularityInputs (baseAt S a)) (A : Set (Fin n → K)) :
    letI _addDefFn := DefFn.instAddCommMonoid I Ireg A
    Module (IspQuotient S)ᵐᵒᵖ (DefFn I A) := by
  letI _addDefFn := DefFn.instAddCommMonoid I Ireg A
  let smul (q : (IspQuotient S)ᵐᵒᵖ) : DefFn I A → DefFn I A :=
    Quotient.map (DefFnRep.smulRepRight Ireg q.unop) fun {_ _} ⟨B, hB, dB, h⟩ =>
      ⟨B, hB, dB, fun a ha hn => by
        rw [DefFnRep.value_smulRepRight, DefFnRep.value_smulRepRight, h a ha hn]⟩
  refine
    { smul := smul
      one_smul := Quotient.ind fun R => Quotient.sound <| DefFnRep.equiv_of_value_eq fun a => ?_
      mul_smul := fun q p => Quotient.ind fun R =>
        Quotient.sound <| DefFnRep.equiv_of_value_eq fun a => ?_
      smul_zero := fun q => Quotient.sound <| DefFnRep.equiv_of_value_eq fun a => ?_
      smul_add := fun q x y => Quotient.inductionOn₂ x y fun R T =>
        Quotient.sound <| DefFnRep.equiv_of_value_eq fun a => ?_
      add_smul := fun q p => Quotient.ind fun R =>
        Quotient.sound <| DefFnRep.equiv_of_value_eq fun a => ?_
      zero_smul := Quotient.ind fun R => Quotient.sound <| DefFnRep.equiv_of_value_eq fun a => ?_ }
  all_goals
    let fiberScalars := RingCon.instSemiringQuotient (ispRingCon (baseAt S a))
    simp only [DefFnRep.value_smulRepRight, DefFnRep.value_zero, DefFnRep.value_add _ _ _ (Ireg a),
      MulOpposite.unop_one, MulOpposite.unop_zero, MulOpposite.unop_add, MulOpposite.unop_mul,
      map_one, map_zero, map_add, map_mul, mul_one, zero_mul, mul_zero, mul_assoc, mul_add, add_mul]

theorem DefFn.op_smul_mk (I : VFDimensionInputs (J := L) (P := P) S)
    (Ireg : ∀ a : Fin n → K, RVRegularityInputs (baseAt S a)) {k : ℕ}
    (W : MuRVObject M₀ S k) (R : DefFnRep S A) :
    letI _addDefFn := DefFn.instAddCommMonoid I Ireg A
    letI _moduleDefFn := DefFn.instModuleOp I Ireg A
    (MulOpposite.op ((ispRingCon S).mk' ((muRV M₀ S).cls W)) • ⟦R⟧ : DefFn I A) =
      ⟦R.smulRight W⟧ := by
  apply Quotient.sound
  exact DefFnRep.equiv_of_value_eq fun a => (DefFnRep.value_smulRepRight Ireg _ R a).trans
    (R.value_smulRight W a (Ireg a)).symm

end IntegrationTCVF.Section5

end

/-! ## Products of lifted representatives -/

section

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

local instance instPreorderTopologyRightProduct : TopologicalSpace K := Preorder.topology K

open scoped Classical

private def rightPattern {m : ℕ} (J : Finset (Fin m)) (k : ℕ) : Finset (Fin (m + k)) :=
  J.map (Fin.castAddEmb k) ∪ Finset.univ.map (Fin.natAddEmb m)

private theorem mem_rightPattern_left {m : ℕ} (J : Finset (Fin m)) (k : ℕ) (i : Fin m) :
    Fin.castAdd k i ∈ rightPattern J k ↔ i ∈ J := by
  classical
  simp only [rightPattern, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
    Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  exact ⟨fun
    | .inl ⟨j, hj, he⟩ => (Fin.castAdd_injective _ _ he) ▸ hj
    | .inr ⟨j, he⟩ => ((DefFnRep.castAdd_lt_natAdd i j).ne he.symm).elim,
    fun h => .inl ⟨i, h, rfl⟩⟩

private theorem rightPattern_card {m : ℕ} (J : Finset (Fin m)) (k : ℕ) :
    (rightPattern J k).card = J.card + k := by
  classical
  rw [rightPattern, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map,
    Finset.card_univ, Fintype.card_fin]
  rw [Finset.disjoint_left]
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  rintro _ ⟨i, _, rfl⟩ ⟨j, hj⟩
  exact (DefFnRep.castAdd_lt_natAdd i j).ne hj.symm

private theorem rightPattern_order {m : ℕ} (J : Finset (Fin m)) (k : ℕ) :
    ((rightPattern J k).orderEmbOfFin (rightPattern_card J k) : Fin (J.card + k) → Fin (m + k)) =
      combine (Fin.castAdd k ∘ J.orderEmbOfFin rfl) (Fin.natAdd m) := by
  symm
  apply Finset.orderEmbOfFin_unique
  · intro i
    induction i using Fin.addCases with
    | left i => simpa only [combine_castAdd, Function.comp_apply] using
        (mem_rightPattern_left J k (J.orderEmbOfFin rfl i)).mpr (J.orderEmbOfFin_mem rfl i)
    | right i =>
      rw [combine_natAdd]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  · intro i j
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        intro h
        rw [combine_castAdd, combine_castAdd]
        exact (Fin.strictMono_castAdd k) ((J.orderEmbOfFin rfl).strictMono h)
      | right j => simpa only [combine_castAdd, combine_natAdd, Function.comp_apply] using
          fun _ => DefFnRep.castAdd_lt_natAdd (J.orderEmbOfFin rfl i) j
    | right i =>
      induction j using Fin.addCases with
      | left j => exact fun h => ((DefFnRep.castAdd_lt_natAdd j i).asymm h).elim
      | right j =>
        intro h
        rw [combine_natAdd, combine_natAdd]
        exact (Fin.strictMono_natAdd m) (show i.val < j.val from Nat.lt_of_add_lt_add_left h)

private theorem DefFnRep.smulRight_support (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (t : Fin (R.m + R.l) → RV0 O) (w : W.carrier) :
    RVLeObject.support (R.smulRightTuple W t w ∘ Fin.castAdd (R.smulRight W).l) =
      rightPattern (RVLeObject.support (t ∘ Fin.castAdd R.l)) k := by
  erw [R.smulRightTuple_struct, DefFnRep.support_combine, RVLeObject.support_eq_univ (W.nonzero w)]
  rfl

private theorem DefFnRep.smulRight_pattern_valid (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (J : Finset (Fin (R.smulRight W).m)) {a : Fin n → K}
    {s : Fin (J.card + (R.smulRight W).l) → RV0 O}
    (h : (a, s) ∈ ((R.smulRight W).patternPair J).carrier) :
    ∃ J₀ : Finset (Fin R.m), rightPattern J₀ k = J := by
  let Q := R.smulRight W
  obtain ⟨t, w, _, he⟩ := (R.mem_smulRight W).mp h.1
  refine ⟨RVLeObject.support (t ∘ Fin.castAdd R.l), ?_⟩
  rw [← R.smulRight_support W t w, he]
  exact Q.support_unpackPattern J s h.2

private theorem sum_rightPattern {m k : ℕ} {C : Type*} [AddCommMonoid C]
    (f : Finset (Fin (m + k)) → C)
    (hz : ∀ J, (∀ J₀, rightPattern J₀ k ≠ J) → f J = 0) :
    (∑ J, f J) = ∑ J₀ : Finset (Fin m), f (rightPattern J₀ k) := by
  classical
  let e : Finset (Fin m) ↪ Finset (Fin (m + k)) := ⟨fun J => rightPattern J k, by
    intro J J' h
    ext i
    change rightPattern J k = rightPattern J' k at h
    exact (mem_rightPattern_left J k i).symm.trans
      ((iff_of_eq (congrArg (Fin.castAdd k i ∈ ·) h)).trans (mem_rightPattern_left J' k i))⟩
  calc
    (∑ J, f J) = ∑ J ∈ Finset.univ.map e, f J := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro J _ hj
      exact hz J fun J₀ h => hj (Finset.mem_map.mpr ⟨J₀, Finset.mem_univ _, h⟩)
    _ = _ := Finset.sum_map _ e f

private theorem DefFnRep.packPattern_nonzero (R : DefFnRep S A) (J : Finset (Fin R.m))
    (t : Fin (R.m + R.l) → RV0 O) (h : RVLeObject.support (t ∘ Fin.castAdd R.l) = J) :
    ∀ i : Fin J.card, R.packPattern J t (Fin.castAdd R.l i) ≠ 0 := by
  intro i
  have hi := J.orderEmbOfFin_mem rfl i
  have hj : J.orderEmbOfFin rfl i ∈ RVLeObject.support (t ∘ Fin.castAdd R.l) :=
    h.symm.subset hi
  simpa only [packPattern, Fin.append_left, Function.comp_apply] using RVLeObject.mem_support.mp hj

private def DefFnRep.rightPacked (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (J : Finset (Fin R.m)) (t : Fin (J.card + R.l) → RV0 O) (w : W.carrier) :
    Fin ((rightPattern J k).card + (R.smulRight W).l) → RV0 O :=
  (R.smulRight W).packPattern (rightPattern J k) (R.smulRightTuple W (R.unpackPattern J t) w)

private theorem DefFnRep.unpack_rightPacked (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (J : Finset (Fin R.m)) (t : Fin (J.card + R.l) → RV0 O) (w : W.carrier)
    (hn : ∀ i : Fin J.card, t (Fin.castAdd R.l i) ≠ 0) :
    (R.smulRight W).unpackPattern (rightPattern J k) (R.rightPacked W J t w) =
      R.smulRightTuple W (R.unpackPattern J t) w := by
  apply (R.smulRight W).unpack_packPattern
  exact (R.smulRight_support W (R.unpackPattern J t) w).trans
    (congrArg (rightPattern · k) (R.support_unpackPattern J t hn))

private theorem DefFnRep.rightPacked_head (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (J : Finset (Fin R.m)) (t : Fin (J.card + R.l) → RV0 O) (w : W.carrier)
    (i : Fin (J.card + k)) :
    R.rightPacked W J t w (Fin.castAdd (R.smulRight W).l (Fin.cast (rightPattern_card J k).symm i)) =
      combine (t ∘ Fin.castAdd R.l) (W.label w) i := by
  let Q := R.smulRight W
  let raw := R.smulRightTuple W (R.unpackPattern J t) w
  have hidx : (rightPattern J k).orderEmbOfFin rfl (Fin.cast (rightPattern_card J k).symm i) =
      (rightPattern J k).orderEmbOfFin (rightPattern_card J k) i :=
    Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  change Q.packPattern (rightPattern J k) raw _ = _
  unfold packPattern
  erw [Fin.append_left]
  change (raw ∘ Fin.castAdd Q.l) ((rightPattern J k).orderEmbOfFin rfl _) = _
  erw [hidx, rightPattern_order, R.smulRightTuple_struct]
  induction i using Fin.addCases with
  | left i =>
    simp only [combine_castAdd, Function.comp_apply, unpackPattern, Fin.addCases_left,
      ← Finset.coe_orderIsoOfFin_apply]
    rw [dite_eq_left ((J.orderIsoOfFin rfl i).property)]
    exact congrArg (t ∘ Fin.castAdd R.l) ((J.orderIsoOfFin rfl).symm_apply_apply i)
  | right i => simp only [combine_natAdd]

private theorem DefFnRep.rightPacked_tail (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (J : Finset (Fin R.m)) (t : Fin (J.card + R.l) → RV0 O) (w : W.carrier)
    (i : Fin (R.smulRight W).l) :
    R.rightPacked W J t w (Fin.natAdd (rightPattern J k).card i) =
      combine (t ∘ Fin.natAdd J.card) (combine
        (fun j => if w.val j = 0 then rv O (-1) else 1)
        (fun j => if w.val j = 0 then 1 else w.val j)) i := by
  classical
  unfold rightPacked packPattern
  erw [Fin.append_right]
  change R.smulRightTuple W (R.unpackPattern J t) w (Fin.natAdd (R.m + k) i) = _
  unfold smulRightTuple
  erw [combine_natAdd]
  have ht : R.unpackPattern J t ∘ Fin.natAdd R.m = t ∘ Fin.natAdd J.card := by
    funext j
    simp only [Function.comp_apply, unpackPattern, Fin.addCases_right]
  erw [ht]

private theorem DefFnRep.mem_rightPatternPair (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (J : Finset (Fin R.m)) (a : Fin n → K)
    (s : Fin ((rightPattern J k).card + (R.smulRight W).l) → RV0 O) :
    (a, s) ∈ ((R.smulRight W).patternPair (rightPattern J k)).carrier ↔
      ∃ (t : Fin (J.card + R.l) → RV0 O) (w : W.carrier), (a, t) ∈ (R.patternPair J).carrier ∧
        R.rightPacked W J t w = s := by
  let Q := R.smulRight W
  let J' := rightPattern J k
  constructor
  · intro h
    obtain ⟨u, w, hu, he⟩ := (R.mem_smulRight W).mp h.1
    have hsupport := (R.smulRight_support W u w).symm.trans
      ((congrArg (fun b => RVLeObject.support (b ∘ Fin.castAdd Q.l)) he).trans
        (Q.support_unpackPattern J' s h.2))
    have hs : RVLeObject.support (u ∘ Fin.castAdd R.l) = J := by
      ext i
      rw [← mem_rightPattern_left _ k i, hsupport, mem_rightPattern_left]
    have hp := R.unpack_packPattern J u hs
    refine ⟨R.packPattern J u, w, ⟨?_, R.packPattern_nonzero J u hs⟩, ?_⟩
    · change (a, R.unpackPattern J (R.packPattern J u)) ∈ R.carrier
      rwa [hp]
    · change Q.packPattern J' (R.smulRightTuple W (R.unpackPattern J (R.packPattern J u)) w) = s
      rw [hp, he]
      exact (Q.unpackPattern_injective J') (Q.unpack_packPattern J' _ (Q.support_unpackPattern J' s h.2))
  · rintro ⟨t, w, ht, rfl⟩
    have hsup := (R.smulRight_support W (R.unpackPattern J t) w).trans
      (congrArg (rightPattern · k) (R.support_unpackPattern J t ht.2))
    refine ⟨?_, Q.packPattern_nonzero J' _ hsup⟩
    change (a, Q.unpackPattern J' (R.rightPacked W J t w)) ∈ Q.carrier
    rw [R.unpack_rightPacked W J t w ht.2]
    exact (R.mem_smulRight W).mpr ⟨_, w, ht.1, rfl⟩

private theorem DefFnRep.rightPatternPair_form (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (J : Finset (Fin R.m)) (a : Fin n → K) (t : Fin (J.card + R.l) → RV0 O)
    (w : W.carrier) (ht : (a, t) ∈ (R.patternPair J).carrier) :
    ((R.smulRight W).patternPair (rightPattern J k)).form (a, R.rightPacked W J t w) =
      (R.patternPair J).form (a, t) * W.form w := by
  let Q := R.smulRight W
  let J' := rightPattern J k
  have h := (R.mem_rightPatternPair W J a (R.rightPacked W J t w)).mpr ⟨t, w, ht, rfl⟩
  erw [Q.patternPair_form_of_mem J' _ h.1, R.patternPair_form_of_mem J _ ht.1]
  let hs := (R.mem_smulRight W).mpr ⟨R.unpackPattern J t, w, ht.1, rfl⟩
  have he : (⟨(a, Q.unpackPattern J' (R.rightPacked W J t w)), h.1⟩ : Q.carrier) =
      ⟨(a, R.smulRightTuple W (R.unpackPattern J t) w), hs⟩ :=
    Subtype.ext (Prod.ext rfl (R.unpack_rightPacked W J t w ht.2))
  exact (congrArg Q.form he).trans (R.smulRight_form W _ w ht.1)

/-- Multiplying a proper function by a doubly bounded constant in bounded coordinates
preserves proper invariance on every zero pattern. -/
theorem DefFnRep.smulRight_patternPair_proper {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (hW : W.IsDoublyBounded) (hc : IsDoublyBoundedRV O W.carrier)
    (hR : ∀ J : Finset (Fin R.m), IsProperInvariantPair (L := L) (P := P) (R.patternPair J).carrier (R.patternPair J).form)
    (J : Finset (Fin (R.smulRight W).m)) :
    IsProperInvariantPair (L := L) (P := P) ((R.smulRight W).patternPair J).carrier
      ((R.smulRight W).patternPair J).form := by
  by_cases hJ : ∃ J₀ : Finset (Fin R.m), rightPattern J₀ k = J
  · obtain ⟨J₀, rfl⟩ := hJ
    let U := R.patternPair J₀
    let V := (R.smulRight W).patternPair (rightPattern J₀ k)
    obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp (hR J₀).1.bounded
    obtain ⟨δ₀, hδ₀, hd₀⟩ := (isDoublyBoundedRV_iff _).mp (hR J₀).1.doublyBounded
    obtain ⟨δ₁, hδ₁, hd₁⟩ := RVObject.exists_label_bound (U := W.toRVObject) hW
    obtain ⟨δ₂, hδ₂, hd₂⟩ := (isDoublyBoundedRV_iff _).mp hc
    let δ := min (min δ₀ δ₁) (min δ₂ 1)
    have hδ := lt_min (lt_min (zero_lt_iff.mpr hδ₀) (zero_lt_iff.mpr hδ₁))
      (lt_min (zero_lt_iff.mpr hδ₂) (zero_lt_one' O.ValueGroup))
    have weaken {d v : O.ValueGroup} (h : δ ≤ d) (hv : d ≤ v ∧ v ≤ d⁻¹) :
        δ ≤ v ∧ v ≤ δ⁻¹ := ⟨h.trans hv.1, hv.2.trans (inv_anti₀ hδ h)⟩
    have hunit {v : O.ValueGroup} (h : v = 1) : δ ≤ v ∧ v ≤ δ⁻¹ := by
      subst v
      exact weaken ((min_le_right _ _).trans (min_le_right _ _)) (by simp)
    obtain ⟨γ, hγ, hγf⟩ := (hR J₀).2.exists_uniform cov
    apply V.proper_of_form_radius cov
    · refine (isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩
      rintro _ ⟨⟨a, s⟩, hs, rfl⟩ i
      obtain ⟨t, w, ht, _⟩ := (R.mem_rightPatternPair W J₀ a s).mp hs
      exact hb _ ⟨(a, t), ht, rfl⟩ i
    · refine (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ.ne', ?_⟩
      rintro _ ⟨⟨a, s⟩, hs, rfl⟩ i
      obtain ⟨t, w, ht, rfl⟩ := (R.mem_rightPatternPair W J₀ a s).mp hs
      have hRt (j) := weaken ((min_le_left _ _).trans (min_le_left _ _)) (hd₀ _ ⟨(a, t), ht, rfl⟩ j)
      let bounded (r : RV0 O) := δ ≤ unsignedValue O r ∧ unsignedValue O r ≤ δ⁻¹
      change bounded (R.rightPacked W J₀ t w i)
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · let j' := Fin.cast (rightPattern_card J₀ k) j
        have hj := R.rightPacked_head W J₀ t w j'
        have hcast : Fin.cast (rightPattern_card J₀ k).symm j' = j := Fin.ext rfl
        rw [hcast] at hj
        refine hj.symm ▸ ?_
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j'
        · simpa only [combine_castAdd, Function.comp_apply] using hRt (Fin.castAdd R.l j)
        · simpa only [combine_natAdd] using
            weaken ((min_le_left _ _).trans (min_le_right _ _)) (hd₁ w j)
      · refine (R.rightPacked_tail W J₀ t w j).symm ▸ ?_
        change Fin (R.l + (W.arity + W.arity)) at j
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa only [combine_castAdd, Function.comp_apply] using hRt (Fin.natAdd J₀.card j)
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
            · exact weaken ((min_le_right _ _).trans (min_le_left _ _)) (hd₂ _ w.property _)
    · refine ⟨γ, hγ, ?_⟩
      rintro ⟨a, s⟩ hs b hb
      obtain ⟨t, w, ht, rfl⟩ := (R.mem_rightPatternPair W J₀ a s).mp hs
      let f := formValue U.form
      have hfa : a ∈ fiberDom U.carrier f t (f (a, t)).2 := ⟨ht, rfl⟩
      obtain ⟨_, _, _, hI, _⟩ := hγf t (f (a, t)).2 ⟨a, hfa⟩
      have hfb := (isInvariant_const_iff hγ).mp hI a hfa hb
      refine ⟨(R.mem_rightPatternPair W J₀ b _).mpr ⟨t, w, hfb.1, rfl⟩, ?_⟩
      rw [R.rightPatternPair_form W J₀ b t w hfb.1, R.rightPatternPair_form W J₀ a t w ht]
      exact congrArg (· * W.form w) (congrFun hfb.2 0)
  · have he : ((R.smulRight W).patternPair J).carrier = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => hJ (R.smulRight_pattern_valid W J h)
    rw [he]
    exact properInvariantPair_empty _

private theorem rightPattern_degree {m : ℕ} (n : ℕ) (J : Finset (Fin m)) (k : ℕ) :
    n + J.card + k = n + (rightPattern J k).card :=
  (Nat.add_assoc _ _ _).trans (congrArg (n + ·) (rightPattern_card J k).symm)

private theorem DefFnRep.mem_rightPatternSharp (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (J : Finset (Fin R.m)) (v : Fin (n + J.card + k) → K)
    (y : Fin ((rightPattern J k).card + (R.smulRight W).l + 1) → RV0 O) :
    (v ∘ Fin.cast (rightPattern_degree n J k).symm, y) ∈
      fromSorted ((R.smulRight W).patternPair (rightPattern J k)).sharp.carrier ↔
    ∃ (u : Fin (J.card + R.l + 1) → RV0 O) (w : W.carrier),
      (v ∘ Fin.castAdd k, u) ∈ fromSorted (R.patternPair J).sharp.carrier ∧
      W.label w = rv O ∘ v ∘ Fin.natAdd (n + J.card) ∧
      y = Fin.snoc (R.rightPacked W J (Fin.init u) w) (u (Fin.last _) * W.form w) := by
  let U := R.patternPair J
  let V := (R.smulRight W).patternPair (rightPattern J k)
  let a := v ∘ Fin.castAdd k ∘ Fin.castAdd J.card
  let v' := v ∘ Fin.cast (rightPattern_degree n J k).symm
  have ha : v' ∘ Fin.castAdd (rightPattern J k).card = a := rfl
  have hhead (t : Fin (J.card + R.l) → RV0 O) (w : W.carrier) :
      (∀ i, rv O (v' (Fin.natAdd n i)) = R.rightPacked W J t w (Fin.castAdd (R.smulRight W).l i)) ↔
      (∀ i, rv O (v (Fin.castAdd k (Fin.natAdd n i))) = t (Fin.castAdd R.l i)) ∧
        W.label w = rv O ∘ v ∘ Fin.natAdd (n + J.card) := by
    let e := finCongr (rightPattern_card J k).symm
    have hleft (i : Fin J.card) : v' (Fin.natAdd n (e (Fin.castAdd k i))) =
        v (Fin.castAdd k (Fin.natAdd n i)) := rfl
    have hright (i : Fin k) : v' (Fin.natAdd n (e (Fin.natAdd J.card i))) =
        v (Fin.natAdd (n + J.card) i) :=
      congrArg v (Fin.ext (Nat.add_assoc _ _ _).symm)
    constructor
    · intro h
      refine ⟨fun i => ?_, funext fun i => ?_⟩
      · have hi := h (e (Fin.castAdd k i))
        rwa [hleft, show e (Fin.castAdd k i) = Fin.cast (rightPattern_card J k).symm (Fin.castAdd k i) from rfl,
          R.rightPacked_head, combine_castAdd] at hi
      · have hi := h (e (Fin.natAdd J.card i))
        rw [hright, show e (Fin.natAdd J.card i) =
          Fin.cast (rightPattern_card J k).symm (Fin.natAdd J.card i) from rfl,
          R.rightPacked_head, combine_natAdd] at hi
        exact hi.symm
    · rintro ⟨h₁, h₂⟩ i
      obtain ⟨j, rfl⟩ := e.surjective i
      rw [show e j = Fin.cast (rightPattern_card J k).symm j from rfl, R.rightPacked_head]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · exact (congrArg (rv O) (hleft j)).trans ((h₁ j).trans (combine_castAdd (t ∘ Fin.castAdd R.l) (W.label w) j).symm)
      · exact (congrArg (rv O) (hright j)).trans ((congrFun h₂ j).symm.trans (combine_natAdd _ _ _).symm)
  erw [V.mem_sharp_change v' y, ha]
  constructor
  · rintro ⟨hm, hh, hf⟩
    obtain ⟨t, w, ht, he⟩ := (R.mem_rightPatternPair W J a (Fin.init y)).mp hm
    have hfield := (hhead t w).mp (fun i => (hh i).trans (congrFun he _).symm)
    let u := Fin.snoc (α := fun _ => RV0 O) t (U.form (a, t))
    have hui : Fin.init u = t := Fin.init_snoc _ _
    have hul : u (Fin.last (J.card + R.l)) = U.form (a, t) := Fin.snoc_last _ _
    refine ⟨u, w, (U.mem_sharp_change (v ∘ Fin.castAdd k) u).mpr ?_, hfield.2, ?_⟩
    · refine ⟨hui.symm ▸ ht, fun i => ?_, ?_⟩
      · exact (hfield.1 i).trans (congrFun hui (Fin.castAdd R.l i)).symm
      · exact hul.trans (congrArg (fun t => U.form (a, t)) hui.symm)
    · have hprod : y (Fin.last _) = u (Fin.last _) * W.form w :=
        hf.trans ((congrArg (fun s => V.form (a, s)) he.symm).trans
          ((R.rightPatternPair_form W J a t w ht).trans (congrArg (· * W.form w) hul.symm)))
      exact (Fin.snoc_init_self y).symm.trans (congrArg₂ (Fin.snoc (α := fun _ => RV0 O))
        (he.symm.trans (congrArg (R.rightPacked W J · w) hui.symm)) hprod)
  · rintro ⟨u, w, hu, hw, rfl⟩
    obtain ⟨ht, hh, hf⟩ := (U.mem_sharp_change (v ∘ Fin.castAdd k) u).mp hu
    let t := Fin.init u
    let s := R.rightPacked W J t w
    let y := Fin.snoc (α := fun _ => RV0 O) s (u (Fin.last _) * W.form w)
    have hyi : Fin.init y = s := Fin.init_snoc _ _
    have hyl : y (Fin.last _) = u (Fin.last _) * W.form w := Fin.snoc_last _ _
    refine ⟨hyi.symm ▸ (R.mem_rightPatternPair W J a s).mpr ⟨t, w, ht, rfl⟩, fun i => ?_, ?_⟩
    · exact ((hhead t w).mpr ⟨hh, hw⟩ i).trans (congrFun hyi _).symm
    · exact hyl.trans ((congrArg (· * W.form w) hf).trans
        ((R.rightPatternPair_form W J a t w ht).symm.trans (congrArg (fun s => V.form (a, s)) hyi.symm)))

private theorem DefFnRep.rightPacked_form_graph (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (J : Finset (Fin R.m)) {I T : Type}
    (f : Fin (J.card + R.l + 1) → T) (g : Fin W.arity → T)
    (e : Fin ((rightPattern J k).card + (R.smulRight W).l + 1) → T) :
    MixedPred S (fun (_ : I → K) (z : T → RV0 O) =>
      ∃ h : z ∘ g ∈ W.carrier,
        R.smulRightTuple W (R.unpackPattern J (Fin.init (z ∘ f))) ⟨_, h⟩ =
          (R.smulRight W).unpackPattern (rightPattern J k) (Fin.init (z ∘ e)) ∧
        z (e (Fin.last _)) = z (f (Fin.last _)) * W.form ⟨_, h⟩) := by
  let Q := R.smulRight W
  let J' := rightPattern J k
  let Z := Fin (R.m + R.l) ⊕ (Fin (Q.m + Q.l) ⊕ Fin 1)
  let i : Fin (R.m + R.l) → T ⊕ Z := Sum.inr ∘ Sum.inl
  let j : Fin (Q.m + Q.l) → T ⊕ Z := Sum.inr ∘ Sum.inr ∘ Sum.inl
  let c : T ⊕ Z := .inr (.inr (.inr 0))
  have hu := R.unpackPattern_pred (I := I) J (f ∘ Fin.castSucc)
  have hv := Q.unpackPattern_pred (I := I) J' (e ∘ Fin.castSucc)
  have hU := hu.comap id (Sum.elim Sum.inl i)
  have hV := hv.comap id (Sum.elim Sum.inl j)
  have hWdef : isRVSet M₀ S {z : Fin W.arity ⊕ Fin 1 → RV0 O | ∃ w : W.carrier,
      w.val = z ∘ Sum.inl ∧ (fun _ : Fin 1 => W.form w) = z ∘ Sum.inr} := W.form_graph
  have hW := (DefFnRep.mixedOfRV (I := I) hWdef).comap id
    (Sum.elim (Sum.inl ∘ g) (fun _ => c))
  have hT := R.smulRightTuple_definable (I := I) W i (Sum.inl ∘ g) j
  have hM := DefFnRep.mixedOfRV (I := I)
    (isRVSet_mul (S := S) (.inl (f (Fin.last _))) c (.inl (e (Fin.last _))))
  refine (DefFnRep.mixedExistsRV (hU.and (hV.and (hT.and (hW.and hM))))).congr ?_
  intro a z
  constructor
  · rintro ⟨b, hb, hd, ⟨hw, hh⟩, ⟨w, hval, hf⟩, hm⟩
    change b ∘ Sum.inl = R.unpackPattern J (Fin.init (z ∘ f)) at hb
    change b ∘ Sum.inr ∘ Sum.inl = Q.unpackPattern J' (Fin.init (z ∘ e)) at hd
    change z ∘ g ∈ W.carrier at hw
    change R.smulRightTuple W (b ∘ Sum.inl) ⟨z ∘ g, hw⟩ = b ∘ Sum.inr ∘ Sum.inl at hh
    change z (e (Fin.last _)) = z (f (Fin.last _)) * b (.inr (.inr 0)) at hm
    have he : (⟨z ∘ g, hw⟩ : W.carrier) = w := Subtype.ext hval.symm
    have hform : W.form w = b (.inr (.inr 0)) := congrFun hf 0
    refine ⟨hw, ?_, (show _ = _ from hm).trans (congrArg (z (f (Fin.last _)) * ·)
      (hform.symm.trans (congrArg W.form he.symm)))⟩
    exact (congrArg (fun t => R.smulRightTuple W t ⟨z ∘ g, hw⟩) hb).symm.trans (hh.trans hd)
  · rintro ⟨hw, ht, hf⟩
    let b : Z → RV0 O := Sum.elim (R.unpackPattern J (Fin.init (z ∘ f)))
      (Sum.elim (Q.unpackPattern J' (Fin.init (z ∘ e))) (fun _ => W.form ⟨_, hw⟩))
    exact ⟨b, rfl, rfl, ⟨hw, ht⟩, ⟨⟨_, hw⟩, rfl, rfl⟩, hf⟩

private theorem DefFnRep.rightSharpRecoding (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (J : Finset (Fin R.m)) :
    let X := (R.patternPair J).sharp.prod (MuRVObject.lift W)
    let Y := ((R.smulRight W).patternPair (rightPattern J k)).sharp
    let d := rightPattern_degree n J k
    ∃ ψ : (Fin X.rvArity → RV0 O) → Fin Y.rvArity → RV0 O,
      let f := fun p : (Fin (n + J.card + k) → K) × (Fin X.rvArity → RV0 O) =>
        (p.1 ∘ Fin.cast d.symm, ψ p.2)
      BijOn f (fromSorted X.carrier) (fromSorted Y.carrier) ∧
      MixedPred S (GraphOn (fromSorted X.carrier) f) ∧
      ∀ p ∈ fromSorted X.carrier, MuVFObject.formExt X p = MuVFObject.formExt Y (f p) := by
  let U := R.patternPair J
  let V := (R.smulRight W).patternPair (rightPattern J k)
  let B := MuRVObject.lift W
  let X := U.sharp.prod B
  let Y := V.sharp
  let d := rightPattern_degree n J k
  let left (z : Fin X.rvArity → RV0 O) := z ∘ Fin.castAdd W.arity
  let right (z : Fin X.rvArity → RV0 O) := z ∘ Fin.natAdd U.sharp.rvArity
  let ψ (z : Fin X.rvArity → RV0 O) : Fin Y.rvArity → RV0 O :=
    if h : right z ∈ W.carrier then
      Fin.snoc (R.rightPacked W J (Fin.init (left z)) ⟨_, h⟩)
        (left z (Fin.last _) * W.form ⟨_, h⟩)
    else fun _ => 0
  let f (p : (Fin (n + J.card + k) → K) × (Fin X.rvArity → RV0 O)) :=
    (p.1 ∘ Fin.cast d.symm, ψ p.2)
  have hm (p : (Fin (n + J.card + k) → K) × (Fin X.rvArity → RV0 O)) :
      p ∈ fromSorted X.carrier ↔
        (p.1 ∘ Fin.castAdd k, left p.2) ∈ fromSorted U.sharp.carrier ∧
        ∃ h : right p.2 ∈ W.carrier,
          W.label ⟨_, h⟩ = rv O ∘ p.1 ∘ Fin.natAdd (n + J.card) := by
    have hX : fromSorted X.carrier =
        pointProduct (fromSorted U.sharp.carrier) (fromSorted B.carrier) :=
      fromSorted_mixedProd U.sharp.carrier B.carrier
    erw [hX]
    exact and_congr_right fun _ =>
      MuRVObject.mem_lift_iff W (mixedPoint (p.1 ∘ Fin.natAdd (n + J.card)) (right p.2))
  have hψ {z} (h : right z ∈ W.carrier) : ψ z =
      Fin.snoc (R.rightPacked W J (Fin.init (left z)) ⟨_, h⟩)
        (left z (Fin.last _) * W.form ⟨_, h⟩) := dite_eq_left h
  have hmap : MapsTo f (fromSorted X.carrier) (fromSorted Y.carrier) := by
    intro p hp
    obtain ⟨hu, hw, hv⟩ := (hm p).mp hp
    exact (R.mem_rightPatternSharp W J p.1 (ψ p.2)).mpr ⟨_, ⟨_, hw⟩, hu, hv, hψ hw⟩
  have hinj : InjOn f (fromSorted X.carrier) := by
    intro p hp q hq he
    obtain ⟨hpu, hpw, _⟩ := (hm p).mp hp
    obtain ⟨hqu, hqw, _⟩ := (hm q).mp hq
    have hv : p.1 = q.1 := funext fun i => congrFun (congrArg Prod.fst he) (Fin.cast d i)
    have hpt := ((U.mem_sharp_change _ _).mp hpu).1.2
    have hqt := ((U.mem_sharp_change _ _).mp hqu).1.2
    have ht : R.rightPacked W J (Fin.init (left p.2)) ⟨_, hpw⟩ =
        R.rightPacked W J (Fin.init (left q.2)) ⟨_, hqw⟩ := by
      have ht := congrArg Prod.snd he
      change ψ p.2 = ψ q.2 at ht
      rw [hψ hpw, hψ hqw] at ht
      exact (Fin.init_snoc _ _).symm.trans ((congrArg Fin.init ht).trans (Fin.init_snoc _ _))
    have ht' := congrArg ((R.smulRight W).unpackPattern (rightPattern J k)) ht
    rw [R.unpack_rightPacked W J _ _ hpt, R.unpack_rightPacked W J _ _ hqt] at ht'
    obtain ⟨hu, hw⟩ := R.smulRightTuple_inj W ht'
    have hl := congrArg Prod.snd (U.eq_of_sharp_coords hpu hqu (congrArg (· ∘ Fin.castAdd k) hv)
      (R.unpackPattern_injective J hu))
    have hr := congrArg Subtype.val hw
    exact Prod.ext hv ((combine_eta p.2).symm.trans
      ((congrArg₂ combine hl hr).trans (combine_eta q.2)))
  have hsurj : SurjOn f (fromSorted X.carrier) (fromSorted Y.carrier) := by
    rintro ⟨v, y⟩ hy
    let v' := v ∘ Fin.cast d
    have hv : v' ∘ Fin.cast d.symm = v := funext fun i => congrArg v (Fin.ext rfl)
    have hy' : (v' ∘ Fin.cast d.symm, y) ∈ fromSorted Y.carrier := hv.symm ▸ hy
    obtain ⟨u, w, hu, hw, he⟩ := (R.mem_rightPatternSharp W J v' y).mp hy'
    let z := combine u w.val
    have hl : left z = u := combine_comp_castAdd _ _
    have hr : right z = w.val := combine_comp_natAdd _ _
    have hc : right z ∈ W.carrier := hr.symm ▸ w.property
    have hwe : (⟨right z, hc⟩ : W.carrier) = w := Subtype.ext hr
    refine ⟨(v', z), (hm _).mpr ⟨?_, hc, ?_⟩, Prod.ext hv ?_⟩
    · change (v' ∘ Fin.castAdd k, left z) ∈ fromSorted U.sharp.carrier
      rwa [hl]
    · rwa [hwe]
    · change ψ z = y
      exact (hψ hc).trans (by rw [hl, hwe]; exact he.symm)
  have hd : MixedPred S (GraphOn (fromSorted X.carrier) f) := by
    have hf : MixedPred S (I := Fin (n + J.card + k) ⊕ Fin (n + (rightPattern J k).card))
        (R := Fin X.rvArity ⊕ Fin Y.rvArity)
        (fun v _ => v ∘ Sum.inr = v ∘ Sum.inl ∘ Fin.cast d.symm) :=
      (MixedPred.iInter fun i => MixedPred.eq_vf (.inr i) (.inl (Fin.cast d.symm i))).congr
        fun _ _ => funext_iff.symm
    have hg := R.rightPacked_form_graph (I := Fin (n + J.card + k) ⊕ Fin (n + (rightPattern J k).card))
      W J (Sum.inl ∘ Fin.castAdd W.arity) (Sum.inl ∘ Fin.natAdd U.sharp.rvArity)
      (Sum.inr : Fin Y.rvArity → Fin X.rvArity ⊕ Fin Y.rvArity)
    refine (((MixedPred.of_set X.definable).comap Sum.inl Sum.inl).and (hf.and hg)).congr ?_
    intro v z
    refine and_congr_right fun hp => ?_
    obtain ⟨hu, hw, _⟩ := (hm (v ∘ Sum.inl, z ∘ Sum.inl)).mp hp
    have hn := ((U.mem_sharp_change _ _).mp hu).1.2
    let tag := Fin.init (left (z ∘ Sum.inl))
    let w : W.carrier := ⟨_, hw⟩
    change ((v ∘ Sum.inr = v ∘ Sum.inl ∘ Fin.cast d.symm) ∧ (∃ h : right (z ∘ Sum.inl) ∈ W.carrier,
      R.smulRightTuple W (R.unpackPattern J tag) ⟨_, h⟩ =
        (R.smulRight W).unpackPattern (rightPattern J k) (Fin.init (z ∘ Sum.inr)) ∧
      z (Sum.inr (Fin.last _)) = left (z ∘ Sum.inl) (Fin.last _) * W.form ⟨_, h⟩)) ↔ _
    constructor
    · rintro ⟨hv, ⟨h, hr, he⟩⟩
      refine Prod.ext hv.symm ?_
      have hi := (R.smulRight W).unpackPattern_injective (rightPattern J k)
        ((R.unpack_rightPacked W J tag w hn).trans hr)
      change ψ (z ∘ Sum.inl) = z ∘ Sum.inr
      erw [hψ hw, ← Fin.snoc_init_self (z ∘ Sum.inr)]
      exact congrArg₂ (Fin.snoc (α := fun _ => RV0 O)) hi he.symm
    · intro he
      have hv := congrArg Prod.fst he
      have ht := congrArg Prod.snd he
      change ψ (z ∘ Sum.inl) = z ∘ Sum.inr at ht
      erw [hψ hw] at ht
      have hi : R.rightPacked W J tag w = Fin.init (z ∘ Sum.inr) :=
        (Fin.init_snoc _ _).symm.trans (congrArg Fin.init ht)
      exact ⟨hv.symm, hw, (R.unpack_rightPacked W J tag w hn).symm.trans
        (congrArg ((R.smulRight W).unpackPattern (rightPattern J k)) hi),
        (congrFun ht (Fin.last _)).symm.trans (Fin.snoc_last _ _)⟩
  refine ⟨ψ, ⟨hmap, hinj, hsurj⟩, hd, ?_⟩
  intro p hp
  obtain ⟨hu, hw, hv⟩ := (hm p).mp hp
  have hB : (p.1 ∘ Fin.natAdd (n + J.card), right p.2) ∈ fromSorted B.carrier :=
    (MuRVObject.mem_lift_iff W _).mpr ⟨hw, hv⟩
  have hform : MuVFObject.formExt B (p.1 ∘ Fin.natAdd (n + J.card), right p.2) =
      W.form ⟨_, hw⟩ := (MuVFObject.formExt_of_mem B hB).trans
        (congrArg W.form (Subtype.ext (ObjectLift.tag_val _ _)))
  rw [rvForm_product hp]
  change MuVFObject.formExt U.sharp (p.1 ∘ Fin.castAdd k, left p.2) *
      MuVFObject.formExt B (p.1 ∘ Fin.natAdd (n + J.card), right p.2) =
    MuVFObject.formExt V.sharp (f p)
  have hY := MuVFObject.formExt_of_mem V.sharp (v := (f p).1) (t := (f p).2) (hmap hp)
  rw [hform, MuVFObject.formExt_of_mem U.sharp hu, show MuVFObject.formExt V.sharp (f p) = _ from hY]
  change _ = ψ p.2 (Fin.last _)
  erw [hψ hw, Fin.snoc_last]
  rfl

private theorem right_recode_cls {k k' : ℕ} (d : k = k')
    (I : MuVFInputs S) (X : MuVFObject M₀ S k) (Y : MuVFObject M₀ S k')
    (ψ : (Fin X.rvArity → RV0 O) → Fin Y.rvArity → RV0 O)
    (hb : BijOn (fun p => (p.1 ∘ Fin.cast d.symm, ψ p.2)) (fromSorted X.carrier) (fromSorted Y.carrier))
    (hd : MixedPred S (GraphOn (fromSorted X.carrier) (fun p => (p.1 ∘ Fin.cast d.symm, ψ p.2))))
    (hw : ∀ p ∈ fromSorted X.carrier,
      MuVFObject.formExt X p = MuVFObject.formExt Y (p.1 ∘ Fin.cast d.symm, ψ p.2)) :
    (muVF S).cls X = (muVF S).cls Y := by
  subst k'
  refine permutation_liftClass_eq X Y (1 : Equiv.Perm (Fin k)) ψ I hb hd ?_
  intro p hp
  rw [map_one, Units.val_one, Int.cast_one, map_one, mul_one (M := RV0 O)]
  exact hw p hp

/-- The ordinary sharp lift of a representative times a constant is the product of the lifts. -/
theorem DefFnRep.sum_patternSharp_smulRight (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (I : MuVFInputs S) :
    (∑ J : Finset (Fin (R.smulRight W).m), (muVF S).cls ((R.smulRight W).patternPair J).sharp) =
      (∑ J : Finset (Fin R.m), (muVF S).cls (R.patternPair J).sharp) *
        (muVF S).cls (MuRVObject.lift W) := by
  classical
  let Q := R.smulRight W
  let w (J : Finset (Fin Q.m)) := (muVF S).cls (Q.patternPair J).sharp
  change (∑ J, w J) = _
  erw [sum_rightPattern w, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun J _ => ?_
    obtain ⟨ψ, hb, hd, hw⟩ := R.rightSharpRecoding W J
    exact (right_recode_cls (rightPattern_degree n J k) I _ _ ψ hb hd hw).symm.trans
      (cls_prod_vf I _ _)
  · intro J hJ
    apply GradedScissors.cls_eq_zero (C := muVF S)
    exact Set.eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨_, hc, _⟩ := hp.1
      obtain ⟨J₀, h⟩ := R.smulRight_pattern_valid W J hc
      exact hJ J₀ h

/-- The proper sharp lift of a representative times a constant is the product of the lifts. -/
theorem DefFnRep.sum_patternSharp_smulRight_diamond {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (hW : MuVFObject.IsProperInvariantObject (MuRVObject.lift W))
    (hR : ∀ J : Finset (Fin R.m), MuVFObject.IsProperInvariantObject (R.patternPair J).sharp)
    (hQ : ∀ J : Finset (Fin (R.smulRight W).m), MuVFObject.IsProperInvariantObject ((R.smulRight W).patternPair J).sharp) :
    (∑ J : Finset (Fin (R.smulRight W).m), (muVFDiamond S).cls ⟨_, hQ J⟩) =
      (∑ J : Finset (Fin R.m), (muVFDiamond S).cls ⟨_, hR J⟩) *
        (muVFDiamond S).cls ⟨MuRVObject.lift W, hW⟩ := by
  classical
  let Q := R.smulRight W
  let w (J : Finset (Fin Q.m)) := (muVFDiamond S).cls ⟨_, hQ J⟩
  change (∑ J, w J) = _
  erw [sum_rightPattern w, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun J _ => ?_
    let X : (muVFDiamond S).Obj (n + J.card + k) :=
      rvDiamondProduct cov ⟨(R.patternPair J).sharp, hR J⟩ ⟨_, hW⟩
    let Y : (muVFDiamond S).Obj (n + (rightPattern J k).card) :=
      ⟨_, hQ (rightPattern J k)⟩
    obtain ⟨ψ, hb, hd, hw⟩ := R.rightSharpRecoding W J
    exact (tag_recode_cls_of_cast (rightPattern_degree n J k) X Y ψ hb hd hw).symm.trans
      (GradedScissors.cls_eq_mul (C := muVFDiamond S) (W := X) rfl)
  · intro J hJ
    apply GradedScissors.cls_eq_zero (C := muVFDiamond S)
    exact Set.eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨_, hc, _⟩ := hp.1
      obtain ⟨J₀, h⟩ := R.smulRight_pattern_valid W J hc
      exact hJ J₀ h

end IntegrationTCVF.Section5

end

module

public import TCVFSection5.Integrals
public import TCVFSection5.IntegralsGamma
public import TCVFSection5.DefFnRight
public import TCVFSection5.DefinableFunctions
import all TCVFSection5.DefinableFunctions
import all TCVFSection5.IntegralsLinear
import TCVFSection3.VFExchange

/-! # Integration of left products -/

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

local instance instPreorderTopologyLeftProduct : TopologicalSpace K := Preorder.topology K

namespace DefFnRep

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem support_label_eq_of_combine_left {m k i : ℕ} (x : Fin k → RV0 O)
    (y : Fin m → RV0 O) (hnz : ∀ j, x j ≠ 0)
    (hy : (RVLeObject.support y).card = i)
    (hxy : (RVLeObject.support (combine x y)).card = k + i) :
    combine x y ∘ (RVLeObject.support (combine x y)).orderEmbOfFin hxy =
      combine x (y ∘ (RVLeObject.support y).orderEmbOfFin hy) := by
  let p := (RVLeObject.support y).orderEmbOfFin hy
  let e : Fin (k + i) → Fin (k + m) := combine (Fin.castAdd m) (Fin.natAdd k ∘ p)
  have hm : StrictMono e := by
    intro a b
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · refine Fin.addCases (fun b h => ?_) (fun b _ => ?_) b
      · simpa [e] using (Fin.strictMono_castAdd m) (show a < b from h)
      · simpa [e] using castAdd_lt_natAdd a (p b)
    · refine Fin.addCases (fun b h => ?_) (fun b h => ?_) b
      · exact ((castAdd_lt_natAdd b a).asymm h).elim
      · have hab : a < b := Nat.lt_of_add_lt_add_left h
        simpa [e] using (Fin.strictMono_natAdd k) (p.strictMono hab)
  have hs : ∀ j, e j ∈ RVLeObject.support (combine x y) := by
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [e, RVLeObject.mem_support] using hnz j
    · simpa [e, RVLeObject.mem_support] using
        RVLeObject.mem_support.mp (Finset.orderEmbOfFin_mem _ hy j)
  rw [← Finset.orderEmbOfFin_unique hxy hs hm]
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [e, p]

private theorem smulTuple_degree (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (w : W.carrier) (t : Fin (R.m + R.l) → RV0 O) :
    (RVLeObject.support (R.smulTuple W w t ∘ Fin.castAdd (R.smulObj W).l)).card =
      k + (RVLeObject.support (t ∘ Fin.castAdd R.l)).card := by
  change (RVLeObject.support
    (R.smulTuple W w t ∘ Fin.castAdd (R.l + (W.arity + W.arity)))).card = _
  rw [R.smulTuple_struct, card_support_combine, RVLeObject.support_eq_univ (W.nonzero w)]
  simp

private theorem fiberComponent_smulObj_iso (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (a : Fin n → K) (i : ℕ) (I : RVRegularityInputs (baseAt S a)) :
    ((baseChangeObj (le_baseAt a) W).prod (R.fiberComponent a i)).Isomorphic
      ((R.smulObj W).fiberComponent a (k + i)) := by
  let U := baseChangeObj (le_baseAt a) W
  let V := R.fiberComponent a i
  let Q := (R.smulObj W).fiberComponent a (k + i)
  let B := U.prod V
  let left (x : B.carrier) : W.carrier := RVObject.productLeft U.toRVObject V.toRVObject x
  let right (x : B.carrier) : V.carrier := RVObject.productRight U.toRVObject V.toRVObject x
  let F (x : B.carrier) : Q.carrier := ⟨R.smulTuple W (left x) (right x).val,
    (mem_fiberComponent _ _ _ _).mpr
      ⟨⟨left x, (right x).val, (right x).property.1, rfl⟩,
        (R.smulTuple_degree W (left x) (right x).val).trans
          (congrArg (k + ·) (right x).property.2)⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · intro x y h
      obtain ⟨hL, hR⟩ := R.smulTuple_inj W (congrArg Subtype.val h)
      exact Subtype.ext ((combine_split x.val).symm.trans
        ((congrArg₂ combine (congrArg Subtype.val hL) hR).trans (combine_split y.val)))
    · intro z
      obtain ⟨⟨w, t, ht, he⟩, hc⟩ := (mem_fiberComponent _ _ _ _).mp z.property
      have hdegree : k + (RVLeObject.support (t ∘ Fin.castAdd R.l)).card = k + i :=
        (R.smulTuple_degree W w t).symm.trans
          ((congrArg (fun u => (RVLeObject.support (u ∘ Fin.castAdd (R.smulObj W).l)).card)
            he).trans hc)
      have ht' : t ∈ V.carrier := (mem_fiberComponent _ _ _ _).mpr
        ⟨ht, Nat.add_left_cancel hdegree⟩
      let x : B.carrier := ⟨combine w.val t,
        combine_mem_productCarrier (U := U.toRVObject) (V := V.toRVObject) w.property ht'⟩
      have hL : left x = w := Subtype.ext (combine_comp_inl _ _)
      have hR : right x = ⟨t, ht'⟩ := Subtype.ext (combine_comp_inr _ _)
      refine ⟨x, Subtype.ext ?_⟩
      change R.smulTuple W (left x) (right x).val = z.val
      rw [hL, hR]
      exact he
  let e := Equiv.ofBijective F hF
  have hg : SortedDefinableOver M₀ (baseAt S a).carrier
      (rvGraph (X := CanonicalSort O) fun x : B.carrier => (e x).val) := by
    let f : Fin W.arity → Fin B.arity ⊕ Fin Q.arity := Sum.inl ∘ finSumFinEquiv ∘ Sum.inl
    let g : Fin (R.m + R.l) → Fin B.arity ⊕ Fin Q.arity := Sum.inl ∘ finSumFinEquiv ∘ Sum.inr
    have hd := isRVSet_mixedFiber (R.smulTuple_definable W (I := Fin n) f g Sum.inr) a
    have h := isRVSet_inter (isRVSet_precomp Sum.inl B.definable) hd
    change isRVSet M₀ (baseAt S a) {t : Fin B.arity ⊕ Fin Q.arity → RV0 O |
      ∃ x : B.carrier, x.val = t ∘ Sum.inl ∧ (F x).val = t ∘ Sum.inr}
    convert h using 1
    ext t
    constructor
    · rintro ⟨⟨x, hx⟩, rfl, he⟩
      exact ⟨hx, hx.1, he⟩
    · rintro ⟨hx, hw, he⟩
      exact ⟨⟨_, hx⟩, rfl, he⟩
  have hlabel (t : V.carrier) (w : W.carrier) (z : Fin (k + R.m) → RV0 O)
      (hz : z = combine (W.label w) (t.val ∘ Fin.castAdd R.l))
      (hc : (RVLeObject.support z).card = k + i) :
      z ∘ (RVLeObject.support z).orderEmbOfFin hc = combine (W.label w) (V.label t) := by
    subst z
    exact support_label_eq_of_combine_left _ _ (W.nonzero w) t.property.2 hc
  refine isomorphic_of_label_form I B Q e hg (fun x => ?_) (fun x => ?_)
  · exact hlabel (right x) (left x) _ (R.smulTuple_struct W (left x) (right x).val) (F x).property.2
  · exact (R.smulCarrierForm_eq W ⟨_, (F x).property.1⟩ (left x) (right x).val
      (right x).property.1 rfl).symm

private theorem fiberSum_smulObj (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (a : Fin n → K) (I : RVRegularityInputs (baseAt S a)) :
    (R.smulObj W).fiberSum a =
      (muRV M₀ (baseAt S a)).cls (baseChangeObj (le_baseAt a) W) * R.fiberSum a := by
  let C := muRV M₀ (baseAt S a)
  let Q := R.smulObj W
  let f (i : ℕ) := C.cls (Q.fiberComponent a i)
  change (∑ i : Fin (k + R.m + 1), f i) = C.cls (baseChangeObj (le_baseAt a) W) *
    (∑ i : Fin (R.m + 1), C.cls (R.fiberComponent a i))
  rw [Fin.sum_univ_eq_sum_range f, Nat.add_assoc k R.m 1, ← Fin.sum_univ_eq_sum_range f,
    Fin.sum_univ_add (a := k) (b := R.m + 1), Finset.mul_sum]
  have hzero : (∑ j : Fin k, C.cls (Q.fiberComponent a (Fin.castAdd (R.m + 1) j))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => GradedScissors.cls_eq_zero (C := C) ?_
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨⟨w, t, _, he⟩, hc⟩ := (mem_fiberComponent _ _ _ _).mp hz
    have hdegree : k + (RVLeObject.support (t ∘ Fin.castAdd R.l)).card = j.val :=
      (R.smulTuple_degree W w t).symm.trans
        ((congrArg (fun u => (RVLeObject.support (u ∘ Fin.castAdd Q.l)).card) he).trans hc)
    have := j.isLt
    omega
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  change C.cls (Q.fiberComponent a (k + j.val)) = _
  rw [← cls_prod_rv I.laws I.sat]
  exact (GradedScissors.cls_eq_of_iso (C := C) (R.fiberComponent_smulObj_iso W a j I)).symm

private theorem value_smulObj (R : DefFnRep S A) (W : MuRVObject M₀ S k)
    (a : Fin n → K) (I : RVRegularityInputs (baseAt S a)) :
    (R.smulObj W).value a =
      ispQuotientBaseChange (le_baseAt a) ((ispRingCon S).mk' ((muRV M₀ S).cls W)) * R.value a := by
  let π := (ispRingCon (baseAt S a)).mk'
  change π ((R.smulObj W).fiberSum a) =
    ispQuotientBaseChange (le_baseAt a) ((ispRingCon S).mk' ((muRV M₀ S).cls W)) * π (R.fiberSum a)
  rw [ispQuotientBaseChange_cls, R.fiberSum_smulObj W a I, map_mul]

private theorem lift_rvSignPoint_class (I : MuVFInputs S)
    (neg : rv O (-1) ∈ S.carrier .rv) (s : ℤˣ) :
    (muVF S).cls (MuRVObject.lift (rvSignPoint neg s)) = (muVF S).cls (signPointVF neg s) := by
  apply GradedScissors.cls_eq_of_iso (C := muVF S)
  refine MuVFObject.isomorphic_of_reindex I _ _ 1 (Equiv.refl _) (fun x => ?_) (fun x => ?_)
  · exact (MuRVObject.mem_lift_iff (rvSignPoint neg s) x).trans
      ⟨fun _ => mem_univ _, fun _ => ⟨mem_univ _, Subsingleton.elim _ _⟩⟩
  · rw [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, map_one, mul_one (M := RV0 O)]
    change rvSign s = rv O ((s : ℤ) : K)
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [rvSign_one]
    · simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] using
        rvSign_neg_one (O := O)

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)

include H fibers cov in
private theorem exists_sum_integral_rep {ι : Type*} (R : ι → DefFnRep S A) (s : Finset ι) :
    ∃ T : DefFnRep S A, (∀ a, T.value a = ∑ j ∈ s, (R j).value a) ∧
      T.integral H fibers cov = ∑ j ∈ s, (R j).integral H fibers cov := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨DefFnRep.zero A, fun a => ?_, ?_⟩
    · rw [DefFnRep.value_zero, Finset.sum_empty]
    · rw [Finset.sum_empty]
      exact integralOn_zero (A := A) H fibers cov
  | @insert j s hj ih =>
    obtain ⟨T, hv, hT⟩ := ih
    refine ⟨(R j).add T, fun a => ?_, ?_⟩
    · rw [Finset.sum_insert hj, DefFnRep.value_add _ _ _ (fibers a).rv.toRVRegularityInputs, hv]
    · rw [Finset.sum_insert hj, DefFnRep.integral_add H fibers cov, hT]

include H fibers cov in
private theorem integral_smulObj_on_pair {m i : ℕ} (W : MuRVObject M₀ S k)
    (Q : ContractionPair S n m i) (hA : ∀ x ∈ Q.carrier, x.1 ∈ A)
    (neg : rv O (-1) ∈ S.carrier .rv) :
    ((ofContractionPair Q hA).smulObj W).integral H fibers cov =
      ((ispRingCon S).mk' ((muRV M₀ S).cls (minusOnePointRV neg))) ^ (k * n) *
        ((ispRingCon S).mk' ((muRV M₀ S).cls W) *
          (theorem_5_28_graded H fibers cov).choose ((muVF S).cls Q.sharp)) := by
  let R := ofContractionPair Q hA
  let N := rvSignPoint neg ((-1) ^ (k * i))
  have hvalue : (R.smulObj W).Equiv ((R.smulRight W).smulRight N) := by
    apply DefFnRep.equiv_of_value_eq
    intro a
    let I := (fibers a).rv.toRVRegularityInputs
    let U := baseChangeObj (le_baseAt a) W
    let V := Q.fiberComponent a i
    let C := muRV M₀ (baseAt S a)
    let π := (ispRingCon (baseAt S a)).mk'
    have neg' : rv O (-1) ∈ (baseAt S a).carrier .rv := le_baseAt a _ neg
    rw [R.value_smulObj W a I, (R.smulRight W).value_smulRight N a I,
      R.value_smulRight W a I, ispQuotientBaseChange_cls, ispQuotientBaseChange_cls]
    change π (C.cls U) * π (R.fiberSum a) =
      (π (R.fiberSum a) * π (C.cls U)) * π (C.cls (rvSignPoint neg' ((-1) ^ (k * i))))
    rw [ofContractionPair_fiberSum Q hA a (fibers a).rv, ← map_mul, ← map_mul, ← map_mul]
    apply congrArg π
    rw [exchange_rv I.laws I.sat neg' U V, cls_minusOnePointRV_pow I.laws I.sat neg']
    simpa only [cls_prod_rv I.laws I.sat] using
      cls_point_mul_comm_rv I.laws I.sat (rvSign_mem neg' ((-1) ^ (k * i)))
        (rvSign_ne_zero ((-1) ^ (k * i))) (V.prod U)
  have hR : R.liftClass = (muVF S).cls Q.sharp := ofContractionPair_sharp_sum Q hA H.dim
  let e := (theorem_5_28_graded H fibers cov).choose
  let C := muVF S
  let X := MuRVObject.lift W
  let c := C.cls (minusOnePointVF neg)
  have hN : C.cls (MuRVObject.lift N) = c ^ (k * i) := by
    rw [lift_rvSignPoint_class H.dim neg ((-1) ^ (k * i)), cls_minusOnePointVF_pow H.dim]
  have hc : c ^ (k * i) * (C.cls Q.sharp * C.cls X) =
      (C.cls Q.sharp * C.cls X) * c ^ (k * i) := by
    rw [cls_minusOnePointVF_pow H.dim, ← cls_prod_vf H.dim]
    exact cls_pointVF_mul_comm H.dim (signRep_mem neg _) (signRep_ne_zero _) _
  have hswap : (C.cls Q.sharp * C.cls X) * c ^ (k * i) =
      c ^ (k * n) * (C.cls X * C.cls Q.sharp) := by
    rw [← hc, exchange_vf H.dim neg Q.sharp X, ← mul_assoc, ← pow_add]
    rw [show k * i + (n + i) * k = 2 * (k * i) + k * n by ring, pow_add, pow_mul,
      cls_minusOnePointVF_sq H.dim neg, one_pow, one_mul]
  rw [integral_congr H fibers cov hvalue, integral_smulRight, integral_smulRight]
  change (e R.liftClass * _) * _ = _
  have hsign : C.cls (MuRVObject.lift (minusOnePointRV neg)) = c :=
    lift_rvSignPoint_class H.dim neg (-1)
  rw [hR, ← (theorem_5_28_graded H fibers cov).choose_spec W,
    ← (theorem_5_28_graded H fibers cov).choose_spec N,
    ← (theorem_5_28_graded H fibers cov).choose_spec (minusOnePointRV neg),
    hsign, hN]
  change (e (C.cls Q.sharp) * e (C.cls X)) * e (c ^ (k * i)) =
    e c ^ (k * n) * (e (C.cls X) * e (C.cls Q.sharp))
  simpa only [map_mul, map_pow] using congrArg e hswap

include H fibers cov in
/-- Integrating a left product multiplies by the constant class and the sign from moving its
lifted coordinates past the base coordinates. -/
theorem integral_smulObj (R : DefFnRep S A) (W : MuRVObject M₀ S k) :
    let neg := (H.toComparisonInputs cov).rv_neg_one_mem
    (R.smulObj W).integral H fibers cov =
      ((ispRingCon S).mk' ((muRV M₀ S).cls (minusOnePointRV neg))) ^ (k * n) *
        (ispRingCon S).mk' ((muRV M₀ S).cls W) * R.integral H fibers cov := by
  classical
  let neg := (H.toComparisonInputs cov).rv_neg_one_mem
  change (R.smulObj W).integral H fibers cov =
    ((ispRingCon S).mk' ((muRV M₀ S).cls (minusOnePointRV neg))) ^ (k * n) *
      (ispRingCon S).mk' ((muRV M₀ S).cls W) * R.integral H fibers cov
  let sign := ((ispRingCon S).mk' ((muRV M₀ S).cls (minusOnePointRV neg))) ^ (k * n)
  let coeff := (ispRingCon S).mk' ((muRV M₀ S).cls W)
  calc
    (R.smulObj W).integral H fibers cov = sign * (coeff * R.integral H fibers cov) := ?_
    _ = (sign * coeff) * R.integral H fibers cov :=
      (mul_assoc sign coeff (R.integral H fibers cov)).symm
  obtain ⟨_, Q, hA, hsharp, hfiber, _⟩ :=
    R.exists_degree_pairs H fibers cov R.m le_rfl
  let U (i : Fin (R.m + 1)) := (ofContractionPair (Q i) (hA i)).smulObj W
  obtain ⟨T, hT, hsum⟩ := exists_sum_integral_rep H fibers cov U Finset.univ
  have hv : (R.smulObj W).Equiv T := by
    apply DefFnRep.equiv_of_value_eq
    intro a
    let I := (fibers a).rv.toRVRegularityInputs
    let π := (ispRingCon (baseAt S a)).mk'
    rw [R.value_smulObj W a I, hT]
    change ispQuotientBaseChange (le_baseAt a) ((ispRingCon S).mk' ((muRV M₀ S).cls W)) *
      π (R.fiberSum a) = ∑ i, (U i).value a
    rw [hfiber a, map_sum, Finset.mul_sum (R := IspQuotient (baseAt S a))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (U i).value a = _ from (ofContractionPair (Q i) (hA i)).value_smulObj W a I]
    change _ = _ * π ((ofContractionPair (Q i) (hA i)).fiberSum a)
    rw [ofContractionPair_fiberSum _ _ _ (fibers a).rv]
  rw [integral_congr H fibers cov hv, hsum]
  have hR : R.integral H fibers cov =
      ∑ i, (theorem_5_28_graded H fibers cov).choose ((muVF S).cls (Q i).sharp) := by
    change (theorem_5_28_graded H fibers cov).choose R.sharpSum = _
    rw [hsharp, map_sum]
  rw [hR, Finset.mul_sum (R := IspQuotient S), Finset.mul_sum (R := IspQuotient S)]
  exact Finset.sum_congr rfl fun i _ => integral_smulObj_on_pair H fibers cov W (Q i) (hA i) neg

end DefFnRep

end IntegrationTCVF.Section5

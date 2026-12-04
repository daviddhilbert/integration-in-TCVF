module

public import TCVFSection3.LambdaMap
public import TCVFSection3.FiniteRestriction
import all Section4.ValuePullback

/-!
# §3.2 · The ring homomorphism `λ : K₊ μΓ[*] → ℤΓ ⊕ X fn(|Γ|, ℤ)[X]`

The target `ℤΓ ⊕ X fn(|Γ|, ℤ)[X]` is the ring of pairs `(a, P)` of an element `a` of the group
ring `ℤΓ` of the signed values over the base (`baseSignedGroup`) and a polynomial `P` with
coefficients in `fn(|Γ|, ℤ)` whose constant term is the image of `a` under `p_γ ↦ p_{|γ|}`
(`lambdaTarget`). An object `(I, μ)` of `μΓ[k]` goes to `(λ⁰_I, λ_I X^k)`, where in degree `0`
`λ⁰_I` is the sum of the points `p_{μ_I(γ)}` (`MuValueObject.deg0`). The assignment respects
isomorphisms, cuts, the unit and products (`lambdaHom`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section4.ValueObject FirstOrder FirstOrder.Language Set Polynomial

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {JG : Language} [JG.Structure O.ValueGroupˣ]

local instance lambdaRingAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

section Target

variable [Field F] [Module F (Additive O.ValueGroupˣ)]

variable (F) in
/-- The signed values over the base: those whose absolute value is in the base value space. -/
@[expose]
def baseSignedGroup (Gm : Submodule F (Additive O.ValueGroupˣ)) :
    Subgroup (SignedValueGroup O) where
  carrier := {γ | Additive.ofMul γ.2 ∈ Gm}
  mul_mem' {a b} ha hb := by
    change Additive.ofMul (a * b).2 ∈ Gm
    rw [Prod.snd_mul, ofMul_mul]
    exact Gm.add_mem ha hb
  one_mem' := by
    change Additive.ofMul (1 : SignedValueGroup O).2 ∈ Gm
    exact Gm.zero_mem
  inv_mem' {a} ha := by
    change Additive.ofMul a⁻¹.2 ∈ Gm
    rw [Prod.snd_inv, ofMul_inv]
    exact Gm.neg_mem ha

variable [LinearOrder F] {Gm : Submodule F (Additive O.ValueGroupˣ)}

variable (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (hV : OrderedValueData JG Gm.toAddSubgroup)

/-- The point `p_{|γ|}` of `fn(|Γ|, ℤ)`, a homomorphism of groups. -/
@[expose]
def pointHom : baseSignedGroup F Gm →* EulerFn χ hV where
  toFun γ := EulerFn.pt (Additive.ofMul γ.val.2)
    (show Additive.ofMul γ.val.2 ∈ Gm.toAddSubgroup from γ.property)
  map_one' := by
    ext t
    rw [EulerFn.pt_toFun, EulerFn.one_toFun]
    rfl
  map_mul' a b := by
    ext t
    rw [EulerFn.pt_mul_pt, EulerFn.pt_toFun, EulerFn.pt_toFun]
    rfl

/-- `ℤΓ → fn(|Γ|, ℤ)`, `p_γ ↦ p_{|γ|}`. -/
@[expose]
def iotaHom : MonoidAlgebra ℤ (baseSignedGroup F Gm) →+* EulerFn χ hV :=
  (MonoidAlgebra.lift ℤ (EulerFn χ hV) (baseSignedGroup F Gm) (pointHom χ hV)).toRingHom

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem iotaHom_single (γ : baseSignedGroup F Gm) :
    iotaHom χ hV (MonoidAlgebra.single γ 1) = EulerFn.pt (Additive.ofMul γ.val.2) γ.property := by
  simp [iotaHom, pointHom]

/-- §3.2: the ring `ℤΓ ⊕ X fn(|Γ|, ℤ)[X]`, as the pairs `(a, P)` with `P(0) = p_{|·|}(a)`. -/
@[expose]
def lambdaTarget : Subring (MonoidAlgebra ℤ (baseSignedGroup F Gm) × (EulerFn χ hV)[X]) where
  carrier := {x | iotaHom χ hV x.1 = x.2.coeff 0}
  mul_mem' {a b} ha hb := by
    change iotaHom χ hV (a.1 * b.1) = (a.2 * b.2).coeff 0
    rw [map_mul, Polynomial.mul_coeff_zero, ha, hb]
  one_mem' := by
    change iotaHom χ hV 1 = (1 : (EulerFn χ hV)[X]).coeff 0
    rw [map_one, Polynomial.coeff_one_zero]
  add_mem' {a b} ha hb := by
    change iotaHom χ hV (a.1 + b.1) = (a.2 + b.2).coeff 0
    rw [map_add, Polynomial.coeff_add, ha, hb]
  zero_mem' := by
    change iotaHom χ hV 0 = (0 : (EulerFn χ hV)[X]).coeff 0
    rw [map_zero, Polynomial.coeff_zero]
  neg_mem' {a} ha := by
    change iotaHom χ hV (-a.1) = (-a.2).coeff 0
    rw [map_neg, Polynomial.coeff_neg, ha]

end Target

/-! ### Degree `0` -/

section Lambda

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  {J JS : Language} [J.Structure K] [J.Structure (Residue O)]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {Gm : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance lambdaHomSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (Gm) in
/-- The point `p_γ` of `ℤΓ`, `0` off the base. -/
@[expose]
def pointVal (γ : SignedValueGroup O) : MonoidAlgebra ℤ (baseSignedGroup F Gm) := by
  classical
  exact if h : Additive.ofMul γ.2 ∈ Gm then MonoidAlgebra.single ⟨γ, h⟩ 1 else 0

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem pointVal_of_mem {γ : SignedValueGroup O} (h : Additive.ofMul γ.2 ∈ Gm) :
    pointVal Gm γ = MonoidAlgebra.single ⟨γ, h⟩ 1 := by
  classical
  unfold pointVal
  rw [dite_pos_eq h]

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem pointVal_mul {a b : SignedValueGroup O} (ha : Additive.ofMul a.2 ∈ Gm)
    (hb : Additive.ofMul b.2 ∈ Gm) : pointVal Gm (a * b) = pointVal Gm a * pointVal Gm b := by
  have hab : Additive.ofMul (a * b).2 ∈ Gm := (baseSignedGroup F Gm).mul_mem ha hb
  rw [pointVal_of_mem hab, pointVal_of_mem ha, pointVal_of_mem hb, MonoidAlgebra.single_mul_single,
    mul_one]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem pointVal_one : pointVal Gm (1 : SignedValueGroup O) = 1 := by
  rw [pointVal_of_mem (baseSignedGroup F Gm).one_mem]
  rfl

variable (Gm) in
/-- §3.2: `λ_I` in degree `0`, the sum of the points `p_{μ_I(γ)}` of the pieces. -/
@[expose]
def MuValueObject.deg0 {k : ℕ} (U : MuValueObject (J := JS) A k) :
    MonoidAlgebra ℤ (baseSignedGroup F Gm) := by
  classical
  exact if k = 0 then ∑ t, (if h : (U.piece t).Nonempty then
    pointVal Gm (U.form t ⟨h.some, h.some_mem⟩) else 0) else 0

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem MuValueObject.deg0_of_ne {k : ℕ} (U : MuValueObject (J := JS) A k) (hk : k ≠ 0) :
    U.deg0 Gm = 0 := by
  unfold MuValueObject.deg0
  rw [ite_neg_eq hk]

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
open Classical in
theorem MuValueObject.deg0_zero (U : MuValueObject (J := JS) A 0) :
    U.deg0 Gm = ∑ t, (if h : (U.piece t).Nonempty then
      pointVal Gm (U.form t ⟨h.some, h.some_mem⟩) else 0) := by
  unfold MuValueObject.deg0
  rw [ite_pos_eq rfl]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem piece_subsingleton (U : MuValueObject (J := JS) A 0) (t : Fin U.tags) :
    Subsingleton (U.piece t) :=
  ⟨fun _ _ => Subtype.ext (funext fun i => i.elim0)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] [IsStrictOrderedRing F] in
open Classical in
/-- In degree `0`, `λ⁰_I` is the sum over the points. -/
theorem MuValueObject.deg0_eq_sum_points (U : MuValueObject (J := JS) A 0) :
    U.deg0 Gm = ∑ p : U.data.points, pointVal Gm (U.data.formAt p) := by
  have := fun t => piece_subsingleton U t
  rw [U.deg0_zero, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : (U.piece t).Nonempty
  · rw [dite_pos_eq h]
    have : Subsingleton (U.data.piece t) := piece_subsingleton U t
    exact (Fintype.sum_subsingleton (fun x : U.data.piece t => pointVal Gm (U.data.formAt ⟨t, x⟩))
      ⟨h.some, h.some_mem⟩).symm
  · rw [dite_neg_eq h]
    have : IsEmpty (U.data.piece t) := ⟨fun x => h ⟨x.val, x.property⟩⟩
    exact (Fintype.sum_empty _).symm

variable (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (base : ∀ t : S.carrier .rv, Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ Gm)

include defSharp witness base in
omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- A point of `Γ^k` definable over the base has its absolute values in the base value space. -/
theorem abs_mem_of_definable_singleton {k : ℕ} {γ : Fin k → SignedValueGroup O}
    (h : A.Definable JS ({γ} : Set (Fin k → SignedValueGroup O))) (i : Fin k) :
    Additive.ofMul (γ i).2 ∈ Gm := by
  choose t nt ht using fun i => signedLabel_rep O hO.out (γ i)
  have eq : signedLabel O hO.out ∘ t = γ := funext ht
  obtain ⟨y, ⟨ny, hy⟩, old⟩ := witness _ (defSharp h) ⟨t, nt, eq⟩
  have hy' : signedLabel O hO.out ∘ y = γ := hy
  have vEq : (signedLabel O hO.out (y i)).2 = RVValueSection.valueCoordinate (y i) := by
    apply Units.ext
    rw [RVValueSection.coe_valueCoordinate (ny i), unsignedValue_of_signedLabel O hO.out _ (ny i)]
  rw [← congrFun hy' i]
  change Additive.ofMul (signedLabel O hO.out (y i)).2 ∈ Gm
  rw [vEq]
  exact base ⟨y i, old i⟩

include defSharp witness base in
omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- The volume form of an object of `μΓ[0]` takes values over the base. -/
theorem MuValueObject.form_mem_base (U : MuValueObject (J := JS) A 0) (t : Fin U.tags)
    (x : U.piece t) : Additive.ofMul (U.form t x).2 ∈ Gm := by
  have hset : {v : Fin (0 + 1) → SignedValueGroup O | ∃ x' : U.piece t, x'.val = Fin.init v ∧
      v (Fin.last 0) = U.form t x'} = {fun _ => U.form t x} := by
    ext v
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨x', _, hv⟩
      have hxx : x' = x := Subtype.ext (funext fun i => i.elim0)
      rw [hxx] at hv
      funext i
      rw [Fin.fin_one_eq_zero i]
      exact hv
    · intro hv
      exact ⟨x, funext fun i => i.elim0, by rw [hv]⟩
  have h := U.form_definable t
  rw [hset] at h
  exact abs_mem_of_definable_singleton defSharp witness base h 0

/-! ### The relations in degree `0` -/

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- An isomorphism of `μΓ[0]` preserves the volume forms. -/
theorem MuValueObject.form_of_hom_zero {U W : MuValueObject (J := JS) A 0}
    (Fh : MuValueObject.Hom F U W) (p : U.data.points) :
    U.data.formAt p = W.data.formAt (Fh.toEquiv p) := by
  obtain ⟨N, _, hNdim, hN⟩ := Fh.generic
  have hNe : ∀ t, N t = ∅ := fun t => eq_empty_of_gammaDimLT_zero (hNdim t)
  obtain ⟨D, s, _, hs, hform⟩ := hN p (by rw [hNe]; exact Set.notMem_empty _)
  have hs1 : s = 1 := Units.ext (by rw [hs, Matrix.det_isEmpty, sign_one]; rfl)
  rw [hform, hs1]
  have hJ : valueJacobian O p.2.val (Fh.toEquiv p).2.val = 1 := by
    unfold valueJacobian
    simp [Finset.univ_eq_empty]
  rw [hJ, mul_one, show (((1 : SignTypeˣ), (1 : O.ValueGroupˣ)) : SignedValueGroup O) = 1 from rfl,
    mul_one]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem MuValueObject.deg0_iso {k : ℕ} {U W : MuValueObject (J := JS) A k}
    (Fh : MuValueObject.Hom F U W) : U.deg0 Gm = W.deg0 Gm := by
  classical
  by_cases hk : k = 0
  · subst hk
    rw [U.deg0_eq_sum_points, W.deg0_eq_sum_points]
    exact Fintype.sum_equiv Fh.toEquiv _ _ fun p =>
      congrArg (pointVal Gm) (MuValueObject.form_of_hom_zero Fh p)
  · rw [U.deg0_of_ne hk, W.deg0_of_ne hk]

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem MuValueObject.deg0_empty {k : ℕ} (U : MuValueObject (J := JS) A k)
    (h : IsEmpty U.data.points) : U.deg0 Gm = 0 := by
  classical
  by_cases hk : k = 0
  · subst hk
    rw [U.deg0_zero]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [dite_neg_eq]
    rintro ⟨x, hx⟩
    exact h.false ⟨t, x, hx⟩
  · exact U.deg0_of_ne hk

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem MuValueObject.deg0_unit (U : MuValueObject (J := JS) A 0) (p : U.data.points)
    (huniq : ∀ q, q = p) (h1 : U.data.formAt p = 1) : U.deg0 Gm = 1 := by
  classical
  have : Subsingleton U.data.points := ⟨fun a b => (huniq a).trans (huniq b).symm⟩
  rw [U.deg0_eq_sum_points, Fintype.sum_subsingleton _ p, h1, pointVal_one]

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem MuValueObject.deg0_cut {k : ℕ} (U : MuValueObject (J := JS) A k)
    (B C : Fin U.tags → Set (Fin k → SignedValueGroup O)) (hB : ∀ t, A.Definable JS (B t))
    (hC : ∀ t, A.Definable JS (C t)) (hBU : ∀ t, B t ⊆ U.piece t) (hCU : ∀ t, C t ⊆ U.piece t)
    (hdisj : ∀ t, Disjoint (B t) (C t)) (hcover : ∀ t, B t ∪ C t = U.piece t) :
    U.deg0 Gm = (U.restrict B hB hBU).deg0 Gm + (U.restrict C hC hCU).deg0 Gm := by
  classical
  by_cases hk : k = 0
  · subst hk
    rw [U.deg0_zero, (U.restrict B hB hBU).deg0_zero, (U.restrict C hC hCU).deg0_zero]
    trans ∑ t : Fin U.tags, ((if h : (B t).Nonempty then
        pointVal Gm (U.form t ⟨h.some, hBU t h.some_mem⟩) else 0) +
      (if h : (C t).Nonempty then pointVal Gm (U.form t ⟨h.some, hCU t h.some_mem⟩) else 0))
    swap
    · exact Finset.sum_add_distrib
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsub (x y : Fin 0 → SignedValueGroup O) : x = y := funext fun i => i.elim0
    by_cases hb : (B t).Nonempty
    · have hc : ¬ (C t).Nonempty := fun hc => Set.disjoint_left.mp (hdisj t) hb.some_mem
        (by rw [hsub hb.some hc.some]; exact hc.some_mem)
      have hu : (U.piece t).Nonempty := ⟨hb.some, hBU t hb.some_mem⟩
      rw [dite_pos_eq hu, dite_pos_eq hb, dite_neg_eq hc, add_zero]
      exact congrArg (pointVal Gm) (U.form_congr rfl (hsub _ _) _ _)
    · by_cases hc : (C t).Nonempty
      · have hu : (U.piece t).Nonempty := ⟨hc.some, hCU t hc.some_mem⟩
        rw [dite_pos_eq hu, dite_neg_eq hb, dite_pos_eq hc, zero_add]
        exact congrArg (pointVal Gm) (U.form_congr rfl (hsub _ _) _ _)
      · have hu : ¬ (U.piece t).Nonempty := by
          rintro ⟨x, hx⟩
          rw [← hcover t] at hx
          rcases hx with hx | hx
          · exact hb ⟨x, hx⟩
          · exact hc ⟨x, hx⟩
        rw [dite_neg_eq hu, dite_neg_eq hb, dite_neg_eq hc, add_zero]
  · rw [U.deg0_of_ne hk, (U.restrict B hB hBU).deg0_of_ne hk,
      (U.restrict C hC hCU).deg0_of_ne hk, add_zero]

variable (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

include defSharp witness base in
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem MuValueObject.deg0_prod (U W : MuValueObject (J := JS) A 0) :
    (U.prod hmul W).deg0 Gm = U.deg0 Gm * W.deg0 Gm := by
  classical
  have hsub (x y : Fin 0 → SignedValueGroup O) : x = y := funext fun i => i.elim0
  have hsub' (x y : Fin (0 + 0) → SignedValueGroup O) : x = y := funext fun i => i.elim0
  rw [(U.prod hmul W).deg0_zero, U.deg0_zero, W.deg0_zero, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv finProdFinEquiv.symm _ _ fun T => ?_)
  have hT : finProdFinEquiv.symm T = ((finProdFinEquiv.symm T).1, (finProdFinEquiv.symm T).2) :=
    rfl
  by_cases h₁ : (U.piece (finProdFinEquiv.symm T).1).Nonempty
  · by_cases h₂ : (W.piece (finProdFinEquiv.symm T).2).Nonempty
    · have hP : ((U.prod hmul W).piece T).Nonempty := by
        refine ⟨fun _ => 1, ?_, ?_⟩
        · change (fun _ => 1) ∘ finSumFinEquiv ∘ Sum.inl ∈ U.piece (finProdFinEquiv.symm T).1
          rw [hsub ((fun _ => 1) ∘ finSumFinEquiv ∘ Sum.inl) h₁.some]
          exact h₁.some_mem
        · change (fun _ => 1) ∘ finSumFinEquiv ∘ Sum.inr ∈ W.piece (finProdFinEquiv.symm T).2
          rw [hsub ((fun _ => 1) ∘ finSumFinEquiv ∘ Sum.inr) h₂.some]
          exact h₂.some_mem
      rw [dite_pos_eq hP, dite_pos_eq h₁, dite_pos_eq h₂, ← pointVal_mul
        (U.form_mem_base defSharp witness base _ _) (W.form_mem_base defSharp witness base _ _)]
      congr 1
      change U.form _ _ * W.form _ _ = _
      rw [U.form_congr rfl (hsub _ _) _ h₁.some_mem, W.form_congr rfl (hsub _ _) _ h₂.some_mem]
    · have hP : ¬ ((U.prod hmul W).piece T).Nonempty := fun ⟨w, hw⟩ => h₂ ⟨_, hw.2⟩
      rw [dite_neg_eq hP, dite_neg_eq h₂, mul_zero]
  · have hP : ¬ ((U.prod hmul W).piece T).Nonempty := fun ⟨w, hw⟩ => h₁ ⟨_, hw.1⟩
    rw [dite_neg_eq hP, dite_neg_eq h₁, zero_mul]

/-! ### The homomorphism -/

theorem EulerFn.sum_toFun {V : Type*} [AddCommGroup V] [LinearOrder V] {J : Language}
    [J.Structure V] {G : AddSubgroup V} {χ : EulerCharacteristic V J} {hV : OrderedValueData J G}
    {ι : Type*} (S : Finset ι) (f : ι → EulerFn χ hV) (t : V) :
    (∑ i ∈ S, f i).toFun t = ∑ i ∈ S, (f i).toFun t := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EulerFn.add_toFun, ih]

variable (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)

omit [LinearOrder K] [IsStrictOrderedRing K] hO [IsStrictOrderedRing F] [LinearOrder F] in
open Classical in
/-- `λ_I` in degree `0`. -/
theorem MuValueObject.lamFun_zero (U : MuValueObject (J := JS) A 0)
    (s : Additive O.ValueGroupˣ) :
    U.lamFun χ s = ∑ t, (if h : (U.piece t).Nonempty then
      (if Additive.ofMul (U.form t ⟨h.some, h.some_mem⟩).2 = s then 1 else 0) else 0) := by
  unfold MuValueObject.lamFun
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold signedChi
  rw [Fintype.sum_unique]
  have hpt (b : Fin 0 → SignTypeˣ) (y : Fin 0 → Additive O.ValueGroupˣ) (x : Fin 0 → SignedValueGroup O) :
      (fun i => ((b i, (y i).toMul) : SignedValueGroup O)) = x := funext fun i => i.elim0
  have hτ (x : U.piece t) : U.tau t x = U.form t x := by
    unfold MuValueObject.tau
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  by_cases h : (U.piece t).Nonempty
  · rw [dite_pos_eq h]
    by_cases hs : Additive.ofMul (U.form t ⟨h.some, h.some_mem⟩).2 = s
    · rw [ite_pos_eq hs]
      have huniv (b : Fin 0 → SignTypeˣ) : stratum b (U.levelSet t s) = Set.univ := by
        ext y
        simp only [mem_univ, iff_true]
        change (fun i => ((b i, (y i).toMul) : SignedValueGroup O)) ∈ U.levelSet t s
        rw [hpt b y h.some]
        refine ⟨h.some_mem, ?_⟩
        rw [hτ]
        exact hs
      rw [huniv, χ.chi_point]
    · rw [ite_neg_eq hs]
      have hempty (b : Fin 0 → SignTypeˣ) : stratum b (U.levelSet t s) = ∅ := by
        ext y
        simp only [mem_empty_iff_false, iff_false]
        intro hy
        change (fun i => ((b i, (y i).toMul) : SignedValueGroup O)) ∈ U.levelSet t s at hy
        rw [hpt b y h.some] at hy
        obtain ⟨hx, hxs⟩ := hy
        rw [hτ] at hxs
        exact hs hxs
      rw [hempty, χ.chi_empty]
  · rw [dite_neg_eq h]
    have hempty (b : Fin 0 → SignTypeˣ) : stratum b (U.levelSet t s) = ∅ := by
      ext y
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨hx, _⟩
      exact h ⟨_, hx⟩
    rw [hempty, χ.chi_empty]

variable (interpret : SignedInterpretation (J := JG) (H := JS) (Gm : Set (Additive O.ValueGroupˣ)) A)
  (hV : OrderedValueData JG Gm.toAddSubgroup)

/-- `λ_I` as an element of `fn(|Γ|, ℤ)`. -/
@[expose]
def MuValueObject.lamE {k : ℕ} (U : MuValueObject (J := JS) A k) : EulerFn χ hV :=
  ⟨U.lamFun χ, U.lamFun_isEulerFn interpret hmul χ⟩

include defSharp witness base in
omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- The constant term of `λ_I X^k` is the image of `λ⁰_I`. -/
theorem MuValueObject.iota_deg0 {k : ℕ} (U : MuValueObject (J := JS) A k) :
    iotaHom χ hV (U.deg0 Gm) = (monomial k (U.lamE hmul χ interpret hV)).coeff 0 := by
  classical
  by_cases hk : k = 0
  · subst hk
    rw [Polynomial.coeff_monomial, ite_pos_eq rfl]
    ext s
    change (iotaHom χ hV (U.deg0 Gm)).toFun s = U.lamFun χ s
    rw [U.lamFun_zero χ s, U.deg0_zero, map_sum, EulerFn.sum_toFun]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (U.piece t).Nonempty
    · rw [dite_pos_eq h, dite_pos_eq h, pointVal_of_mem (U.form_mem_base defSharp witness base t _),
        iotaHom_single]
      change (if s ∈ ({Additive.ofMul (U.form t ⟨h.some, h.some_mem⟩).2} :
        Set (Additive O.ValueGroupˣ)) then (1 : ℤ) else 0) = _
      by_cases hs : Additive.ofMul (U.form t ⟨h.some, h.some_mem⟩).2 = s
      · rw [ite_pos_eq hs, ite_pos_eq (Set.mem_singleton_iff.mpr hs.symm)]
      · rw [ite_neg_eq hs, ite_neg_eq (fun h' => hs (Set.mem_singleton_iff.mp h').symm)]
    · rw [dite_neg_eq h, dite_neg_eq h, map_zero]
      rfl
  · rw [U.deg0_of_ne hk, map_zero, Polynomial.coeff_monomial, ite_neg_eq hk]

/-- The image `(λ⁰_I, λ_I X^k)` of an object of `μΓ[k]`. -/
@[expose]
def MuValueObject.lambdaVal {k : ℕ} (U : MuValueObject (J := JS) A k) : lambdaTarget χ hV :=
  ⟨(U.deg0 Gm, monomial k (U.lamE hmul χ interpret hV)),
    U.iota_deg0 defSharp witness base hmul χ interpret hV⟩

include defSharp witness base in
theorem MuValueObject.lambdaVal_iso {k : ℕ} {U W : MuValueObject (J := JS) A k}
    (Fh : MuValueObject.Hom F U W) :
    U.lambdaVal defSharp witness base hmul χ interpret hV =
      W.lambdaVal defSharp witness base hmul χ interpret hV := by
  refine Subtype.ext (Prod.ext (MuValueObject.deg0_iso Fh) ?_)
  change monomial k (U.lamE hmul χ interpret hV) = monomial k (W.lamE hmul χ interpret hV)
  congr 1
  ext s
  exact congrFun (MuValueObject.lamFun_iso interpret hmul χ Fh) s

include defSharp witness base interpret in
/-- **§3.2: the ring homomorphism `λ : K₊ μΓ[*] → ℤΓ ⊕ X fn(|Γ|, ℤ)[X]`**,
`[(I, μ)] ↦ λ_{[I]} X^k`. -/
@[expose]
def lambdaHom : (muGamma (J := JS) A F).Semiring →+* lambdaTarget χ hV :=
  (muGamma (J := JS) A F).semiringLift
    (fun U => U.lambdaVal defSharp witness base hmul χ interpret hV)
    (fun {_ _ _} h => by
      obtain ⟨Fh⟩ := h
      exact MuValueObject.lambdaVal_iso defSharp witness base hmul χ interpret hV Fh)
    (fun {k U} h => by
      refine Subtype.ext (Prod.ext (U.deg0_empty h) ?_)
      change monomial k (U.lamE hmul χ interpret hV) = 0
      have hl : U.lamE hmul χ interpret hV = 0 := by
        ext s
        exact congrFun (U.lamFun_empty χ h) s
      rw [hl, map_zero])
    (fun {U} h => by
      obtain ⟨p, huniq, h1⟩ := h
      refine Subtype.ext (Prod.ext (U.deg0_unit p huniq h1) ?_)
      change monomial 0 (U.lamE hmul χ interpret hV) = 1
      have hl : U.lamE hmul χ interpret hV = 1 := by
        ext s
        rw [EulerFn.one_toFun]
        exact congrFun (U.lamFun_unit χ p.1 p.2 (fun t x => congrArg Sigma.fst (huniq ⟨t, x⟩)) h1) s
      rw [hl, Polynomial.monomial_zero_left, map_one])
    (fun {k U V W} h => by
      obtain ⟨B, C, hB, hC, hBU, hCU, hdisj, hcover, ⟨F₁⟩, ⟨F₂⟩⟩ := h
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change U.deg0 Gm = V.deg0 Gm + W.deg0 Gm
        rw [U.deg0_cut B C hB hC hBU hCU hdisj hcover, MuValueObject.deg0_iso F₁,
          MuValueObject.deg0_iso F₂]
      · change monomial k (U.lamE hmul χ interpret hV) =
          monomial k (V.lamE hmul χ interpret hV) + monomial k (W.lamE hmul χ interpret hV)
        rw [← map_add]
        congr 1
        ext s
        rw [EulerFn.add_toFun]
        change U.lamFun χ s = V.lamFun χ s + W.lamFun χ s
        rw [U.lamFun_cut interpret hmul χ B C hB hC hBU hCU hdisj hcover,
          MuValueObject.lamFun_iso interpret hmul χ F₁, MuValueObject.lamFun_iso interpret hmul χ F₂])
    (fun {k l U V W} h => by
      obtain ⟨Fh⟩ := h
      let Fh' : MuValueObject.Hom F (U.prod hmul V) W := Fh
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change W.deg0 Gm = U.deg0 Gm * V.deg0 Gm
        rw [← MuValueObject.deg0_iso Fh']
        by_cases hk : k = 0
        · by_cases hl : l = 0
          · subst hk
            subst hl
            exact MuValueObject.deg0_prod defSharp witness base hmul U V
          · rw [(U.prod hmul V).deg0_of_ne (by omega), V.deg0_of_ne hl, mul_zero]
        · rw [(U.prod hmul V).deg0_of_ne (by omega), U.deg0_of_ne hk, zero_mul]
      · change monomial (k + l) (W.lamE hmul χ interpret hV) =
          monomial k (U.lamE hmul χ interpret hV) * monomial l (V.lamE hmul χ interpret hV)
        rw [Polynomial.monomial_mul_monomial]
        congr 1
        ext s
        rw [EulerFn.mul_toFun]
        change W.lamFun χ s = _
        rw [← MuValueObject.lamFun_iso interpret hmul χ Fh',
          MuValueObject.lamFun_prod interpret hmul χ hV U V]
        rfl)

include defSharp witness base interpret in
theorem lambdaHom_cls {k : ℕ} (U : MuValueObject (J := JS) A k) :
    lambdaHom defSharp witness base hmul χ interpret hV ((muGamma (J := JS) A F).cls U) =
      U.lambdaVal defSharp witness base hmul χ interpret hV :=
  GradedScissors.semiringLift_cls (muGamma (J := JS) A F) _ _ _ _ _ _ U

end Lambda

end IntegrationTCVF.Section3

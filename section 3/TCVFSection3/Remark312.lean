module

public import TCVFSection3.Remark324Forcing
public import TCVFSection3.Unfoldings
public import TCVFSection3.Cited

/-!
# Remark 3.12 · Translating away a constant volume form

Let `k > 0` and let `(U, ω)` be an object of `μΓRES[k]` whose volume form is constant, equal to
`vrv(t)` for a nonzero `t` over the base. Let `tU` be `U` with the first coordinate of its label
multiplied by `t`. Then `(U, ω)` is isomorphic to `(tU, 1)` (`remark_3_12_isomorphic`): the
identity of `U` has normalized Jacobian `1` and `RV`-Jacobian `t`. The carrier does not change,
so `tU` is still an object of `RES`, now with the volume form `1`. In the total semiring
`K₊ μΓRES[*]`, the class of `(U, ω)`, of degree `k`, is the image of the class of `(tU, 1)`, also
of degree `k`, under the map `K₊ vΓRES[*] → K₊ μΓRES[*]` induced by the inclusion
(`remark_3_12_cls`).

The remark goes on to state `K₊ μΓRES[k] ≅ K₊ vΓRES[k]`. Every class of an object of `μΓRES[k]`
lies in the image of `K₊ vΓRES[*]`, since such an object is a finite disjoint union of objects
with constant volume forms whose values are attained over the base (`remark_3_12_surjective`,
below). The bijectivity of the map of the Grothendieck semigroups of one degree `k`
(`remark_3_12_semigroup`), and of the Grothendieck groups (`remark_3_12`), are in module
`Remark312Injective`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder
open FirstOrder.Language Set Filter Topology

namespace GradedScissors

universe u

/-- The image of a class under the homomorphism induced by a map of objects. -/
theorem semiringMap_cls (C D : GradedScissors.{u}) (f : ∀ {k}, C.Obj k → D.Obj k)
    (hiso : ∀ {k} {U V : C.Obj k}, C.Iso U V → D.Iso (f U) (f V))
    (hempty : ∀ {k} {U : C.Obj k}, C.IsEmpty U → D.IsEmpty (f U))
    (hunit : ∀ {U : C.Obj 0}, C.IsUnit U → D.IsUnit (f U))
    (hcut : ∀ {k} {U V W : C.Obj k}, C.IsCut U V W → D.IsCut (f U) (f V) (f W))
    (hprod : ∀ {k l} {U : C.Obj k} {V : C.Obj l} {W : C.Obj (k + l)},
      C.IsProduct U V W → D.IsProduct (f U) (f V) (f W)) {k : ℕ} (U : C.Obj k) :
    semiringMap C D f hiso hempty hunit hcut hprod (C.cls U) = D.cls (f U) := by
  simp [semiringMap, cls]

end GradedScissors

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-- The label `y` with its first coordinate multiplied by `t`. -/
@[expose]
def translateLabel {k : ℕ} (t : RV0 O) (y : Fin (k + 1) → RV0 O) : Fin (k + 1) → RV0 O :=
  Function.update y 0 (t * y 0)

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- The graph of the translated label is definable. -/
theorem definable_translate_graph {k : ℕ} (U : RVObject M₀ S (k + 1)) {t : RV0 O}
    (ht : t ∈ S.carrier .rv) :
    isRVSet M₀ S {w : Fin U.arity ⊕ Fin (k + 1) → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ translateLabel t (U.label x) = w ∘ Sum.inr} := by
  -- extra coordinates: the first coordinate `z` of the old label, and `t`
  let g : Fin U.arity ⊕ Fin (k + 1) → (Fin U.arity ⊕ Fin (k + 1)) ⊕ (Fin 1 ⊕ Fin 1) :=
    Sum.elim (fun i => .inl (.inl i)) (Fin.cases (.inr (.inl 0)) fun j => .inl (.inr j.succ))
  have hg : isRVSet M₀ S {w : Fin U.arity ⊕ Fin (k + 1) → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ U.label x = w ∘ Sum.inr} := U.graph
  have hD := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) g hg)
    (isRVSet_inter (isRVSet_eq_param (S := S)
        (.inr (.inr 0) : (Fin U.arity ⊕ Fin (k + 1)) ⊕ (Fin 1 ⊕ Fin 1)) t ht)
      (isRVSet_mul (S := S) (.inr (.inr 0) : (Fin U.arity ⊕ Fin (k + 1)) ⊕ (Fin 1 ⊕ Fin 1))
        (.inr (.inl 0)) (.inl (.inr 0))))
  have h := isRVSet_project (M := M₀) (S := S) hD
  unfold isRVSet at h ⊢
  convert h using 1
  ext a
  change (∃ x : U.carrier, x.val = a .rv ∘ Sum.inl ∧
      translateLabel t (U.label x) = a .rv ∘ Sum.inr) ↔
    ∃ y : Fin 1 ⊕ Fin 1 → RV0 O, (∃ x : U.carrier, x.val = (Sum.elim (a .rv) y ∘ g) ∘ Sum.inl ∧
      U.label x = (Sum.elim (a .rv) y ∘ g) ∘ Sum.inr) ∧ y (.inr 0) = t ∧
        a .rv (.inr 0) = y (.inr 0) * y (.inl 0)
  constructor
  · rintro ⟨x, hx, hlab⟩
    refine ⟨Sum.elim (fun _ => U.label x 0) (fun _ => t), ⟨x, hx, funext fun j => ?_⟩, rfl, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · have := congrFun hlab j.succ
        simp only [translateLabel, Function.update_of_ne (Fin.succ_ne_zero j)] at this
        exact this
    · have := congrFun hlab 0
      simp only [translateLabel, Function.update_self] at this
      exact this.symm
  · rintro ⟨y, ⟨x, hx, hlab⟩, hyt, hmul⟩
    refine ⟨x, hx, funext fun j => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · have h0 : U.label x 0 = y (.inl 0) := congrFun hlab 0
      simp only [translateLabel, Function.update_self]
      rw [h0, ← hyt]
      exact hmul.symm
    · have hs : U.label x j.succ = a .rv (.inr j.succ) := congrFun hlab j.succ
      simp only [translateLabel, Function.update_of_ne (Fin.succ_ne_zero j)]
      exact hs

/-- An object of `RV[k + 1]` with the first coordinate of its label multiplied by `t`. -/
@[expose]
def translateRVObject {k : ℕ} (U : RVObject M₀ S (k + 1)) (t : RV0 O) (ht : t ∈ S.carrier .rv)
    (ht0 : t ≠ 0) : RVObject M₀ S (k + 1) where
  arity := U.arity
  carrier := U.carrier
  definable := U.definable
  label x := translateLabel t (U.label x)
  graph := definable_translate_graph U ht
  nonzero x j := by
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [translateLabel, Function.update_self]
      exact mul_ne_zero ht0 (U.nonzero x 0)
    · simp only [translateLabel, Function.update_of_ne (Fin.succ_ne_zero j)]
      exact U.nonzero x j.succ
  finiteFibers y := by
    apply (U.finiteFibers (Function.update y 0 (y 0 / t))).subset
    intro x hx
    change translateLabel t (U.label x) = y at hx
    change U.label x = Function.update y 0 (y 0 / t)
    rw [← hx]
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [translateLabel, Function.update_self]
      exact (rv_self_div_aux ht0 (U.nonzero x 0)).symm
    · simp only [translateLabel, Function.update_of_ne (Fin.succ_ne_zero j)]

/-- `tU`: an object of `μΓRV[k + 1]` with the first coordinate of its label multiplied by `t`, and
the volume form `1`. -/
@[expose]
def MuGammaRVObject.translate {k : ℕ} (U : MuGammaRVObject M₀ S (k + 1)) (t : RV0 O)
    (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) : MuGammaRVObject M₀ S (k + 1) where
  toRVObject := translateRVObject U.toRVObject t ht ht0
  form _ := 1
  form_graph := definable_setForm (A := U.carrier) (fun _ => 1) (isRVSet_unitForm U.definable)

/-- The normalized partial derivatives of the translation form the identity matrix. -/
theorem translateLabel_partials {k : ℕ} {t : RV0 O} (ht0 : t ≠ 0) {a : Fin (k + 1) → RV0 O}
    (ha : ∀ i, a i ≠ 0) : HasNormalizedPartials O (translateLabel t) a 1 := by
  refine hasNormalizedPartials_of_eventually _ a
    (fun i j s => Function.update (1 : Fin (k + 1) → Residue O) j s i) (fun i j => ?_) _
    (fun i j => ?_)
  · filter_upwards [eventually_ne_nhds (one_ne_zero (α := Residue O))] with s hs
    have hι : ∀ l, residueRV O (Function.update (1 : Fin (k + 1) → Residue O) j s l) ≠ 0 := by
      intro l
      apply residueRV_ne_zero
      by_cases hl : l = j
      · rw [hl, Function.update_self]
        exact hs
      · rw [Function.update_of_ne hl, Pi.one_apply]
        exact one_ne_zero
    refine Fin.cases ?_ (fun i => ?_) i
    · change rvResidue O (t * (a 0 * residueRV O (Function.update (1 : Fin (k + 1) → Residue O) j s 0))
        / (t * a 0)) = _
      rw [rv_mul_mul_div_aux ht0 (ha 0) (hι 0), rvResidue_residueRV]
    · change rvResidue O (a i.succ * residueRV O
        (Function.update (1 : Fin (k + 1) → Residue O) j s i.succ) / a i.succ) = _
      rw [rv_self_div_aux (ha i.succ) (hι i.succ), rvResidue_residueRV]
  · by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, Matrix.one_apply_eq]
      exact hasOrderDerivAt_id' 1
    · simp only [Function.update_of_ne hij, Pi.one_apply, Matrix.one_apply_ne hij]
      exact hasOrderDerivAt_const 1 1

/-- **Remark 3.12.** An object of `μΓRV[k + 1]` with the constant volume form `vrv(t)`, for a
nonzero `t` over the base, is isomorphic to its translate `tU` with the volume form `1`. -/
theorem remark_3_12_isomorphic (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {k : ℕ} (U : MuGammaRVObject M₀ S (k + 1)) {t : RV0 O}
    (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) (hform : ∀ x, U.form x = signedLabel O hO.out t) :
    U.Isomorphic (U.translate t ht ht0) := by
  refine MuGammaRVObject.isomorphic_of_graph laws sat U _ (Equiv.refl _)
    (definable_identity_label M₀ S U.definable) (translateLabel t) (fun _ => rfl) (fun _ => 1)
    (fun _ => 1) (fun x _ => translateLabel_partials ht0 (U.nonzero x)) (fun x _ => ?_)
    (fun x => ?_)
  · simp only [Matrix.det_one, residueRV_one, map_one, WithZero.coe_one]
  · change U.form x = 1 * valueJacobian O (fun i => signedLabel O hO.out (U.label x i))
      (fun i => signedLabel O hO.out (translateLabel t (U.label x) i)) * signElement O 1
    rw [hform, map_one, mul_one, one_mul, valueJacobian, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [translateLabel, Function.update_self,
      fun i : Fin k => Function.update_of_ne (Fin.succ_ne_zero i) (t * U.label x 0) (U.label x)]
    rw [signedLabel_mul' ht0 (U.nonzero x 0)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

/-- The translate of an object of `RES` is in `RES`: the set does not change. -/
theorem MuGammaRVObject.translate_isResidue {k : ℕ} {U : MuGammaRVObject M₀ S (k + 1)}
    (hU : U.IsResidue) {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    (U.translate t ht ht0).IsResidue :=
  (rvObject_isResidue_iff _ _ _ (U.translate t ht ht0).toRVObject).mpr
    ((rvObject_isResidue_iff _ _ _ U.toRVObject).mp hU)

/-- The inclusion `K₊ vΓRES[*] → K₊ μΓRES[*]`. -/
@[expose]
def volGammaRESToMuGammaRES : (volGammaRES M₀ S).Semiring →+* (muGammaRES M₀ S).Semiring :=
  GradedScissors.semiringMap (volGammaRES M₀ S) (muGammaRES M₀ S) (fun U => ⟨U.1, U.2.1⟩)
    id id id id id

/-- **Remark 3.12**, in the total semiring `K₊ μΓRES[*]`: the class of an object of `μΓRES[k + 1]`
with the constant volume form `vrv(t)`, for a nonzero `t` over the base, is the image of the class
of its translate (also of degree `k + 1`) under `K₊ vΓRES[*] → K₊ μΓRES[*]`. The bijection of the
semigroups of one degree is `remark_3_12_semigroup`. -/
theorem remark_3_12_cls (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k : ℕ} (U : MuGammaRVObject M₀ S (k + 1)) (hU : U.IsResidue) {t : RV0 O}
    (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) (hform : ∀ x, U.form x = signedLabel O hO.out t) :
    (muGammaRES M₀ S).cls (⟨U, hU⟩ : (muGammaRES M₀ S).Obj (k + 1)) =
      volGammaRESToMuGammaRES (S := S) ((volGammaRES M₀ S).cls
        (⟨U.translate t ht ht0, MuGammaRVObject.translate_isResidue hU ht ht0, fun _ => rfl⟩ :
          (volGammaRES M₀ S).Obj (k + 1))) := by
  refine (GradedScissors.cls_eq_of_iso (C := muGammaRES M₀ S) (U := ⟨U, hU⟩)
    (V := ⟨U.translate t ht ht0, MuGammaRVObject.translate_isResidue hU ht ht0⟩)
    (remark_3_12_isomorphic laws sat U ht ht0 hform)).trans ?_
  exact (GradedScissors.semiringMap_cls (volGammaRES M₀ S) (muGammaRES M₀ S)
    (fun U => ⟨U.1, U.2.1⟩) id id id id id
    (⟨U.translate t ht ht0, MuGammaRVObject.translate_isResidue hU ht ht0, fun _ => rfl⟩ :
      (volGammaRES M₀ S).Obj (k + 1))).symm

end Canonical

end IntegrationTCVF.Section3

/-!
# Remark 3.12 · Classes of `μΓRES` in positive degree come from `vΓRES`

Every object of `μΓRES[k]`, `k > 0`, has a definable finite partition on whose pieces the volume
form is constant (Lemma 3.16, the first paper's Lemma 4.17, applied to the graph of the volume form:
`exists_constant_form_partition`). On a nonempty piece the constant value is `vrv(t)` for a point
`t` over the base, by the first paper's hypothesis that nonempty definable sets have points over the
base, and Remark 3.12 replaces the piece by its translate with the volume form `1`. Hence the class
of every object of `μΓRES[k]`, `k > 0`, lies in the image of `K₊ vΓRES[*] → K₊ μΓRES[*]`
(`remark_3_12_surjective`).

The hypotheses are those of the first paper's Lemma 4.17: a section `T` of the values in `RV`, the
orthogonality of the value group and the residue field (`separate`), and points over the base
(`witness`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder
open FirstOrder.Language Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- The restriction of an object of `RES` is in `RES`. -/
theorem MuGammaRVObject.restrict_isResidue {k : ℕ} {U : MuGammaRVObject M₀ S k}
    (hU : U.IsResidue) (A : Set (Fin U.arity → RV0 O)) (hA : isRVSet M₀ S A)
    (hAU : A ⊆ U.carrier) : (U.restrict A hA hAU).IsResidue := by
  refine (rvObject_isResidue_iff _ _ _ (U.restrict A hA hAU).toRVObject).mpr ?_
  refine ((rvObject_isResidue_iff _ _ _ U.toRVObject).mp hU).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨x.val, hAU x.property⟩, rfl⟩

/-- An object of `μΓRES[k]` restricted to a definable subset of its set. -/
abbrev resRestrict {k : ℕ} (U : MuGammaRVObject M₀ S k) (hU : U.IsResidue)
    (A : Set (Fin U.arity → RV0 O)) (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier) :
    (muGammaRES M₀ S).Obj k :=
  ⟨U.restrict A hA hAU, MuGammaRVObject.restrict_isResidue hU A hA hAU⟩

/-- Cutting an object of `μΓRES[k]` into two definable parts. -/
theorem cls_res_cut (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k : ℕ} (U : MuGammaRVObject M₀ S k) (hU : U.IsResidue) {A B : Set (Fin U.arity → RV0 O)}
    (hA : isRVSet M₀ S A) (hB : isRVSet M₀ S B) (hAU : A ⊆ U.carrier) (hBU : B ⊆ U.carrier)
    (hAB : Disjoint A B) (hcover : A ∪ B = U.carrier) :
    (muGammaRES M₀ S).cls (⟨U, hU⟩ : (muGammaRES M₀ S).Obj k) =
      (muGammaRES M₀ S).cls (resRestrict U hU A hA hAU) +
        (muGammaRES M₀ S).cls (resRestrict U hU B hB hBU) :=
  GradedScissors.cls_eq_add (C := muGammaRES M₀ S)
    ⟨A, B, hA, hB, hAU, hBU, hAB, hcover, MuGammaRVObject.isomorphic_refl laws sat _,
      MuGammaRVObject.isomorphic_refl laws sat _⟩

/-- The class of an object of `μΓRES[k]` is the sum of the classes of the pieces of a definable
finite partition. -/
theorem cls_res_partition (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k : ℕ} : ∀ (n : ℕ) (U : MuGammaRVObject M₀ S k) (hU : U.IsResidue)
    (Q : Fin n → Set (Fin U.arity → RV0 O)) (hQ : ∀ i, isRVSet M₀ S (Q i))
    (_ : Pairwise fun i j => Disjoint (Q i) (Q j)) (hcover : ⋃ i, Q i = U.carrier),
    (muGammaRES M₀ S).cls (⟨U, hU⟩ : (muGammaRES M₀ S).Obj k) =
      ∑ i, (muGammaRES M₀ S).cls (resRestrict U hU (Q i) (hQ i) (hcover ▸ subset_iUnion Q i))
  | 0, U, hU, Q, hQ, _, hcover => by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    apply GradedScissors.cls_eq_zero (C := muGammaRES M₀ S)
    change U.carrier = ∅
    rw [← hcover]
    exact iUnion_of_empty Q
  | n + 1, U, hU, Q, hQ, hdisj, hcover => by
    let B := ⋃ i : Fin n, Q i.succ
    have hB : isRVSet M₀ S B := isRVSet_iUnion fun i => hQ i.succ
    have hsplit : Q 0 ∪ B = U.carrier := by
      rw [← hcover]
      ext x
      simp only [mem_union, mem_iUnion, B]
      constructor
      · rintro (h | ⟨i, h⟩)
        exacts [⟨0, h⟩, ⟨i.succ, h⟩]
      · rintro ⟨i, h⟩
        revert h
        refine Fin.cases (fun h => Or.inl h) (fun i h => Or.inr ⟨i, h⟩) i
    have hAU : Q 0 ⊆ U.carrier := by
      rw [← hcover]
      exact subset_iUnion Q 0
    have hBU : B ⊆ U.carrier := by
      rw [← hsplit]
      exact subset_union_right
    have hdisjB : Disjoint (Q 0) B := by
      rw [Set.disjoint_iUnion_right]
      intro i
      exact hdisj (Fin.succ_ne_zero i).symm
    rw [cls_res_cut laws sat U hU (hQ 0) hB hAU hBU hdisjB hsplit, Fin.sum_univ_succ]
    congr 1
    exact cls_res_partition laws sat n (U.restrict B hB hBU)
      (MuGammaRVObject.restrict_isResidue hU B hB hBU) (fun i => Q i.succ) (fun i => hQ i.succ)
      (fun i j hij => hdisj fun h => hij (Fin.succ_injective _ h)) rfl

variable (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := L) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := L) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)

include separate witness in
/-- **Lemma 3.16 applied to a volume form.** An object of `μΓRES[k]` has a definable finite
partition on whose pieces the volume form is constant. -/
theorem exists_constant_form_partition {k : ℕ} (U : MuGammaRVObject M₀ S k)
    (hU : U.IsResidue) :
    ∃ (n : ℕ) (Q : Fin n → Set (Fin U.arity → RV0 O)), (∀ i, isRVSet M₀ S (Q i)) ∧
      (Pairwise fun i j => Disjoint (Q i) (Q j)) ∧ (⋃ i, Q i = U.carrier) ∧
      ∀ i, ∀ x y : U.carrier, x.val ∈ Q i → y.val ∈ Q i → U.form x = U.form y := by
  let A : Set ((Fin U.arity → RV0 O) × (Fin 1 → SignedValueGroup O)) :=
    {p | ∃ h : p.1 ∈ U.carrier, p.2 0 = U.form ⟨p.1, h⟩}
  have hA : isRVSet M₀ S (mixedValuePullback O hO.out A) := by
    have h := U.form_graph
    unfold isRVSet
    convert h using 1
    ext a
    change a .rv ∈ mixedValuePullback O hO.out A ↔ _
    rw [mem_mixedValuePullback_iff]
    change ((∀ j, a .rv (.inr j) ≠ 0) ∧ ∃ h : a .rv ∘ Sum.inl ∈ U.carrier,
        signedLabel O hO.out (a .rv (.inr 0)) = U.form ⟨_, h⟩) ↔
      ∃ x : U.carrier, x.val = a .rv ∘ Sum.inl ∧
        signedValue O hO.out (a .rv (.inr 0)) = (U.form x : WithZero (SignedValueGroup O))
    constructor
    · rintro ⟨hnz, hx, hl⟩
      refine ⟨⟨_, hx⟩, rfl, ?_⟩
      rw [← signedLabel_coe O hO.out (hnz 0), hl]
    · rintro ⟨⟨x, hx'⟩, hx, hv⟩
      change x = a .rv ∘ Sum.inl at hx
      subst hx
      have hnz : a .rv (.inr 0) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hv
        exact WithZero.zero_ne_coe hv
      refine ⟨fun j => by rw [Fin.fin_one_eq_zero j]; exact hnz, hx', ?_⟩
      apply WithZero.coe_injective
      rw [signedLabel_coe O hO.out hnz]
      exact hv
  have values : (Set.range fun x : {x // ∃ γ, (x, γ) ∈ A} =>
      signedLabel O hO.out ∘ x.val).Finite := by
    refine ((rvObject_isResidue_iff _ _ _ U.toRVObject).mp hU).subset ?_
    rintro _ ⟨⟨x, γ, hx, _⟩, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨n, Q, hQ, hdisj, hcover, hconst⟩ :=
    fixed_base_fiber_partition O hO.out P S T separate witness A hA values
  refine ⟨n, Q, hQ, hdisj, ?_, fun i x y hx hy => ?_⟩
  · rw [hcover]
    ext x
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨fun _ => U.form ⟨x, h⟩, h, rfl⟩⟩
  · have hmem : (x.val, fun _ : Fin 1 => U.form x) ∈ A := ⟨x.property, rfl⟩
    obtain ⟨h, hy'⟩ := (hconst i x.val hx y.val hy _).mp hmem
    exact hy'

include separate witness in
/-- **Remark 3.12**, surjectivity on classes: the class of every object of `μΓRES[k + 1]` lies in
the image of `K₊ vΓRES[*] → K₊ μΓRES[*]`. -/
theorem remark_3_12_surjective (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {k : ℕ} (U : MuGammaRVObject M₀ S (k + 1))
    (hU : U.IsResidue) :
    (muGammaRES M₀ S).cls (⟨U, hU⟩ : (muGammaRES M₀ S).Obj (k + 1)) ∈
      (volGammaRESToMuGammaRES (S := S)).rangeS := by
  obtain ⟨n, Q, hQ, hdisj, hcover, hconst⟩ :=
    exists_constant_form_partition T separate witness U hU
  rw [cls_res_partition laws sat n U hU Q hQ hdisj hcover]
  refine Subsemiring.sum_mem _ fun i _ => ?_
  have hQU : Q i ⊆ U.carrier := hcover ▸ subset_iUnion Q i
  rcases (Q i).eq_empty_or_nonempty with hne | ⟨x0, hx0⟩
  · rw [GradedScissors.cls_eq_zero (C := muGammaRES M₀ S)
      (U := resRestrict U hU (Q i) (hQ i) hQU) hne]
    exact Subsemiring.zero_mem _
  · let α := U.form ⟨x0, hQU hx0⟩
    -- the values `vrv(s) = α` over the piece form a definable set with a point over the base
    have hG : isRVSet M₀ S {w : Fin U.arity ⊕ Fin 1 → RV0 O | ∃ x : U.carrier,
        x.val = w ∘ Sum.inl ∧ signedValue O hO.out (w (.inr 0)) = U.form x} := U.form_graph
    have hE := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S)
      (Sum.swap : Fin U.arity ⊕ Fin 1 → Fin 1 ⊕ Fin U.arity) hG)
      (isRVSet_precomp (M := M₀) (S := S) (Sum.inr : Fin U.arity → Fin 1 ⊕ Fin U.arity) (hQ i))
    have hD := isRVSet_project (M := M₀) (S := S) hE
    obtain ⟨s0, hs0⟩ := exists_signedValue_eq (O := O) α
    obtain ⟨w, ⟨y, ⟨x, hxy, hv⟩, hyQ⟩, hw⟩ := witness _ hD
      ⟨fun _ => s0, x0, ⟨⟨x0, hQU hx0⟩, rfl, hs0⟩, hx0⟩
    change x.val = y at hxy
    change y ∈ Q i at hyQ
    change signedValue O hO.out (w 0) = (U.form x : WithZero (SignedValueGroup O)) at hv
    have hxα : U.form x = α := hconst i x _ (hxy ▸ hyQ) hx0
    have ht0 : w 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hv
      exact WithZero.zero_ne_coe hv
    have hform : ∀ z, (U.restrict (Q i) (hQ i) hQU).form z = signedLabel O hO.out (w 0) := by
      intro z
      apply WithZero.coe_injective
      rw [signedLabel_coe O hO.out ht0, hv, hxα]
      exact congrArg _ (hconst i ⟨z.val, hQU z.property⟩ _ z.property hx0)
    exact RingHom.mem_rangeS.mpr ⟨_, (remark_3_12_cls laws sat (U.restrict (Q i) (hQ i) hQU)
      (MuGammaRVObject.restrict_isResidue hU _ _ _) (hw 0) ht0 hform).symm⟩

end Canonical

end IntegrationTCVF.Section3

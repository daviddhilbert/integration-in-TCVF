module

public import TCVFSection3.Relabel
public import TCVFSection3.BlockSign
public import Section4.SignedValueReflection

/-!
# Products, points and relabelling of objects with volume forms

The product of two objects `(U, f, ω)`, `(V, g, σ)` is `(U × V, f × g, ω σ)` (the paragraph after
Definition 3.14): the coordinates of `U` come first, then those of `V`, and likewise for the
labels. `MuGammaRVObject.prod` and `MuRVObject.prod` are these products in the canonical
structure, where the product volume form is definable. The point of degree `0` with the volume
form `vrv(t)` (or `t`), for `t` a nonzero element of `RV` over the base, is
`MuGammaRVObject.point t` (or `MuRVObject.point t`); `[-1]` in the paper is the point with the
volume form `-1`. Composing the label with a bijection `Fin m ≃ Fin n` changes the degree
(`relabel`); with `finCongr` it identifies degrees that are equal but not definitionally so.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Relabelling -/

section Relabel

variable {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)}
  {S : SortedSubstructure M}

/-- An object of `RV[m]` with its label composed with a bijection `Fin m ≃ Fin n` of the
coordinates of the label, an object of `RV[n]`. -/
@[expose]
def relabelRVObject {m n : ℕ} (U : RVObject M S m) (e : Fin m ≃ Fin n) : RVObject M S n where
  arity := U.arity
  carrier := U.carrier
  definable := U.definable
  label x := U.label x ∘ e.symm
  graph := by
    have hg : isRVSet M S {w : Fin U.arity ⊕ Fin m → RV0 O | ∃ x : U.carrier,
        x.val = w ∘ Sum.inl ∧ U.label x = w ∘ Sum.inr} := U.graph
    have h := isRVSet_precomp (M := M) (S := S) (Sum.map id e) hg
    unfold isRVSet at h
    convert h using 1
    ext a
    change (∃ x : U.carrier, x.val = a .rv ∘ Sum.inl ∧ U.label x ∘ e.symm = a .rv ∘ Sum.inr) ↔
      ∃ x : U.carrier, x.val = (a .rv ∘ Sum.map id e) ∘ Sum.inl ∧
        U.label x = (a .rv ∘ Sum.map id e) ∘ Sum.inr
    refine exists_congr fun x => and_congr Iff.rfl ?_
    constructor
    · intro h
      funext j
      simpa using congrFun h (e j)
    · intro h
      funext j
      simpa using congrFun h (e.symm j)
  nonzero x j := U.nonzero x _
  finiteFibers y := by
    apply (U.finiteFibers (y ∘ e)).subset
    intro x hx
    change U.label x ∘ e.symm = y at hx
    change U.label x = y ∘ e
    rw [← hx]
    funext j
    simp

/-- An object of `μΓRV[m]` with its label composed with `e : Fin m ≃ Fin n`. -/
@[expose]
def MuGammaRVObject.relabel {m n : ℕ} (U : MuGammaRVObject M S m) (e : Fin m ≃ Fin n) :
    MuGammaRVObject M S n where
  toRVObject := relabelRVObject U.toRVObject e
  form := U.form
  form_graph := U.form_graph

/-- An object of `μRV[m]` with its label composed with `e : Fin m ≃ Fin n`. -/
@[expose]
def MuRVObject.relabel {m n : ℕ} (U : MuRVObject M S m) (e : Fin m ≃ Fin n) :
    MuRVObject M S n where
  toRVObject := relabelRVObject U.toRVObject e
  form := U.form
  form_ne_zero := U.form_ne_zero
  form_graph := U.form_graph

end Relabel

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-! ### Products -/

/-- The value `vrv(s)` of every nonzero `s` is attained. -/
theorem exists_signedValue_eq (c : SignedValueGroup O) :
    ∃ s : RV0 O, signedValue O hO.out s = (c : WithZero (SignedValueGroup O)) := by
  obtain ⟨t, ht, htc⟩ := signedLabel_rep O hO.out c
  exact ⟨t, (signedLabel_coe O hO.out ht).symm.trans (congrArg _ htc)⟩

/-- The product volume form of two objects of `μΓRV` is definable. -/
theorem definable_product_gammaForm {k l : ℕ} (U : MuGammaRVObject M₀ S k)
    (V : MuGammaRVObject M₀ S l) :
    SortedDefinableOver M₀ S.carrier (gammaGraph (n := U.arity + V.arity)
      (D := RVObject.productCarrier U.toRVObject V.toRVObject) fun x =>
        U.form (RVObject.productLeft U.toRVObject V.toRVObject x) *
          V.form (RVObject.productRight U.toRVObject V.toRVObject x)) := by
  -- coordinates: the point `w`, its value coordinate, and `s`, `t`, `s t`
  let I := (Fin (U.arity + V.arity) ⊕ Fin 1) ⊕ Fin 3
  let pU : Fin U.arity ⊕ Fin 1 → I :=
    Sum.elim (fun i => .inl (.inl (finSumFinEquiv (.inl i)))) fun _ => .inr 0
  let pV : Fin V.arity ⊕ Fin 1 → I :=
    Sum.elim (fun i => .inl (.inl (finSumFinEquiv (.inr i)))) fun _ => .inr 1
  have hU : isRVSet M₀ S {w : Fin U.arity ⊕ Fin 1 → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ signedValue O hO.out (w (.inr 0)) = U.form x} := U.form_graph
  have hV : isRVSet M₀ S {w : Fin V.arity ⊕ Fin 1 → RV0 O | ∃ x : V.carrier,
      x.val = w ∘ Sum.inl ∧ signedValue O hO.out (w (.inr 0)) = V.form x} := V.form_graph
  have hD : isRVSet M₀ S ({w : I → RV0 O | w ∘ pU ∈ {w : Fin U.arity ⊕ Fin 1 → RV0 O |
      ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ signedValue O hO.out (w (.inr 0)) = U.form x}} ∩
      {w : I → RV0 O | w ∘ pV ∈ {w : Fin V.arity ⊕ Fin 1 → RV0 O |
      ∃ x : V.carrier, x.val = w ∘ Sum.inl ∧ signedValue O hO.out (w (.inr 0)) = V.form x}} ∩
      ({w : I → RV0 O | w (.inr 2) = w (.inr 0) * w (.inr 1)} ∩
      {w : I → RV0 O | signedValue O hO.out (w (.inl (.inr 0))) =
        signedValue O hO.out (w (.inr 2))})) :=
    isRVSet_inter (isRVSet_inter (isRVSet_precomp pU hU) (isRVSet_precomp pV hV))
      (isRVSet_inter (isRVSet_mul _ _ _) (isRVSet_signedValue_eq _ _))
  have hP := isRVSet_project (M := M₀) (S := S) hD
  unfold isRVSet at hP
  convert hP using 1
  ext a
  simp only [gammaGraph, mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨x, hx, hval⟩
    obtain ⟨s, hs⟩ := exists_signedValue_eq (U.form (RVObject.productLeft U.toRVObject
      V.toRVObject x))
    obtain ⟨t, ht⟩ := exists_signedValue_eq (V.form (RVObject.productRight U.toRVObject
      V.toRVObject x))
    refine ⟨![s, t, s * t], ⟨⟨⟨RVObject.productLeft U.toRVObject V.toRVObject x, ?_, ?_⟩,
      ⟨RVObject.productRight U.toRVObject V.toRVObject x, ?_, ?_⟩⟩, rfl, ?_⟩⟩
    · funext i
      exact congrFun hx _
    · simpa [pU] using hs
    · funext i
      exact congrFun hx _
    · simpa [pV] using ht
    · change signedValue O hO.out (a .rv (.inr 0)) = signedValue O hO.out (s * t)
      rw [map_mul, hs, ht, hval, WithZero.coe_mul]
  · rintro ⟨y, ⟨⟨⟨xu, hxu, hu⟩, ⟨xv, hxv, hv⟩⟩, hm, hsv⟩⟩
    have hmem : a .rv ∘ Sum.inl ∈ RVObject.productCarrier U.toRVObject V.toRVObject := by
      constructor
      · rw [show (a .rv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl = xu.val by rw [hxu]; rfl]
        exact xu.property
      · rw [show (a .rv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inr = xv.val by rw [hxv]; rfl]
        exact xv.property
    refine ⟨⟨a .rv ∘ Sum.inl, hmem⟩, rfl, ?_⟩
    have exu : RVObject.productLeft U.toRVObject V.toRVObject ⟨a .rv ∘ Sum.inl, hmem⟩ = xu :=
      Subtype.ext (by rw [hxu]; rfl)
    have exv : RVObject.productRight U.toRVObject V.toRVObject ⟨a .rv ∘ Sum.inl, hmem⟩ = xv :=
      Subtype.ext (by rw [hxv]; rfl)
    rw [exu, exv]
    have hsv' : signedValue O hO.out (a .rv (.inr 0)) = signedValue O hO.out (y 2) := hsv
    have hm' : y 2 = y 0 * y 1 := hm
    have hu' : signedValue O hO.out (y 0) = U.form xu := hu
    have hv' : signedValue O hO.out (y 1) = V.form xv := hv
    rw [hsv', hm', map_mul, hu', hv', WithZero.coe_mul]

/-- The product `(U × V, f × g, ω σ)` of two objects of `μΓRV`, an object of degree `k + l`. -/
@[expose]
def MuGammaRVObject.prod {k l : ℕ} (U : MuGammaRVObject M₀ S k) (V : MuGammaRVObject M₀ S l) :
    MuGammaRVObject M₀ S (k + l) where
  toRVObject := RVObject.cartesianProduct U.toRVObject V.toRVObject
  form x := U.form (RVObject.productLeft U.toRVObject V.toRVObject x) *
    V.form (RVObject.productRight U.toRVObject V.toRVObject x)
  form_graph := definable_product_gammaForm U V

/-! ### Points -/

/-- The whole space is definable. -/
theorem isRVSet_univ {I : Type} : isRVSet M₀ S (univ : Set (I → RV0 O)) :=
  ⟨.imp .falsum .falsum, fun _ => by simp [SortedFormula.realize]⟩

/-- The object of degree `0` consisting of one point. -/
@[expose]
def pointRVObject : RVObject M₀ S 0 where
  arity := 0
  carrier := univ
  definable := isRVSet_univ
  label _ := Fin.elim0
  graph := by
    have := isRVSet_univ (S := S) (I := Fin 0 ⊕ Fin 0)
    unfold isRVSet at this
    convert this using 1
    ext a
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨⟨a .rv ∘ Sum.inl, mem_univ _⟩, rfl, funext fun i => i.elim0⟩
  nonzero _ j := j.elim0
  finiteFibers _ := Set.toFinite _

end Canonical

end IntegrationTCVF.Section3

/-!
# The exchange rule `[A][B] = [-1]^{kl}[B][A]` in `K₊ μΓRV[*]`

Commutation rule stated after Definition 3.14. Multiplication of classes comes from the cartesian
product of objects. Swapping the factors of a product of objects of degrees `k` and `l` reorders
the label coordinates by a block permutation of sign `(-1)^{kl}`, which yields
`[A][B] = [-1]^{kl}[B][A]` with `[-1]` the class of `minusOnePoint`.

In Lean, for the canonical structure over a base `S` that contains `rv(-1)`:

* `cls_prod`: the class of the product object is the product of the classes;
* `cls_point_mul_comm`: the classes of points commute with every class;
* `cls_minusOnePoint_sq`: `[-1]^2 = 1` (and `cls_minusOnePoint_pow` for `[-1]^n`);
* `exchange`: `[A][B] = [-1]^{kl}[B][A]`.

The isomorphisms are relabellings (`MuGammaRVObject.relabel`, `exchange_isomorphic`): they permute
the coordinates of the sets and of the labels; the block exchange of the labels has sign
`(-1)^{kl}` (`sign_blockSwap`). The hypotheses
are the weakly o-minimal dimension laws (`OrdinaryRVProjectionLaws`) and the saturation of `RV`
over the base (`RVCountableSaturation`), as in the first paper.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language} [L.Structure K] [L.Structure (Residue O)]
  {E : Type*} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-! ### Points -/

/-- The volume form `vrv(t)` on the point is definable. -/
theorem definable_point_form (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    SortedDefinableOver M₀ S.carrier (gammaGraph (D := (univ : Set (Fin 0 → RV0 O)))
      fun _ => signedLabel O hO.out t) := by
  have h := isRVSet_signedValue_eq_param (S := S) (I := Fin 0 ⊕ Fin 1) (.inr 0) t ht
  unfold isRVSet at h
  convert h using 1
  ext a
  change (∃ x : (univ : Set (Fin 0 → RV0 O)), x.val = a .rv ∘ Sum.inl ∧
      signedValue O hO.out (a .rv (.inr 0)) = (signedLabel O hO.out t : WithZero _)) ↔
    signedValue O hO.out (a .rv (.inr 0)) = signedValue O hO.out t
  rw [signedLabel_coe O hO.out ht0]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨⟨a .rv ∘ Sum.inl, mem_univ _⟩, rfl, h⟩⟩

/-- The point of degree `0` with the volume form `vrv(t)`, for a nonzero `t` over the base. -/
@[expose]
def MuGammaRVObject.point (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    MuGammaRVObject M₀ S 0 where
  toRVObject := pointRVObject
  form _ := signedLabel O hO.out t
  form_graph := definable_point_form t ht ht0

/-! ### Isomorphisms that reindex the coordinates -/

/-- A reindexing of the coordinates of the sets that permutes the labels by `σ` and multiplies the
volume forms by `sgn σ` is an isomorphism of `μΓRV[k]`. -/
theorem MuGammaRVObject.isomorphic_of_reindex (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {k : ℕ} (U V : MuGammaRVObject M₀ S k)
    (τ : Fin V.arity ≃ Fin U.arity)
    (hmem : ∀ x : Fin U.arity → RV0 O, x ∈ U.carrier ↔ x ∘ τ ∈ V.carrier)
    (σ : Equiv.Perm (Fin k))
    (hlabel : ∀ x : U.carrier, (V.label ⟨x.val ∘ τ, (hmem _).mp x.property⟩ : Fin k → RV0 O) =
      U.label x ∘ σ)
    (hform : ∀ x : U.carrier, U.form x =
      V.form ⟨x.val ∘ τ, (hmem _).mp x.property⟩ * signElement O (Equiv.Perm.sign σ)) :
    U.Isomorphic V := by
  let F : U.carrier ≃ V.carrier :=
    { toFun := fun x => ⟨x.val ∘ τ, (hmem _).mp x.property⟩
      invFun := fun y => ⟨y.val ∘ τ.symm, (hmem _).mpr (by
        convert y.property using 1
        funext i
        simp)⟩
      left_inv := fun x => Subtype.ext (funext fun i => by simp)
      right_inv := fun y => Subtype.ext (funext fun i => by simp) }
  have hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val) := by
    have h := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) Sum.inl U.definable)
      (isRVSet_iInter (S := S) fun j : Fin V.arity =>
        isRVSet_eq (S := S) (I := Fin U.arity ⊕ Fin V.arity) (.inr j) (.inl (τ j)))
    unfold isRVSet at h
    convert h using 1
    ext a
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨x, hx, hFx⟩
      refine ⟨hx ▸ x.property, fun j => ?_⟩
      have := congrFun hFx j
      simp only [Function.comp_apply] at this
      rw [← this]
      exact congrFun hx (τ j)
    · rintro ⟨hx, hj⟩
      refine ⟨⟨a .rv ∘ Sum.inl, hx⟩, rfl, funext fun j => (hj j).symm⟩
  exact gammaHom_of_perm laws sat U V F hF σ hlabel hform

/-! ### Identities in `K₊ μΓRV[*]` -/

/-- The base is closed under the product of `RV`. -/
theorem mul_mem_base {t t' : RV0 O} (ht : t ∈ S.carrier .rv) (ht' : t' ∈ S.carrier .rv) :
    t * t' ∈ S.carrier .rv := by
  let args : SortedArgs (CanonicalSort O) [.rv, .rv] :=
    Fin.cases t (Fin.cases t' (fun i => i.elim0))
  exact S.closed .rvMul args (fun i => Fin.cases ht (Fin.cases ht' (fun j => j.elim0)) i)

/-- The class of the product of two objects is the product of their classes. -/
theorem cls_prod (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k l : ℕ} (U : MuGammaRVObject M₀ S k) (V : MuGammaRVObject M₀ S l) :
    (muGammaRV M₀ S).cls (U.prod V) = (muGammaRV M₀ S).cls U * (muGammaRV M₀ S).cls V :=
  GradedScissors.cls_eq_mul (C := muGammaRV M₀ S)
    (MuGammaRVObject.isomorphic_refl laws sat (U.prod V))

/-- Composing the label with a cast between equal degrees does not change the class. -/
theorem cls_relabel_cast (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {m n : ℕ} (h : m = n) (U : MuGammaRVObject M₀ S m) :
    (muGammaRV M₀ S).cls (U.relabel (finCongr h)) = (muGammaRV M₀ S).cls U := by
  subst h
  apply GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S)
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
    (fun x => funext fun j => ?_) (fun x => ?_)
  · rfl
  · rw [Equiv.Perm.sign_one, map_one, mul_one]
    rfl

/-- A point with the volume form `1` is the unit. -/
theorem cls_point_eq_one {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (h1 : signedLabel O hO.out t = 1) :
    (muGammaRV M₀ S).cls (MuGammaRVObject.point t ht ht0) = 1 :=
  GradedScissors.cls_eq_one (C := muGammaRV M₀ S)
    ⟨Fin.elim0, Set.eq_singleton_iff_unique_mem.mpr ⟨mem_univ _, fun _ _ => funext fun i => i.elim0⟩,
      fun _ => h1⟩

/-- Points with the same volume form have the same class. -/
theorem cls_point_congr (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {t t' : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (ht' : t' ∈ S.carrier .rv) (ht0' : t' ≠ 0)
    (h : signedLabel O hO.out t = signedLabel O hO.out t') :
    (muGammaRV M₀ S).cls (MuGammaRVObject.point t ht ht0) =
      (muGammaRV M₀ S).cls (MuGammaRVObject.point t' ht' ht0') := by
  apply GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S)
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
    (fun _ => funext fun i => i.elim0) (fun _ => ?_)
  change signedLabel O hO.out t = signedLabel O hO.out t' * signElement O (Equiv.Perm.sign 1)
  rw [Equiv.Perm.sign_one, map_one, mul_one, h]

/-- The product of two points is the point with the product of the volume forms. -/
theorem cls_point_mul (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {t t' : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (ht' : t' ∈ S.carrier .rv) (ht0' : t' ≠ 0) :
    (muGammaRV M₀ S).cls (MuGammaRVObject.point t ht ht0) *
      (muGammaRV M₀ S).cls (MuGammaRVObject.point t' ht' ht0') =
      (muGammaRV M₀ S).cls (MuGammaRVObject.point (t * t') (mul_mem_base ht ht')
        (mul_ne_zero ht0 ht0')) := by
  rw [← cls_prod laws sat]
  apply GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S)
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) ?_ 1
    (fun _ => funext fun i => i.elim0) (fun _ => ?_)
  · intro x
    exact ⟨fun _ => mem_univ _, fun _ => ⟨mem_univ _, mem_univ _⟩⟩
  · change signedLabel O hO.out t * signedLabel O hO.out t' =
      signedLabel O hO.out (t * t') * signElement O (Equiv.Perm.sign 1)
    rw [Equiv.Perm.sign_one, map_one, mul_one, signedLabel_mul O hO.out ht0 ht0']

/-! ### Indices -/

theorem finSumFinEquiv_symm_add_zero {k : ℕ} (i : Fin (k + 0)) :
    (finSumFinEquiv.symm i : Fin k ⊕ Fin 0) = Sum.inl i := by
  have := finSumFinEquiv_symm_apply_castAdd (n := 0) i
  simpa using this

theorem finSumFinEquiv_symm_zero_add {k : ℕ} (i : Fin (0 + k)) :
    (finSumFinEquiv.symm i : Fin 0 ⊕ Fin k) = Sum.inr (finCongr (Nat.zero_add k) i) := by
  have := finSumFinEquiv_symm_apply_natAdd (m := 0) (finCongr (Nat.zero_add k) i)
  rw [← this]
  congr 1
  ext
  simp

/-- The classes of points commute with every class. -/
theorem cls_point_mul_comm (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) {k : ℕ} (X : MuGammaRVObject M₀ S k) :
    (muGammaRV M₀ S).cls (MuGammaRVObject.point t ht ht0) * (muGammaRV M₀ S).cls X =
      (muGammaRV M₀ S).cls X * (muGammaRV M₀ S).cls (MuGammaRVObject.point t ht ht0) := by
  rw [← cls_prod laws sat, ← cls_prod laws sat,
    ← cls_relabel_cast laws sat (Nat.zero_add k) ((MuGammaRVObject.point t ht ht0).prod X)]
  apply GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S)
  let τ : Fin (X.arity + 0) ≃ Fin (0 + X.arity) := finCongr (by omega)
  have hcoord (x : Fin (0 + X.arity) → RV0 O) :
      (x ∘ τ) ∘ finSumFinEquiv ∘ Sum.inl = x ∘ finSumFinEquiv ∘ Sum.inr := by
    funext i
    simp only [Function.comp_apply]
    congr 1
    ext
    simp [τ]
    rfl
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ τ (fun x => ?_) 1
    (fun x => ?_) (fun x => ?_)
  · have e := congrArg (· ∈ X.carrier) (hcoord x)
    exact ⟨fun h => ⟨e.mpr h.2, mem_univ _⟩, fun h => ⟨mem_univ _, e.mp h.1⟩⟩
  · have hx : (⟨(x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inl, by
        exact (congrArg (· ∈ X.carrier) (hcoord x.val)).mpr x.property.2⟩ : X.carrier) =
        ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ := Subtype.ext (hcoord x.val)
    funext i
    change Sum.elim (X.label ⟨(x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inl, _⟩)
        (fun j : Fin 0 => j.elim0) (finSumFinEquiv.symm i) =
      Sum.elim (fun j : Fin 0 => j.elim0) (X.label ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, _⟩)
        (finSumFinEquiv.symm ((finCongr (Nat.zero_add k)).symm i))
    rw [finSumFinEquiv_symm_add_zero, finSumFinEquiv_symm_zero_add]
    simp only [Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply]
    rw [hx]
  · have hx : (⟨(x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inl, by
        exact (congrArg (· ∈ X.carrier) (hcoord x.val)).mpr x.property.2⟩ : X.carrier) =
        ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ := Subtype.ext (hcoord x.val)
    change signedLabel O hO.out t * X.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, _⟩ =
      X.form ⟨(x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inl, _⟩ * signedLabel O hO.out t *
        signElement O (Equiv.Perm.sign 1)
    rw [hx, Equiv.Perm.sign_one, map_one, mul_one, mul_comm]

/-! ### The exchange rule -/

/-- The exchange of the factors: `A × B` is isomorphic to `B × A` times the point with the volume
form `sgn` of the block exchange, with the degrees identified. -/
theorem exchange_isomorphic (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    {k l : ℕ} (hts : signedLabel O hO.out t = signElement O (Equiv.Perm.sign (blockSwap k l))) (A : MuGammaRVObject M₀ S k) (B : MuGammaRVObject M₀ S l) :
    (A.prod B).Isomorphic (((B.prod A).prod (MuGammaRVObject.point t ht ht0)).relabel
      (finCongr (by omega : l + k + 0 = k + l))) := by
  let τ : Fin (B.arity + A.arity) ≃ Fin (A.arity + B.arity) := finAddFlip
  have hB (x : Fin (A.arity + B.arity) → RV0 O) :
      (x ∘ τ) ∘ (finSumFinEquiv : Fin B.arity ⊕ Fin A.arity ≃ _) ∘ Sum.inl =
        x ∘ finSumFinEquiv ∘ Sum.inr := by
    funext i
    simp [τ]
  have hA (x : Fin (A.arity + B.arity) → RV0 O) :
      (x ∘ τ) ∘ (finSumFinEquiv : Fin B.arity ⊕ Fin A.arity ≃ _) ∘ Sum.inr =
        x ∘ finSumFinEquiv ∘ Sum.inl := by
    funext i
    simp [τ]
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ τ (fun x => ?_) (blockSwap k l)
    (fun x => ?_) (fun x => ?_)
  · have eB := congrArg (· ∈ B.carrier) (hB x)
    have eA := congrArg (· ∈ A.carrier) (hA x)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨eB.mpr h2, eA.mpr h1⟩, mem_univ _⟩
    · rintro ⟨⟨h1, h2⟩, -⟩
      exact ⟨eA.mp h2, eB.mp h1⟩
  · funext i
    obtain ⟨j, rfl⟩ := (finCongr (Nat.add_comm k l)).symm.surjective i
    induction j using Fin.addCases with
    | left a =>
      rw [Function.comp_apply, blockSwap_castAdd]
      simp only [MuGammaRVObject.relabel, relabelRVObject, MuGammaRVObject.prod,
        RVObject.cartesianProduct, RVObject.productLabel, Function.comp_apply]
      have key : ∀ z : Fin (l + k), z.val = a.val →
          (finSumFinEquiv.symm z : Fin l ⊕ Fin k) = Sum.inl a := by
        intro z hz
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        ext
        simp [hz]
      rw [finSumFinEquiv_symm_add_zero, Sum.elim_inl, Function.comp_apply, key _ (by simp),
        Sum.elim_inl, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
      congr 1
      exact Subtype.ext (hB x.val)
    | right b =>
      rw [Function.comp_apply, blockSwap_natAdd]
      simp only [MuGammaRVObject.relabel, relabelRVObject, MuGammaRVObject.prod,
        RVObject.cartesianProduct, RVObject.productLabel, Function.comp_apply]
      have key : ∀ z : Fin (l + k), z.val = l + b.val →
          (finSumFinEquiv.symm z : Fin l ⊕ Fin k) = Sum.inr b := by
        intro z hz
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        ext
        simp [hz]
      rw [finSumFinEquiv_symm_add_zero, Sum.elim_inl, Function.comp_apply, key _ (by simp),
        Sum.elim_inr, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
      congr 1
      exact Subtype.ext (hA x.val)
  · change A.form (RVObject.productLeft A.toRVObject B.toRVObject x) *
        B.form (RVObject.productRight A.toRVObject B.toRVObject x) =
      (B.form _ * A.form _) * signedLabel O hO.out t * signElement O (Equiv.Perm.sign (blockSwap k l))
    rw [hts, mul_assoc _ (signElement O _), signElement_mul_self, mul_one, mul_comm (B.form _)]
    congr 1
    · congr 1
      exact Subtype.ext (hA x.val).symm
    · congr 1
      exact Subtype.ext (hB x.val).symm

/-- The base contains `1`. -/
theorem one_mem_base : (1 : RV0 O) ∈ S.carrier .rv :=
  S.closed .rvOne (fun i => i.elim0) (fun i => i.elim0)

omit hO in
theorem rv_neg_one_ne_zero : rv O (-1 : K) ≠ 0 := by
  rw [Ne, rv_eq_zero_iff]
  norm_num

theorem signedLabel_rv_neg_one : signedLabel O hO.out (rv O (-1)) = signElement O (-1) := by
  apply WithZero.coe_injective
  rw [signedLabel_coe O hO.out rv_neg_one_ne_zero, ← residueRV_neg_one,
    ← signedValue_residueRV_units O hO.out (-1)]
  simp

theorem signedLabel_one : signedLabel O hO.out (1 : RV0 O) = 1 := by
  apply WithZero.coe_injective
  have h1 : (1 : RV0 O) ≠ 0 := WithZero.coe_ne_zero
  rw [signedLabel_coe O hO.out h1]
  exact (map_one (signedValue O hO.out)).trans WithZero.coe_one.symm

/-- The representative `rv(±1)` of a sign lies in the base when `rv(-1)` does. -/
theorem signRep_mem (neg : rv O (-1) ∈ S.carrier .rv) (s : ℤˣ) :
    rv O ((s : ℤ) : K) ∈ S.carrier .rv := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using one_mem_base (S := S)
  · simpa using neg

omit hO in
theorem signRep_ne_zero (s : ℤˣ) : rv O ((s : ℤ) : K) ≠ 0 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using (WithZero.coe_ne_zero : ((1 : RV O) : RV0 O) ≠ 0)
  · simp

theorem signedLabel_signRep (s : ℤˣ) :
    signedLabel O hO.out (rv O ((s : ℤ) : K)) = signElement O s := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, map_one]
    exact signedLabel_one
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    exact signedLabel_rv_neg_one

/-- The point of degree `0` with the volume form `±1`. -/
abbrev signPoint (neg : rv O (-1) ∈ S.carrier .rv) (s : ℤˣ) : MuGammaRVObject M₀ S 0 :=
  MuGammaRVObject.point (rv O ((s : ℤ) : K)) (signRep_mem neg s) (signRep_ne_zero s)

/-- The point `[-1]` of degree `0` with the volume form `-1`. -/
abbrev minusOnePoint (neg : rv O (-1) ∈ S.carrier .rv) : MuGammaRVObject M₀ S 0 :=
  signPoint neg (-1)

theorem cls_signPoint_one (neg : rv O (-1) ∈ S.carrier .rv) :
    (muGammaRV M₀ S).cls (signPoint neg 1) = 1 :=
  cls_point_eq_one _ _ (by rw [signedLabel_signRep, map_one])

theorem cls_signPoint_mul (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (neg : rv O (-1) ∈ S.carrier .rv) (s s' : ℤˣ) :
    (muGammaRV M₀ S).cls (signPoint neg s) * (muGammaRV M₀ S).cls (signPoint neg s') =
      (muGammaRV M₀ S).cls (signPoint neg (s * s')) := by
  rw [cls_point_mul laws sat]
  apply cls_point_congr laws sat
  rw [signedLabel_mul O hO.out (signRep_ne_zero s) (signRep_ne_zero s'), signedLabel_signRep,
    signedLabel_signRep, signedLabel_signRep, map_mul]

/-- `[-1]^n` is the point with the volume form `(-1)^n`. -/
theorem cls_minusOnePoint_pow (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) (neg : rv O (-1) ∈ S.carrier .rv) (n : ℕ) :
    (muGammaRV M₀ S).cls (minusOnePoint neg) ^ n =
      (muGammaRV M₀ S).cls (signPoint neg ((-1) ^ n)) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, cls_signPoint_one]
  | succ n ih => rw [pow_succ, ih, cls_signPoint_mul laws sat, pow_succ]

/-- `[-1]^2 = 1`. -/
theorem cls_minusOnePoint_sq (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) (neg : rv O (-1) ∈ S.carrier .rv) :
    (muGammaRV M₀ S).cls (minusOnePoint neg) ^ 2 = 1 := by
  rw [cls_minusOnePoint_pow laws sat, show ((-1 : ℤˣ) ^ 2) = 1 by decide, cls_signPoint_one]

/-- **The exchange rule** (the paragraph after Definition 3.14), in `K₊ μΓRV[*]`:
`[A][B] = [-1]^{kl}[B][A]` for objects `A`, `B` of degrees `k`, `l`. -/
theorem exchange (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (neg : rv O (-1) ∈ S.carrier .rv) {k l : ℕ} (A : MuGammaRVObject M₀ S k)
    (B : MuGammaRVObject M₀ S l) :
    (muGammaRV M₀ S).cls A * (muGammaRV M₀ S).cls B =
      (muGammaRV M₀ S).cls (minusOnePoint neg) ^ (k * l) *
        ((muGammaRV M₀ S).cls B * (muGammaRV M₀ S).cls A) := by
  have ht := signRep_mem neg ((-1) ^ (k * l))
  have ht0 := signRep_ne_zero (O := O) ((-1) ^ (k * l))
  have hts : signedLabel O hO.out (rv O ((((-1) ^ (k * l) : ℤˣ) : ℤ) : K)) =
      signElement O (Equiv.Perm.sign (blockSwap k l)) := by
    rw [signedLabel_signRep, sign_blockSwap]
  rw [← cls_prod laws sat A B, GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S)
    (exchange_isomorphic laws sat ht ht0 hts A B), cls_relabel_cast laws sat,
    cls_prod laws sat, cls_minusOnePoint_pow laws sat neg, ← cls_prod laws sat B A,
    cls_point_mul_comm laws sat]

end IntegrationTCVF.Section3

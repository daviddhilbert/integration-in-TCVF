module

public import TCVFSection3.Exchange
public import TCVFSection3.ResidueRays

/-!
# The exchange rule `[A][B] = [-1]^{kl}[B][A]` in `K₊ μRV[*]`

The `RV`-volume form version of `Exchange`. In `μRV[*]` the volume forms take values in `RV`, a
morphism multiplies them by `jcb_RV`, and the exchange of the factors of `A × B` permutes the
labels by the block exchange, whose normalized Jacobian is its sign `(-1)^{kl}`. Hence
`[A][B] = [-1]^{kl}[B][A]` (`exchange_rv`), where `[-1]` is the point of degree `0` with the
volume form `rv(-1)`.

* `MuRVObject.prod`: the product `(U × V, f × g, ω σ)`, with a definable volume form;
* `MuRVObject.point t`: the point of degree `0` with the volume form `t`;
* `MuRVObject.isomorphic_of_reindex`: reindexing the coordinates, permuting the labels by `σ` and
  multiplying the volume forms by `sgn σ`;
* `cls_prod_rv`, `cls_point_mul_comm_rv`, `cls_minusOnePointRV_sq`, `exchange_rv`.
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

/-! ### Products and points -/

/-- The product volume form of two objects of `μRV` is definable. -/
theorem definable_product_rvForm {k l : ℕ} (U : MuRVObject M₀ S k) (V : MuRVObject M₀ S l) :
    SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : RVObject.productCarrier U.toRVObject V.toRVObject =>
        fun _ : Fin 1 => (U.form (RVObject.productLeft U.toRVObject V.toRVObject x) *
          V.form (RVObject.productRight U.toRVObject V.toRVObject x) : CanonicalSort O .rv)) := by
  -- coordinates: the point `w`, its value coordinate, and `s`, `t`
  let I := (Fin (U.arity + V.arity) ⊕ Fin 1) ⊕ Fin 2
  let pU : Fin U.arity ⊕ Fin 1 → I :=
    Sum.elim (fun i => .inl (.inl (finSumFinEquiv (.inl i)))) fun _ => .inr 0
  let pV : Fin V.arity ⊕ Fin 1 → I :=
    Sum.elim (fun i => .inl (.inl (finSumFinEquiv (.inr i)))) fun _ => .inr 1
  have hU : isRVSet M₀ S {w : Fin U.arity ⊕ Fin 1 → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ (fun _ : Fin 1 => U.form x) = w ∘ Sum.inr} := U.form_graph
  have hV : isRVSet M₀ S {w : Fin V.arity ⊕ Fin 1 → RV0 O | ∃ x : V.carrier,
      x.val = w ∘ Sum.inl ∧ (fun _ : Fin 1 => V.form x) = w ∘ Sum.inr} := V.form_graph
  have hD := isRVSet_inter (isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) pU hU)
      (isRVSet_precomp (M := M₀) (S := S) pV hV))
    (isRVSet_mul (S := S) (I := I) (.inr 0) (.inr 1) (.inl (.inr 0)))
  have hP := isRVSet_project (M := M₀) (S := S) hD
  unfold isRVSet at hP
  convert hP using 1
  ext a
  change (∃ x : RVObject.productCarrier U.toRVObject V.toRVObject, x.val = a .rv ∘ Sum.inl ∧
      (fun _ : Fin 1 => U.form (RVObject.productLeft U.toRVObject V.toRVObject x) *
        V.form (RVObject.productRight U.toRVObject V.toRVObject x)) = a .rv ∘ Sum.inr) ↔
    ∃ y : Fin 2 → RV0 O, ((∃ x : U.carrier, x.val = (Sum.elim (a .rv) y ∘ pU) ∘ Sum.inl ∧
      (fun _ : Fin 1 => U.form x) = (Sum.elim (a .rv) y ∘ pU) ∘ Sum.inr) ∧
      (∃ x : V.carrier, x.val = (Sum.elim (a .rv) y ∘ pV) ∘ Sum.inl ∧
      (fun _ : Fin 1 => V.form x) = (Sum.elim (a .rv) y ∘ pV) ∘ Sum.inr)) ∧
      a .rv (.inr 0) = y 0 * y 1
  constructor
  · rintro ⟨x, hx, hval⟩
    refine ⟨![U.form (RVObject.productLeft U.toRVObject V.toRVObject x),
      V.form (RVObject.productRight U.toRVObject V.toRVObject x)],
      ⟨⟨RVObject.productLeft U.toRVObject V.toRVObject x, ?_, ?_⟩,
        ⟨RVObject.productRight U.toRVObject V.toRVObject x, ?_, ?_⟩⟩, ?_⟩
    · funext i
      exact congrFun hx _
    · funext i
      rfl
    · funext i
      exact congrFun hx _
    · funext i
      rfl
    · exact (congrFun hval 0).symm
  · rintro ⟨y, ⟨⟨xu, hxu, hu⟩, ⟨xv, hxv, hv⟩⟩, hm⟩
    have hmem : a .rv ∘ Sum.inl ∈ RVObject.productCarrier U.toRVObject V.toRVObject := by
      constructor
      · rw [show (a .rv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl = xu.val by rw [hxu]; rfl]
        exact xu.property
      · rw [show (a .rv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inr = xv.val by rw [hxv]; rfl]
        exact xv.property
    refine ⟨⟨a .rv ∘ Sum.inl, hmem⟩, rfl, funext fun j => ?_⟩
    have exu : RVObject.productLeft U.toRVObject V.toRVObject ⟨a .rv ∘ Sum.inl, hmem⟩ = xu :=
      Subtype.ext (by rw [hxu]; rfl)
    have exv : RVObject.productRight U.toRVObject V.toRVObject ⟨a .rv ∘ Sum.inl, hmem⟩ = xv :=
      Subtype.ext (by rw [hxv]; rfl)
    rw [exu, exv, Fin.fin_one_eq_zero j]
    have hu' : U.form xu = y 0 := congrFun hu 0
    have hv' : V.form xv = y 1 := congrFun hv 0
    change U.form xu * V.form xv = a .rv (.inr 0)
    rw [hu', hv']
    exact hm.symm

/-- The product `(U × V, f × g, ω σ)` of two objects of `μRV`, an object of degree `k + l`. -/
@[expose]
def MuRVObject.prod {k l : ℕ} (U : MuRVObject M₀ S k) (V : MuRVObject M₀ S l) :
    MuRVObject M₀ S (k + l) where
  toRVObject := RVObject.cartesianProduct U.toRVObject V.toRVObject
  form x := U.form (RVObject.productLeft U.toRVObject V.toRVObject x) *
    V.form (RVObject.productRight U.toRVObject V.toRVObject x)
  form_ne_zero _ := mul_ne_zero (U.form_ne_zero _) (V.form_ne_zero _)
  form_graph := definable_product_rvForm U V

/-- The volume form `t` on the point is definable. -/
theorem definable_point_rvForm (t : RV0 O) (ht : t ∈ S.carrier .rv) :
    SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun _ : (univ : Set (Fin 0 → RV0 O)) =>
        fun _ : Fin 1 => (t : CanonicalSort O .rv)) := by
  have h := isRVSet_eq_param (S := S) (I := Fin 0 ⊕ Fin 1) (.inr 0) t ht
  unfold isRVSet at h
  convert h using 1
  ext a
  change (∃ x : (univ : Set (Fin 0 → RV0 O)), x.val = a .rv ∘ Sum.inl ∧
      (fun _ : Fin 1 => t) = a .rv ∘ Sum.inr) ↔ a .rv (.inr 0) = t
  constructor
  · rintro ⟨_, _, h⟩
    exact (congrFun h 0).symm
  · intro h
    refine ⟨⟨a .rv ∘ Sum.inl, mem_univ _⟩, rfl, funext fun j => ?_⟩
    rw [Fin.fin_one_eq_zero j]
    exact h.symm

/-- The point of degree `0` with the volume form `t`, for a nonzero `t` over the base. -/
@[expose]
def MuRVObject.point (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) : MuRVObject M₀ S 0 where
  toRVObject := pointRVObject
  form _ := t
  form_ne_zero _ := ht0
  form_graph := definable_point_rvForm t ht

/-! ### Isomorphisms that reindex the coordinates -/

/-- A reindexing of the coordinates of the sets that permutes the labels by `σ` and multiplies the
volume forms by `sgn σ` is an isomorphism of `μRV[k]`. -/
theorem MuRVObject.isomorphic_of_reindex (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {k : ℕ} (U V : MuRVObject M₀ S k)
    (τ : Fin V.arity ≃ Fin U.arity)
    (hmem : ∀ x : Fin U.arity → RV0 O, x ∈ U.carrier ↔ x ∘ τ ∈ V.carrier)
    (σ : Equiv.Perm (Fin k))
    (hlabel : ∀ x : U.carrier, (V.label ⟨x.val ∘ τ, (hmem _).mp x.property⟩ : Fin k → RV0 O) =
      U.label x ∘ σ)
    (hform : ∀ x : U.carrier, U.form x = V.form ⟨x.val ∘ τ, (hmem _).mp x.property⟩ *
      residueRV O ((Equiv.Perm.sign σ : ℤ) : Residue O)) :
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
  exact rvHom_of_perm laws sat U V F hF σ hlabel hform

/-! ### Identities in `K₊ μRV[*]` -/

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem residueRV_sign_one {k : ℕ} : residueRV O (((Equiv.Perm.sign (1 : Equiv.Perm (Fin k)) : ℤˣ) : ℤ) :
    Residue O) = 1 := by
  rw [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, residueRV_one]

/-- The class of the product of two objects is the product of their classes. -/
theorem cls_prod_rv (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k l : ℕ} (U : MuRVObject M₀ S k) (V : MuRVObject M₀ S l) :
    (muRV M₀ S).cls (U.prod V) = (muRV M₀ S).cls U * (muRV M₀ S).cls V :=
  GradedScissors.cls_eq_mul (C := muRV M₀ S) (MuRVObject.isomorphic_refl laws sat (U.prod V))

/-- Composing the label with a cast between equal degrees does not change the class. -/
theorem cls_relabel_cast_rv (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {m n : ℕ} (h : m = n) (U : MuRVObject M₀ S m) :
    (muRV M₀ S).cls (U.relabel (finCongr h)) = (muRV M₀ S).cls U := by
  subst h
  apply GradedScissors.cls_eq_of_iso (C := muRV M₀ S)
  refine MuRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
    (fun x => funext fun j => ?_) (fun x => ?_)
  · rfl
  · rw [residueRV_sign_one]
    exact (mul_one (U.form x)).symm

/-- A point with the volume form `1` is the unit. -/
theorem cls_point_eq_one_rv {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) (h1 : t = 1) :
    (muRV M₀ S).cls (MuRVObject.point t ht ht0) = 1 :=
  GradedScissors.cls_eq_one (C := muRV M₀ S)
    ⟨Fin.elim0, Set.eq_singleton_iff_unique_mem.mpr ⟨mem_univ _, fun _ _ => funext fun i => i.elim0⟩,
      fun _ => h1⟩

/-- Points with the same volume form have the same class. -/
theorem cls_point_congr_rv {t t' : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (ht' : t' ∈ S.carrier .rv) (ht0' : t' ≠ 0) (h : t = t') :
    (muRV M₀ S).cls (MuRVObject.point t ht ht0) =
      (muRV M₀ S).cls (MuRVObject.point t' ht' ht0') := by
  subst h
  rfl

/-- The product of two points is the point with the product of the volume forms. -/
theorem cls_point_mul_rv (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {t t' : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (ht' : t' ∈ S.carrier .rv) (ht0' : t' ≠ 0) :
    (muRV M₀ S).cls (MuRVObject.point t ht ht0) * (muRV M₀ S).cls (MuRVObject.point t' ht' ht0') =
      (muRV M₀ S).cls (MuRVObject.point (t * t') (mul_mem_base ht ht')
        (mul_ne_zero ht0 ht0')) := by
  rw [← cls_prod_rv laws sat]
  apply GradedScissors.cls_eq_of_iso (C := muRV M₀ S)
  refine MuRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) ?_ 1
    (fun _ => funext fun i => i.elim0) (fun _ => ?_)
  · intro x
    exact ⟨fun _ => mem_univ _, fun _ => ⟨mem_univ _, mem_univ _⟩⟩
  · change t * t' = t * t' * residueRV O (((Equiv.Perm.sign (1 : Equiv.Perm (Fin 0)) : ℤˣ) : ℤ) :
      Residue O)
    rw [residueRV_sign_one]
    exact (mul_one (t * t')).symm

/-- The classes of points commute with every class. -/
theorem cls_point_mul_comm_rv (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) {k : ℕ}
    (X : MuRVObject M₀ S k) :
    (muRV M₀ S).cls (MuRVObject.point t ht ht0) * (muRV M₀ S).cls X =
      (muRV M₀ S).cls X * (muRV M₀ S).cls (MuRVObject.point t ht ht0) := by
  rw [← cls_prod_rv laws sat, ← cls_prod_rv laws sat,
    ← cls_relabel_cast_rv laws sat (Nat.zero_add k) ((MuRVObject.point t ht ht0).prod X)]
  apply GradedScissors.cls_eq_of_iso (C := muRV M₀ S)
  let τ : Fin (X.arity + 0) ≃ Fin (0 + X.arity) := finCongr (by omega)
  have hcoord (x : Fin (0 + X.arity) → RV0 O) :
      (x ∘ τ) ∘ finSumFinEquiv ∘ Sum.inl = x ∘ finSumFinEquiv ∘ Sum.inr := by
    funext i
    simp only [Function.comp_apply]
    congr 1
    ext
    simp [τ]
    rfl
  refine MuRVObject.isomorphic_of_reindex laws sat _ _ τ (fun x => ?_) 1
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
    change t * X.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, _⟩ =
      X.form ⟨(x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inl, _⟩ * t *
        residueRV O (((Equiv.Perm.sign (1 : Equiv.Perm (Fin k)) : ℤˣ) : ℤ) : Residue O)
    rw [hx, residueRV_sign_one]
    exact (mul_comm t (X.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩)).trans
      (mul_one (X.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ * t)).symm

/-! ### The exchange rule -/

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rv_exchange_aux {a b t s : RV0 O} (h : t * s = 1) : a * b = b * a * t * s :=
  calc a * b = b * a := mul_comm a b
    _ = b * a * 1 := (mul_one (b * a)).symm
    _ = b * a * (t * s) := by rw [h]
    _ = b * a * t * s := (mul_assoc (b * a) t s).symm

/-- The exchange of the factors: `A × B` is isomorphic to `B × A` times the point with the volume
form `sgn` of the block exchange, with the degrees identified. -/
theorem exchange_isomorphic_rv (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    {k l : ℕ}
    (hts : t * residueRV O (((Equiv.Perm.sign (blockSwap k l)) : ℤ) : Residue O) = 1)
    (A : MuRVObject M₀ S k) (B : MuRVObject M₀ S l) :
    (A.prod B).Isomorphic (((B.prod A).prod (MuRVObject.point t ht ht0)).relabel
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
  refine MuRVObject.isomorphic_of_reindex laws sat _ _ τ (fun x => ?_) (blockSwap k l)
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
      simp only [MuRVObject.relabel, relabelRVObject, MuRVObject.prod,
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
      simp only [MuRVObject.relabel, relabelRVObject, MuRVObject.prod,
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
  · obtain ⟨x', hx'⟩ := x
    let y : Fin (A.arity + B.arity) → RV0 O := x'
    have eA : ∀ h1 : ((y ∘ τ) ∘ (finSumFinEquiv : Fin B.arity ⊕ Fin A.arity ≃ _)) ∘ Sum.inr ∈
        A.carrier, A.form ⟨_, h1⟩ = A.form ⟨y ∘ finSumFinEquiv ∘ Sum.inl, hx'.1⟩ :=
      fun _ => congrArg A.form (Subtype.ext (hA y))
    have eB : ∀ h1 : ((y ∘ τ) ∘ (finSumFinEquiv : Fin B.arity ⊕ Fin A.arity ≃ _)) ∘ Sum.inl ∈
        B.carrier, B.form ⟨_, h1⟩ = B.form ⟨y ∘ finSumFinEquiv ∘ Sum.inr, hx'.2⟩ :=
      fun _ => congrArg B.form (Subtype.ext (hB y))
    change A.form ⟨y ∘ finSumFinEquiv ∘ Sum.inl, hx'.1⟩ *
        B.form ⟨y ∘ finSumFinEquiv ∘ Sum.inr, hx'.2⟩ =
      (B.form ⟨((y ∘ τ) ∘ (finSumFinEquiv : Fin B.arity ⊕ Fin A.arity ≃ _)) ∘ Sum.inl, _⟩ *
        A.form ⟨((y ∘ τ) ∘ (finSumFinEquiv : Fin B.arity ⊕ Fin A.arity ≃ _)) ∘ Sum.inr, _⟩) * t *
        residueRV O (((Equiv.Perm.sign (blockSwap k l)) : ℤ) : Residue O)
    exact (rv_exchange_aux hts).trans (congrArg (fun z => z * t *
      residueRV O (((Equiv.Perm.sign (blockSwap k l)) : ℤ) : Residue O))
      (congrArg₂ (fun p q : RV0 O => p * q) (eB _).symm (eA _).symm))

/-- The residue `±1` in `RV`. -/
abbrev rvSign (s : ℤˣ) : RV0 O := residueRV O ((s : ℤ) : Residue O)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rvSign_one : rvSign (O := O) 1 = 1 := by
  change residueRV O (((1 : ℤˣ) : ℤ) : Residue O) = 1
  rw [Units.val_one, Int.cast_one, residueRV_one]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rvSign_neg_one : rvSign (O := O) (-1) = rv O (-1) := by
  change residueRV O (((-1 : ℤˣ) : ℤ) : Residue O) = rv O (-1)
  rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, residueRV_neg_one]

theorem rvSign_mem (neg : rv O (-1) ∈ S.carrier .rv) (s : ℤˣ) :
    rvSign (O := O) s ∈ S.carrier .rv := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [rvSign_one]
    exact one_mem_base
  · rw [rvSign_neg_one]
    exact neg

omit hO in
theorem rvSign_ne_zero (s : ℤˣ) : rvSign (O := O) s ≠ 0 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [rvSign_one]
    exact rv_one_ne_zero
  · rw [rvSign_neg_one]
    exact rv_neg_one_ne_zero

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rvSign_mul (s s' : ℤˣ) : rvSign (O := O) (s * s') = rvSign s * rvSign s' := by
  change residueRV O (((s * s' : ℤˣ) : ℤ) : Residue O) =
    residueRV O ((s : ℤ) : Residue O) * residueRV O ((s' : ℤ) : Residue O)
  rw [Units.val_mul, Int.cast_mul]
  exact residueRV_mul O _ _

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rvSign_mul_self (s : ℤˣ) : rvSign (O := O) s * rvSign s = 1 := by
  rw [← rvSign_mul, Int.units_mul_self, rvSign_one]

/-- The point of degree `0` with the volume form `±1`. -/
abbrev rvSignPoint (neg : rv O (-1) ∈ S.carrier .rv) (s : ℤˣ) : MuRVObject M₀ S 0 :=
  MuRVObject.point (rvSign s) (rvSign_mem neg s) (rvSign_ne_zero s)

/-- The point `[-1]` of `μRV[0]`, with the volume form `rv(-1)`. -/
abbrev minusOnePointRV (neg : rv O (-1) ∈ S.carrier .rv) : MuRVObject M₀ S 0 :=
  rvSignPoint neg (-1)

theorem cls_rvSignPoint_one (neg : rv O (-1) ∈ S.carrier .rv) :
    (muRV M₀ S).cls (rvSignPoint neg 1) = 1 :=
  cls_point_eq_one_rv _ _ rvSign_one

theorem cls_rvSignPoint_mul (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (neg : rv O (-1) ∈ S.carrier .rv) (s s' : ℤˣ) :
    (muRV M₀ S).cls (rvSignPoint neg s) * (muRV M₀ S).cls (rvSignPoint neg s') =
      (muRV M₀ S).cls (rvSignPoint neg (s * s')) := by
  rw [cls_point_mul_rv laws sat]
  exact cls_point_congr_rv _ _ _ _ (rvSign_mul s s').symm

/-- `[-1]^n` is the point with the volume form `(-1)^n`. -/
theorem cls_minusOnePointRV_pow (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) (neg : rv O (-1) ∈ S.carrier .rv) (n : ℕ) :
    (muRV M₀ S).cls (minusOnePointRV neg) ^ n = (muRV M₀ S).cls (rvSignPoint neg ((-1) ^ n)) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, cls_rvSignPoint_one]
  | succ n ih => rw [pow_succ, ih, cls_rvSignPoint_mul laws sat, pow_succ]

/-- `[-1]^2 = 1` in `K₊ μRV[0]`. -/
theorem cls_minusOnePointRV_sq (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) (neg : rv O (-1) ∈ S.carrier .rv) :
    (muRV M₀ S).cls (minusOnePointRV neg) ^ 2 = 1 := by
  rw [cls_minusOnePointRV_pow laws sat, show ((-1 : ℤˣ) ^ 2) = 1 by decide, cls_rvSignPoint_one]

/-- **The exchange rule** (the paragraph after Definition 3.14), in `K₊ μRV[*]`:
`[A][B] = [-1]^{kl}[B][A]` for objects `A`, `B` of degrees `k`, `l`. -/
theorem exchange_rv (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (neg : rv O (-1) ∈ S.carrier .rv) {k l : ℕ} (A : MuRVObject M₀ S k) (B : MuRVObject M₀ S l) :
    (muRV M₀ S).cls A * (muRV M₀ S).cls B =
      (muRV M₀ S).cls (minusOnePointRV neg) ^ (k * l) *
        ((muRV M₀ S).cls B * (muRV M₀ S).cls A) := by
  have ht := rvSign_mem neg ((-1) ^ (k * l))
  have ht0 := rvSign_ne_zero (O := O) ((-1) ^ (k * l))
  have hts : rvSign (O := O) ((-1) ^ (k * l)) *
      residueRV O (((Equiv.Perm.sign (blockSwap k l)) : ℤ) : Residue O) = 1 := by
    rw [sign_blockSwap]
    exact rvSign_mul_self _
  rw [← cls_prod_rv laws sat A B, GradedScissors.cls_eq_of_iso (C := muRV M₀ S)
    (exchange_isomorphic_rv laws sat ht ht0 hts A B), cls_relabel_cast_rv laws sat,
    cls_prod_rv laws sat, cls_minusOnePointRV_pow laws sat neg, ← cls_prod_rv laws sat B A,
    cls_point_mul_comm_rv laws sat]

end IntegrationTCVF.Section3

module

public import TCVFSection4.LiftSemigroup
import all Section2.SignedValue

/-!
# The forgetful maps of Remark 4.29 on Grothendieck semigroups

* `MuGammaVFObject.restrict`, `MuGammaVFObject.restrictHom`: restrictions of objects of `μΓVF[k]`,
  as `MuVFObject.restrict` for `μVF[k]`.
* `muGammaVFLevels`: the presentation of the semigroups `K₊ μΓVF[k]`, as `muVFLevels`.
* `muVFToGammaLevel`, `muRVToGammaLevel`: the maps `F : K₊ μVF[k] → K₊ μΓVF[k]` and
  `F : K₊ μRV[k] → K₊ μΓRV[k]` induced by the forgetful functors.
* `MuGammaRVObject.lift_restrict_isomorphic`, `MuGammaRVObject.lpcls_lift_split`: the lift of a
  restriction and the additivity of `μΓL` on cuts.
-/

public section

noncomputable section

/-!
## Volume forms in `Γ`: the forgetful maps of Remark 4.29

* `MuVFObject.toGamma`: the object `(A, vrv ∘ ω)` of `μΓVF[k]` of an object `(A, ω)` of `μVF[k]`
  (the forgetful functor `F` on objects), as Section 3's `MuRVObject.toGamma` for `μRV`;
  `MuVFObject.Hom.toGamma`, `MuVFObject.Isomorphic.toGamma`: on morphisms.
* `MuGammaRVObject.lift`: the lift `μΓL` of an object of `μΓRV[k]`; `MuRVObject.lift_toGamma`: the
  square on objects.
-/

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

/-- The graph of `vrv ∘ ω` for an object `(A, ω)` of `μVF[k]` is definable. -/
theorem MuVFObject.definable_gammaForm {S : SortedSubstructure M₀} {k : ℕ}
    (𝒜 : MuVFObject M₀ S k) :
    DefinableRelation M₀ S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin 𝒜.rvArity)))
        (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
          ∃ h : a ∈ 𝒜.carrier, signedValue O hO.out (b .rv 0) =
            (signedLabel O hO.out (𝒜.form ⟨a, h⟩) : WithZero (SignedValueGroup O))) := by
  -- the point, the value `ω(x)` and a point with the same signed value
  have h1 := (MuVFObject.mixedPred_formExt 𝒜).comap id
    (Sum.elim (Sum.inl ∘ Sum.inl) fun _ => Sum.inr 0 :
      Fin 𝒜.rvArity ⊕ Fin 1 → (Fin 𝒜.rvArity ⊕ Fin 1) ⊕ Fin 1)
  have h2 := mixedPred_of_isRVSet (I := Fin k)
    (isRVSet_signedValue_eq (S := S) (I := Fin 2) 0 1)
    (![Sum.inl (Sum.inr 0), Sum.inr 0] : Fin 2 → (Fin 𝒜.rvArity ⊕ Fin 1) ⊕ Fin 1)
  refine (definableRelation_of_mixedPred_rv
    (Q := fun v t s => ∃ h : mixedPoint v t ∈ 𝒜.carrier, signedValue O hO.out s =
      (signedLabel O hO.out (𝒜.form ⟨_, h⟩) : WithZero (SignedValueGroup O)))
    ((((h1.and h2).comap (Sum.inl : Fin k → Fin k ⊕ Empty) id).exists_mixed (Y := Empty)
      (Z := Fin 1)).congr fun v t => ?_)).congr
      fun a b => ?_
  · constructor
    · rintro ⟨_, r, ⟨hC0, hr⟩, hs⟩
      have hC : mixedPoint v (t ∘ Sum.inl) ∈ 𝒜.carrier := hC0
      refine ⟨hC, ?_⟩
      have hr' : r 0 = MuVFObject.formExt 𝒜 (v, t ∘ Sum.inl) := hr
      rw [MuVFObject.formExt_of_mem 𝒜 hC] at hr'
      have hs' : signedValue O hO.out (t (Sum.inr 0)) = signedValue O hO.out (r 0) := hs
      rw [hs', hr', signedLabel_coe O hO.out (𝒜.form_ne_zero _)]
    · rintro ⟨hC, hs⟩
      refine ⟨Empty.elim, fun _ => MuVFObject.formExt 𝒜 (v, t ∘ Sum.inl), ⟨hC, rfl⟩, ?_⟩
      change signedValue O hO.out (t (Sum.inr 0)) =
        signedValue O hO.out (MuVFObject.formExt 𝒜 (v, t ∘ Sum.inl))
      rw [hs, MuVFObject.formExt_of_mem 𝒜 hC, signedLabel_coe O hO.out (𝒜.form_ne_zero _)]
  · rw [mixedPoint_eta]

/-- **The forgetful map of Remark 4.29** on objects: `(A, ω) ↦ (A, vrv ∘ ω)`. -/
@[expose]
def MuVFObject.toGamma {S : SortedSubstructure M₀} {k : ℕ} (𝒜 : MuVFObject M₀ S k) :
    MuGammaVFObject M₀ S k where
  rvArity := 𝒜.rvArity
  carrier := 𝒜.carrier
  definable := 𝒜.definable
  dimension := 𝒜.dimension
  finiteFibers := 𝒜.finiteFibers
  form x := signedLabel O hO.out (𝒜.form x)
  form_graph := MuVFObject.definable_gammaForm 𝒜

/-- **The lifting map `μΓL` of Remark 4.29** on objects: `(U, f, ω) ↦ (L U, L ω)` for an object of
`μΓRV[k]`, with `L ω(a, u) = ω(u)`. -/
@[expose]
def MuGammaRVObject.lift {S : SortedSubstructure M₀} {k : ℕ} (U : MuGammaRVObject M₀ S k) :
    MuGammaVFObject M₀ S k where
  rvArity := U.arity
  carrier := ObjectLift.carrier U.toRVObject
  definable := ObjectLift.definable U.toRVObject
  dimension := (liftFieldObject U.toRVObject).dimension
  finiteFibers := (liftFieldObject U.toRVObject).finiteFibers
  form x := U.form (ObjectLift.tag U.toRVObject x)
  form_graph := Section4.definable_liftFormGraph U.toRVObject (signedValue O hO.out)
    (fun x => (U.form x : WithZero (SignedValueGroup O))) U.form_graph

/-- **The square of Remark 4.29 commutes on objects**: forgetting to `Γ` after lifting is lifting
after forgetting. -/
theorem MuRVObject.lift_toGamma {S : SortedSubstructure M₀} {k : ℕ} (U : MuRVObject M₀ S k) :
    MuVFObject.toGamma (MuRVObject.lift U) = MuGammaRVObject.lift U.toGamma :=
  rfl

omit hO in
/-- The signed valuation is `vrv ∘ rv`. -/
theorem signedValuation_eq_signedValue_rv (hO' : IsOrderConvex O) (x : K) :
    signedValuation O hO' x = signedValue O hO' (rv O x) := by unfold signedValuation; rfl

/-- **The forgetful map of Remark 4.29 on morphisms**: a morphism of `μVF[k]` is a morphism of
`μΓVF[k]` between the objects with the forms `vrv ∘ ω` (the Jacobian identity read through `vrv`,
`vrv ∘ rv` being the signed valuation). -/
@[expose]
def MuVFObject.Hom.toGamma {S : SortedSubstructure M₀} {k : ℕ} {𝒜 ℬ : MuVFObject M₀ S k}
    (φ : 𝒜.Hom ℬ) : (MuVFObject.toGamma 𝒜).Hom (MuVFObject.toGamma ℬ) where
  toEssential := φ.toEssential
  generic := by
    obtain ⟨N, hN, hNk, h⟩ := φ.generic
    refine ⟨N, hN, hNk, fun x hx => ?_⟩
    obtain ⟨J, hJ, he⟩ := h x hx
    refine ⟨J, hJ, ?_⟩
    have e1 := signedLabel_coe O hO.out
      (𝒜.form_ne_zero ⟨x.val, φ.toEssential.domain_subset x.property⟩)
    have e2 := signedLabel_coe O hO.out (ℬ.form_ne_zero
      ⟨(φ.toEssential.equiv x).val, φ.toEssential.range_subset (φ.toEssential.equiv x).property⟩)
    rw [signedValuation_eq_signedValue_rv]
    exact e1.trans ((congrArg (signedValue O hO.out) he).trans
      ((map_mul _ _ _).trans (congrArg (· * signedValue O hO.out (rv O J)) e2.symm)))

theorem MuVFObject.Isomorphic.toGamma {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 ℬ : MuVFObject M₀ S k} (h : 𝒜.Isomorphic ℬ) :
    (MuVFObject.toGamma 𝒜).Isomorphic (MuVFObject.toGamma ℬ) :=
  let ⟨φ⟩ := h
  ⟨MuVFObject.Hom.toGamma φ⟩

end IntegrationTCVF.Section4

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

/-- The restriction of an object of `μΓVF[k]` to a definable subset of its points. -/
@[expose]
def MuGammaVFObject.restrict {S : SortedSubstructure M₀} {k : ℕ} (A : MuGammaVFObject M₀ S k)
    (D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin A.rvArity))))
    (hD : SortedDefinableOver M₀ S.carrier D) (hDA : D ⊆ A.carrier) :
    MuGammaVFObject M₀ S k :=
  IntegrationTCVF.Section3.MuGammaVFObject.restrict A D hD hDA

/-- An object of `μΓVF[k]` is isomorphic to its restriction to a definable subset whose complement
has `VF`-dimension less than `k` (the `Γ`-version of `MuVFObject.restrictHom`). -/
@[expose]
def MuGammaVFObject.restrictHom {S : SortedSubstructure M₀} (reg : VFRegularity S) {k : ℕ}
    (A : MuGammaVFObject M₀ S k)
    (D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin A.rvArity))))
    (hD : SortedDefinableOver M₀ S.carrier D) (hDA : D ⊆ A.carrier)
    (hsmall : VFDimLT (A.carrier \ D) k) : A.Hom (MuGammaVFObject.restrict A D hD hDA) :=
  ⟨Section4.restrictionEssentialBijection hD hDA hsmall,
    Section4.EssentialBijection.JacobianOne.preserves
      (Section4.restrictionEssentialBijection_jacobianOne reg hD hDA hsmall)
      (signedValuation O hO.out) (map_one (signedValuation O hO.out))
      (ω := fun x => A.form x) (σ := fun x => (Section4.MuGammaVFObject.restrict A D hD hDA).form x)
      (fun _ => rfl)⟩

variable (O L P) in
/-- The degree-wise presentation of the categories `μΓVF[k]`, as `muVFLevels` for `μVF[k]`. -/
@[expose]
def muGammaVFLevels (S : SortedSubstructure M₀) : GradedScissors :=
  { IntegrationTCVF.Section3.muGammaVF S with IsProduct := fun _ _ _ => False }

variable (O L P) in
/-- **The forgetful map `F : K₊ μVF[k] → K₊ μΓVF[k]` of Remark 4.29.** -/
@[expose]
def muVFToGammaLevel (S : SortedSubstructure M₀) (k : ℕ) :
    (muVFLevels O L P S).LevelPlus k →+ (muGammaVFLevels O L P S).LevelPlus k :=
  GradedScissors.levelPlusMap (muGammaVFLevels O L P S) (fun A => MuVFObject.toGamma A)
    (fun _ _ h => MuVFObject.Isomorphic.toGamma h)
    (fun _ _ _ ⟨D₁, D₂, h₁, h₂, h₁A, h₂A, hdisj, hcov, hB, hC⟩ =>
      ⟨D₁, D₂, h₁, h₂, h₁A, h₂A, hdisj, hcov, MuVFObject.Isomorphic.toGamma hB,
        MuVFObject.Isomorphic.toGamma hC⟩)
    (fun _ h => h)

/-- **The forgetful map `F : K₊ μRV[k] → K₊ μΓRV[k]` of Remark 4.29.** -/
@[expose]
def muRVToGammaLevel (S : SortedSubstructure M₀) (k : ℕ) :
    (muRV M₀ S).LevelPlus k →+ (muGammaRV M₀ S).LevelPlus k :=
  GradedScissors.levelPlusMap (muGammaRV M₀ S) (fun U => MuRVObject.toGamma U)
    (fun _ _ h => MuRVObject.isomorphic_toGamma h)
    (fun _ _ _ ⟨A, B, hA, hB, hAU, hBU, hdisj, hcov, hV, hW⟩ =>
      ⟨A, B, hA, hB, hAU, hBU, hdisj, hcov, MuRVObject.isomorphic_toGamma hV,
        MuRVObject.isomorphic_toGamma hW⟩)
    (fun _ h => h)

theorem muVFToGammaLevel_lpcls (S : SortedSubstructure M₀) {k : ℕ} (A : MuVFObject M₀ S k) :
    muVFToGammaLevel O L P S k (GradedScissors.lpcls A) =
      GradedScissors.lpcls (C := muGammaVFLevels O L P S) (MuVFObject.toGamma A) :=
  GradedScissors.levelPlusMap_lpcls (C := muVFLevels O L P S) _ _ _ _ _ A

theorem muRVToGammaLevel_lpcls (S : SortedSubstructure M₀) {k : ℕ} (U : MuRVObject M₀ S k) :
    muRVToGammaLevel S k (GradedScissors.lpcls U) =
      GradedScissors.lpcls (C := muGammaRV M₀ S) (MuRVObject.toGamma U) :=
  GradedScissors.levelPlusMap_lpcls (C := muRV M₀ S) _ _ _ _ _ U

/-! ### Lifts of restrictions in `μΓVF[k]` -/

/-- **A unimodular map is a morphism of `μΓVF[k]`** (the `Γ`-version of `IsUnimodularOn.toHom`). -/
@[expose]
def IsUnimodularOn.toGammaHom {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 ℬ : MuGammaVFObject M₀ S k}
    {f : (Fin k → K) × (Fin 𝒜.rvArity → RV0 O) → (Fin k → K) × (Fin ℬ.rvArity → RV0 O)}
    (h : IsUnimodularOn S (fromSorted 𝒜.carrier) f)
    (himg : f '' fromSorted 𝒜.carrier = fromSorted ℬ.carrier)
    (hform : ∀ x (hx : x ∈ 𝒜.carrier) y (hy : y ∈ ℬ.carrier),
      mixedPoint (f (x .vf, x .rv)).1 (f (x .vf, x .rv)).2 = y → 𝒜.form ⟨x, hx⟩ = ℬ.form ⟨y, hy⟩) :
    𝒜.Hom ℬ :=
  ⟨EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff 𝒜.definable ℬ.definable
      h.injOn himg h.mixedPred_graph,
    Section4.EssentialBijection.JacobianOne.preserves
      (h.jacobianOne mem_fromSorted_iff mem_fromSorted_iff 𝒜.definable ℬ.definable
        h.injOn himg h.mixedPred_graph) (signedValuation O hO.out)
      (map_one (signedValuation O hO.out)) (ω := fun x => 𝒜.form x) (σ := fun x => ℬ.form x)
      (fun _ =>
        congrArg (fun w : SignedValueGroup O => (w : WithZero (SignedValueGroup O)))
          (hform _ _ _ _ rfl))⟩

/-- The lift of an empty object of `μΓRV[k]` is empty. -/
theorem MuGammaRVObject.lift_carrier_eq_empty {S : SortedSubstructure M₀} {k : ℕ}
    (U : MuGammaRVObject M₀ S k) (h : U.carrier = ∅) : (MuGammaRVObject.lift U).carrier = ∅ :=
  MuRVObject.lift_carrier_eq_empty (RVObject.withUnitForm U.toRVObject) h

/-- Restricting the signed lift to a set of tags gives the signed lift of the restriction. -/
theorem MuGammaRVObject.restrict_lift_eq {S : SortedSubstructure M₀} {k : ℕ}
    (U : MuGammaRVObject M₀ S k) {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A)
    (hAU : A ⊆ U.carrier) :
    Section4.MuGammaVFObject.restrict (Section4.MuGammaRVObject.lift U)
      (Section4.liftAbove (RVObject.withUnitForm U.toRVObject) A)
      (Section4.sortedDefinableOver_liftAbove (RVObject.withUnitForm U.toRVObject) hA)
      (fun _ hx => hx.1) = Section4.MuGammaRVObject.lift (U.restrict A hA hAU) := by
  unfold Section4.MuGammaVFObject.restrict IntegrationTCVF.Section3.MuGammaVFObject.restrict
    Section4.MuGammaRVObject.lift
  exact (MuGammaVFObject.mk.injEq ..).mpr
    ⟨rfl, heq_of_eq (Section4.liftAbove_eq_restrictTags_carrier U.toRVObject hA hAU),
      Section4.liftAbove_form_heq U.toRVObject hA hAU U.form⟩

/-- **The lift of a restriction is the restriction of the lift** in `μΓVF[k]` (the `Γ`-version of
`MuRVObject.lift_restrict_isomorphic`; the points above `A` are those of the lift of the object
with the form `1`). -/
theorem MuGammaRVObject.lift_restrict_isomorphic {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    {k : ℕ} (U : MuGammaRVObject M₀ S k) (A : Set (Fin U.arity → RV0 O)) (hA : isRVSet M₀ S A)
    (hAU : A ⊆ U.carrier) :
    (MuGammaRVObject.lift (U.restrict A hA hAU)).Isomorphic
      (MuGammaVFObject.restrict (MuGammaRVObject.lift U)
        (liftAbove (RVObject.withUnitForm U.toRVObject) A)
        (sortedDefinableOver_liftAbove (RVObject.withUnitForm U.toRVObject) hA)
        fun _ hx => hx.1) := by
  rw [Section4.MuGammaRVObject.restrict_lift_eq U hA hAU]
  exact ⟨MuGammaVFObject.Hom.refl Idim _⟩

/-- **`μΓL` is additive on cuts** (the `Γ`-version of `MuRVObject.lpcls_lift_split`). -/
theorem MuGammaRVObject.lpcls_lift_split {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    {k : ℕ} (U : MuGammaRVObject M₀ S k) {A B : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A)
    (hB : isRVSet M₀ S B) (hAU : A ⊆ U.carrier) (hBU : B ⊆ U.carrier) (hdisj : Disjoint A B)
    (hunion : A ∪ B = U.carrier) :
    (muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift U) =
      (muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift (U.restrict A hA hAU)) +
        (muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift (U.restrict B hB hBU)) := by
  let U₁ := RVObject.withUnitForm U.toRVObject
  obtain ⟨hdisj', hcov⟩ := Section4.liftAbove_cut U₁ hdisj hunion
  exact GradedScissors.lpcls_eq_add ⟨Section4.liftAbove U₁ A, Section4.liftAbove U₁ B,
    Section4.sortedDefinableOver_liftAbove U₁ hA, Section4.sortedDefinableOver_liftAbove U₁ hB,
    fun _ hx => hx.1, fun _ hx => hx.1, hdisj', hcov,
    (Section4.MuGammaRVObject.lift_restrict_isomorphic Idim U A hA hAU).map
      (MuGammaVFObject.Hom.symm Idim),
    (Section4.MuGammaRVObject.lift_restrict_isomorphic Idim U B hB hBU).map
      (MuGammaVFObject.Hom.symm Idim)⟩

end IntegrationTCVF.Section4

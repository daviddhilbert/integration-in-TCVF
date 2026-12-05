module

public import TCVFSection4.ProperPreparation
public import TCVFSection4.FormGraph
public import TCVFSection4.ContinuousCovariance
import all TCVFSection4.FormGraph
public import TCVFSection4.Lifting

/-!
# Definition 4.21 and Definition 4.26 · Relatively unary morphisms and the categories `μVF^◇[k]`

Definition 4.21: a map of sets with `RV`-coordinates is relatively unary in the `i`-th field
coordinate if it fixes the other field coordinates (`RelativelyUnaryOn`; the `RV`-coordinates may
change, as for the tags of centripetal transformations). A step that fixes every field coordinate
(`FieldFixedOn`, a recoding of the `RV`-coordinates) is relatively unary in every coordinate; it is
allowed separately so that the case `k = 0` is covered (`IsUnaryStepOn`).

Remark 4.17: an object of `μVF[k]` is proper invariant if its points form a proper invariant set and
its volume form is proper covariant (`MuVFObject.IsProperInvariantObject`).

Definition 4.26: the morphisms of `μVF^◇[k]` are the composites of continuous proper covariant
relatively unary morphisms between proper invariant objects. `DiamondStep 𝒜 ℬ` is one such
morphism: a relatively unary map of the points of `𝒜` onto those of `ℬ`, injective, with a
definable graph, continuous on its `VF`-fibers, proper covariant, and with the volume forms related
by the Jacobian generically (`DiamondStep.toHom`: it is a morphism of `μVF[k]`). The Grothendieck
semigroups `K₊ μVF^◇[k]` are those of the presentation `muVFDiamondLevels` (proper invariant
objects, one step as isomorphism, cuts into definable parts); composites and inverses of steps are
taken care of by the congruence that defines `K₊`.
-/

public section

noncomputable section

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

/-! ### Definition 4.21 -/

section Unary

variable {k r r' : ℕ}

/-- **Definition 4.21**: `f` is relatively unary in the `i`-th field coordinate on `A`: it fixes
the other field coordinates. -/
@[expose]
def RelativelyUnaryOn (i : Fin k) (A : Set ((Fin k → K) × (Fin r → RV0 O)))
    (f : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)) : Prop :=
  ∀ x ∈ A, ∀ j, j ≠ i → (f x).1 j = x.1 j

/-- `f` fixes every field coordinate on `A` (it only recodes the `RV`-coordinates). -/
@[expose]
def FieldFixedOn (A : Set ((Fin k → K) × (Fin r → RV0 O)))
    (f : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)) : Prop :=
  ∀ x ∈ A, (f x).1 = x.1

/-- One relatively unary step: relatively unary in some field coordinate, or fixing all of them. -/
@[expose]
def IsUnaryStepOn (A : Set ((Fin k → K) × (Fin r → RV0 O)))
    (f : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)) : Prop :=
  (∃ i, RelativelyUnaryOn (O := O) i A f) ∨ FieldFixedOn (O := O) A f

end Unary

/-! ### Proper invariant objects and diamond steps -/

/-- **Remark 4.17 for objects of `μVF[k]`**: the points form a proper invariant set and the volume
form is proper covariant. -/
@[expose]
def MuVFObject.IsProperInvariantObject {S : SortedSubstructure M₀} {k : ℕ}
    (𝒜 : MuVFObject M₀ S k) : Prop :=
  IsProperInvariantPair (L := L) (P := P) (fromSorted 𝒜.carrier) (MuVFObject.formExt 𝒜)

/-- **Definition 4.26, one morphism**: a continuous proper covariant relatively unary morphism of
`μVF[k]`, given by a map of the points of `𝒜` onto those of `ℬ`. -/
structure DiamondStep {S : SortedSubstructure M₀} {k : ℕ} (𝒜 ℬ : MuVFObject M₀ S k) where
  /-- The map of points. -/
  map : (Fin k → K) × (Fin 𝒜.rvArity → RV0 O) → (Fin k → K) × (Fin ℬ.rvArity → RV0 O)
  unary : IsUnaryStepOn (O := O) (fromSorted 𝒜.carrier) map
  injOn : InjOn map (fromSorted 𝒜.carrier)
  image : map '' fromSorted 𝒜.carrier = fromSorted ℬ.carrier
  graph : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted 𝒜.carrier) map)
  /-- Continuity of the `VF`-fibers. -/
  cont : ∀ s s', ContinuousOn (fiberMap map s) (fiberDom (fromSorted 𝒜.carrier) map s s')
  covariant : IsProperCovariant (L := L) O P (fromSorted 𝒜.carrier) map
  /-- The volume forms are related by the Jacobian outside a definable set of `VF`-dimension
  less than `k`. -/
  jacobian : ∃ N, SortedDefinableOver M₀ S.carrier N ∧ VFDimLT N k ∧
    ∀ x ∈ 𝒜.carrier, x ∉ N → ∀ J : K, HasVFJacobianAt (fun a => (map (a, x .rv)).1) (x .vf) J →
      MuVFObject.formExt 𝒜 (x .vf, x .rv) = MuVFObject.formExt ℬ (map (x .vf, x .rv)) * rv O J

variable (O L P) in
/-- **Definition 4.26**: the degree-wise presentation of `μVF^◇[k]`: proper invariant objects of
`μVF[k]`, one diamond step as isomorphism, empty objects and cuts into two disjoint definable parts
(each part related to the corresponding object by a diamond step). -/
@[expose]
def muVFDiamondLevels (S : SortedSubstructure M₀) : GradedScissors where
  Obj k := {𝒜 : MuVFObject M₀ S k // MuVFObject.IsProperInvariantObject 𝒜}
  Iso 𝒜 ℬ := Nonempty (DiamondStep 𝒜.1 ℬ.1)
  IsEmpty 𝒜 := 𝒜.1.carrier = ∅
  IsUnit 𝒜 := ∃ x, 𝒜.1.carrier = {x} ∧ ∀ y, 𝒜.1.form y = 1
  IsCut 𝒜 ℬ 𝒞 := ∃ (D₁ D₂ : Set (SortedAssignment (CanonicalSort O)
      (MixedVariables _ (Fin 𝒜.1.rvArity))))
    (h₁ : SortedDefinableOver M₀ S.carrier D₁) (h₂ : SortedDefinableOver M₀ S.carrier D₂)
    (h₁A : D₁ ⊆ 𝒜.1.carrier) (h₂A : D₂ ⊆ 𝒜.1.carrier), Disjoint D₁ D₂ ∧ D₁ ∪ D₂ = 𝒜.1.carrier ∧
      Nonempty (DiamondStep (MuVFObject.restrict 𝒜.1 D₁ h₁ h₁A) ℬ.1) ∧
        Nonempty (DiamondStep (MuVFObject.restrict 𝒜.1 D₂ h₂ h₂A) 𝒞.1)
  IsProduct _ _ _ := False

/-! ### Basic properties -/

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Maps agreeing on the source have the same fiber domains and ranges and agree on each fiber. -/
theorem diamond_fiber_eqOn {k k' r r' : ℕ}
    {A : Set ((Fin k → K) × (Fin r → RV0 O))}
    {f g : (Fin k → K) × (Fin r → RV0 O) → (Fin k' → K) × (Fin r' → RV0 O)}
    (he : EqOn f g A) (s : Fin r → RV0 O) (t : Fin r' → RV0 O) :
    fiberDom A f s t = fiberDom A g s t ∧
      EqOn (fiberMap f s) (fiberMap g s) (fiberDom A g s t) ∧
      fiberRan A f s t = fiberRan A g s t := by
  have hd : fiberDom A f s t = fiberDom A g s t :=
    Set.ext fun _ => and_congr_right fun ha => by rw [he ha]
  have hm : EqOn (fiberMap f s) (fiberMap g s) (fiberDom A g s t) :=
    fun _ ha => congrArg Prod.fst (he ha.1)
  exact ⟨hd, hm, by rw [fiberRan, hd, hm.image_eq, ← fiberRan]⟩

section Jacobian

variable {k r r' : ℕ}

local notation "Pts[" k ", " r "]" =>
  SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))
local notation "Pairs[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)

/-- The Jacobian identity for the field part of a map, away from a small definable set. -/
abbrev DiamondJacobianOn {S : SortedSubstructure M₀} {W : Type*} [Mul W]
    (χ : K → W) {A : Set Pts[k, r]} {f : Pairs[k, r] → Pairs[k, r']}
    (ω : Pairs[k, r] → W) (σ : Pairs[k, r'] → W) : Prop :=
  ∃ N, SortedDefinableOver M₀ S.carrier N ∧ VFDimLT N k ∧
    ∀ x ∈ A, x ∉ N → ∀ J : K, HasVFJacobianAt (fun a => (f (a, x .rv)).1) (x .vf) J →
      ω (x .vf, x .rv) = σ (f (x .vf, x .rv)) * χ J

/-- A diamond form identity holds at the regular Jacobian, on both the essential bijection
and its total field map. -/
theorem diamond_regular_jacobian {S : SortedSubstructure M₀}
    (I : MuVFInputs S) {W : Type*} [Mul W] (χ : K → W)
    {A : Set Pts[k, r]} {B : Set Pts[k, r']} (hA : SortedDefinableOver M₀ S.carrier A)
    (hB : SortedDefinableOver M₀ S.carrier B) {f : Pairs[k, r] → Pairs[k, r']}
    (hi : InjOn f (fromSorted A)) (himg : f '' fromSorted A = fromSorted B)
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A) f))
    {ω : Pairs[k, r] → W} {σ : Pairs[k, r'] → W}
    (hjac : DiamondJacobianOn (S := S) (A := A) (f := f) χ ω σ) :
    let e := EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff hA hB hi himg hf
    ∃ N, SortedDefinableOver M₀ S.carrier N ∧ VFDimLT N k ∧
      ∀ x : e.domain, x.val ∉ N → ∃ J : K, e.HasVFJacobian x J ∧
        HasVFJacobianAt (fun a => (f (a, x.val .rv)).1) (x.val .vf) J ∧
        ω (x.val .vf, x.val .rv) = σ (f (x.val .vf, x.val .rv)) * χ J := by
  let e := EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff hA hB hi himg hf
  obtain ⟨R, hR, hRk, hreg⟩ := I.reg e
  obtain ⟨N, hN, hNk, hjac⟩ := hjac
  refine ⟨R ∪ N, hR.union hN, I.union hR hN hRk hNk, fun x hx => ?_⟩
  obtain ⟨D, -, hJ⟩ := EssentialBijection.hasVFJacobian_of_isRegularAt e
    (hreg x fun hxR => hx (Or.inl hxR))
  have hJmap : HasVFJacobianAt (fun a => (f (a, x.val .rv)).1) (x.val .vf) D.det := by
    obtain ⟨U, g, hU, hxU, hval, D', hD', hdet⟩ := hJ
    have heq : EqOn g (fun a => (f (a, x.val .rv)).1) U := fun a ha => by
      obtain ⟨_, -, he⟩ := hval a ha
      exact he.symm
    exact ⟨D', fun i j => hasOrderDerivativeAt_partial_congr hU hxU heq (hD' i j), hdet⟩
  exact ⟨D.det, hJ, hJmap, hjac x.val x.property (fun hxN => hx (Or.inr hxN)) _ hJmap⟩

/-- For a total bijection the diamond Jacobian identity agrees with preservation of forms. -/
theorem diamond_jacobian_iff_preserves {S : SortedSubstructure M₀}
    (I : MuVFInputs S) {W : Type*} [CommGroupWithZero W] (χ : K → W)
    {A : Set Pts[k, r]} {B : Set Pts[k, r']} (hA : SortedDefinableOver M₀ S.carrier A)
    (hB : SortedDefinableOver M₀ S.carrier B) {f : Pairs[k, r] → Pairs[k, r']}
    (hi : InjOn f (fromSorted A)) (himg : f '' fromSorted A = fromSorted B)
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A) f))
    (ω : Pairs[k, r] → W) (σ : Pairs[k, r'] → W) :
    DiamondJacobianOn (S := S) (A := A) (f := f) χ ω σ ↔
      (EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff hA hB hi himg hf).Preserves
        χ (fun x => ω (x.val .vf, x.val .rv)) (fun y => σ (y.val .vf, y.val .rv)) := by
  constructor
  · intro hjac
    obtain ⟨N, hN, hNk, h⟩ :=
      IntegrationTCVF.Section4.diamond_regular_jacobian I χ hA hB hi himg hf hjac
    refine ⟨N, hN, hNk, fun x hx => ?_⟩
    obtain ⟨J, hJ, -, hlaw⟩ := h x hx
    exact ⟨J, hJ, hlaw⟩
  · rintro ⟨N, hN, hNk, hjac⟩
    refine ⟨N, hN, hNk, fun x hx hxN J hJ => ?_⟩
    obtain ⟨J₀, hJ₀, h⟩ := hjac ⟨x, hx⟩ hxN
    have hJ' : J = J₀ := EssentialBijection.ofInjOn_jacobian_eq
      mem_fromSorted_iff mem_fromSorted_iff hA hB hi himg hf hJ₀ hJ
    exact hJ'.symm ▸ h

end Jacobian

/-- **A diamond step is a morphism of `μVF[k]`**. -/
noncomputable def DiamondStep.toHom {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    {𝒜 ℬ : MuVFObject M₀ S k} (f : DiamondStep 𝒜 ℬ) : 𝒜.Hom ℬ := by
  let e := EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff
    𝒜.definable ℬ.definable f.injOn f.image f.graph
  refine ⟨e, ?_⟩
  obtain ⟨N, hN, hNk, hjac⟩ :=
    (IntegrationTCVF.Section4.diamond_jacobian_iff_preserves I (rv O)
      𝒜.definable ℬ.definable f.injOn f.image f.graph
      (MuVFObject.formExt 𝒜) (MuVFObject.formExt ℬ)).mp f.jacobian
  refine ⟨N, hN, hNk, fun x hx => ?_⟩
  obtain ⟨J, hJ, he⟩ := hjac x hx
  rw [← IntegrationTCVF.Section4.MuVFObject.formExt_eq 𝒜 _ (e.domain_subset x.property),
    ← IntegrationTCVF.Section4.MuVFObject.formExt_eq ℬ _ (e.range_subset (e.equiv x).property)]
  exact ⟨J, hJ, he⟩

/-- **The identity of a proper invariant object is a diamond step.** -/
noncomputable def DiamondStep.refl {S : SortedSubstructure M₀} {k : ℕ}
    (𝒜 : MuVFObject M₀ S k)
    (h : MuVFObject.IsProperInvariantObject 𝒜) : DiamondStep 𝒜 𝒜 := by
  let A := fromSorted 𝒜.carrier
  have hA : IsProperInvariant O A := h.1
  have hdef := mixedPred_of_sorted mem_fromSorted_iff 𝒜.definable
  have heq : MixedPred (O := O) (J := L) (P := P) S
      (I := Fin k ⊕ Fin k) (R := Fin 𝒜.rvArity ⊕ Fin 𝒜.rvArity)
      (fun v t => (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)) :=
    ((MixedPred.iInter fun i => MixedPred.eq_vf (Sum.inl i) (Sum.inr i)).and
      (MixedPred.iInter fun j => MixedPred.eq_rv (Sum.inl j) (Sum.inr j))).congr fun _ _ => by
        simp only [Prod.ext_iff, funext_iff, Function.comp_apply]
  refine
    { map := id
      unary := Or.inr fun _ _ => rfl
      injOn := injOn_id _
      image := image_id _
      graph := (hdef.comap Sum.inl Sum.inl).and heq
      cont := fun _ _ => continuous_id.continuousOn
      covariant := ?_
      jacobian := ?_ }
  · have hf : MapDefinable (L := L) (P := P) (id : _ → _) := MixedPred.toTop heq
    obtain ⟨γ, hγ, hinv⟩ := hA.radius
    have hγdef := valueGraphDefinable_const (MixedPred.toTop hdef) hf γ
    refine ⟨hA.bounded, ?_, hA.doublyBounded, ?_, fun _ => γ, fun _ => γ, hγdef, hγdef, ?_⟩
    · simpa only [image_id] using hA.bounded
    · simpa only [image_id] using hA.doublyBounded
    · rintro u ⟨a, _, hs⟩
      change leftPart u = rightPart u at hs
      have hdom : fiberDom A id (leftPart u) (rightPart u) = vfFiber A (leftPart u) := by
        ext b
        simp [fiberDom, vfFiber, hs]
      have hran : fiberRan A id (leftPart u) (rightPart u) = vfFiber A (leftPart u) := by
        change id '' fiberDom A id (leftPart u) (rightPart u) = _
        rw [image_id, hdom]
      rw [hdom, hran]
      exact ⟨hγ, hγ, fun _ _ _ _ hab => hab, hinv _, hinv _⟩
  · refine ⟨∅, sortedDefinableOver_empty, vfDimLT_empty k, fun x _ _ J hJ => ?_⟩
    have hJ₁ : J = 1 :=
      jacobian_eq_one_of_eqOn_id isOpen_univ (mem_univ _) (fun _ _ => rfl) hJ
    rw [hJ₁, map_one]
    exact (mul_one (M := RV0 O) _).symm

/-- **The inclusion `μVF^◇[k] → μVF[k]`** on Grothendieck semigroups: `[𝒜] ↦ [𝒜]`. -/
theorem exists_diamondToLevels {S : SortedSubstructure M₀} (I : MuVFInputs S) (k : ℕ) :
    ∃ ι : (muVFDiamondLevels O L P S).LevelPlus k →+ (muVFLevels O L P S).LevelPlus k,
      ∀ 𝒜, ι ((muVFDiamondLevels O L P S).lpcls 𝒜) = (muVFLevels O L P S).lpcls 𝒜.1 := by
  refine ⟨GradedScissors.levelPlusMap (C := muVFDiamondLevels O L P S) (muVFLevels O L P S)
      (fun 𝒜 => 𝒜.1) ?_ ?_ (fun _ h => h), GradedScissors.levelPlusMap_lpcls _ _ _ _ _⟩
  · rintro 𝒜 ℬ ⟨f⟩
    exact ⟨DiamondStep.toHom I f⟩
  · rintro 𝒜 ℬ 𝒞 ⟨D₁, D₂, h₁, h₂, h₁A, h₂A, hd, hu, ⟨f₁⟩, ⟨f₂⟩⟩
    exact ⟨D₁, D₂, h₁, h₂, h₁A, h₂A, hd, hu,
      ⟨DiamondStep.toHom I f₁⟩, ⟨DiamondStep.toHom I f₂⟩⟩

end IntegrationTCVF.Section4

/-!
## Proper invariant objects: a criterion, and lifts

* A criterion (`isProperInvariantObject_of_const`): an object of `μVF[k]` whose points form a
  proper invariant set and whose volume form is constant on the open polydiscs of one radius (at
  fixed `RV`-coordinates) is proper invariant (Lemma 2.33 bounds the values of the form).
* **The note after Definition 4.16, for objects** (`MuRVObject.isProperInvariantObject_lift`): the
  lift of an object of `μRV[k]` whose labels and coordinates are doubly bounded is a proper
  invariant object (its volume form is read off the `RV`-coordinates).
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
local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

attribute [local instance] Preorder.topology

variable {F : OrderedFieldTerms L}

/-- **A criterion for proper invariant objects**: proper invariant points and a volume form
constant on the open polydiscs of one radius. -/
theorem isProperInvariantObject_of_const (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ}
    (𝒜 : MuVFObject M₀ S k) (hA : IsProperInvariant O (fromSorted 𝒜.carrier))
    (hconst : ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ x ∈ fromSorted 𝒜.carrier, ∀ b ∈ openPolydisc O x.1 γ,
      (b, x.2) ∈ fromSorted 𝒜.carrier →
        MuVFObject.formExt 𝒜 (b, x.2) = MuVFObject.formExt 𝒜 x) :
    MuVFObject.IsProperInvariantObject 𝒜 := by
  have hF := I.section2.terms
  let A := fromSorted 𝒜.carrier
  let ω := MuVFObject.formExt 𝒜
  let f := formValue ω
  have hAdef : MixedPred ⊤ₛ (fun v t => (v, t) ∈ A) :=
    IntegrationTCVF.Section4.MixedPred.toTop (MixedPred.of_set 𝒜.definable)
  have hω : MixedPred ⊤ₛ (I := Fin k) (R := Fin 𝒜.rvArity ⊕ Fin 1)
      (fun v t => t (Sum.inr 0) = ω (v, t ∘ Sum.inl)) := by
    have hzero : MixedPred ⊤ₛ (I := Fin k) (R := Fin 𝒜.rvArity ⊕ Fin 1)
        (fun _ t => t (Sum.inr 0) = 0) := by
      unfold MixedPred
      convert SortedDefinableOver.coordinate_eq_term (M := M₀) (A := (⊤ₛ).carrier)
        (Var := VRVars (Fin k) (Fin 𝒜.rvArity ⊕ Fin 1)) .rv (Sum.inr 0)
        (rvOfVF (vfZeroTerm F)) using 1
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, eval_rvOfVF, realize_vfZeroTerm O hO.out P hF, map_zero]
    refine ((IntegrationTCVF.Section4.MixedPred.toTop (MuVFObject.mixedPred_formExt 𝒜)).or
      ((hAdef.comap id Sum.inl).not.and hzero)).congr fun v t => ?_
    by_cases h : mixedPoint v (t ∘ Sum.inl) ∈ 𝒜.carrier
    · simp [A, h, ω]
    · simp [A, h, ω, MuVFObject.formExt]
  have hf : MapDefinable (L := L) (P := P) f := by
    refine (hω.comap Sum.inl id).congr fun v t => ?_
    refine ⟨fun h => Prod.ext (Subsingleton.elim _ _) (funext fun j => ?_),
      fun h => (congrArg (fun y => y.2 0) h).symm⟩
    rw [Fin.fin_one_eq_zero j]
    exact h.symm
  obtain ⟨γ, hγ, hconst⟩ := hconst
  obtain ⟨δ, hδ, hinv⟩ := hA.radius
  have hρ : min δ γ ≠ 0 := (lt_min (zero_lt_iff.mpr hδ) (zero_lt_iff.mpr hγ)).ne'
  refine ⟨hA, isProperCovariant_formValue I hAdef hf hA ?_ ?_⟩
  · rintro ⟨a, t⟩ ha
    change MuVFObject.formExt 𝒜 (a, t) ≠ 0
    rw [MuVFObject.formExt_of_mem 𝒜 ha]
    exact 𝒜.form_ne_zero _
  · refine ⟨fun _ => min δ γ, fun _ => 1,
      valueGraphDefinable_const hAdef hf _, valueGraphDefinable_const hAdef hf _, ?_⟩
    intro u _
    refine ⟨hρ, one_ne_zero, (fun _ _ _ _ _ j => j.elim0), ?_, ?_⟩
    · refine (isInvariant_const_iff hρ).mpr ?_
      rintro a ⟨ha, hfa⟩ b hb
      have hbA : (b, leftPart u) ∈ A :=
        (isInvariant_const_iff hδ).mp (hinv (leftPart u)) a ha
          (openPolydisc_mono a (min_le_left _ _) hb)
      have he := hconst (a, leftPart u) ha b (openPolydisc_mono a (min_le_right _ _) hb) hbA
      exact ⟨hbA, (congrArg (fun r (_ : Fin 1) => r) he).trans hfa⟩
    · exact isInvariant_iff.mpr fun a b _ => by rw [Subsingleton.elim a b]

/-- **The note after Definition 4.16, for objects**: the lift of an object of `μRV[k]` whose
labels and coordinates are doubly bounded is a proper invariant object. -/
theorem MuRVObject.isProperInvariantObject_lift (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ}
    (U : MuRVObject M₀ S k) (hU : MuRVObject.IsDoublyBounded U)
    (hc : IsDoublyBoundedRV O U.carrier) :
    MuVFObject.IsProperInvariantObject (MuRVObject.lift U) := by
  refine IntegrationTCVF.Section4.isProperInvariantObject_of_const I (MuRVObject.lift U)
    (MuRVObject.isProperInvariant_lift U hU hc).1 ⟨1, one_ne_zero, ?_⟩
  rintro ⟨a, t⟩ ha b - hb
  rw [MuVFObject.formExt_of_mem _ hb, MuVFObject.formExt_of_mem _ ha]
  exact congrArg U.form (Subtype.ext
    ((ObjectLift.tag_val U.toRVObject ⟨_, hb⟩).trans
      (ObjectLift.tag_val U.toRVObject ⟨_, ha⟩).symm))

end IntegrationTCVF.Section4
